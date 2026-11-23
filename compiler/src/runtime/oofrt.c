#define _POSIX_C_SOURCE 200809L
#include "oofrt.h"

#include <pthread.h>
#include <sched.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

_Noreturn void oofrt_panic(const char *msg, const char *file, uint32_t line, uint32_t column) {
    fflush(stdout);
    fprintf(stderr, "panic: %s\n  at %s:%u:%u\n", msg, file, line, column);
    abort();
}

_Noreturn void oofrt_panic_error(const char *error, const char *callee, const char *file, uint32_t line,
                                 uint32_t column) {
    char msg[512];
    if (callee) {
        snprintf(msg, sizeof msg, "unhandled error %s from call to %s", error, callee);
    } else {
        snprintf(msg, sizeof msg, "error %s", error);
    }
    oofrt_panic(msg, file, line, column);
}

_Noreturn void oofrt_fail(const oofrt_site *site, const char *msg) {
    fflush(stdout);
    fprintf(stderr, "panic: runtime check %s in %s failed: %s\n  at %s:%u:%u\n", site->id, site->item, msg,
            site->file, site->line, site->column);
    abort();
}

/* malloc-compatible alignment is all the allocation functions provide */
static void oofrt_check_align(size_t align) {
    if (align > 16) {
        oofrt_panic("over-aligned allocations are not supported", "<runtime>", 0, 0);
    }
}

static void *oofrt_check_oom(void *p) {
    if (!p) {
        oofrt_panic("out of memory", "<runtime>", 0, 0);
    }
    return p;
}

void *oofrt_alloc(size_t size, size_t align) {
    /* the header is a multiple of 16 bytes, so the payload keeps the allocation's alignment */
    _Static_assert(sizeof(oofrt_header) % 16 == 0, "header size must keep 16 byte alignment");
    oofrt_check_align(align);
    return oofrt_payload_of(oofrt_check_oom(calloc(1, sizeof(oofrt_header) + (size ? size : 1))));
}

void oofrt_free(void *payload) {
    if (payload) {
        free(oofrt_header_of(payload));
    }
}

void *oofrt_alloc_bare(size_t size, size_t align) {
    oofrt_check_align(align);
    return oofrt_check_oom(malloc(size ? size : 1));
}

void oofrt_free_bare(void *payload) {
    free(payload);
}

/* --------------------------------------------------------------------------------------------- */
/* views                                                                                         */
/* --------------------------------------------------------------------------------------------- */

/* Replaces the view state of `root` by `update(old)` unless `update` reports a conflict (returns the reason, the
 * state is then unchanged). Atomic roots use a compare-and-swap loop. */
typedef const char *(*oofrt_view_update)(int64_t old, int64_t *new_views, const void *arg);

static const char *oofrt_update_views(oofrt_header *root, bool atomic, oofrt_view_update update, const void *arg) {
    int64_t old = oofrt_load_views(root, atomic);
    for (;;) {
        int64_t next;
        const char *why = update(old, &next, arg);
        if (why) {
            return why;
        }
        if (!atomic) {
            root->views = next;
            return NULL;
        }
        if (__atomic_compare_exchange_n(&root->views, &old, next, true, __ATOMIC_ACQ_REL, __ATOMIC_RELAXED)) {
            return NULL;
        }
    }
}

const char *oofrt_access_conflict(int64_t views, bool write) {
    int32_t lock = oofrt_lock_views(views), thread = oofrt_thread_views(views);
    if (lock != 0 && (write || lock == OOFRT_EXCLUSIVE)) {
        return "access conflicts with a held view";
    }
    if (thread >= OOFRT_SMU) {
        if (thread & OOFRT_SMU_WRITER) {
            if ((uint32_t)(thread & OOFRT_SMU_COUNT) != oofrt_thread_id()) {
                return "access to shared-mutable storage locked by another thread";
            }
        } else if ((thread & OOFRT_SMU_COUNT) == 0) {
            return "access to shared-mutable storage outside of a `lock` block";
        } else if (write) {
            return "write to shared-mutable storage that is only locked for reading";
        }
    } else if (thread < 0) {
        if ((uint32_t)-thread != oofrt_thread_id()) {
            return "access conflicts with the exclusive view of a running context";
        }
    } else if (thread > 0 && write) {
        return "write conflicts with the shared view of a running context";
    }
    return NULL;
}

static const char *oofrt_add_lock_view(int64_t old, int64_t *next, const void *arg) {
    bool exclusive = *(const bool *)arg;
    int32_t lock = oofrt_lock_views(old), thread = oofrt_thread_views(old);
    /* a lock view conflicts with the views of contexts like an access through the place */
    const char *why = oofrt_access_conflict(oofrt_views(0, thread), exclusive);
    if (why) {
        return why;
    }
    if (exclusive) {
        if (lock != 0) {
            return "exclusive view conflicts with a held view";
        }
        *next = oofrt_views(OOFRT_EXCLUSIVE, thread);
    } else {
        if (lock == OOFRT_EXCLUSIVE) {
            return "shared view conflicts with a held exclusive view";
        }
        *next = oofrt_views(lock + 1, thread);
    }
    return NULL;
}

static const char *oofrt_remove_lock_view(int64_t old, int64_t *next, const void *arg) {
    bool exclusive = *(const bool *)arg;
    int32_t lock = oofrt_lock_views(old);
    *next = oofrt_views(exclusive ? 0 : lock - 1, oofrt_thread_views(old));
    return NULL;
}

void oofrt_enter_view(oofrt_header *root, bool exclusive, bool atomic, const oofrt_site *site) {
    if (root) {
        const char *why = oofrt_update_views(root, atomic, oofrt_add_lock_view, &exclusive);
        if (why) {
            oofrt_fail(site, why);
        }
    }
}

void oofrt_exit_view(oofrt_header *root, bool exclusive, bool atomic) {
    if (root) {
        oofrt_update_views(root, atomic, oofrt_remove_lock_view, &exclusive);
    }
}

/* a context's view on a root it uses by link; `arg` is the view: exclusive or shared, and the thread id */
typedef struct oofrt_thread_view {
    oofrt_header *root;
    bool exclusive;
    uint32_t thread;
} oofrt_thread_view;

static const char *oofrt_add_thread_view(int64_t old, int64_t *next, const void *arg) {
    const oofrt_thread_view *v = arg;
    int32_t lock = oofrt_lock_views(old), thread = oofrt_thread_views(old);
    if (thread >= OOFRT_SMU) {
        return "a context cannot hold a view on shared-mutable storage";
    }
    if (lock != 0 && (v->exclusive || lock == OOFRT_EXCLUSIVE)) {
        return "the context's view conflicts with a held view";
    }
    if (v->exclusive) {
        if (thread != 0) {
            return "the context's exclusive view conflicts with the view of another context";
        }
        *next = oofrt_views(lock, -(int32_t)v->thread);
    } else {
        if (thread < 0) {
            return "the context's shared view conflicts with the exclusive view of another context";
        }
        *next = oofrt_views(lock, thread + 1);
    }
    return NULL;
}

static const char *oofrt_remove_thread_view(int64_t old, int64_t *next, const void *arg) {
    const oofrt_thread_view *v = arg;
    int32_t thread = oofrt_thread_views(old);
    *next = oofrt_views(oofrt_lock_views(old), v->exclusive ? 0 : thread - 1);
    return NULL;
}

/* --------------------------------------------------------------------------------------------- */
/* threads and shared-mutable storage                                                            */
/* --------------------------------------------------------------------------------------------- */

/* thread ids: 1 for the main thread, fresh ids for the threads of contexts (0: not assigned yet) */
static _Thread_local uint32_t oofrt_tid;
static uint32_t oofrt_next_tid = 2;
/* the context running on this thread (NULL on the main thread) */
static _Thread_local oofrt_task *oofrt_current_task;
/* number of shared-mutable locks the running thread holds (D45: it must not wait while holding one) */
static _Thread_local uint32_t oofrt_held_locks;

uint32_t oofrt_thread_id(void) {
    if (!oofrt_tid) {
        oofrt_tid = 1;
    }
    return oofrt_tid;
}

static uint32_t oofrt_fresh_tid(void) {
    uint32_t id = __atomic_fetch_add(&oofrt_next_tid, 1, __ATOMIC_RELAXED);
    if (id >= (uint32_t)OOFRT_SMU_WRITER) {
        oofrt_panic("too many contexts", "<runtime>", 0, 0);
    }
    return id;
}

void oofrt_check_no_locks(const oofrt_site *site) {
    if (oofrt_held_locks) {
        oofrt_fail(site, "waiting while holding a lock on shared-mutable storage could deadlock");
    }
}

/* tries to take the lock of one smu root; false if another thread holds a conflicting lock */
static bool oofrt_try_lock(oofrt_header *root, bool exclusive) {
    int64_t old = __atomic_load_n(&root->views, __ATOMIC_RELAXED);
    int32_t thread = oofrt_thread_views(old);
    int32_t next;
    if (exclusive) {
        if (thread != OOFRT_SMU) {
            return false;
        }
        next = OOFRT_SMU | OOFRT_SMU_WRITER | (int32_t)oofrt_thread_id();
    } else {
        if ((thread & OOFRT_SMU_WRITER) || (thread & OOFRT_SMU_COUNT) == OOFRT_SMU_COUNT) {
            return false;
        }
        next = thread + 1;
    }
    int64_t new_views = oofrt_views(oofrt_lock_views(old), next);
    return __atomic_compare_exchange_n(&root->views, &old, new_views, false, __ATOMIC_ACQUIRE, __ATOMIC_RELAXED);
}

static void oofrt_release_lock(oofrt_header *root, bool exclusive) {
    int64_t old = __atomic_load_n(&root->views, __ATOMIC_RELAXED);
    for (;;) {
        int32_t thread = oofrt_thread_views(old);
        int32_t next = exclusive ? OOFRT_SMU : thread - 1;
        int64_t new_views = oofrt_views(oofrt_lock_views(old), next);
        if (__atomic_compare_exchange_n(&root->views, &old, new_views, true, __ATOMIC_RELEASE, __ATOMIC_RELAXED)) {
            return;
        }
    }
}

/* The distinct roots of a lock block in address order (the global acquisition order), each with its strongest
 * mode. Returns their number. */
static size_t oofrt_lock_order(oofrt_header **roots, const bool *exclusive, size_t n, oofrt_header **out_roots,
                               bool *out_exclusive) {
    size_t m = 0;
    for (size_t i = 0; i < n; i++) {
        size_t j = 0;
        while (j < m && out_roots[j] != roots[i]) {
            j++;
        }
        if (j < m) {
            out_exclusive[j] = out_exclusive[j] || exclusive[i];
            continue;
        }
        /* insertion into the sorted prefix */
        size_t k = m++;
        while (k > 0 && (uintptr_t)out_roots[k - 1] > (uintptr_t)roots[i]) {
            out_roots[k] = out_roots[k - 1];
            out_exclusive[k] = out_exclusive[k - 1];
            k--;
        }
        out_roots[k] = roots[i];
        out_exclusive[k] = exclusive[i];
    }
    return m;
}

#define OOFRT_MAX_LOCKS 64

void oofrt_lock(oofrt_header **roots, const bool *exclusive, size_t n, const oofrt_site *site) {
    oofrt_header *order[OOFRT_MAX_LOCKS];
    bool modes[OOFRT_MAX_LOCKS];
    if (n > OOFRT_MAX_LOCKS) {
        oofrt_fail(site, "too many locks in one `lock` block");
    }
    size_t m = oofrt_lock_order(roots, exclusive, n, order, modes);
    for (size_t i = 0; i < m; i++) {
        for (unsigned spins = 0; !oofrt_try_lock(order[i], modes[i]); spins++) {
            if (spins >= 64) {
                sched_yield();
            }
        }
    }
    oofrt_held_locks += 1;
}

void oofrt_unlock(oofrt_header **roots, const bool *exclusive, size_t n) {
    oofrt_header *order[OOFRT_MAX_LOCKS];
    bool modes[OOFRT_MAX_LOCKS];
    size_t m = oofrt_lock_order(roots, exclusive, n, order, modes);
    for (size_t i = m; i-- > 0;) {
        oofrt_release_lock(order[i], modes[i]);
    }
    oofrt_held_locks -= 1;
}

/* --------------------------------------------------------------------------------------------- */
/* contexts                                                                                      */
/* --------------------------------------------------------------------------------------------- */

struct oofrt_task {
    pthread_t thread;
    uint32_t id;
    /* set by `oofrt_task_cancel`, read by `context::cancelled()` in the task */
    bool cancelled;
    void (*run)(void *env);
    void *env;
    void *result;
    oofrt_thread_view *views;
    size_t nviews, cap_views;
};

static void *oofrt_xrealloc(void *p, size_t size) {
    void *q = realloc(p, size ? size : 1);
    if (!q) {
        oofrt_panic("out of memory", "<runtime>", 0, 0);
    }
    return q;
}

void *oofrt_env_alloc(size_t size) {
    return oofrt_xrealloc(NULL, size);
}

oofrt_task *oofrt_task_new(void (*run)(void *env), void *env, void *result) {
    oofrt_task *t = oofrt_xrealloc(NULL, sizeof *t);
    *t = (oofrt_task){.id = oofrt_fresh_tid(), .run = run, .env = env, .result = result};
    return t;
}

void oofrt_task_view(oofrt_task *task, oofrt_header *root, bool exclusive, const oofrt_site *site) {
    if (!root) {
        return;
    }
    oofrt_thread_view v = {root, exclusive, task->id};
    const char *why = oofrt_update_views(root, true, oofrt_add_thread_view, &v);
    if (why) {
        oofrt_fail(site, why);
    }
    if (task->nviews == task->cap_views) {
        task->cap_views = task->cap_views ? task->cap_views * 2 : 4;
        task->views = oofrt_xrealloc(task->views, task->cap_views * sizeof *task->views);
    }
    task->views[task->nviews++] = v;
}

static void *oofrt_task_main(void *arg) {
    oofrt_task *t = arg;
    oofrt_tid = t->id;
    oofrt_current_task = t;
    t->run(t->env);
    return NULL;
}

void oofrt_task_start(oofrt_task *task) {
    if (pthread_create(&task->thread, NULL, oofrt_task_main, task) != 0) {
        oofrt_panic("cannot start a thread for a context", "<runtime>", 0, 0);
    }
}

void oofrt_task_join(oofrt_task *task) {
    if (pthread_join(task->thread, NULL) != 0) {
        oofrt_panic("cannot join the thread of a context", "<runtime>", 0, 0);
    }
    for (size_t i = 0; i < task->nviews; i++) {
        oofrt_update_views(task->views[i].root, true, oofrt_remove_thread_view, &task->views[i]);
    }
    task->nviews = 0;
}

void oofrt_task_cancel(oofrt_task *task) {
    __atomic_store_n(&task->cancelled, true, __ATOMIC_RELAXED);
    oofrt_task_join(task);
}

void *oofrt_task_result(oofrt_task *task) {
    return task->result;
}

void oofrt_task_free(oofrt_task *task) {
    free(task->views);
    free(task->env);
    free(task);
}

bool oofrt_cancelled(void) {
    return oofrt_current_task && __atomic_load_n(&oofrt_current_task->cancelled, __ATOMIC_RELAXED);
}

/* --------------------------------------------------------------------------------------------- */
/* isolation                                                                                     */
/* --------------------------------------------------------------------------------------------- */

static void oofrt_push_header(oofrt_header ***v, size_t *n, size_t *cap, oofrt_header *h) {
    if (*n == *cap) {
        *cap = *cap ? *cap * 2 : 16;
        *v = oofrt_xrealloc(*v, *cap * sizeof **v);
    }
    (*v)[(*n)++] = h;
}

void oofrt_iso_root(oofrt_iso *iso, oofrt_header *root) {
    oofrt_push_header(&iso->roots, &iso->nroots, &iso->cap_roots, root);
}

void oofrt_iso_link(oofrt_iso *iso, oofrt_header *root) {
    if (root) {
        oofrt_push_header(&iso->links, &iso->nlinks, &iso->cap_links, root);
    }
}

static int oofrt_cmp_headers(const void *a, const void *b) {
    uintptr_t x = (uintptr_t) * (oofrt_header *const *)a, y = (uintptr_t) * (oofrt_header *const *)b;
    return (x > y) - (x < y);
}

static bool oofrt_is_smu_root(oofrt_header *h) {
    return oofrt_thread_views(__atomic_load_n(&h->views, __ATOMIC_RELAXED)) >= OOFRT_SMU;
}

void oofrt_iso_finish(oofrt_iso *iso, const oofrt_site *site) {
    const char *why = NULL;
    qsort(iso->roots, iso->nroots, sizeof *iso->roots, oofrt_cmp_headers);
    uint64_t *internal = oofrt_xrealloc(NULL, iso->nroots * sizeof *internal);
    memset(internal, 0, iso->nroots * sizeof *internal);
    for (size_t i = 0; i < iso->nlinks && !why; i++) {
        oofrt_header *h = iso->links[i];
        oofrt_header **found = iso->nroots ? bsearch(&h, iso->roots, iso->nroots, sizeof *iso->roots, oofrt_cmp_headers)
                                           : NULL;
        if (found) {
            internal[found - iso->roots] += 1;
        } else if (h != iso->self && !oofrt_is_smu_root(h)) {
            why = "the value is not isolated: it contains a link to storage outside of it";
        }
    }
    for (size_t i = 0; i < iso->nroots && !why; i++) {
        if (__atomic_load_n(&iso->roots[i]->links, __ATOMIC_RELAXED) != internal[i]) {
            why = "the value is not isolated: a link from outside points into it";
        }
    }
    free(internal);
    free(iso->roots);
    free(iso->links);
    if (why) {
        oofrt_fail(site, why);
    }
}

void oofrt_check_not_ancestor(oofrt_header *owned, oofrt_header *destination, const oofrt_site *site) {
    for (oofrt_header *h = destination; h && h != OOFRT_FRAME_ROOT;) {
        OOFRT_OWNERSHIP_STEP();
        if (h == owned) {
            oofrt_fail(site, "moving the owner here would make the object own itself");
        }
        /* element storage continues at the holder of the array's handle */
        h = oofrt_is_storage(h) ? oofrt_untag_storage(h->parent) : h->parent;
    }
}

/* The capacity after growing a full array. */
static uint64_t oofrt_grown_cap(const oofrt_buffer *buf) {
    return buf->cap ? buf->cap * 2 : 4;
}

/* Moves the storage block `block` (NULL: none yet) to one with room for `prefix` bytes (the header, if any) and
 * `cap` elements. realloc grows in place or remaps large blocks instead of copying. Elements beyond the length
 * stay uninitialized: after a push they are written before being read. */
static void *oofrt_storage_grow(void *block, size_t prefix, uint64_t cap, size_t elem_size, size_t elem_align) {
    oofrt_check_align(elem_align);
    return oofrt_check_oom(realloc(block, prefix + cap * elem_size));
}

void oofrt_buffer_reserve_one(oofrt_buffer *buf, size_t elem_size, size_t elem_align, oofrt_header *storage_owner,
                              const oofrt_site *site) {
    if (buf->len < buf->cap) {
        return;
    }
    oofrt_header *old = buf->data ? oofrt_header_of(buf->data) : NULL;
    if (old && site) { /* no site: the relocation check was proven statically */
        oofrt_check_unlinked_atomic(old, site);
    }
    /* no link reaches the storage, so it may move; the header moves with it */
    uint64_t cap = oofrt_grown_cap(buf);
    oofrt_header *h = oofrt_storage_grow(old, sizeof(oofrt_header), cap, elem_size, elem_align);
    if (!old) {
        *h = (oofrt_header){0};
    }
    h->parent = storage_owner;
    buf->data = oofrt_payload_of(h);
    buf->cap = cap;
}

void oofrt_buffer_free(oofrt_buffer *buf) {
    oofrt_free(buf->data);
    *buf = (oofrt_buffer){0};
}

void oofrt_buffer_reserve_one_bare(oofrt_buffer *buf, size_t elem_size, size_t elem_align) {
    if (buf->len < buf->cap) {
        return;
    }
    uint64_t cap = oofrt_grown_cap(buf);
    buf->data = oofrt_storage_grow(buf->data, 0, cap, elem_size, elem_align);
    buf->cap = cap;
}

void oofrt_buffer_free_bare(oofrt_buffer *buf) {
    oofrt_free_bare(buf->data);
    *buf = (oofrt_buffer){0};
}

void oofrt_print_str(const char *bytes, size_t len) { fwrite(bytes, 1, len, stdout); }
void oofrt_print_i64(int64_t v) { printf("%lld", (long long)v); }
void oofrt_print_u64(uint64_t v) { printf("%llu", (unsigned long long)v); }
void oofrt_print_f64(double v) { printf("%g", v); }
void oofrt_print_bool(bool v) { fputs(v ? "true" : "false", stdout); }
void oofrt_print_char(uint8_t c) { putchar(c); }
void oofrt_print_newline(void) { putchar('\n'); }
