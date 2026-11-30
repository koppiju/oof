#if defined(__APPLE__)
#define _DARWIN_C_SOURCE 1
#else
#define _DEFAULT_SOURCE 1
#define _POSIX_C_SOURCE 200809L
#endif
#include "oofrt.h"

#include <errno.h>
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>

/* the environment: heap, panic output, threads and waiting (the SAL port) */
#include "oofrt_port_posix.c"

/* Writes the panic message formatted from `fmt` through the port and aborts; what was printed to standard output
 * comes first. */
_Noreturn static void oofrt_panic_out(const char *fmt, ...) {
    fflush(stdout);
    char text[1024];
    va_list args;
    va_start(args, fmt);
    int n = vsnprintf(text, sizeof text, fmt, args);
    va_end(args);
    if (n > 0) {
        oofport_panic_write(text, (size_t)n < sizeof text ? (size_t)n : sizeof text - 1);
    }
    oofport_abort();
}

/* A mutex on the port's address waits (Drepper, "Futexes Are Tricky", mutex 2): `state` 0 free, 1 locked,
 * 2 locked with possible waiters. Zero-initialized storage is a free mutex. */
typedef struct {
    uint32_t state;
} oofrt_mutex;

static void oofrt_mutex_lock(oofrt_mutex *m) {
    uint32_t c = 0;
    if (__atomic_compare_exchange_n(&m->state, &c, 1, false, __ATOMIC_ACQUIRE, __ATOMIC_RELAXED)) {
        return;
    }
    if (c != 2) {
        c = __atomic_exchange_n(&m->state, 2, __ATOMIC_ACQUIRE);
    }
    while (c != 0) {
        oofport_wait(&m->state, 2, 0);
        c = __atomic_exchange_n(&m->state, 2, __ATOMIC_ACQUIRE);
    }
}

static void oofrt_mutex_unlock(oofrt_mutex *m) {
    if (__atomic_exchange_n(&m->state, 0, __ATOMIC_RELEASE) == 2) {
        oofport_wake(&m->state, false);
    }
}

_Noreturn void oofrt_panic(const char *msg, const char *file, uint32_t line, uint32_t column) {
    oofrt_panic_out("panic: %s\n  at %s:%u:%u\n", msg, file, line, column);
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

void oofrt_fail(const oofrt_site *site, const char *msg) {
    if (site->result) {
        *site->result = false;
        return;
    }
    oofrt_panic_out("panic: runtime check %s in %s failed: %s\n  at %s:%u:%u\n", site->id, site->item, msg,
                    site->file, site->line, site->column);
}

/* --------------------------------------------------------------------------------------------- */
/* stack                                                                                         */
/* --------------------------------------------------------------------------------------------- */

/* the reserve where the build computed none: enough for the runtime's own failure path and deep call chains */
#define OOFRT_STACK_DEFAULT_RESERVE ((size_t)64 * 1024)

OOFPORT_TLS uintptr_t oofrt_stack_limit = UINTPTR_MAX;
__attribute__((weak)) const size_t oofrt_stack_reserve = OOFRT_STACK_DEFAULT_RESERVE;

_Noreturn static void oofrt_stack_fail(const oofrt_site *site) {
    oofrt_panic_out("panic: runtime check %s in %s failed: the stack is exhausted\n  at %s:%u:%u\n", site->id,
                    site->item, site->file, site->line, site->column);
}

void oofrt_stack_slow(uintptr_t frame, const oofrt_site *site) {
    if (oofrt_stack_limit == UINTPTR_MAX) {
        /* the first check of the thread: the limit from the extent of its stack the port reports */
        uintptr_t low;
        size_t size;
        oofrt_stack_limit = oofport_stack_extent(&low, &size) ? low + oofrt_stack_reserve : 0;
        if (frame >= oofrt_stack_limit) {
            return;
        }
    }
    oofrt_stack_fail(site);
}

void *oofrt_check_oom(void *block) {
    if (!block) {
        oofrt_panic("out of memory", "<runtime>", 0, 0);
    }
    return block;
}

/* --------------------------------------------------------------------------------------------- */
/* destruction work list                                                                         */
/* --------------------------------------------------------------------------------------------- */

typedef struct oofrt_work {
    oofrt_work_fn run;
    void *p;
    uintptr_t aux;
    const oofrt_site *site;
} oofrt_work;

#define OOFRT_WORK_INLINE 32

static OOFPORT_TLS oofrt_work oofrt_work_inline[OOFRT_WORK_INLINE];
/* the work list of the running thread; `items` is NULL until the first push, then the inline array or a heap block */
static OOFPORT_TLS struct {
    oofrt_work *items;
    size_t len;
    size_t cap;
} oofrt_work_list;

size_t oofrt_work_mark(void) {
    return oofrt_work_list.len;
}

static void oofrt_work_grow(void) {
    if (!oofrt_work_list.items) {
        oofrt_work_list.items = oofrt_work_inline;
        oofrt_work_list.cap = OOFRT_WORK_INLINE;
        return;
    }
    size_t cap = oofrt_work_list.cap * 2;
    oofrt_work *items;
    if (oofrt_work_list.items == oofrt_work_inline) {
        items = oofrt_check_oom(malloc(cap * sizeof *items));
        memcpy(items, oofrt_work_inline, sizeof oofrt_work_inline);
    } else {
        items = oofrt_check_oom(realloc(oofrt_work_list.items, cap * sizeof *items));
    }
    oofrt_work_list.items = items;
    oofrt_work_list.cap = cap;
}

void oofrt_work_push(oofrt_work_fn run, void *p, uintptr_t aux, const oofrt_site *site) {
    if (oofrt_work_list.len == oofrt_work_list.cap) {
        oofrt_work_grow();
    }
    oofrt_work_list.items[oofrt_work_list.len++] = (oofrt_work){run, p, aux, site};
}

void oofrt_work_drain(size_t mark) {
    while (oofrt_work_list.len > mark) {
        /* copied out: running the item may push and grow the list */
        oofrt_work w = oofrt_work_list.items[--oofrt_work_list.len];
        w.run(w.p, w.aux, w.site);
    }
    if (oofrt_work_list.len == 0 && oofrt_work_list.items && oofrt_work_list.items != oofrt_work_inline) {
        free(oofrt_work_list.items);
        oofrt_work_list.items = oofrt_work_inline;
        oofrt_work_list.cap = OOFRT_WORK_INLINE;
    }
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
            *oofrt_views_of(root) = next;
            return NULL;
        }
        if (__atomic_compare_exchange_n(oofrt_views_of(root), &old, next, true, __ATOMIC_ACQ_REL, __ATOMIC_RELAXED)) {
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
static OOFPORT_TLS uint32_t oofrt_tid;
static uint32_t oofrt_next_tid = 2;
/* the context running on this thread (NULL on the main thread) */
static OOFPORT_TLS oofrt_task *oofrt_current_task;
/* number of shared-mutable locks the running thread holds (D45: it must not wait while holding one) */
static OOFPORT_TLS uint32_t oofrt_held_locks;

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
    int64_t old = __atomic_load_n(oofrt_views_of(root), __ATOMIC_RELAXED);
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
    int64_t *views = oofrt_views_of(root);
    return __atomic_compare_exchange_n(views, &old, new_views, false, __ATOMIC_ACQUIRE, __ATOMIC_RELAXED);
}

static void oofrt_release_lock(oofrt_header *root, bool exclusive) {
    int64_t old = __atomic_load_n(oofrt_views_of(root), __ATOMIC_RELAXED);
    for (;;) {
        int32_t thread = oofrt_thread_views(old);
        int32_t next = exclusive ? OOFRT_SMU : thread - 1;
        int64_t new_views = oofrt_views(oofrt_lock_views(old), next);
        int64_t *views = oofrt_views_of(root);
        if (__atomic_compare_exchange_n(views, &old, new_views, true, __ATOMIC_RELEASE, __ATOMIC_RELAXED)) {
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

/* Waiting for a lock: a thread that fails to take a lock a few times waits on the global sequence number of
 * lock releases. It registers as a waiter, reads the sequence number and tries once more before it waits, and every
 * release that finds a waiter increments the number and wakes the waiters, so a release after the last try is
 * never missed. A wait is also bounded (1 ms), because other changes of a root's views (the end of a held view of
 * a match arm) can make a lock available without a release. */
static uint32_t oofrt_lock_seq;
static uint32_t oofrt_lock_waiters;

static void oofrt_acquire(oofrt_header *root, bool exclusive) {
    for (unsigned tries = 0; !oofrt_try_lock(root, exclusive); tries++) {
        if (tries < 64) {
            continue;
        }
        __atomic_add_fetch(&oofrt_lock_waiters, 1, __ATOMIC_SEQ_CST);
        uint32_t seq = __atomic_load_n(&oofrt_lock_seq, __ATOMIC_SEQ_CST);
        bool taken = oofrt_try_lock(root, exclusive);
        if (!taken) {
            oofport_wait(&oofrt_lock_seq, seq, 1000000);
        }
        __atomic_sub_fetch(&oofrt_lock_waiters, 1, __ATOMIC_SEQ_CST);
        if (taken) {
            return;
        }
    }
}

void oofrt_lock(oofrt_header **roots, const bool *exclusive, size_t n, const oofrt_site *site) {
    oofrt_header *order[OOFRT_MAX_LOCKS];
    bool modes[OOFRT_MAX_LOCKS];
    if (n > OOFRT_MAX_LOCKS) {
        oofrt_fail(site, "too many locks in one `lock` block");
    }
    size_t m = oofrt_lock_order(roots, exclusive, n, order, modes);
    for (size_t i = 0; i < m; i++) {
        oofrt_acquire(order[i], modes[i]);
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
    /* a full fence orders the releases before the read of the waiters (see `oofrt_acquire`) */
    __atomic_thread_fence(__ATOMIC_SEQ_CST);
    if (__atomic_load_n(&oofrt_lock_waiters, __ATOMIC_RELAXED)) {
        __atomic_add_fetch(&oofrt_lock_seq, 1, __ATOMIC_RELAXED);
        oofport_wake(&oofrt_lock_seq, true);
    }
}

/* --------------------------------------------------------------------------------------------- */
/* contexts                                                                                      */
/* --------------------------------------------------------------------------------------------- */

struct oofrt_task {
    uintptr_t thread;
    uint32_t id;
    /* set by `oofrt_task_cancel`, read by `context::cancelled()` in the task */
    bool cancelled;
    void (*run)(void *env);
    void *env;
    void *result;
    /* the stack the frames of the program need on the task's thread (0: unknown, the default size is used) */
    size_t stack;
    oofrt_thread_view *views;
    size_t nviews, cap_views;
};

static void *oofrt_xrealloc(void *p, size_t size) {
    return oofrt_check_oom(oofport_realloc(p, size));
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

/* set once by `main` before any context starts (thread creation orders the write before the reads) */
static void (*oofrt_thread_start)(void);
static void (*oofrt_thread_end)(void);

void oofrt_thread_hooks(void (*start)(void), void (*end)(void)) {
    oofrt_thread_start = start;
    oofrt_thread_end = end;
}

static void *oofrt_task_main(void *arg) {
    oofrt_task *t = arg;
    oofrt_tid = t->id;
    oofrt_current_task = t;
    if (oofrt_thread_start) {
        oofrt_thread_start();
    }
    t->run(t->env);
    if (oofrt_thread_end) {
        oofrt_thread_end();
    }
    return NULL;
}

void oofrt_task_stack(oofrt_task *task, size_t bytes) {
    task->stack = bytes;
}

void oofrt_task_start(oofrt_task *task) {
    if (oofport_thread_start(&task->thread, oofrt_task_main, task, task->stack) != 0) {
        oofrt_panic("cannot start a thread for a context", "<runtime>", 0, 0);
    }
}

void oofrt_task_join(oofrt_task *task) {
    if (oofport_thread_join(task->thread) != 0) {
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
    oofport_free(task->views);
    oofport_free(task->env);
    oofport_free(task);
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
    return oofrt_thread_views(__atomic_load_n(oofrt_views_of(h), __ATOMIC_RELAXED)) >= OOFRT_SMU;
}

void oofrt_iso_finish(oofrt_iso *iso, const oofrt_site *site) {
    const char *why = NULL;
    if (iso->nroots) { /* no root: `roots` is NULL, which qsort must not be given */
        qsort(iso->roots, iso->nroots, sizeof *iso->roots, oofrt_cmp_headers);
    }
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
        if (__atomic_load_n(oofrt_links_of(iso->roots[i]), __ATOMIC_RELAXED) != internal[i]) {
            why = "the value is not isolated: a link from outside points into it";
        }
    }
    oofport_free(internal);
    oofport_free(iso->roots);
    oofport_free(iso->links);
    if (why) {
        oofrt_fail(site, why);
    }
}

/* the next root on the way up the ownership parents: element storage continues at the holder of the array's handle */
static oofrt_header *oofrt_parent_step(oofrt_header *h) {
    return oofrt_is_storage(h) ? oofrt_untag_storage(oofrt_owner_of(h)) : oofrt_owner_of(h);
}

/* whether the walk up the ownership parents has passed the last root (a frame, a global or a root without parent) */
static bool oofrt_above_roots(const oofrt_header *h) {
    return !h || h == OOFRT_FRAME_ROOT;
}

/* fails the ownership check at `site` (returns only for the test of a predicate) */
static void oofrt_fail_cycle(const oofrt_site *site) {
    oofrt_fail(site, "moving the owner here would make the object own itself");
}

void oofrt_check_not_ancestor(oofrt_header *owned, oofrt_header *destination, const oofrt_site *site) {
    for (oofrt_header *h = destination; !oofrt_above_roots(h); h = oofrt_parent_step(h)) {
        OOFRT_OWNERSHIP_STEP();
        if (h == owned) {
            oofrt_fail_cycle(site);
            return;
        }
    }
}

void oofrt_check_interleaved(oofrt_header *owned, void *object, size_t size, oofrt_descend_fn below,
                             oofrt_header *destination_root, uintptr_t destination, const oofrt_site *site) {
    oofrt_check_outside(object, size, destination, site);
    oofrt_header *up = destination_root;
    for (uint64_t budget = OOFRT_INTERLEAVE_BUDGET;; budget *= 2) {
        for (uint64_t i = 0; i < budget; i++, up = oofrt_parent_step(up)) {
            if (oofrt_above_roots(up)) {
                return; /* the object is no ancestor of the destination */
            }
            OOFRT_OWNERSHIP_STEP();
            if (up == owned) {
                oofrt_fail_cycle(site);
                return;
            }
        }
        oofrt_descent walk = {destination, budget, site, false};
        if (!below || !below(object, &walk)) {
            return; /* the descent has visited everything the object owns */
        }
    }
}

/* --------------------------------------------------------------------------------------------- */
/* exposed objects                                                                               */
/* --------------------------------------------------------------------------------------------- */

/* The registry: the address ranges [lo, hi) of the exposed roots, sorted by `lo`. Ranges of different roots are
 * disjoint (they lie in the storage of different live roots), so the range containing an address is found by
 * binary search, and so is the range of a root from the start of its storage (no other root lies between it and
 * the range). */
typedef struct oofrt_exposure {
    uintptr_t lo, hi;
    oofrt_header *root;
} oofrt_exposure;

size_t oofrt_exposed_roots;
static oofrt_exposure *exposures;
static size_t cap_exposures;
static oofrt_mutex exposures_lock;

/* the number of ranges with `lo <= addr` */
static size_t oofrt_exposures_upto(uintptr_t addr) {
    size_t a = 0, b = oofrt_exposed_roots;
    while (a < b) {
        size_t m = a + (b - a) / 2;
        if (exposures[m].lo <= addr) {
            a = m + 1;
        } else {
            b = m;
        }
    }
    return a;
}

static void oofrt_exposures_remove(size_t i) {
    memmove(&exposures[i], &exposures[i + 1], (oofrt_exposed_roots - i - 1) * sizeof *exposures);
    __atomic_store_n(&oofrt_exposed_roots, oofrt_exposed_roots - 1, __ATOMIC_RELAXED);
}

void oofrt_expose(const void *addr, size_t size, oofrt_header *root) {
    if (!root) {
        return;
    }
    uintptr_t lo = (uintptr_t)addr, hi = lo + (size ? size : 1);
    oofrt_mutex_lock(&exposures_lock);
    size_t i = oofrt_exposures_upto(lo);
    if (i > 0 && exposures[i - 1].root == root) {
        /* grow the root's range; it may now reach the root's next range, which it absorbs */
        oofrt_exposure *e = &exposures[i - 1];
        e->hi = hi > e->hi ? hi : e->hi;
        if (i < oofrt_exposed_roots && exposures[i].root == root) {
            e->hi = exposures[i].hi > e->hi ? exposures[i].hi : e->hi;
            oofrt_exposures_remove(i);
        }
    } else if (i < oofrt_exposed_roots && exposures[i].root == root) {
        exposures[i].lo = lo;
        exposures[i].hi = hi > exposures[i].hi ? hi : exposures[i].hi;
    } else {
        if (oofrt_exposed_roots == cap_exposures) {
            cap_exposures = cap_exposures ? 2 * cap_exposures : 16;
            exposures = oofrt_check_oom(oofport_realloc(exposures, cap_exposures * sizeof *exposures));
        }
        memmove(&exposures[i + 1], &exposures[i], (oofrt_exposed_roots - i) * sizeof *exposures);
        exposures[i] = (oofrt_exposure){lo, hi, root};
        __atomic_store_n(&oofrt_exposed_roots, oofrt_exposed_roots + 1, __ATOMIC_RELAXED);
    }
    oofrt_mutex_unlock(&exposures_lock);
}

oofrt_header *oofrt_exposed_root_slow(const void *addr) {
    uintptr_t a = (uintptr_t)addr;
    oofrt_mutex_lock(&exposures_lock);
    size_t i = oofrt_exposures_upto(a);
    oofrt_header *root = i > 0 && a < exposures[i - 1].hi ? exposures[i - 1].root : NULL;
    oofrt_mutex_unlock(&exposures_lock);
    return root;
}

void oofrt_forget_slow(const void *payload, oofrt_header *root) {
    oofrt_mutex_lock(&exposures_lock);
    /* the root's range is the first one at or after the start of its storage */
    size_t i = oofrt_exposures_upto((uintptr_t)payload - 1);
    if (i < oofrt_exposed_roots && exposures[i].root == root) {
        oofrt_exposures_remove(i);
    }
    oofrt_mutex_unlock(&exposures_lock);
}

void oofrt_buffer_reserve_one(oofrt_buffer *buf, size_t elem_size, size_t elem_align, unsigned header_words,
                              oofrt_header *storage_owner, const oofrt_site *site) {
    if (buf->len < buf->cap) {
        return;
    }
    size_t header = oofrt_header_size(header_words, elem_align);
    char *old = buf->data ? (char *)buf->data - header : NULL;
    if (old && site) { /* no site: the relocation check was proven statically */
        oofrt_check_unlinked_atomic((oofrt_header *)old, site);
    }
    if (old && header_words) {
        oofrt_forget(buf->data, (oofrt_header *)old);
    }
    /* no link reaches the storage, so it may move, with its header: realloc grows in place or remaps large blocks
       instead of copying. Elements beyond the length stay uninitialized: after a push they are written before being
       read. */
    uint64_t cap = buf->cap ? buf->cap * 2 : 4;
    char *block = oofrt_check_oom(oofport_realloc(old, header + cap * elem_size));
    if (!old) {
        memset(block, 0, header);
    }
    if (header_words >= OOFRT_PARENT_WORDS) {
        oofrt_set_owner((oofrt_header *)block, storage_owner);
    }
    buf->data = block + header;
    buf->cap = cap;
}

void oofrt_buffer_free(oofrt_buffer *buf, unsigned header_words) {
    oofrt_free(buf->data, header_words);
    *buf = (oofrt_buffer){0};
}

/* --------------------------------------------------------------------------------------------- */
/* formatting                                                                                    */
/* --------------------------------------------------------------------------------------------- */

typedef struct oofrt_text {
    char *data;
    size_t len;
    size_t cap;
} oofrt_text;

void *oofrt_text_new(void) { return oofrt_check_oom(oofport_zalloc(sizeof(oofrt_text))); }
size_t oofrt_text_len(void *text) { return ((oofrt_text *)text)->len; }
const char *oofrt_text_data(void *text) { return ((oofrt_text *)text)->data; }

void oofrt_text_free(void *text) {
    oofport_free(((oofrt_text *)text)->data);
    oofport_free(text);
}

void oofrt_out(void *sink, const char *bytes, size_t len) {
    if (!sink) {
        fwrite(bytes, 1, len, stdout);
        return;
    }
    if (sink == OOFRT_STDERR_SINK) {
        fflush(stdout); /* what was printed before comes first */
        fwrite(bytes, 1, len, stderr);
        return;
    }
    oofrt_text *t = sink;
    if (t->len + len > t->cap) {
        t->cap = (t->len + len) * 2 + 16;
        t->data = oofrt_check_oom(oofport_realloc(t->data, t->cap));
    }
    memcpy(t->data + t->len, bytes, len);
    t->len += len;
}

static void oofrt_fill(void *sink, uint8_t fill, size_t n) {
    char c = (char)fill;
    for (size_t i = 0; i < n; i++) {
        oofrt_out(sink, &c, 1);
    }
}

/* `bytes` padded to the width of `spec`; numbers are aligned to the right by default and may be padded with zeros
 * after their sign */
static void oofrt_out_padded(void *sink, const char *bytes, size_t len, const oofrt_spec *spec, bool numeric) {
    if (!spec || spec->width <= len) {
        oofrt_out(sink, bytes, len);
        return;
    }
    size_t pad = spec->width - len;
    if (numeric && spec->zero && spec->align == OOFRT_ALIGN_AUTO) {
        size_t sign = len > 0 && (bytes[0] == '-' || bytes[0] == '+');
        oofrt_out(sink, bytes, sign);
        oofrt_fill(sink, '0', pad);
        oofrt_out(sink, bytes + sign, len - sign);
        return;
    }
    uint8_t align = spec->align == OOFRT_ALIGN_AUTO ? (numeric ? OOFRT_ALIGN_RIGHT : OOFRT_ALIGN_LEFT) : spec->align;
    size_t before = align == OOFRT_ALIGN_RIGHT ? pad : align == OOFRT_ALIGN_CENTER ? pad / 2 : 0;
    oofrt_fill(sink, spec->fill, before);
    oofrt_out(sink, bytes, len);
    oofrt_fill(sink, spec->fill, pad - before);
}

/* the digits of `v` in the radix of `spec` at the end of `buf` (of 65 bytes); returns the first one */
static char *oofrt_digits(uint64_t v, const oofrt_spec *spec, char *end) {
    unsigned radix = 10;
    const char *digits = "0123456789abcdef";
    switch (spec ? spec->radix : OOFRT_RADIX_DECIMAL) {
    case OOFRT_RADIX_HEX: radix = 16; break;
    case OOFRT_RADIX_HEX_UPPER: radix = 16; digits = "0123456789ABCDEF"; break;
    case OOFRT_RADIX_OCTAL: radix = 8; break;
    case OOFRT_RADIX_BINARY: radix = 2; break;
    default: break;
    }
    char *p = end;
    do {
        *--p = digits[v % radix];
        v /= radix;
    } while (v);
    return p;
}

void oofrt_fmt_u64(void *sink, uint64_t v, const oofrt_spec *spec) {
    char buf[66];
    char *p = oofrt_digits(v, spec, buf + sizeof buf);
    oofrt_out_padded(sink, p, (size_t)(buf + sizeof buf - p), spec, true);
}

void oofrt_fmt_i64(void *sink, int64_t v, const oofrt_spec *spec) {
    char buf[66];
    uint64_t magnitude = v < 0 ? 0 - (uint64_t)v : (uint64_t)v;
    char *p = oofrt_digits(magnitude, spec, buf + sizeof buf);
    if (v < 0) {
        *--p = '-';
    }
    oofrt_out_padded(sink, p, (size_t)(buf + sizeof buf - p), spec, true);
}

void oofrt_fmt_f64(void *sink, double v, const oofrt_spec *spec) {
    char buf[512];
    int n = spec && spec->precision >= 0 ? snprintf(buf, sizeof buf, "%.*f", (int)spec->precision, v)
                                         : snprintf(buf, sizeof buf, "%g", v);
    size_t len = n < 0 ? 0 : (size_t)n < sizeof buf ? (size_t)n : sizeof buf - 1;
    oofrt_out_padded(sink, buf, len, spec, true);
}

void oofrt_fmt_bool(void *sink, bool v, const oofrt_spec *spec) {
    oofrt_out_padded(sink, v ? "true" : "false", v ? 4 : 5, spec, false);
}

void oofrt_fmt_char(void *sink, uint8_t c, const oofrt_spec *spec) {
    char b = (char)c;
    oofrt_out_padded(sink, &b, 1, spec, false);
}

void oofrt_fmt_str(void *sink, const uint8_t *bytes, size_t len, const oofrt_spec *spec) {
    if (spec && spec->precision >= 0 && (size_t)spec->precision < len) {
        len = (size_t)spec->precision;
    }
    oofrt_out_padded(sink, (const char *)bytes, len, spec, false);
}

void oofrt_fmt_cstr(void *sink, const char *s, const oofrt_spec *spec) {
    oofrt_fmt_str(sink, (const uint8_t *)s, strlen(s), spec);
}

/* ---- SAL port `posix`: error codes and the console ------------------------------------------- */

int32_t oofrt_error_code(int e) {
    switch (e) {
    case ENOENT: return OOFSAL_ENOT_FOUND;
    case EACCES:
    case EPERM:
    case EROFS: return OOFSAL_EDENIED;
    case EEXIST: return OOFSAL_EEXISTS;
    case EISDIR: return OOFSAL_EIS_DIR;
    case ENOTDIR: return OOFSAL_ENOT_DIR;
    case ENOSPC:
#ifdef EDQUOT
    case EDQUOT:
#endif
        return OOFSAL_ENO_SPACE;
    case EINTR: return OOFSAL_EINTERRUPTED;
    case EINVAL:
    case ENAMETOOLONG:
    case EBADF:
    case EFAULT: return OOFSAL_EINVALID;
    case ENOSYS:
#if defined(ENOTSUP)
    case ENOTSUP:
#endif
#if defined(EOPNOTSUPP) && (!defined(ENOTSUP) || EOPNOTSUPP != ENOTSUP)
    case EOPNOTSUPP:
#endif
        return OOFSAL_EUNSUPPORTED;
    case ENOTEMPTY: return OOFSAL_ENOT_EMPTY;
    case EPIPE: return OOFSAL_EBROKEN_PIPE;
    case EBUSY: return OOFSAL_EBUSY;
    case EMFILE:
    case ENFILE: return OOFSAL_ETOO_MANY;
    default: return OOFSAL_EOTHER;
    }
}

/* ---- console ----------------------------------------------------------------------------------------------- */

/* Writes to standard output (`fd` 1) or standard error (2). Standard output goes through the C library's buffer,
 * which `io::print` shares, so that both keep their order; it is flushed when the program exits or reads from
 * standard input. Standard error is unbuffered. */
int64_t oofrt_console_write(int32_t fd, const uint8_t *bytes, size_t len) {
    FILE *f = fd == 2 ? stderr : stdout;
    size_t n = fwrite(bytes, 1, len, f);
    if (n < len && ferror(f)) {
        clearerr(f);
        return n > 0 ? (int64_t)n : -(int64_t)oofrt_error_code(errno);
    }
    return (int64_t)n;
}

/* Flushes the buffer of standard output. */
int64_t oofrt_console_flush(void) {
    return fflush(stdout) == EOF ? -(int64_t)oofrt_error_code(errno) : 0;
}

/* Reads from standard input, after flushing standard output (so that a prompt is visible). */
int64_t oofrt_console_read(uint8_t *buf, size_t len) {
    fflush(stdout);
    ssize_t n = read(0, buf, len);
    return n < 0 ? -(int64_t)oofrt_error_code(errno) : (int64_t)n;
}

