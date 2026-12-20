/* Unit tests for oofrt; run by the Rust test `runtime_c_tests` if a C compiler is available. */
#include "../oofrt.h"

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include <unistd.h>

static const oofrt_site site = {"L0001", "test", "test.oof", 1, 1, NULL};

/* the reserve of the stack checks, which every build links in (`oofrt.h`, "stack") */
const size_t oofrt_stack_reserve = OOFRT_STACK_DEFAULT_RESERVE;

/* a context incrementing a shared-mutable counter under its lock */
typedef struct counter_env {
    oofrt_header *root;
    long *value;
    long result;
} counter_env;

static void count_up(void *p) {
    counter_env *e = p;
    bool exclusive = true;
    for (int i = 0; i < 1000; i++) {
        oofrt_check_no_locks(&site);
        oofrt_lock(&e->root, &exclusive, 1, NULL, &site);
        *e->value += 1;
        oofrt_check_access(e->root, true, true, &site);
        oofrt_unlock(&e->root, &exclusive, 1);
    }
    e->result = oofrt_cancelled() ? -1 : 1;
}

static void sleep_ms(long ms) {
    struct timespec ts = {ms / 1000, (ms % 1000) * 1000000};
    nanosleep(&ts, NULL);
}

/* fair locks: readers that keep arriving with overlapping read locks (held for a millisecond each) hardly ever let the
 * reader count drop to zero */
typedef struct reader_env {
    oofrt_header *root;
    const uint32_t *stop;
    uint32_t *reads;
} reader_env;

static void keep_reading(void *p) {
    reader_env *e = p;
    bool shared = false;
    while (!__atomic_load_n(e->stop, __ATOMIC_ACQUIRE)) {
        oofrt_lock(&e->root, &shared, 1, NULL, &site);
        sleep_ms(1);
        oofrt_unlock(&e->root, &shared, 1);
        __atomic_add_fetch(e->reads, 1, __ATOMIC_RELAXED);
    }
}

typedef struct writer_env {
    oofrt_header *root;
    uint32_t *written;
} writer_env;

static void write_once(void *p) {
    writer_env *e = p;
    bool exclusive = true;
    oofrt_lock(&e->root, &exclusive, 1, NULL, &site);
    oofrt_check_access(e->root, true, true, &site);
    __atomic_store_n(e->written, 1, __ATOMIC_RELEASE);
    oofrt_unlock(&e->root, &exclusive, 1);
}

/* mixed readers and writers: a writer is alone in the lock, readers only share it with readers */
typedef struct mixed_env {
    oofrt_header *root;
    unsigned seed;
    uint32_t *writers, *readers, *violations;
    long *value;
} mixed_env;

static void mixed_locking(void *p) {
    mixed_env *e = p;
    for (int i = 0; i < 5000; i++) {
        bool write = rand_r(&e->seed) % 4 == 0;
        oofrt_lock(&e->root, &write, 1, NULL, &site);
        oofrt_check_access(e->root, write, true, &site);
        uint32_t *inside = write ? e->writers : e->readers;
        __atomic_add_fetch(inside, 1, __ATOMIC_SEQ_CST);
        if (__atomic_load_n(e->writers, __ATOMIC_SEQ_CST) > (write ? 1u : 0u) ||
            (write && __atomic_load_n(e->readers, __ATOMIC_SEQ_CST) != 0)) {
            __atomic_add_fetch(e->violations, 1, __ATOMIC_SEQ_CST);
        }
        if (write) {
            *e->value += 1;
        }
        __atomic_sub_fetch(inside, 1, __ATOMIC_SEQ_CST);
        oofrt_unlock(&e->root, &write, 1);
    }
}

/* A writer gets the lock while four readers keep taking it (strict FIFO hand-off, D183): with a reader-preferring
 * lock the readers overlap and the writer waits for as long as they run. */
static void fair_lock_tests(void) {
    oofrt_frame_header smu = OOFRT_SMU_FRAME_HEADER;
    uint32_t writers = 0, inside_readers = 0, violations = 0;
    long value = 0;
    oofrt_task *mixed[8];
    for (unsigned i = 0; i < 8; i++) {
        mixed_env *e = oofrt_env_alloc(sizeof *e);
        *e = (mixed_env){smu.words, i + 1, &writers, &inside_readers, &violations, &value};
        mixed[i] = oofrt_task_new(mixed_locking, e, NULL);
        oofrt_task_start(mixed[i]);
    }
    for (int i = 0; i < 8; i++) {
        oofrt_task_join(mixed[i]);
        oofrt_task_free(mixed[i]);
    }
    assert(violations == 0 && value > 0);
    assert(*oofrt_views_of(smu.words) == (int64_t)OOFRT_SMU_UNLOCKED);

    uint32_t stop = 0, reads = 0, written = 0;
    oofrt_task *readers[4];
    for (int i = 0; i < 4; i++) {
        reader_env *e = oofrt_env_alloc(sizeof *e);
        *e = (reader_env){smu.words, &stop, &reads};
        readers[i] = oofrt_task_new(keep_reading, e, NULL);
        oofrt_task_start(readers[i]);
    }
    while (__atomic_load_n(&reads, __ATOMIC_RELAXED) < 100) {
        sleep_ms(1);
    }
    writer_env *w = oofrt_env_alloc(sizeof *w);
    *w = (writer_env){smu.words, &written};
    oofrt_task *writer = oofrt_task_new(write_once, w, NULL);
    oofrt_task_start(writer);
    for (int ms = 0; !__atomic_load_n(&written, __ATOMIC_ACQUIRE); ms++) {
        if (ms == 10000) {
            fprintf(stderr, "a writer starved while readers kept arriving\n");
            exit(1);
        }
        sleep_ms(1);
    }
    uint32_t before = __atomic_load_n(&reads, __ATOMIC_RELAXED);
    while (__atomic_load_n(&reads, __ATOMIC_RELAXED) < before + 100) {
        sleep_ms(1); /* the readers go on after the writer */
    }
    __atomic_store_n(&stop, 1, __ATOMIC_RELEASE);
    for (int i = 0; i < 4; i++) {
        oofrt_task_join(readers[i]);
        oofrt_task_free(readers[i]);
    }
    oofrt_task_join(writer);
    oofrt_task_free(writer);
    assert(*oofrt_views_of(smu.words) == (int64_t)OOFRT_SMU_UNLOCKED);
}

/* cancellation (D183): acquiring a lock is not a cancellation point, a join is */
typedef struct cancel_env {
    oofrt_header *root;
    oofrt_task *task;
    long value;
    bool cancelled_in_block;
} cancel_env;

/* waits for the lock (held by `main`) and runs its block, although it is cancelled while it waits */
static void locked_increment(void *p) {
    cancel_env *e = p;
    bool exclusive = true;
    oofrt_lock(&e->root, &exclusive, 1, NULL, &site);
    e->value += 1;
    e->cancelled_in_block = oofrt_cancelled();
    oofrt_unlock(&e->root, &exclusive, 1);
}

static void cancel_task(void *p) {
    oofrt_task_cancel(((cancel_env *)p)->task);
}

/* runs until it observes a cancellation */
static void until_cancelled(void *p) {
    (void)p;
    while (!oofrt_cancelled()) {
        sleep_ms(1);
    }
}

/* starts `until_cancelled` and joins it: the join passes the cancellation of this context on */
static void join_inner(void *p) {
    (void)p;
    oofrt_task *inner = oofrt_task_new(until_cancelled, oofrt_env_alloc(1), NULL);
    oofrt_task_start(inner);
    oofrt_task_join(inner);
    oofrt_task_free(inner);
}

static void cancellation_tests(void) {
    oofrt_frame_header smu = OOFRT_SMU_FRAME_HEADER;
    cancel_env e = {smu.words, NULL, 0, false};
    bool exclusive = true;
    oofrt_lock(&e.root, &exclusive, 1, NULL, &site);
    cancel_env *env = oofrt_env_alloc(sizeof *env);
    *env = e;
    oofrt_task *waiter = oofrt_task_new(locked_increment, env, NULL);
    oofrt_task_start(waiter);
    sleep_ms(20); /* the waiter is parked on the lock (most likely; the outcome is the same if not) */
    cancel_env *c = oofrt_env_alloc(sizeof *c);
    *c = (cancel_env){NULL, waiter, 0, false};
    oofrt_task *canceller = oofrt_task_new(cancel_task, c, NULL);
    oofrt_task_start(canceller);
    sleep_ms(20);
    oofrt_unlock(&e.root, &exclusive, 1);
    oofrt_task_join(canceller); /* returns once the cancelled waiter has run its block */
    assert(env->value == 1 && env->cancelled_in_block);
    oofrt_task_free(canceller);
    oofrt_task_free(waiter);

    oofrt_task *outer = oofrt_task_new(join_inner, oofrt_env_alloc(1), NULL);
    oofrt_task_start(outer);
    sleep_ms(5);
    oofrt_task_cancel(outer); /* returns only if the inner context observed the cancellation */
    oofrt_task_free(outer);
}

/* the registry of exposed objects */
static void exposure_tests(void) {
    long *a = oofrt_alloc(4 * sizeof(long), _Alignof(long), 1);
    long *b = oofrt_alloc(4 * sizeof(long), _Alignof(long), 1);
    oofrt_header *ha = oofrt_header_at(a, 1), *hb = oofrt_header_at(b, 1);
    assert(oofrt_exposed_root(&a[0]) == NULL);
    /* objects without a root are not recorded */
    oofrt_expose(&a[0], sizeof(long), NULL);
    assert(oofrt_exposed_roots == 0);
    /* exposing two objects of one root records their hull */
    oofrt_expose(&a[2], sizeof(long), ha);
    oofrt_expose(&a[0], sizeof(long), ha);
    oofrt_expose(&b[1], sizeof(long), hb);
    assert(oofrt_exposed_roots == 2);
    assert(oofrt_exposed_root(&a[1]) == ha && oofrt_exposed_root((char *)&a[2] + 7) == ha);
    assert(oofrt_exposed_root(&a[3]) == NULL && oofrt_exposed_root(&b[0]) == NULL);
    assert(oofrt_exposed_root(&b[1]) == hb);
    /* freeing a root takes it out; the other root stays */
    oofrt_free(a, 1);
    assert(oofrt_exposed_roots == 1 && oofrt_exposed_root(&b[1]) == hb);
    /* a frame root: the header is apart from the storage */
    struct { oofrt_frame_header h; long v[2]; } frame = {OOFRT_FRAME_HEADER, {0, 0}};
    oofrt_expose(&frame.v[1], sizeof(long), frame.h.words);
    assert(oofrt_exposed_root(&frame.v[1]) == frame.h.words);
    oofrt_forget(&frame.v, frame.h.words);
    assert(oofrt_exposed_root(&frame.v[1]) == NULL);
    oofrt_free(b, 1);
    assert(oofrt_exposed_roots == 0);
}

/* contexts, shared-mutable locks, context views and isolation */
static void concurrency_tests(void) {
    oofrt_frame_header smu = OOFRT_SMU_FRAME_HEADER;
    long value = 0;
    oofrt_task *tasks[4];
    for (int i = 0; i < 4; i++) {
        counter_env *e = oofrt_env_alloc(sizeof *e);
        *e = (counter_env){smu.words, &value, 0};
        tasks[i] = oofrt_task_new(count_up, e, &e->result);
        oofrt_task_start(tasks[i]);
    }
    for (int i = 0; i < 4; i++) {
        oofrt_task_join(tasks[i]);
        assert(*(long *)oofrt_task_result(tasks[i]) == 1);
        oofrt_task_free(tasks[i]);
    }
    assert(value == 4000);
    /* unlocked smu storage cannot be accessed; multi-target locks with duplicates lock each root once */
    assert(oofrt_access_conflict(*oofrt_views_of(smu.words), false) != NULL);
    oofrt_frame_header smu2 = OOFRT_SMU_FRAME_HEADER;
    oofrt_header *both[3] = {smu2.words, smu.words, smu2.words};
    bool modes[3] = {false, true, true};
    oofrt_lock(both, modes, 3, NULL, &site);
    assert(oofrt_access_conflict(*oofrt_views_of(smu.words), true) == NULL);
    assert(oofrt_access_conflict(*oofrt_views_of(smu2.words), true) == NULL);
    oofrt_unlock(both, modes, 3);
    assert(oofrt_thread_views(*oofrt_views_of(smu.words)) == OOFRT_SMU);
    assert(oofrt_thread_views(*oofrt_views_of(smu2.words)) == OOFRT_SMU);

    /* a context's exclusive view blocks other threads until the context is joined; cancellation is cooperative */
    oofrt_frame_header x = OOFRT_FRAME_HEADER;
    counter_env *e = oofrt_env_alloc(sizeof *e);
    *e = (counter_env){smu.words, &value, 0};
    oofrt_task *t = oofrt_task_new(count_up, e, &e->result);
    oofrt_task_view(t, x.words, true, &site);
    assert(oofrt_access_conflict(*oofrt_views_of(x.words), false) != NULL);
    oofrt_task_start(t);
    oofrt_task_cancel(t);
    assert(oofrt_access_conflict(*oofrt_views_of(x.words), true) == NULL);
    oofrt_task_free(t);

    /* a shared view of a context allows reads only */
    e = oofrt_env_alloc(sizeof *e);
    *e = (counter_env){smu.words, &value, 0};
    t = oofrt_task_new(count_up, e, &e->result);
    oofrt_task_view(t, x.words, false, &site);
    assert(oofrt_access_conflict(*oofrt_views_of(x.words), false) == NULL);
    assert(oofrt_access_conflict(*oofrt_views_of(x.words), true) != NULL);
    oofrt_task_start(t);
    oofrt_task_join(t);
    oofrt_task_free(t);
    assert(*oofrt_views_of(x.words) == 0);

    /* isolation: internal links are fine, a link from outside is not */
    long *n1 = oofrt_alloc(8, 8, OOFRT_HEADER_WORDS), *n2 = oofrt_alloc(8, 8, OOFRT_HEADER_WORDS);
    oofrt_header *h1 = oofrt_header_of(n1), *h2 = oofrt_header_of(n2);
    *oofrt_links_of(h2) = 1; /* n1 links to n2 */
    oofrt_iso iso = {0};
    oofrt_iso_root(&iso, h1);
    oofrt_iso_root(&iso, h2);
    oofrt_iso_link(&iso, h2);
    oofrt_iso_link(&iso, smu.words); /* links into smu storage are allowed */
    oofrt_iso_link(&iso, NULL); /* static data */
    oofrt_iso_finish(&iso, &site);
    *oofrt_links_of(h2) = 0; /* (a link from outside would make `oofrt_iso_finish` fail, which aborts) */
    oofrt_free(n1, OOFRT_HEADER_WORDS);
    oofrt_free(n2, OOFRT_HEADER_WORDS);
}

/* the destruction work list: items run last in, first out, may push further items (beyond the inline capacity), and
 * a nested drain stops at its own mark */
static uintptr_t work_trace[256];
static size_t work_traced;

static void work_record(void *p, uintptr_t aux, const oofrt_site *s) {
    (void)p;
    (void)s;
    work_trace[work_traced++] = aux;
}

static void work_fan_out(void *p, uintptr_t aux, const oofrt_site *s) {
    work_record(p, aux, s);
    if (aux == 0) {
        for (uintptr_t i = 100; i > 0; i--) {
            oofrt_work_push(work_record, NULL, i, s);
        }
        size_t mark = oofrt_work_mark();
        oofrt_work_push(work_record, NULL, 1000, s);
        oofrt_work_drain(mark);
        assert(oofrt_work_mark() == mark);
    }
}

static void work_list_tests(void) {
    size_t mark = oofrt_work_mark();
    oofrt_work_push(work_record, NULL, 200, &site);
    oofrt_work_push(work_fan_out, NULL, 0, &site);
    oofrt_work_drain(mark);
    assert(oofrt_work_mark() == mark && work_traced == 103);
    assert(work_trace[0] == 0 && work_trace[1] == 1000);
    for (uintptr_t i = 1; i <= 100; i++) {
        assert(work_trace[i + 1] == i);
    }
    assert(work_trace[102] == 200);
}

/* the lock order (D142): keys (level, address) must increase; erased blocks keep the thread's greatest key */
static void lock_order_tests(void) {
    oofrt_frame_header a = OOFRT_SMU_FRAME_HEADER, b = OOFRT_SMU_FRAME_HEADER;
    bool ok = true;
    oofrt_site test = site;
    test.result = &ok;
    oofrt_check_lock_order(0, a.words, &test); /* nothing held: any lock */
    oofrt_lock1(a.words, true, 2, &site);
    oofrt_check_lock_order(3, b.words, &test);
    oofrt_check_lock_order(OOFRT_LEVEL_UNNAMED, b.words, &test);
    assert(ok);
    oofrt_check_lock_order(1, b.words, &test);
    assert(!ok);
    ok = true;
    oofrt_check_lock_order(2, a.words, &test); /* the held lock itself */
    assert(!ok);
    ok = true;
    oofrt_hold();
    oofrt_check_lock_order(3, b.words, &test);
    assert(ok);
    oofrt_unhold();
    /* several locks: acquired by level first, the greatest key counts */
    oofrt_frame_header c = OOFRT_SMU_FRAME_HEADER;
    oofrt_header *roots[2] = {b.words, c.words};
    bool modes[2] = {true, true};
    uint32_t levels[2] = {OOFRT_LEVEL_UNNAMED, 5};
    oofrt_lock(roots, modes, 2, levels, &site);
    oofrt_check_lock_order(6, a.words, &test);
    assert(!ok);
    oofrt_unlock(roots, modes, 2);
    oofrt_unlock1(a.words, true);
    ok = true;
    oofrt_check_lock_order(0, a.words, &test);
    oofrt_check_no_locks(&test);
    assert(ok);
}

int main(void) {
    alarm(60); /* a starved or deadlocked test fails instead of hanging */
    /* allocation gives a zeroed header and an aligned payload */
    long *p = oofrt_alloc(sizeof(long), _Alignof(long), OOFRT_HEADER_WORDS);
    oofrt_header *h = oofrt_header_of(p);
    assert(*oofrt_links_of(h) == 0 && *oofrt_views_of(h) == 0 && oofrt_owner_of(h) == NULL);
    assert(((uintptr_t)p % _Alignof(long)) == 0);

    /* link counting */
    oofrt_link l = {p, h};
    oofrt_retain(l);
    oofrt_retain(l);
    assert(*oofrt_links_of(h) == 2);
    oofrt_release(l);
    oofrt_release(l);
    oofrt_check_unlinked(h, &site);

    /* a check run as a test clears the result of its site instead of failing */
    bool ok = true;
    oofrt_site test_site = site;
    test_site.result = &ok;
    oofrt_retain(l);
    oofrt_check_unlinked(h, &test_site);
    assert(!ok);
    oofrt_release(l);
    ok = true;
    oofrt_check_unlinked(h, &test_site);
    assert(ok);

    /* links into roots without header are not counted */
    oofrt_link stack_link = {p, NULL};
    oofrt_retain(stack_link);
    assert(*oofrt_links_of(h) == 0);

    /* views */
    oofrt_enter_view(h, false, false, &site);
    oofrt_enter_view(h, false, false, &site);
    oofrt_check_access(h, false, false, &site);
    oofrt_exit_view(h, false, false);
    oofrt_exit_view(h, false, false);
    oofrt_enter_view(h, true, false, &site);
    /* an access through a link lent by the holder of the view does not conflict with it (D193) */
    oofrt_check_access_lent(h, true, true, false, &site);
    ok = true;
    oofrt_check_access_lent(h, false, false, false, &test_site);
    assert(!ok);
    oofrt_exit_view(h, true, false);
    oofrt_check_access(h, true, false, &site);
    /* but it does with the view of a context running on another thread */
    *oofrt_views_of(h) = oofrt_views(0, -(int32_t)(oofrt_thread_id() + 1));
    ok = true;
    oofrt_check_access_lent(h, false, true, false, &test_site);
    assert(!ok);
    *oofrt_views_of(h) = 0;

    /* ownership chain: a owns b owns c */
    long *a = oofrt_alloc(8, 8, OOFRT_HEADER_WORDS), *b = oofrt_alloc(8, 8, OOFRT_HEADER_WORDS);
    long *c = oofrt_alloc(8, 8, OOFRT_HEADER_WORDS);
    oofrt_set_parent(oofrt_header_of(b), oofrt_header_of(a));
    oofrt_set_parent(oofrt_header_of(c), oofrt_header_of(b));
    oofrt_check_not_ancestor(oofrt_header_of(c), oofrt_header_of(a), &site); /* c into a: fine */

    /* element storage held by b: owners stored in it get b as parent, and the ancestor walk continues at b */
    long *s = oofrt_alloc(8, 8, OOFRT_HEADER_WORDS);
    oofrt_header *hs = oofrt_header_of(s);
    oofrt_set_storage_parent(hs, oofrt_header_of(b));
    assert(oofrt_is_storage(hs) && oofrt_owning_root(hs) == oofrt_header_of(b));
    oofrt_set_parent(oofrt_header_of(c), hs);
    assert(oofrt_owner_of(oofrt_header_of(c)) == oofrt_header_of(b));
    oofrt_check_not_ancestor(oofrt_header_of(c), hs, &site); /* c is no ancestor of b */
    oofrt_header *labelled = oofrt_storage_root_of(oofrt_header_of(b)); /* label repr: b's root is a */
    assert(oofrt_untag_storage(labelled) == oofrt_header_of(a));
    oofrt_free(s, OOFRT_HEADER_WORDS);

    /* root labels (the subtree relabelling itself is generated code): d owns e, e is stored into a frame */
    long *d = oofrt_alloc(8, 8, OOFRT_HEADER_WORDS), *e = oofrt_alloc(8, 8, OOFRT_HEADER_WORDS);
    oofrt_header *hd = oofrt_header_of(d), *he = oofrt_header_of(e);
    assert(oofrt_root_of(hd) == hd);
    assert(oofrt_set_root(he, hd) == hd && oofrt_root_of(he) == hd); /* e's subtree must be relabelled with d */
    assert(oofrt_set_root(he, hd) == NULL);                           /* unchanged root: nothing to relabel */
    oofrt_check_not_root(hd, NULL, &site);                            /* no header: cannot be owned */
    oofrt_frame_header frame = OOFRT_FRAME_HEADER;
    assert(oofrt_set_root(he, frame.words) == he && oofrt_root_of(he) == he); /* into a frame: e becomes a root */
    oofrt_check_not_root(hd, frame.words, &site);
    oofrt_check_not_root(hd, he, &site); /* d into e: e is not in d's tree any more */
    oofrt_free(d, OOFRT_HEADER_WORDS);
    oofrt_free(e, OOFRT_HEADER_WORDS);

    /* buffers */
    oofrt_buffer buf = {0};
    for (int i = 0; i < 100; i++) {
        oofrt_buffer_reserve_one(&buf, sizeof(int), _Alignof(int), OOFRT_HEADER_WORDS, oofrt_storage_parent_of(NULL),
                                 &site);
        assert(oofrt_is_storage(oofrt_header_of(buf.data)) && oofrt_owning_root(oofrt_header_of(buf.data)) == NULL);
        ((int *)buf.data)[buf.len++] = i;
    }
    assert(buf.len == 100 && ((int *)buf.data)[99] == 99);
    oofrt_buffer_free(&buf, OOFRT_HEADER_WORDS);
    assert(buf.data == NULL && buf.len == 0 && buf.cap == 0);

    /* shorter headers: the leading fields in front of the payload; no header: the payload is the allocation */
    for (unsigned words = 0; words < OOFRT_HEADER_WORDS; words++) {
        long *q = oofrt_alloc(sizeof(long), _Alignof(long), words);
        *q = 7;
        if (words > 0) {
            oofrt_header *hq = oofrt_header_at(q, words);
            assert((char *)hq + words * sizeof(uint64_t) == (char *)q && *oofrt_links_of(hq) == 0);
            oofrt_link lq = {q, hq};
            oofrt_retain(lq);
            oofrt_release(lq);
            oofrt_check_unlinked(hq, &site);
        }
        assert(*q == 7);
        oofrt_free(q, words);
        for (int i = 0; i < 100; i++) {
            oofrt_buffer_reserve_one(&buf, sizeof(int), _Alignof(int), words, oofrt_tag_storage(NULL),
                                     words > 0 ? &site : NULL);
            ((int *)buf.data)[buf.len++] = i;
        }
        assert(buf.len == 100 && buf.cap >= 100 && ((int *)buf.data)[0] == 0 && ((int *)buf.data)[99] == 99);
        if (words >= OOFRT_PARENT_WORDS) {
            assert(oofrt_is_storage(oofrt_header_at(buf.data, words)));
        }
        oofrt_buffer_free(&buf, words);
        assert(buf.data == NULL && buf.len == 0 && buf.cap == 0);
    }

    oofrt_free(a, OOFRT_HEADER_WORDS);
    oofrt_free(b, OOFRT_HEADER_WORDS);
    oofrt_free(c, OOFRT_HEADER_WORDS);
    oofrt_free(p, OOFRT_HEADER_WORDS);
    exposure_tests();
    concurrency_tests();
    fair_lock_tests();
    cancellation_tests();
    work_list_tests();
    lock_order_tests();
    puts("ok");
    return 0;
}
