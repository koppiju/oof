/* Unit tests for oofrt; run by the Rust test `runtime_c_tests` if a C compiler is available. */
#include "../oofrt.h"

#include <assert.h>
#include <fenv.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

static const oofrt_site site = {"L0001", "test", "test.oof", 1, 1, NULL, ""};

/* the reserve of the stack checks, which every build links in (`oofrt.h`, "stack") */
const size_t oofrt_stack_reserve = OOFRT_STACK_DEFAULT_RESERVE;

/* VARIABLE(name, smu): `name` is the root of a local variable (shared-mutable if `smu`) */
#ifdef OOFRT_HEADERS
#define VARIABLE(name, smu) \
    oofrt_frame_header name##_header = (smu) ? OOFRT_SMU_FRAME_HEADER : OOFRT_FRAME_HEADER; \
    oofrt_header *name = name##_header.words
#else
#define VARIABLE(name, smu) \
    _Alignas(OOFRT_GRANULE) long name##_storage[2] = {0, 0}; \
    oofrt_variable_enter(name##_storage, sizeof name##_storage, (smu), true); \
    oofrt_header *name = (oofrt_header *)name##_storage
#endif

/* a context incrementing a shared-mutable counter under its lock */
typedef struct counter_env {
    oofrt_header *root;
    long *value;
    long result;
} counter_env;

static void count_up(void *p) {
    counter_env *e = p;
    oofrt_lock_mode exclusive = OOFRT_LOCK_WRITE;
    for (int i = 0; i < 1000; i++) {
        oofrt_check_no_locks(&site);
        oofrt_lock(&e->root, &exclusive, 1, NULL, &site);
        *e->value += 1;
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
    oofrt_lock_mode shared = OOFRT_LOCK_READ;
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
    oofrt_lock_mode exclusive = OOFRT_LOCK_WRITE;
    oofrt_lock(&e->root, &exclusive, 1, NULL, &site);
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
        oofrt_lock_mode mode = write ? OOFRT_LOCK_WRITE : OOFRT_LOCK_READ;
        oofrt_lock(&e->root, &mode, 1, NULL, &site);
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
        oofrt_unlock(&e->root, &mode, 1);
    }
}

/* A writer gets the lock while four readers keep taking it (strict FIFO hand-off, D183): with a reader-preferring
 * lock the readers overlap and the writer waits for as long as they run. */
static void fair_lock_tests(void) {
    VARIABLE(smu, true);
    uint32_t writers = 0, inside_readers = 0, violations = 0;
    long value = 0;
    oofrt_task *mixed[8];
    for (unsigned i = 0; i < 8; i++) {
        mixed_env *e = oofrt_env_alloc(sizeof *e);
        *e = (mixed_env){smu, i + 1, &writers, &inside_readers, &violations, &value};
        mixed[i] = oofrt_task_new(mixed_locking, e, NULL);
        oofrt_task_start(mixed[i]);
    }
    for (int i = 0; i < 8; i++) {
        oofrt_task_join(mixed[i]);
        oofrt_task_free(mixed[i]);
    }
    assert(violations == 0 && value > 0);
    assert(*oofrt_views_of(smu) == (int64_t)OOFRT_SMU_UNLOCKED);

    uint32_t stop = 0, reads = 0, written = 0;
    oofrt_task *readers[4];
    for (int i = 0; i < 4; i++) {
        reader_env *e = oofrt_env_alloc(sizeof *e);
        *e = (reader_env){smu, &stop, &reads};
        readers[i] = oofrt_task_new(keep_reading, e, NULL);
        oofrt_task_start(readers[i]);
    }
    while (__atomic_load_n(&reads, __ATOMIC_RELAXED) < 100) {
        sleep_ms(1);
    }
    writer_env *w = oofrt_env_alloc(sizeof *w);
    *w = (writer_env){smu, &written};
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
    assert(*oofrt_views_of(smu) == (int64_t)OOFRT_SMU_UNLOCKED);
}

/* Hierarchical locks (D142): a root `world` with two "players" (each `hits` with an inner field `stats`). Tasks take
 * frame locks on the root and inner write locks on players or their fields; a task that locks a player excludes
 * tasks that lock a part of it, tasks on different players run at the same time. */
typedef struct {
    long hits[2];
} hl_player;

typedef struct {
    oofrt_header *root;
    hl_player *players;
    int player;
    /* lock the whole player (else its first field) */
    bool whole;
    uint32_t *inside, *violations;
} inner_env;

/* another thread locks a part of what the nested blocks of `inner_lock_tests` hold */
typedef struct {
    long *cell;
    int *entered;
} nested_env;

static void nested_other(void *p) {
    nested_env *e = p;
    void *addr = &e->cell[1];
    size_t size = sizeof e->cell[1];
    uint32_t depth = 2;
    uint8_t x = OOFRT_INNER_X;
    oofrt_inner_lock(e->cell, 1, &addr, &size, &depth, &x, &site);
    __atomic_store_n(e->entered, 1, __ATOMIC_SEQ_CST);
    oofrt_inner_exit(e->cell);
}

static void inner_writer(void *p) {
    inner_env *e = p;
    oofrt_lock_mode frame = OOFRT_LOCK_FRAME;
    for (int i = 0; i < 2000; i++) {
        oofrt_lock(&e->root, &frame, 1, NULL, &site);
        /* the array of players is navigated through: mark it before reading it */
        oofrt_inner_mark(e->players, e->players, 2 * sizeof(hl_player), 1, true);
        hl_player *pl = &e->players[e->player];
        void *addr = e->whole ? (void *)pl : (void *)&pl->hits[0];
        size_t size = e->whole ? sizeof *pl : sizeof pl->hits[0];
        uint32_t depth = e->whole ? 2 : 3;
        uint8_t x = OOFRT_INNER_X;
        oofrt_inner_lock(e->players, 1, &addr, &size, &depth, &x, &site);
        if (__atomic_add_fetch(&e->inside[e->player], 1, __ATOMIC_SEQ_CST) > 1) {
            __atomic_add_fetch(e->violations, 1, __ATOMIC_SEQ_CST);
        }
        pl->hits[0] += 1;
        __atomic_sub_fetch(&e->inside[e->player], 1, __ATOMIC_SEQ_CST);
        oofrt_inner_exit(e->players);
        oofrt_unlock(&e->root, &frame, 1);
    }
}

/* holds a frame of `root` until `done` */
typedef struct {
    oofrt_header *root;
    uint32_t *entered, *done;
} frame_env;

static void frame_holder(void *p) {
    frame_env *e = p;
    oofrt_lock_mode frame = OOFRT_LOCK_FRAME;
    oofrt_lock(&e->root, &frame, 1, NULL, &site);
    __atomic_store_n(e->entered, 1, __ATOMIC_RELEASE);
    while (!__atomic_load_n(e->done, __ATOMIC_ACQUIRE)) {
        sleep_ms(1);
    }
    oofrt_unlock(&e->root, &frame, 1);
}

static void inner_lock_tests(void) {
    VARIABLE(world, true);
    hl_player players[2] = {{{0, 0}}, {{0, 0}}};
    uint32_t inside[2] = {0, 0}, violations = 0;
    oofrt_task *tasks[4];
    for (int i = 0; i < 4; i++) {
        inner_env *e = oofrt_env_alloc(sizeof *e);
        *e = (inner_env){world, players, i % 2, i < 2, inside, &violations};
        tasks[i] = oofrt_task_new(inner_writer, e, NULL);
        oofrt_task_start(tasks[i]);
    }
    for (int i = 0; i < 4; i++) {
        oofrt_task_join(tasks[i]);
        oofrt_task_free(tasks[i]);
    }
    assert(violations == 0 && players[0].hits[0] == 4000 && players[1].hits[0] == 4000);
    assert(*oofrt_views_of(world) == (int64_t)OOFRT_SMU_UNLOCKED);

    /* frames share the lock with frames, never with readers */
    oofrt_lock_mode frame = OOFRT_LOCK_FRAME, read = OOFRT_LOCK_READ;
    uint32_t holds = 0, done = 0;
    frame_env *fe = oofrt_env_alloc(sizeof *fe);
    *fe = (frame_env){world, &holds, &done};
    oofrt_task *holder = oofrt_task_new(frame_holder, fe, NULL);
    oofrt_task_start(holder);
    while (!__atomic_load_n(&holds, __ATOMIC_ACQUIRE)) {
        sleep_ms(1);
    }
    oofrt_lock(&world, &frame, 1, NULL, &site);
    assert(oofrt_thread_views(*oofrt_views_of(world)) == (OOFRT_SMU | OOFRT_SMU_FRAME | 2));
    oofrt_unlock(&world, &frame, 1);
    __atomic_store_n(&done, 1, __ATOMIC_RELEASE);
    oofrt_task_join(holder);
    oofrt_task_free(holder);
    oofrt_lock(&world, &read, 1, NULL, &site);
    assert(oofrt_thread_views(*oofrt_views_of(world)) == (OOFRT_SMU | 1));
    oofrt_unlock(&world, &read, 1);
    assert(*oofrt_views_of(world) == (int64_t)OOFRT_SMU_UNLOCKED);

    /* one thread nests inside what it holds; the release ends only the innermost block */
    long cell[2] = {0, 0};
    void *whole = cell, *first = &cell[0];
    size_t whole_size = sizeof cell, first_size = sizeof cell[0];
    uint32_t d1 = 1, d2 = 2;
    uint8_t x = OOFRT_INNER_X;
    oofrt_inner_lock(cell, 1, &whole, &whole_size, &d1, &x, &site);
    oofrt_inner_lock(cell, 1, &first, &first_size, &d2, &x, &site);
    oofrt_inner_exit(cell);
    int entered = 0;
    nested_env *env = oofrt_env_alloc(sizeof *env);
    *env = (nested_env){cell, &entered};
    oofrt_task *other = oofrt_task_new(nested_other, env, NULL);
    oofrt_task_start(other);
    sleep_ms(50);
    assert(__atomic_load_n(&entered, __ATOMIC_SEQ_CST) == 0); /* the outer block still holds all of `cell` */
    oofrt_inner_exit(cell);
    oofrt_task_join(other);
    oofrt_task_free(other);
    assert(entered == 1);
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
    oofrt_lock_mode exclusive = OOFRT_LOCK_WRITE;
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
    VARIABLE(smu, true);
    cancel_env e = {smu, NULL, 0, false};
    oofrt_lock_mode exclusive = OOFRT_LOCK_WRITE;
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

#ifdef OOFRT_HEADERS
/* the registry of exposed objects */
static void root_lookup_tests(void) {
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
    /* a frame root */
    long v[2] = {0, 0};
    VARIABLE(frame, false);
    oofrt_expose(&v[1], sizeof(long), frame);
    assert(oofrt_exposed_root(&v[1]) == frame);
    oofrt_forget(v, frame);
    assert(oofrt_exposed_root(&v[1]) == NULL);
    oofrt_free(b, 1);
    assert(oofrt_exposed_roots == 0);
}

#else
/* the root containing an address */
static void root_lookup_tests(void) {
    long *a = oofrt_alloc(4 * sizeof(long), _Alignof(long), 1);
    long *plain = oofrt_alloc(4 * sizeof(long), _Alignof(long), 0);
    oofrt_header *ha = oofrt_header_at(a, 1);
    assert(oofrt_root_at(a) == ha && oofrt_root_at(&a[1]) == ha && oofrt_root_at((char *)&a[3] + 7) == ha);
    /* storage without metadata, static data, no address at all and addresses beyond the table have no root */
    assert(oofrt_root_at(plain) == NULL && oofrt_root_at(&plain[3]) == NULL);
    assert(oofrt_root_at(&site) == NULL && oofrt_root_at(NULL) == NULL && oofrt_root_at((void *)UINTPTR_MAX) == NULL);
    /* a link is counted by the address of its target, wherever in the root that is */
    oofrt_retain_at(a);
    oofrt_retain_at(&a[3]);
    oofrt_retain_at_atomic(&a[1]);
    oofrt_retain_at(plain);
    oofrt_retain_at(NULL);
    assert(oofrt_count(ha) == 3);
    oofrt_release_at(&a[2]);
    oofrt_release_at_atomic(a);
    oofrt_release_at(a);
    oofrt_check_unlinked(ha, &site);
    /* an empty slice has no root, wherever it points */
    assert(oofrt_slice_root(&a[4], 0) == NULL && oofrt_slice_root(&a[2], 1) == ha);
    oofrt_free(a, 1);
    assert(oofrt_root_at(a) == NULL && oofrt_root_at(&a[1]) == NULL);
    oofrt_free(plain, 0);

    /* variables next to each other: every address belongs to its own root */
    struct { _Alignas(OOFRT_GRANULE) long v[5]; } x, y[2];
    oofrt_variable_enter(&x, sizeof x, false, true);
    oofrt_variable_enter(&y[0], sizeof y[0], false, true);
    oofrt_variable_enter(&y[1], sizeof y[1], false, true);
    assert(oofrt_root_at(&x.v[4]) == (oofrt_header *)&x && oofrt_root_at(&y[0].v[4]) == (oofrt_header *)&y[0]);
    assert(oofrt_root_at(&y[1].v[0]) == (oofrt_header *)&y[1] && oofrt_root_at(&y[1].v[3]) == (oofrt_header *)&y[1]);
    oofrt_root_leave(&y[0]);
    assert(oofrt_root_at(&y[0].v[2]) == NULL && oofrt_root_at(&y[1].v[3]) == (oofrt_header *)&y[1]);
    oofrt_root_leave(&y[1]);
    oofrt_root_leave(&x);
    assert(oofrt_root_at(&x.v[4]) == NULL && oofrt_root_at(&y[1].v[3]) == NULL);

    /* a root over several megabytes: found from its start, its middle and its last byte; gone when it is freed,
     * while its neighbour stays */
    size_t size = 5 * OOFRT_LEAF_SPAN + 100;
    char *big = oofrt_alloc(size, 1, 1), *next = oofrt_alloc(64, 1, 1);
    oofrt_header *hb = oofrt_header_at(big, 1);
    for (size_t at = 0; at < size; at += OOFRT_LEAF_SPAN / 3) {
        assert(oofrt_root_at(big + at) == hb);
    }
    assert(oofrt_root_at(big + size - 1) == hb && oofrt_root_at(next + 63) == oofrt_header_at(next, 1));
    oofrt_retain(oofrt_root_at(big + size / 2));
    assert(oofrt_count(hb) == 1);
    oofrt_release(oofrt_root_at(big + 17));
    oofrt_free(big, 1);
    for (size_t at = 0; at < size; at += OOFRT_LEAF_SPAN / 3) {
        assert(oofrt_root_at(big + at) == NULL);
    }
    assert(oofrt_root_at(next + 63) == oofrt_header_at(next, 1));
    oofrt_free(next, 1);
}

/* Roots over several words of the bitmaps (64 granules each) of a leaf: every granule finds its root at once, by
 * the head of its word, also after the heads of an earlier root in the same storage went stale. */
static _Alignas(OOFRT_GRANULE) char multiword[16 * 64 * OOFRT_GRANULE];

/* asserts that every granule of the `size` bytes at `start` belongs to the root `root` */
static void assert_root_over(char *start, size_t size, oofrt_header *root) {
    for (size_t at = 0; at < size; at += OOFRT_GRANULE) {
        assert(oofrt_root_at(start + at) == root);
    }
    assert(oofrt_root_at(start + size - 1) == root);
}

static void multiword_tests(void) {
    char *a = multiword, *b = multiword + 6 * 64 * OOFRT_GRANULE + 48, *c = multiword + 2 * 64 * OOFRT_GRANULE + 32;
    size_t a_size = (size_t)(b - a), b_size = 100, c_size = 3000;
    oofrt_variable_enter(a, a_size, false, true);
    oofrt_variable_enter(b, b_size, false, true);
    assert_root_over(a, a_size, (oofrt_header *)a);
    assert_root_over(b, b_size, (oofrt_header *)b);
    oofrt_root_leave(a);
    assert_root_over(a, a_size, NULL);
    /* the heads of the words `a` covered still name it: a root starting inside them must not find them */
    oofrt_variable_enter(c, c_size, false, true);
    assert_root_over(a, (size_t)(c - a), NULL);
    assert_root_over(c, c_size, (oofrt_header *)c);
    char *c_end = c + (c_size + OOFRT_GRANULE - 1) / OOFRT_GRANULE * OOFRT_GRANULE;
    assert_root_over(c_end, (size_t)(b - c_end), NULL);
    assert_root_over(b, b_size, (oofrt_header *)b);
    oofrt_root_leave(c);
    oofrt_root_leave(b);
    assert_root_over(multiword, sizeof multiword, NULL);
}

/* The blocks of `sal.heap`: a block is a root from its allocation until it is freed, also after it was resized to more
 * than one leaf; memory that is no block (`malloc`) is freed all the same. */
static void block_tests(void) {
    char *p = oofrt_block_alloc(40, 0);
    assert_root_over(p, 40, (oofrt_header *)p);
    oofrt_count_up(oofrt_root_at(p + 20));
    assert(oofrt_count(oofrt_root_at(p)) == 1);
    oofrt_count_down(oofrt_root_at(p));
    p[39] = 7;
    size_t big = OOFRT_LEAF_SPAN + 100;
    p = oofrt_block_resize(p, big, 0);
    assert(p[39] == 7);
    assert_root_over(p, big, (oofrt_header *)p);
#ifndef __SANITIZE_THREAD__
    /* no memory is left for the new size: the block stays as it is (the allocator of ThreadSanitizer ends the program) */
    assert(!oofrt_block_resize(p, PTRDIFF_MAX, 0));
    assert_root_over(p, big, (oofrt_header *)p);
#endif
    oofrt_block_free(p);
    char *empty = oofrt_block_alloc(0, 0);
    assert(oofrt_root_at(empty) == (oofrt_header *)empty);
    oofrt_block_free(empty);
    char *foreign = malloc(40);
    assert(!oofrt_root_at(foreign));
    foreign = oofrt_block_resize(foreign, 80, 0);
    assert(!oofrt_root_at(foreign));
    oofrt_block_free(foreign);
    oofrt_block_free(malloc(8));
    oofrt_block_free(NULL);
}

/* the outcome of a check: whether it passes, with a site that records it instead of ending the program */
#define PASSES(check)                                                                                                  \
    ({                                                                                                                 \
        bool passed = true;                                                                                            \
        oofrt_site tested = site;                                                                                      \
        tested.result = &passed;                                                                                       \
        check;                                                                                                         \
        passed;                                                                                                        \
    })

/* A block of several values counts the links to each of them; the block as a whole ends with the links it holds itself. */
static void value_tests(void) {
    enum { SIZE = 24 };
    char *p = oofrt_block_alloc(10 * SIZE, SIZE);
    for (size_t i = 0; i < 10 * SIZE; i++) {
        assert(p[i] == 0);
    }
    assert(PASSES(oofrt_check_values_unlinked(p, 10 * SIZE, &tested)));
    oofrt_count_at(p + 3 * SIZE + 8, 1, false);
    oofrt_count_at(p + 3 * SIZE, 1, true);
    oofrt_count_at(p + 5 * SIZE, 1, false);
    assert(oofrt_count(oofrt_root_at(p)) == 3);
    assert(PASSES(oofrt_check_values_unlinked(p, 3 * SIZE, &tested)));
    assert(!PASSES(oofrt_check_values_unlinked(p + 3 * SIZE, SIZE, &tested)));
    assert(!PASSES(oofrt_check_values_unlinked(p + SIZE, 3 * SIZE, &tested)));
    assert(PASSES(oofrt_check_values_unlinked(p + 4 * SIZE, SIZE, &tested)));
    assert(!PASSES(oofrt_check_values_unlinked(p + 4 * SIZE, 2 * SIZE, &tested)));
    assert(PASSES(oofrt_check_values_unlinked(p + 3 * SIZE, 0, &tested)));
    assert(!PASSES(oofrt_check_values_unlinked(p + 9 * SIZE, 9 * SIZE, &tested)));
    oofrt_count_at(p + 3 * SIZE, -1, false);
    assert(!PASSES(oofrt_check_values_unlinked(p + 3 * SIZE, SIZE, &tested)));
    oofrt_count_at(p + 3 * SIZE + 8, -1, true);
    assert(PASSES(oofrt_check_values_unlinked(p + 3 * SIZE, SIZE, &tested)));

    assert(oofrt_linked_block_size(p) == 10 * SIZE);
    assert(PASSES(oofrt_check_only_own_links(p, 1, &tested)));
    assert(!PASSES(oofrt_check_only_own_links(p, 0, &tested)));
    oofrt_count_at(p + 5 * SIZE, -1, false);
    assert(oofrt_linked_block_size(p) == 0);

    /* smaller and larger again: the places that held values before are empty */
    memset(p, 7, 10 * SIZE);
    p = oofrt_block_resize(p, SIZE, SIZE);
    p = oofrt_block_resize(p, 5 * OOFRT_LEAF_SPAN, SIZE);
    for (size_t i = 0; i < 20 * SIZE; i++) {
        assert(p[i] == (i < SIZE ? 7 : 0));
    }
    char *far = p + 4 * OOFRT_LEAF_SPAN / SIZE * SIZE;
    oofrt_count_at(far, 1, false);
    assert(oofrt_linked_block_size(p) == 5 * OOFRT_LEAF_SPAN);
    assert(!PASSES(oofrt_check_values_unlinked(far, SIZE, &tested)));
    assert(PASSES(oofrt_check_values_unlinked(far + SIZE, SIZE, &tested)));
    assert_root_over(p, 5 * OOFRT_LEAF_SPAN, (oofrt_header *)p);
    oofrt_block_free(p);
    assert_root_over(p, 5 * OOFRT_LEAF_SPAN, NULL);

    /* any other root has one count for all that lies in it */
    char *object = oofrt_alloc(64, 16, OOFRT_HEADER_WORDS);
    oofrt_count_at(object + 32, 1, false);
    assert(!PASSES(oofrt_check_values_unlinked(object, 8, &tested)));
    oofrt_count_at(object + 32, -1, false);
    assert(PASSES(oofrt_check_values_unlinked(object, 8, &tested)));
    oofrt_free(object, OOFRT_HEADER_WORDS);
}

/* storage of roots that one thread hands over to another, as the allocator does with a freed block: a root that
 * fits into a granule and one that spills over into the next leaf */
static _Alignas(OOFRT_GRANULE) char handed_small[OOFRT_GRANULE];
static _Alignas(OOFRT_GRANULE) char handed_big[OOFRT_LEAF_SPAN + OOFRT_GRANULE];

typedef struct handover_env {
    uint32_t handed;
    int result;
} handover_env;

/* uses a root of `size` bytes at `start` with every cell of its metadata, then ends it */
static void use_root(void *start, size_t size) {
    oofrt_header *h = (oofrt_header *)start;
    oofrt_variable_enter(start, size, true, true);
    oofrt_count_up(h);
    assert(oofrt_root_at((char *)start + size - 1) == h && oofrt_count(h) == 1);
    oofrt_count_down(h);
    oofrt_set_owner(h, NULL);
    *oofrt_views_of(h) = 0;
    oofrt_root_leave(start);
}

/* uses both roots and hands their storage over with a synchronization that ThreadSanitizer does not model (fences;
 * the locks of an allocator are just as invisible to it; GCC warns that it ignores them) */
#if defined(__GNUC__) && !defined(__clang__)
#pragma GCC diagnostic ignored "-Wtsan"
#endif
static void use_and_hand_over(void *p) {
    handover_env *e = p;
    use_root(handed_small, sizeof handed_small);
    use_root(handed_big, sizeof handed_big);
    __atomic_thread_fence(__ATOMIC_RELEASE);
    __atomic_store_n(&e->handed, 1, __ATOMIC_RELAXED);
    e->result = 1;
}

/* The metadata of a root whose storage another thread used before is no data race (built with ThreadSanitizer, the
 * runtime makes the order of the handover visible to it). */
static void handover_tests(void) {
    handover_env *e = oofrt_env_alloc(sizeof *e);
    *e = (handover_env){0, 0};
    oofrt_task *task = oofrt_task_new(use_and_hand_over, e, &e->result);
    oofrt_task_start(task);
    while (!__atomic_load_n(&e->handed, __ATOMIC_RELAXED)) {
        oofport_thread_yield();
    }
    __atomic_thread_fence(__ATOMIC_ACQUIRE);
    /* the storage is ours before the task is joined */
    use_root(handed_small, sizeof handed_small);
    use_root(handed_big, sizeof handed_big);
    oofrt_task_join(task);
    assert(*(int *)oofrt_task_result(task) == 1);
    oofrt_task_free(task);
}

/* start roots: counted by the byte of their first address, also by the typed updates that skip the lookup */
static void start_root_tests(void) {
    long *a = oofrt_alloc_start(4 * sizeof(long), _Alignof(long));
    long *r = oofrt_alloc(4 * sizeof(long), _Alignof(long), 1);
    long *plain = oofrt_alloc(4 * sizeof(long), _Alignof(long), 0);
    oofrt_header *ha = (oofrt_header *)a;
    /* only the first byte of a live root is a start: not an inner address, storage without metadata, static data */
    assert(oofrt_is_start(a) && oofrt_is_start(r) && !oofrt_is_start(&a[1]) && !oofrt_is_start(plain));
    assert(!oofrt_is_start(&site) && !oofrt_is_start(NULL) && !oofrt_is_start((void *)UINTPTR_MAX));
    /* an inner address of a start root has no root */
    assert(oofrt_root_at(a) == ha && oofrt_root_at(&a[2]) == NULL);
    oofrt_retain_start(a);
    oofrt_retain_start(NULL);
    oofrt_retain_at(a);
    assert(oofrt_count(ha) == 2);
    /* a count that outgrows its byte moves into the column and comes back down through it */
    for (int i = 0; i < 300; i++) {
        oofrt_retain_start(a);
    }
    assert(oofrt_count(ha) == 302);
    for (int i = 0; i < 300; i++) {
        oofrt_release_start(a);
    }
    oofrt_release_start(a);
    oofrt_release_at(a);
    oofrt_check_unlinked(ha, &site);
    oofrt_free_start(a);
    assert(!oofrt_is_start(a));
    oofrt_free(r, 1);
    oofrt_free(plain, 0);
}
#endif

/* contexts, shared-mutable locks, context views and isolation */
static void concurrency_tests(void) {
    VARIABLE(smu, true);
    long value = 0;
    oofrt_task *tasks[4];
    for (int i = 0; i < 4; i++) {
        counter_env *e = oofrt_env_alloc(sizeof *e);
        *e = (counter_env){smu, &value, 0};
        tasks[i] = oofrt_task_new(count_up, e, &e->result);
        oofrt_task_start(tasks[i]);
    }
    for (int i = 0; i < 4; i++) {
        oofrt_task_join(tasks[i]);
        assert(*(long *)oofrt_task_result(tasks[i]) == 1);
        oofrt_task_free(tasks[i]);
    }
    assert(value == 4000);
    /* multi-target locks with duplicates lock each root once, in the strongest mode named; the access checks do not
     * look at the lock */
    assert(oofrt_access_conflict(*oofrt_views_of(smu), true) == NULL);
    VARIABLE(smu2, true);
    oofrt_header *both[3] = {smu2, smu, smu2};
    oofrt_lock_mode modes[3] = {OOFRT_LOCK_READ, OOFRT_LOCK_WRITE, OOFRT_LOCK_WRITE};
    oofrt_lock(both, modes, 3, NULL, &site);
    assert(oofrt_thread_views(*oofrt_views_of(smu)) == (OOFRT_SMU | OOFRT_SMU_WRITER));
    assert(oofrt_thread_views(*oofrt_views_of(smu2)) == (OOFRT_SMU | OOFRT_SMU_WRITER));
    oofrt_unlock(both, modes, 3);
    assert(oofrt_thread_views(*oofrt_views_of(smu)) == OOFRT_SMU);
    assert(oofrt_thread_views(*oofrt_views_of(smu2)) == OOFRT_SMU);

    /* a context's exclusive view blocks other threads until the context is joined; cancellation is cooperative */
    VARIABLE(x, false);
    counter_env *e = oofrt_env_alloc(sizeof *e);
    *e = (counter_env){smu, &value, 0};
    oofrt_task *t = oofrt_task_new(count_up, e, &e->result);
    oofrt_task_view(t, x, true, &site);
    assert(oofrt_access_conflict(*oofrt_views_of(x), false) != NULL);
    oofrt_task_start(t);
    oofrt_task_cancel(t);
    assert(oofrt_access_conflict(*oofrt_views_of(x), true) == NULL);
    oofrt_task_free(t);

    /* a shared view of a context allows reads only */
    e = oofrt_env_alloc(sizeof *e);
    *e = (counter_env){smu, &value, 0};
    t = oofrt_task_new(count_up, e, &e->result);
    oofrt_task_view(t, x, false, &site);
    assert(oofrt_access_conflict(*oofrt_views_of(x), false) == NULL);
    assert(oofrt_access_conflict(*oofrt_views_of(x), true) != NULL);
    oofrt_task_start(t);
    oofrt_task_join(t);
    oofrt_task_free(t);
    assert(*oofrt_views_of(x) == 0);

    /* isolation: internal links are fine, a link from outside is not */
    long *n1 = oofrt_alloc(8, 8, OOFRT_HEADER_WORDS), *n2 = oofrt_alloc(8, 8, OOFRT_HEADER_WORDS);
    oofrt_header *h1 = oofrt_header_of(n1), *h2 = oofrt_header_of(n2);
    oofrt_count_up(h2); /* n1 links to n2 */
    oofrt_iso iso = {0};
    oofrt_iso_root(&iso, h1);
    oofrt_iso_root(&iso, h2);
    oofrt_iso_link(&iso, h2);
    oofrt_iso_link(&iso, smu); /* links into smu storage are allowed */
    oofrt_iso_link(&iso, NULL); /* static data */
    oofrt_iso_finish(&iso, &site);
    oofrt_count_down(h2); /* (a link from outside would make `oofrt_iso_finish` fail, which aborts) */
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
    VARIABLE(a, true);
    VARIABLE(b, true);
    bool ok = true;
    oofrt_site test = site;
    test.result = &ok;
    oofrt_check_lock_order(0, a, &test); /* nothing held: any lock */
    oofrt_lock1(a, OOFRT_LOCK_WRITE, 2, &site);
    oofrt_check_lock_order(3, b, &test);
    oofrt_check_lock_order(OOFRT_LEVEL_UNNAMED, b, &test);
    assert(ok);
    oofrt_check_lock_order(1, b, &test);
    assert(!ok);
    ok = true;
    oofrt_check_lock_order(2, a, &test); /* the held lock itself */
    assert(!ok);
    ok = true;
    oofrt_hold();
    oofrt_check_lock_order(3, b, &test);
    assert(ok);
    oofrt_unhold();
    /* several locks: acquired by level first, the greatest key counts */
    VARIABLE(c, true);
    oofrt_header *roots[2] = {b, c};
    oofrt_lock_mode modes[2] = {OOFRT_LOCK_WRITE, OOFRT_LOCK_WRITE};
    uint32_t levels[2] = {OOFRT_LEVEL_UNNAMED, 5};
    oofrt_lock(roots, modes, 2, levels, &site);
    oofrt_check_lock_order(6, a, &test);
    assert(!ok);
    oofrt_unlock(roots, modes, 2);
    oofrt_unlock1(a, OOFRT_LOCK_WRITE);
    ok = true;
    oofrt_check_lock_order(0, a, &test);
    oofrt_check_no_locks(&test);
    assert(ok);
}

static void store_rounding(void *p) { **(int **)p = fegetround(); }

/* a thread starts with the usual rounding mode, not with that of the thread that starts it */
static void test_float_mode(void) {
    fesetround(FE_UPWARD);
    void *pool = oofrt_executor_new(1, false);
    for (int queued = 0; queued < 2; queued++) {
        int mode = -1;
        int **env = oofrt_env_alloc(sizeof *env);
        *env = &mode;
        oofrt_task *task = oofrt_task_new(store_rounding, env, NULL);
        if (queued) {
            oofrt_task_submit(task, pool);
        } else {
            oofrt_task_start(task);
        }
        oofrt_task_join(task);
        oofrt_task_free(task);
        assert(mode == FE_TONEAREST);
    }
    oofrt_executor_release(pool);
    assert(fegetround() == FE_UPWARD);
    oofrt_float_mode();
    assert(fegetround() == FE_TONEAREST);
}

int main(void) {
    alarm(60); /* a starved or deadlocked test fails instead of hanging */
    test_float_mode();
    /* allocation gives a zeroed header and an aligned payload */
    long *p = oofrt_alloc(sizeof(long), _Alignof(long), OOFRT_HEADER_WORDS);
    oofrt_header *h = oofrt_header_of(p);
    assert(oofrt_count(h) == 0 && *oofrt_views_of(h) == 0 && oofrt_owner_of(h) == NULL);
    assert(((uintptr_t)p % _Alignof(long)) == 0);

    /* link counting */
    oofrt_retain(h);
    oofrt_retain(h);
    assert(oofrt_count(h) == 2);
    oofrt_release(h);
    oofrt_release(h);
    oofrt_check_unlinked(h, &site);

    /* a check run as a test clears the result of its site instead of failing */
    bool ok = true;
    oofrt_site test_site = site;
    test_site.result = &ok;
    oofrt_retain(h);
    oofrt_check_unlinked(h, &test_site);
    assert(!ok);
    oofrt_release(h);
    ok = true;
    oofrt_check_unlinked(h, &test_site);
    assert(ok);

    /* links into roots without metadata are not counted */
    oofrt_retain(NULL);
    oofrt_release(NULL);
    assert(oofrt_count(h) == 0);

#ifndef OOFRT_HEADERS
    /* a count that leaves the range of its byte downwards wraps around like a word */
    oofrt_release(h);
    assert(oofrt_count(h) == UINT64_MAX);
    oofrt_retain(h);
    oofrt_check_unlinked(h, &site);
#endif

    /* large counts, plain and atomic */
    for (int i = 0; i < 1000; i++) {
        oofrt_retain(h);
        oofrt_retain_atomic(h);
    }
    assert(oofrt_count(h) == 2000 && oofrt_count_atomic(h) == 2000);
    for (int i = 0; i < 1000; i++) {
        oofrt_release_atomic(h);
        oofrt_release(h);
    }
    oofrt_check_unlinked(h, &site);
    oofrt_check_unlinked_atomic(h, &site);

    /* views */
    oofrt_enter_view(h, false, false, &site);
    oofrt_enter_view(h, false, false, &site);
    oofrt_check_access(h, false, false, &site);
    oofrt_exit_view(h, false, false);
    oofrt_exit_view(h, false, false);
    /* a write beside the function's own shared view does not conflict with it, but with the view of another arm */
    oofrt_enter_view(h, false, false, &site);
    oofrt_check_access_beside(h, true, false, 1, false, &site);
    oofrt_enter_view(h, false, false, &site);
    oofrt_check_access_beside(h, false, false, 1, false, &site);
    oofrt_check_access_beside(h, true, true, 1, false, &site);
    ok = true;
    oofrt_check_access_beside(h, true, false, 1, false, &test_site);
    assert(!ok);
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
    /* the view of a guard conflicts with writes to the part it protects, not with those beside it */
    char *value = (char *)h + 64;
    oofrt_part_view outer, inner;
    oofrt_enter_part(&outer, h, false, value, 8, &site);
    oofrt_check_write_of_part(h, false, 0, false, value + 8, 8, &site);
    oofrt_check_write_of_part(h, true, 0, false, value + 8, 8, &site);
    ok = true;
    oofrt_check_write_of_part(h, true, 0, false, value + 7, 8, &test_site);
    assert(!ok);
    ok = true;
    oofrt_check_write_of_part(h, false, 0, false, NULL, SIZE_MAX, &test_site);
    assert(!ok);
    /* an exclusive view beside it leaves it as it was */
    oofrt_enter_part(&inner, h, false, value + 16, 8, &site);
    oofrt_enter_view_of_part(h, false, value + 8, 8, &site);
    oofrt_exit_view(h, true, false);
    ok = true;
    oofrt_enter_view_of_part(h, false, value + 16, 8, &test_site);
    assert(!ok);
    oofrt_exit_part(h, false);
    oofrt_check_write_of_part(h, false, 0, false, value + 16, 8, &site);
    oofrt_exit_part(h, false);
    assert(*oofrt_views_of(h) == 0);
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
    VARIABLE(frame, false);
    assert(oofrt_set_root(he, frame) == he && oofrt_root_of(he) == he); /* into a frame: e becomes a root */
    oofrt_check_not_root(hd, frame, &site);
    oofrt_check_not_root(hd, he, &site); /* d into e: e is not in d's tree any more */
    oofrt_free(d, OOFRT_HEADER_WORDS);
    oofrt_free(e, OOFRT_HEADER_WORDS);

    /* buffers; a view on the storage follows it when it moves */
    oofrt_buffer buf = {0};
    for (int i = 0; i < 100; i++) {
        oofrt_buffer_reserve(&buf, 1, sizeof(int), _Alignof(int), OOFRT_HEADER_WORDS, oofrt_storage_parent_of(NULL),
                             &site);
        assert(oofrt_is_storage(oofrt_header_of(buf.data)) && oofrt_owning_root(oofrt_header_of(buf.data)) == NULL);
        ((int *)buf.data)[buf.len++] = i;
    }
    assert(buf.len == 100 && ((int *)buf.data)[99] == 99);
    oofrt_buffer_free(&buf, OOFRT_HEADER_WORDS);
    assert(buf.data == NULL && buf.len == 0 && buf.cap == 0);

    /* less metadata: with headers, the leading fields in front of the payload; none: the payload is the allocation */
    for (unsigned words = 0; words < OOFRT_HEADER_WORDS; words++) {
        long *q = oofrt_alloc(sizeof(long), _Alignof(long), words);
        *q = 7;
        if (words > 0) {
            oofrt_header *hq = oofrt_header_at(q, words);
#ifdef OOFRT_HEADERS
            assert((char *)hq + words * sizeof(uint64_t) == (char *)q);
#else
            assert((void *)hq == (void *)q);
#endif
            assert(oofrt_count(hq) == 0);
            oofrt_retain(hq);
            oofrt_release(hq);
            oofrt_check_unlinked(hq, &site);
        }
        assert(*q == 7);
        oofrt_free(q, words);
        for (int i = 0; i < 100; i++) {
            oofrt_buffer_reserve(&buf, 1, sizeof(int), _Alignof(int), words, oofrt_tag_storage(NULL),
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
    root_lookup_tests();
#ifndef OOFRT_HEADERS
    start_root_tests();
#endif
    concurrency_tests();
#ifndef OOFRT_HEADERS
    handover_tests();
    multiword_tests();
    block_tests();
    value_tests();
#endif
    fair_lock_tests();
    inner_lock_tests();
    cancellation_tests();
    work_list_tests();
    lock_order_tests();
    puts("ok");
    return 0;
}
