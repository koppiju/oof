/* Unit tests for oofrt; run by the Rust test `runtime_c_tests` if a C compiler is available. */
#include "../oofrt.h"

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>

static const oofrt_site site = {"L0001", "test", "test.oof", 1, 1, NULL};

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
        oofrt_lock(&e->root, &exclusive, 1, &site);
        *e->value += 1;
        oofrt_check_access(e->root, true, true, &site);
        oofrt_unlock(&e->root, &exclusive, 1);
    }
    e->result = oofrt_cancelled() ? -1 : 1;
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
    oofrt_lock(both, modes, 3, &site);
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

int main(void) {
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
    work_list_tests();
    puts("ok");
    return 0;
}
