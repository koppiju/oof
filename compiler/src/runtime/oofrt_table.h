/* oofrt_table — the metadata of storage roots, kept outside of the roots (included by oofrt.h unless the program is
 * built with headers, `OOFRT_HEADERS`).
 *
 * A root (a heap object, the element storage of a growable array, a local or global variable) has exactly the layout
 * of its type: nothing precedes it, and a link is the address of its target and nothing else. What hybrid borrow
 * checking records per root — its link count, view state and ownership word — lives in a table indexed by the
 * address of the root. An `oofrt_header *` is the *key* of a root: the address of its first byte, never
 * dereferenced. The root that contains an address is found through the table too (`oofrt_root_at`).
 *
 * The table has two levels. Addresses are divided into granules of 16 bytes; the top level maps every megabyte of
 * address space to a leaf, created when the first root in that megabyte is registered. A leaf holds, per granule,
 *
 * - two bits: whether a root starts in the granule, and whether the granule belongs to a root;
 * - per word of these bitmaps (64 granules), the root its first granule belongs to if that root starts before the
 *   word, so that the root containing an address is found without scanning the bitmap back to its start;
 * - one byte: the link count of the root that starts there;
 * - in columns mapped when they are first used, one word each for the view state, for the ownership word, for a
 *   link count that outgrew its byte, for the frozen mark of a root that a destruction walks (see "Frozen
 *   storage" below), and for the links to each value of a block of `sal.heap` (see "Blocks of values" below).
 *
 * Only the cells of the first granule of a root are used, and a granule belongs to at most one root: registered
 * roots start at addresses that are multiples of 16 (the allocator guarantees it for heap storage, the generated
 * code for variables). Storage that is not registered (roots without metadata, static data, memory of C) has no bits
 * set, and every address in it has the root NULL.
 *
 * All cells and bits of a granule are zero while no root is registered there: `oofrt_root_leave` clears them. */
#ifndef OOFRT_TABLE_H
#define OOFRT_TABLE_H

/* the key of a root */
typedef struct oofrt_root oofrt_header;

/* a root whose metadata uses every column (the roots of the runtime tests; generated code passes the number of
 * leading fields its operations use, of which the table only needs to know whether it is zero) */
#define OOFRT_HEADER_WORDS 3
/* the smallest number of fields that includes the ownership word */
#define OOFRT_PARENT_WORDS 3

#define OOFRT_GRANULE 16
#define OOFRT_LEAF_GRANULES ((size_t)1 << 16)
/* the bytes of address space of one leaf */
#define OOFRT_LEAF_SPAN (OOFRT_GRANULE * OOFRT_LEAF_GRANULES)
/* user-space addresses have at most this many bits */
#define OOFRT_ADDRESS_BITS 48

typedef struct oofrt_leaf {
    /* columns of one word per granule, NULL until first used (see oofrt_leaf_column) */
    uint64_t *views;
    uint64_t *owners;
    uint64_t *wide;
    uint64_t *frozen;
    uint64_t *values;
    /* one bit per granule: a root starts in it / it belongs to a root */
    uint64_t starts[OOFRT_LEAF_GRANULES / 64];
    uint64_t covered[OOFRT_LEAF_GRANULES / 64];
    /* Per word of the bitmaps, the root that its first granule belongs to if the root starts in an earlier word (of
     * this or an earlier leaf). Written when such a root is registered and read only while it is live: an entry of
     * a root that ended is stale but never read, since a granule with no start before it in its word belongs to the
     * root that wrote the word's entry. Only `heads[0]` is cleared when its root ends: it says whether the root that
     * ends continues into this leaf (`oofrt_root_leave_far`). Accessed with relaxed atomics: successive roots of
     * different threads write the same entry, ordered only by the allocator. */
    void *heads[OOFRT_LEAF_GRANULES / 64];
    /* OOFRT_ROOT_START if a root starts in the granule, plus its link count (see below) */
    uint8_t counts[OOFRT_LEAF_GRANULES];
} oofrt_leaf;

/* the top level, indexed by the megabyte of an address; mapped before `main` runs */
extern oofrt_leaf **oofrt_leaves;

static inline size_t oofrt_granule_of(const void *addr) {
    return ((uintptr_t)addr / OOFRT_GRANULE) % OOFRT_LEAF_GRANULES;
}

/* the leaf of the megabyte containing `addr` (below 2^OOFRT_ADDRESS_BITS), or NULL */
static inline oofrt_leaf *oofrt_leaf_of(const void *addr) {
    return __atomic_load_n(&oofrt_leaves[(uintptr_t)addr / OOFRT_LEAF_SPAN], __ATOMIC_ACQUIRE);
}

/* the column `*column` of a leaf, NULL if it is not mapped yet. Columns (and leaves) are published by one thread and
 * then used by others, so they are read with acquire: what the publishing thread wrote before is visible. */
static inline uint64_t *oofrt_column(uint64_t **column) {
    return __atomic_load_n(column, __ATOMIC_ACQUIRE);
}

/* maps the column `*column` of a leaf if it is not mapped yet; returns it */
uint64_t *oofrt_leaf_column(uint64_t **column);

/* the cell of the root `h` in a column of its leaf */
static inline uint64_t *oofrt_column_cell(oofrt_header *h, uint64_t **column) {
    uint64_t *cells = oofrt_column(column);
    return &(cells ? cells : oofrt_leaf_column(column))[oofrt_granule_of(h)];
}

/* Handing the cells of a granule over between threads. The storage of a root that ends on one thread may become a
 * root of another thread: the allocator gives a freed block to another thread, a granule of a stack belongs to a new
 * thread. The thread that leaves the root writes its cells last before the storage goes back (`oofrt_root_leave` runs
 * before `free`), the thread that enters the next root writes them first after it got the storage (`oofrt_root_enter`
 * runs after `malloc`), and what hands the storage over orders the two: C11 makes every deallocation synchronize with
 * the next allocation of the same memory (7.22.3), and a thread's stack is reused only after it was joined. These
 * plain writes are therefore no data race. ThreadSanitizer sees the synchronization of `pthread_join` but not that of
 * the allocator, whose locks it does not instrument: it would report the writes of the cells of a reused block as a
 * race. So in programs built with it the leave releases the granule's cell and the enter acquires it, which makes
 * exactly this order visible; everywhere else the two are nothing. */
#if defined(__SANITIZE_THREAD__)
#define OOFRT_TSAN 1
#elif defined(__has_feature)
#if __has_feature(thread_sanitizer)
#define OOFRT_TSAN 1
#endif
#endif

#ifdef OOFRT_TSAN
void __tsan_acquire(void *addr);
void __tsan_release(void *addr);
#endif

/* the cell `cell` is given up: the last write of this thread to it before its storage goes back */
static inline void oofrt_cell_handed_over(void *cell) {
#ifdef OOFRT_TSAN
    __tsan_release(cell);
#else
    (void)cell;
#endif
}

/* the cell `cell` is taken over: what the thread that handed it over wrote happens before what follows */
static inline void oofrt_cell_taken_over(void *cell) {
#ifdef OOFRT_TSAN
    __tsan_acquire(cell);
#else
    (void)cell;
#endif
}

#define OOFRT_ROOT_START 0x80

/* Whether a context has been started. Until then one thread changes the bitmaps; from then on roots of several
 * threads share their words, and the bits are changed atomically. */
extern bool oofrt_concurrent;

/* the bits `from` to `to` (inclusive) of a word */
static inline uint64_t oofrt_bits(size_t from, size_t to) {
    return (~(uint64_t)0 << from) & (~(uint64_t)0 >> (63 - to));
}

/* sets or clears `bits` in a word of a bitmap */
static inline void oofrt_mark_word(uint64_t *word, uint64_t bits, bool set) {
    if (!__atomic_load_n(&oofrt_concurrent, __ATOMIC_RELAXED)) {
        *word = set ? *word | bits : *word & ~bits;
    } else if (set) {
        __atomic_or_fetch(word, bits, __ATOMIC_RELAXED);
    } else {
        __atomic_and_fetch(word, ~bits, __ATOMIC_RELAXED);
    }
}

/* the general forms of oofrt_root_enter and oofrt_root_leave: roots of any size, leaves that do not exist yet; the
 * latter returns the size of the root, rounded up to granules */
void oofrt_root_enter_far(void *start, size_t size);
size_t oofrt_root_leave_far(void *start);

/* Registers the root of `size` bytes starting at `start` (a multiple of 16): its metadata is zero. Registering a
 * root again resets its link count. Inline for the common case, a root whose granules lie in one word of the
 * bitmaps of an existing leaf. */
static inline void oofrt_root_enter(void *start, size_t size) {
    size_t first = oofrt_granule_of(start), last = first + (size ? size - 1 : 0) / OOFRT_GRANULE;
    oofrt_leaf *leaf = (uintptr_t)start >> OOFRT_ADDRESS_BITS ? NULL : oofrt_leaf_of(start);
    if (!leaf || last / 64 != first / 64) {
        oofrt_root_enter_far(start, size);
        return;
    }
    oofrt_mark_word(&leaf->covered[first / 64], oofrt_bits(first % 64, last % 64), true);
    oofrt_mark_word(&leaf->starts[first / 64], oofrt_bits(first % 64, first % 64), true);
    oofrt_cell_taken_over(&leaf->counts[first]);
    leaf->counts[first] = OOFRT_ROOT_START;
}

/* clears the cells of the root starting in the granule `g` of `leaf` and hands them over */
static inline void oofrt_root_clear(oofrt_leaf *leaf, size_t g) {
    leaf->counts[g] = 0;
    uint64_t *columns[] = {
        oofrt_column(&leaf->views), oofrt_column(&leaf->owners), oofrt_column(&leaf->wide), oofrt_column(&leaf->frozen),
    };
    for (size_t i = 0; i < sizeof columns / sizeof *columns; i++) {
        if (columns[i]) {
            columns[i][g] = 0;
        }
    }
    oofrt_cell_handed_over(&leaf->counts[g]);
}

/* The storage of the root starting at `start` ends: clears its metadata. Inline if the word of the bitmaps with
 * its first granule shows where the root ends: at the next granule that belongs to no root or starts another. */
static inline void oofrt_root_leave(void *start) {
    oofrt_leaf *leaf = oofrt_leaf_of(start);
    size_t g = oofrt_granule_of(start), w = g / 64;
    uint64_t covered = __atomic_load_n(&leaf->covered[w], __ATOMIC_RELAXED);
    uint64_t starts = __atomic_load_n(&leaf->starts[w], __ATOMIC_RELAXED);
    uint64_t ends = g % 64 == 63 ? 0 : (~covered | starts) & oofrt_bits(g % 64 + 1, 63);
    if (!ends) {
        oofrt_root_leave_far(start);
        return;
    }
    oofrt_root_clear(leaf, g);
    oofrt_mark_word(&leaf->starts[w], oofrt_bits(g % 64, g % 64), false);
    oofrt_mark_word(&leaf->covered[w], oofrt_bits(g % 64, (size_t)__builtin_ctzll(ends) - 1), false);
}

/* the key of the heap root whose storage starts at `payload`; `header_words` > 0 */
static inline oofrt_header *oofrt_header_at(void *payload, unsigned header_words) {
    (void)header_words;
    return (oofrt_header *)payload;
}

/* the root containing `addr`, an address inside a root that does not start in its granule */
oofrt_header *oofrt_root_inside(const oofrt_leaf *leaf, const void *addr);

/* The root containing the address `addr`: what a link to `addr` counts against. NULL if the address lies in no
 * registered root. */
static inline oofrt_header *oofrt_root_at(const void *addr) {
    if ((uintptr_t)addr >> OOFRT_ADDRESS_BITS) {
        return NULL;
    }
    const oofrt_leaf *leaf = oofrt_leaf_of(addr);
    if (!leaf) {
        return NULL;
    }
    if (__atomic_load_n(&leaf->counts[oofrt_granule_of(addr)], __ATOMIC_RELAXED) & OOFRT_ROOT_START) {
        return (oofrt_header *)((uintptr_t)addr - (uintptr_t)addr % OOFRT_GRANULE);
    }
    return oofrt_root_inside(leaf, addr);
}

/* The root a slice of `len` elements at `ptr` counts against. An empty slice refers to no storage (its address may
 * be the end of its root, where another root may start), so it has none. */
static inline oofrt_header *oofrt_slice_root(const void *ptr, uint64_t len) {
    return len ? oofrt_root_at(ptr) : NULL;
}

/* Frozen storage (book: `hbc/destruction.md`, "Frozen storage"). A destruction walk freezes what it enters: from
 * then on the frozen check `F` fails for any change of ownership there (an owner or growable array moved in or out,
 * a value in it destroyed), which would make the walk destroy a value twice, keep a destroyed one alive or follow
 * storage that has moved. Only programs with remaining frozen checks emit these operations. Two kinds of storage:
 *
 * - A heap root (an object, the elements of a growable array) is frozen in its cell of the column `frozen` when the
 *   walk enters it, until its storage ends (the walk frees it). Every heap root is registered while frozen checks
 *   remain.
 * - A value destroyed in place (a member of a destruction group: a variable, a global) is frozen as a *span*, its
 *   address range, for the walk of the value only: the storage lives on afterwards (a variable may be assigned
 *   again). The old value of an assignment whose destruction can be observed is moved out of its place first and
 *   destroyed after the last write of the assignment (`ownership/lifecycle.md`, "Overwriting"): its walk freezes the
 *   temporary holding it, not the place. Spans need no registration, so links into variables stay
 *   uncounted where they were. The spans of a thread form a stack of nodes in the frames of the walks.
 *
 * A mark is the description of the walk, a static string for the panic message; 0 is "not frozen". Only one thread
 * walks a value (other threads reach the storage of a destroyed value only through counted links, which the group's
 * checks exclude before its destructors run); the cells are accessed with relaxed atomics, like the other columns of
 * roots that other threads may inspect. */
static inline uint64_t *oofrt_frozen_cell(oofrt_header *h) {
    return oofrt_column_cell(h, &oofrt_leaf_of(h)->frozen);
}

/* the mark of the root `h` (NULL: not frozen, or no root) */
static inline const char *oofrt_frozen_mark(oofrt_header *h) {
    if (!h) {
        return NULL;
    }
    uint64_t *cells = oofrt_column(&oofrt_leaf_of(h)->frozen);
    return cells ? (const char *)(uintptr_t)__atomic_load_n(&cells[oofrt_granule_of(h)], __ATOMIC_RELAXED) : NULL;
}

/* freezes the heap root that starts at `p` with the mark `what`, if `p` is the start of a registered root (a value
 * inside a root is frozen with its root) */
static inline void oofrt_freeze_at(const void *p, const char *what) {
    oofrt_header *h = oofrt_root_at(p);
    if (h && (const void *)h == p && !oofrt_frozen_mark(h)) {
        __atomic_store_n(oofrt_frozen_cell(h), (uint64_t)(uintptr_t)what, __ATOMIC_RELAXED);
    }
}

/* a value destroyed in place, frozen while it is walked: `size` bytes from `lo` (a node in the frame of the walk) */
typedef struct oofrt_frozen_span {
    const char *lo;
    size_t size;
    const char *what;
    struct oofrt_frozen_span *next;
} oofrt_frozen_span;

/* the innermost frozen span of the running thread (NULL: none) */
extern OOFPORT_TLS oofrt_frozen_span *oofrt_frozen_spans;

/* freezes the `size` bytes at `p` with the mark `what` until oofrt_thaw_span(span) */
static inline void oofrt_freeze_span(oofrt_frozen_span *span, const void *p, size_t size, const char *what) {
    *span = (oofrt_frozen_span){(const char *)p, size, what, oofrt_frozen_spans};
    oofrt_frozen_spans = span;
}

/* ends the innermost frozen span (`span`) */
static inline void oofrt_thaw_span(oofrt_frozen_span *span) {
    oofrt_frozen_spans = span->next;
}

/* the mark of the `size` bytes at `addr` (at least 1) if a walk has frozen any of them: their heap root, or a span */
static inline const char *oofrt_frozen_range(const void *addr, size_t size) {
    const char *what = oofrt_frozen_mark(oofrt_root_at(addr));
    const char *lo = (const char *)addr;
    for (oofrt_frozen_span *s = oofrt_frozen_spans; s && !what; s = s->next) {
        if (s->lo < lo + size && lo < s->lo + s->size) {
            what = s->what;
        }
    }
    return what;
}

/* F: the ownership of the storage at `addr` is about to change; it must not be frozen */
void oofrt_frozen_failed(const oofrt_site *site, const char *what);
static inline void oofrt_check_not_frozen(const void *addr, const oofrt_site *site) {
    const char *what = oofrt_frozen_range(addr, 1);
    if (what) {
        oofrt_frozen_failed(site, what);
    }
}

static inline int64_t *oofrt_views_of(oofrt_header *h) {
    return (int64_t *)oofrt_column_cell(h, &oofrt_leaf_of(h)->views);
}

/* the ownership parent or root label (see OOFRT_OWNER in the header layout; atomic, see "Metadata shared between
 * threads" in oofrt.h) */
static inline oofrt_header *oofrt_owner_of(const oofrt_header *h) {
    uint64_t *owners = oofrt_column(&oofrt_leaf_of(h)->owners);
    return owners ? (oofrt_header *)(uintptr_t)__atomic_load_n(&owners[oofrt_granule_of(h)], __ATOMIC_RELAXED) : NULL;
}

static inline void oofrt_set_owner(oofrt_header *h, oofrt_header *owner) {
    __atomic_store_n(oofrt_column_cell(h, &oofrt_leaf_of(h)->owners), (uintptr_t)owner, __ATOMIC_RELAXED);
}

/* Link counts. The low seven bits of the root's byte are its count while that is below OOFRT_COUNT_WIDE. A count
 * that leaves this range (upwards, or below zero: counts wrap around like the word of a header) moves into the
 * `wide` column and stays there until the root's storage ends; the seven bits are then OOFRT_COUNT_WIDE. The atomic
 * operations change the byte with compare-and-swap; the move into the column is made by one thread at a time
 * (oofrt_count_widen). */
#define OOFRT_COUNT_WIDE 0x7f

static inline uint8_t *oofrt_count_cell(oofrt_header *h) {
    return &oofrt_leaf_of(h)->counts[oofrt_granule_of(h)];
}

static inline uint64_t *oofrt_wide_count(oofrt_header *h) {
    return oofrt_column_cell(h, &oofrt_leaf_of(h)->wide);
}

/* adds `change` (1 or -1) to a count that is in the column or leaves the range of the byte, for a link to `addr`, which
 * lies in the root `h` */
void oofrt_count_widen(oofrt_header *h, const void *addr, int change, bool atomic);

/* whether `change` keeps a count held in the byte `cell` inside the byte's range */
static inline bool oofrt_count_stays(uint8_t cell, int change) {
    uint8_t count = cell & OOFRT_COUNT_WIDE;
    return change > 0 ? count < OOFRT_COUNT_WIDE - 1 : (uint8_t)(count - 1) < OOFRT_COUNT_WIDE - 1;
}

static inline void oofrt_count_change(oofrt_header *h, const void *addr, int change) {
    uint8_t *cell = oofrt_count_cell(h);
    if (oofrt_count_stays(*cell, change)) {
        *cell = (uint8_t)(*cell + change);
    } else {
        oofrt_count_widen(h, addr, change, false);
    }
}

static inline void oofrt_count_change_atomic(oofrt_header *h, const void *addr, int change) {
    uint8_t *cell = oofrt_count_cell(h);
    uint8_t old = __atomic_load_n(cell, __ATOMIC_ACQUIRE);
    while (oofrt_count_stays(old, change)) {
        uint8_t next = (uint8_t)(old + change);
        if (__atomic_compare_exchange_n(cell, &old, next, true, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) {
            return;
        }
    }
    oofrt_count_widen(h, addr, change, true);
}

/* the leaf of the megabyte containing `addr`, created if there is none yet */
oofrt_leaf *oofrt_leaf_for(const void *addr);

/* A start root: a root whose only metadata is its link count, and that counted links only point to at its first
 * byte. Such a link finds the count in the byte of its address (oofrt_count_at, oofrt_root_at), so the root needs no
 * bits in the bitmaps: an address inside it has no root. `start` is a multiple of 16; the count is zero. */
static inline void oofrt_start_enter(void *start) {
    oofrt_leaf *leaf = (uintptr_t)start >> OOFRT_ADDRESS_BITS ? NULL : oofrt_leaf_of(start);
    if (!leaf) {
        leaf = oofrt_leaf_for(start);
    }
    leaf->counts[oofrt_granule_of(start)] = OOFRT_ROOT_START;
}

/* The storage of the start root at `start` ends: clears its count (also one that moved into the `wide` column). */
static inline void oofrt_start_leave(void *start) {
    oofrt_leaf *leaf = oofrt_leaf_of(start);
    size_t g = oofrt_granule_of(start);
    if ((leaf->counts[g] & OOFRT_COUNT_WIDE) == OOFRT_COUNT_WIDE) {
        oofrt_column(&leaf->wide)[g] = 0;
    }
    leaf->counts[g] = 0;
}

/* The pin of a pinned window (`hbc::pins`): while `addr` is set, the count updates of links to exactly that address
 * add to `delta` instead of changing a count (`oofrt_retain_at`, `oofrt_release_at`); `oofrt_pin_end` applies the
 * delta. Programs with windows define OOFRT_PINS before including the runtime, so that those updates look at the
 * pin. */
typedef struct {
    const void *addr;
    int delta;
} oofrt_pin_state;

extern OOFPORT_TLS oofrt_pin_state oofrt_pin;

/* Adds `change` (1 or -1) to the link count of the root containing `addr`, if there is one: what a link to `addr`
 * coming or going does. A link to the start of a root, the common case, finds the count in the byte it looks at. */
static inline void oofrt_count_at(const void *addr, int change, bool atomic) {
    oofrt_leaf *leaf = (uintptr_t)addr >> OOFRT_ADDRESS_BITS ? NULL : oofrt_leaf_of(addr);
    if (!leaf) {
        return;
    }
    uint8_t *cell = &leaf->counts[oofrt_granule_of(addr)];
    uint8_t old = __atomic_load_n(cell, __ATOMIC_RELAXED);
    if ((old & OOFRT_ROOT_START) && oofrt_count_stays(old, change) && !atomic) {
        OOFRT_LINK_COUNT();
        *cell = (uint8_t)(old + change);
        return;
    }
    oofrt_header *root = oofrt_root_at(addr);
    if (root) {
        OOFRT_LINK_COUNT();
        if (atomic) {
            oofrt_count_change_atomic(root, addr, change);
        } else {
            oofrt_count_change(root, addr, change);
        }
    }
}

/* Whether `addr` is the first byte of a live start root (or of a registered root, whose count byte looks the same).
 * Reads nothing that may not exist. */
static inline bool oofrt_is_start(const void *addr) {
    if ((uintptr_t)addr >> OOFRT_ADDRESS_BITS || (uintptr_t)addr % OOFRT_GRANULE) {
        return false;
    }
    const oofrt_leaf *leaf = oofrt_leaf_of(addr);
    return leaf && (leaf->counts[oofrt_granule_of(addr)] & OOFRT_ROOT_START);
}

/* Adds `change` (1 or -1) to the count of the start root at `addr`, which the compiler has proven to be the first
 * byte of a live start root (typed count updates, `hbc::start_roots`): its leaf exists and the byte of the address
 * is the count, so neither is tested — the update `oofrt_count_at` makes there. Built with `OOFRT_ASSERTS`
 * (`--runtime-asserts`), the precondition is checked. Not for roots that several threads may access. */
static inline __attribute__((always_inline)) void oofrt_count_start(const void *addr, int change) {
#ifdef OOFRT_ASSERTS
    if (!oofrt_is_start(addr)) {
        oofrt_panic("runtime assertion: typed count update of an address that is no start root", "<runtime>", 0, 0);
    }
#endif
    uint8_t *cell = &oofrt_leaf_of(addr)->counts[oofrt_granule_of(addr)];
    uint8_t old = *cell;
    OOFRT_LINK_COUNT();
    if (oofrt_count_stays(old, change)) {
        *cell = (uint8_t)(old + change);
    } else {
        oofrt_count_widen((oofrt_header *)addr, addr, change, false);
    }
}

/* Applies `delta` updates to the count of the root containing `addr` (raises or lowers, never both). Most windows
 * end with nothing pending; the test keeps that case a compare where the window begins and ends. */
static inline void oofrt_pin_apply(const void *addr, int delta) {
    if (!delta) {
        return;
    }
    for (; delta > 0; delta--) {
        oofrt_count_at(addr, 1, false);
    }
    for (; delta < 0; delta++) {
        oofrt_count_at(addr, -1, false);
    }
}

/* Starts a pinned window on `addr`. A window that is still pinned ends here (its delta is applied); the returned
 * state resumes it, with nothing pending, when this window ends. */
static inline oofrt_pin_state oofrt_pin_begin(const void *addr) {
    oofrt_pin_state outer = oofrt_pin;
    oofrt_pin_apply(outer.addr, outer.delta);
    oofrt_pin.addr = addr;
    oofrt_pin.delta = 0;
    outer.delta = 0;
    return outer;
}

/* Ends the pinned window: its delta is applied, and the window `outer` it interrupted resumes. */
static inline void oofrt_pin_end(oofrt_pin_state outer) {
    oofrt_pin_apply(oofrt_pin.addr, oofrt_pin.delta);
    oofrt_pin = outer;
}

/* Whether the update of a link to `addr` (not NULL) by `change` goes to the delta of the pinned window. */
static inline __attribute__((always_inline)) bool oofrt_pinned(const void *addr, int change) {
#ifdef OOFRT_PINS
    if (__builtin_expect(addr == oofrt_pin.addr, 0)) {
        oofrt_pin.delta += change;
        return true;
    }
#else
    (void)addr;
    (void)change;
#endif
    return false;
}

/* Gives the root `h`, which was just entered (its count is zero and no other thread knows it yet), the count
 * `count`: that of the root it replaces. Any value is possible — a count nothing reads may have wrapped around below
 * zero, by releases whose retains were removed —, so it is stored, not counted up to. */
static inline void oofrt_count_set(oofrt_header *h, uint64_t count) {
    uint8_t *cell = oofrt_count_cell(h);
    if (count < OOFRT_COUNT_WIDE) {
        *cell = (uint8_t)(*cell | count);
    } else {
        *oofrt_wide_count(h) = count;
        *cell |= OOFRT_COUNT_WIDE;
    }
}

static inline void oofrt_count_up(oofrt_header *h) { oofrt_count_change(h, h, 1); }
static inline void oofrt_count_down(oofrt_header *h) { oofrt_count_change(h, h, -1); }
static inline void oofrt_count_up_atomic(oofrt_header *h) { oofrt_count_change_atomic(h, h, 1); }
static inline void oofrt_count_down_atomic(oofrt_header *h) { oofrt_count_change_atomic(h, h, -1); }

static inline uint64_t oofrt_count(oofrt_header *h) {
    uint8_t count = *oofrt_count_cell(h) & OOFRT_COUNT_WIDE;
    return count != OOFRT_COUNT_WIDE ? count : *oofrt_wide_count(h);
}

static inline uint64_t oofrt_count_atomic(oofrt_header *h) {
    uint8_t count = __atomic_load_n(oofrt_count_cell(h), __ATOMIC_ACQUIRE) & OOFRT_COUNT_WIDE;
    return count != OOFRT_COUNT_WIDE ? count : __atomic_load_n(oofrt_wide_count(h), __ATOMIC_ACQUIRE);
}

/* Blocks of values. A block of `sal.heap` that has room for several values, one of which can be destroyed or moved out
 * while links lead to its neighbours, counts the links to each value beside those to the whole block. The cell of its
 * root in the column `values` holds the size of a value (shifted, with the lowest bit set) until the first link into the
 * block comes, and from then on the address of these counts. The count of such a root is kept in the column `wide` from
 * the start: so every update of it leaves the fast path, and the updates of other roots do not look for the counts. */
typedef struct oofrt_value_links {
    size_t size; /* of a value */
    size_t len;
    uint32_t links[];
} oofrt_value_links;

/* The check before the `size` bytes at `addr` end, which are one or more values in raw memory: no counted link may lead
 * to them. In a block without counts per value, and in any other root, no link may lead into the root at all. */
void oofrt_values_linked(oofrt_header *root, const void *addr, uint64_t size, const oofrt_site *site);
static inline void oofrt_check_values_unlinked(const void *addr, uint64_t size, const oofrt_site *site) {
    oofrt_header *root = size ? oofrt_root_at(addr) : NULL;
    if (root && oofrt_count_atomic(root) != 0) {
        oofrt_values_linked(root, addr, size, site);
    }
}

/* the size of the block of `sal.heap` at `p` (rounded up to granules) if links lead into it, otherwise 0 */
size_t oofrt_linked_block_size(const void *p);
/* The check before the block at `p`, into which links lead, is freed: `own` of them are stored in the block itself and
 * end with it, no other may exist. */
void oofrt_check_only_own_links(const void *p, uint64_t own, const oofrt_site *site);

#endif
