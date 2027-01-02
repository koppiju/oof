/* Nothing checks what the library promises about these functions: one that keeps a pointer it is given must be declared
 * without `@noescape` in liboof; tests/liboof.rs lists those and says what else the compiler assumes about them. */
#if defined(_WIN32)
#define _WIN32_WINNT 0x0A00 /* Windows 10: the functions that the headers declare */
#elif defined(__APPLE__)
#define _DARWIN_C_SOURCE 1
#else
#define _DEFAULT_SOURCE 1
#define _POSIX_C_SOURCE 200809L
#endif
#include "oofrt.h"

#include <errno.h>
#include <limits.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* the environment: heap, panic output, threads and waiting (the SAL port) */
#if defined(_WIN32)
#include "oofrt_port_windows.c"
#else
#include "oofrt_port_posix.c"
#endif

static void oofrt_term_restore(void);

/* Writes the panic message formatted from `fmt` through the port and aborts; what was printed to standard output
 * comes first, and a terminal in raw mode is restored before, so that the message is readable. */
_Noreturn static void oofrt_panic_out(const char *fmt, ...) {
    fflush(stdout);
    oofrt_term_restore();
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

#ifndef OOFRT_HEADERS
/* the pin of the running thread's pinned window (oofrt_table.h) */
OOFPORT_TLS oofrt_pin_state oofrt_pin;
#endif

_Noreturn void oofrt_panic(const char *msg, const char *file, uint32_t line, uint32_t column) {
    oofrt_panic_out("panic: %s\n  at %s:%u:%u\n", msg, file, line, column);
}

/* ---- error traces ---------------------------------------------------------------------------- */

__attribute__((weak)) const oofrt_trace_table *oofrt_traces = NULL;
OOFPORT_TLS oofrt_trace oofrt_trace_now;

/* Where the lines of a trace go: the panic output, or the sink of formatted output `sink` (no function pointer, so
 * that the stack bounds of the program stay computable). */
typedef struct {
    bool panic;
    void *sink;
} oofrt_trace_out;

/* Formats one line with `fmt` and writes it to `out`. */
static void oofrt_trace_line(const oofrt_trace_out *out, const char *fmt, ...) {
    char text[512];
    va_list args;
    va_start(args, fmt);
    int n = vsnprintf(text, sizeof text, fmt, args);
    va_end(args);
    if (n > 0) {
        size_t len = (size_t)n < sizeof text ? (size_t)n : sizeof text - 1;
        if (out->panic) {
            oofport_panic_write(text, len);
        } else {
            oofrt_out(out->sink, text, len);
        }
    }
}

/* Writes the sites `sites` (oldest first; `len` were recorded, those beyond OOFRT_TRACE_CAP are omitted in the middle)
 * of a trace in the state `state` to `out`, each line starting with `indent` and the lines separated by `sep`. */
static void oofrt_trace_lines(const oofrt_trace_out *out, const uint32_t *sites, uint32_t len, uint8_t state,
                              const char *indent, const char *sep) {
    static const char *const verbs[] = {"raised", "rethrown", "forwarded"};
    const oofrt_trace_table *table = oofrt_traces;
    switch (state) {
    case OOFRT_TRACE_OFF:
        oofrt_trace_line(out, "%s(no error trace: this build records none, see `--error-traces`)", indent);
        return;
    case OOFRT_TRACE_OTHER:
        oofrt_trace_line(out, "%s(no error trace: a later error replaced it)", indent);
        return;
    case OOFRT_TRACE_PARTIAL:
        oofrt_trace_line(out, "%s(the start of the trace is unknown: another error replaced it)%s", indent, sep);
        break;
    default:
        break;
    }
    uint32_t kept = len < OOFRT_TRACE_CAP ? len : OOFRT_TRACE_CAP;
    for (uint32_t i = 0; i < kept; i++) {
        if (i == 1 && len > OOFRT_TRACE_CAP) {
            oofrt_trace_line(out, "%s... %u more ...%s", indent, len - OOFRT_TRACE_CAP, sep);
        }
        const char *end = i + 1 < kept ? sep : "";
        if (!table || sites[i] >= table->len) {
            oofrt_trace_line(out, "%s(unknown site %u)%s", indent, sites[i], end);
            continue;
        }
        const oofrt_trace_site *s = &table->sites[sites[i]];
        const char *verb = s->kind < 3 ? verbs[s->kind] : "passed";
        oofrt_trace_line(out, "%s%s at %s:%u:%u in %s%s", indent, verb, s->file, s->line, s->column, s->item, end);
    }
}

uint32_t oofrt_trace_copy(uint32_t error, uint32_t *sites, uint32_t cap, uint8_t *state) {
    const oofrt_trace *t = &oofrt_trace_now;
    if (!oofrt_traces) {
        *state = OOFRT_TRACE_OFF;
        return 0;
    }
    if (t->len == 0 || t->error != error) {
        *state = OOFRT_TRACE_OTHER;
        return 0;
    }
    *state = t->partial ? OOFRT_TRACE_PARTIAL : OOFRT_TRACE_COMPLETE;
    uint32_t kept = t->len < OOFRT_TRACE_CAP ? t->len : OOFRT_TRACE_CAP;
    for (uint32_t i = 0; i < kept && i < cap; i++) {
        /* the ring of the latest sites starts after the slot written last */
        uint32_t slot = i == 0 || t->len <= OOFRT_TRACE_CAP ? i : 1 + (t->len - 1 + i - 1) % (OOFRT_TRACE_CAP - 1);
        sites[i] = t->sites[slot];
    }
    return t->len;
}

void oofrt_trace_fmt(void *sink, const uint32_t *sites, uint32_t len, uint8_t state) {
    oofrt_trace_out out = {false, sink};
    oofrt_trace_lines(&out, sites, len, state, "", "\n");
}

_Noreturn void oofrt_panic_error(uint32_t traced, const char *name, const char *callee, const char *file,
                                 uint32_t line, uint32_t column) {
    oofrt_panic_error_text(traced, name, NULL, 0, callee, file, line, column);
}

_Noreturn void oofrt_panic_error_text(uint32_t traced, const char *name, const uint8_t *text, uint64_t len,
                                      const char *callee, const char *file, uint32_t line, uint32_t column) {
    fflush(stdout);
    oofrt_term_restore();
    /* the text of an error held as a value follows the description, shortened to fit */
    const char *sep = text ? ": " : "";
    int shown = (int)(len < 256 ? len : 256);
    const char *value = text ? (const char *)text : "";
    char msg[768];
    int n = callee ? snprintf(msg, sizeof msg, "panic: unhandled error %s from call to %s%s%.*s\n  at %s:%u:%u\n",
                              name, callee, sep, shown, value, file, line, column)
                   : snprintf(msg, sizeof msg, "panic: error %s%s%.*s\n  at %s:%u:%u\n", name, sep, shown, value, file,
                              line, column);
    if (n > 0) {
        oofport_panic_write(msg, (size_t)n < sizeof msg ? (size_t)n : sizeof msg - 1);
    }
    if (traced != 0) {
        uint32_t sites[OOFRT_TRACE_CAP];
        uint8_t state;
        uint32_t len = oofrt_trace_copy(traced, sites, OOFRT_TRACE_CAP, &state);
        oofrt_trace_out out = {true, NULL};
        if (state != OOFRT_TRACE_OTHER) {
            oofrt_trace_line(&out, "  error trace (oldest first):\n");
            oofrt_trace_lines(&out, sites, len, state, "    ", "\n");
            oofrt_trace_line(&out, "\n");
        }
    }
    oofport_abort();
}

void oofrt_fail(const oofrt_site *site, const char *msg) {
    if (site->result) {
        *site->result = false;
        return;
    }
    oofrt_panic_out("panic: runtime check %s in %s failed: %s\n  at %s:%u:%u\n%s", site->id, site->item, msg,
                    site->file, site->line, site->column, site->note);
}

void oofrt_fail_bounds(uint64_t index, uint64_t len, const oofrt_site *site) {
    char msg[96];
    snprintf(msg, sizeof msg, "index %llu out of range for length %llu", (unsigned long long)index,
             (unsigned long long)len);
    oofrt_fail(site, msg);
}

void oofrt_fail_measure(uint64_t now, uint64_t before, const oofrt_site *site) {
    char msg[96];
    snprintf(msg, sizeof msg, "the measure did not decrease (from %llu to %llu)", (unsigned long long)before,
             (unsigned long long)now);
    oofrt_fail(site, msg);
}

#ifndef OOFRT_HEADERS
OOFPORT_TLS oofrt_frozen_span *oofrt_frozen_spans;

void oofrt_frozen_failed(const oofrt_site *site, const char *what) {
    char msg[768];
    snprintf(msg, sizeof msg,
             "the ownership of storage changes while %s walks it, which would then destroy a value twice, keep a "
             "destroyed one or miss one. Take the value out of this storage before the destruction starts, let the "
             "destructor record the change and make it after the destruction, or, if the storage is destroyed beside "
             "the value whose destructor changes it, let it be destroyed after that value (fields: declare it later; "
             "variables: earlier)", what);
    oofrt_fail(site, msg);
}
#endif

/* --------------------------------------------------------------------------------------------- */
/* stack                                                                                         */
/* --------------------------------------------------------------------------------------------- */

OOFPORT_TLS uintptr_t oofrt_stack_limit = UINTPTR_MAX;

_Noreturn static void oofrt_stack_fail(const oofrt_site *site) {
    oofrt_panic_out("panic: runtime check %s in %s failed: the stack is exhausted\n  at %s:%u:%u\n", site->id,
                    site->item, site->file, site->line, site->column);
}

/* Sets the stack limit of the thread at its first check: from the extent of its stack the port reports, 0 if the
 * port does not know it. Whether it was not set before. */
static bool oofrt_stack_first_check(void) {
    if (oofrt_stack_limit != UINTPTR_MAX) {
        return false;
    }
    uintptr_t low;
    size_t size;
    oofrt_stack_limit = oofport_stack_extent(&low, &size) ? low + oofrt_stack_reserve : 0;
    return true;
}

void oofrt_stack_slow(uintptr_t frame, const oofrt_site *site) {
    if (oofrt_stack_first_check() && frame >= oofrt_stack_limit) {
        return;
    }
    oofrt_stack_fail(site);
}

void oofrt_stack_need(uintptr_t frame, uint64_t len, uint64_t pos, const size_t *budget, const oofrt_site *site) {
    oofrt_stack_first_check();
    uintptr_t limit = oofrt_stack_limit;
    if (limit == 0) {
        return;
    }
    /* `rounds * unit + base` must fit between the frame and the limit, without computing the product */
    uint64_t rounds = pos <= len ? len - pos : 0;
    size_t unit = budget[0], base = budget[1];
    if (frame < limit || frame - limit < base) {
        oofrt_stack_fail(site);
    }
    uint64_t room = (uint64_t)(frame - limit - base);
    /* (`rounds + 1` rounds fit if `rounds < room / unit`; `rounds + 1` itself may not be representable) */
    if (unit != 0 && rounds >= room / unit) {
        oofrt_stack_fail(site);
    }
}

void *oofrt_check_oom(void *block) {
    if (!block) {
        oofrt_panic("out of memory", "<runtime>", 0, 0);
    }
    return block;
}

#ifndef OOFRT_HEADERS
/* --------------------------------------------------------------------------------------------- */
/* the metadata table (oofrt_table.h)                                                            */
/* --------------------------------------------------------------------------------------------- */

oofrt_leaf **oofrt_leaves;

/* zeroed memory that is only backed by pages where it is written (oofport_map_zeroed) */
static void *oofrt_map(size_t size) {
    void *p = oofport_map_zeroed(size);
    if (!p) {
        oofrt_panic("out of memory", "<runtime>", 0, 0);
    }
    return p;
}

/* Publishes the mapping `fresh` of `size` bytes in `*slot` unless another thread was faster; returns the published
 * one. */
static void *oofrt_publish(void **slot, void *fresh, size_t size) {
    void *expected = NULL;
    if (__atomic_compare_exchange_n(slot, &expected, fresh, false, __ATOMIC_RELEASE, __ATOMIC_ACQUIRE)) {
        return fresh;
    }
    oofport_unmap(fresh, size);
    return expected;
}

__attribute__((constructor)) static void oofrt_table_init(void) {
    _Static_assert(sizeof(void *) == 8, "the metadata table is laid out for 64-bit addresses");
    oofrt_leaves = oofrt_map(((size_t)1 << OOFRT_ADDRESS_BITS) / OOFRT_LEAF_SPAN * sizeof *oofrt_leaves);
}

uint64_t *oofrt_leaf_column(uint64_t **column) {
    size_t size = OOFRT_LEAF_GRANULES * sizeof **column;
    return oofrt_publish((void **)column, oofrt_map(size), size);
}

/* the leaf with the index `index` in the top level, created if there is none yet */
static oofrt_leaf *oofrt_leaf_at(size_t index) {
    oofrt_leaf *leaf = __atomic_load_n(&oofrt_leaves[index], __ATOMIC_ACQUIRE);
    return leaf ? leaf : oofrt_publish((void **)&oofrt_leaves[index], oofrt_map(sizeof *leaf), sizeof *leaf);
}

oofrt_leaf *oofrt_leaf_for(const void *addr) {
    if ((uintptr_t)addr >> OOFRT_ADDRESS_BITS) {
        oofrt_panic("address outside of the metadata table", "<runtime>", 0, 0);
    }
    return oofrt_leaf_at((uintptr_t)addr / OOFRT_LEAF_SPAN);
}

bool oofrt_concurrent;

/* sets or clears the bits of the granules `from` to `to` (inclusive) of a leaf in `bitmap` */
static void oofrt_mark(uint64_t *bitmap, size_t from, size_t to, bool set) {
    for (size_t w = from / 64; w <= to / 64; w++) {
        uint64_t bits = oofrt_bits(w == from / 64 ? from % 64 : 0, w == to / 64 ? to % 64 : 63);
        oofrt_mark_word(&bitmap[w], bits, set);
    }
}

/* records `start` as the root that the first granules of the words `from` to `to` (inclusive) of a leaf belong to */
static void oofrt_set_heads(oofrt_leaf *leaf, size_t from, size_t to, void *start) {
    for (size_t w = from; w <= to; w++) {
        __atomic_store_n(&leaf->heads[w], start, __ATOMIC_RELAXED);
    }
}

void oofrt_root_enter_far(void *start, size_t size) {
    uintptr_t first = (uintptr_t)start / OOFRT_GRANULE;
    uintptr_t last = ((uintptr_t)start + (size ? size : 1) - 1) / OOFRT_GRANULE;
    if (last >> (OOFRT_ADDRESS_BITS - 4)) {
        oofrt_panic("address outside of the metadata table", "<runtime>", 0, 0);
    }
    for (size_t index = first / OOFRT_LEAF_GRANULES; index <= last / OOFRT_LEAF_GRANULES; index++) {
        oofrt_leaf *leaf = oofrt_leaf_at(index);
        bool starts_here = index == first / OOFRT_LEAF_GRANULES;
        size_t from = starts_here ? first % OOFRT_LEAF_GRANULES : 0;
        size_t to = index == last / OOFRT_LEAF_GRANULES ? last % OOFRT_LEAF_GRANULES : OOFRT_LEAF_GRANULES - 1;
        oofrt_mark(leaf->covered, from, to, true);
        if (starts_here) {
            oofrt_mark(leaf->starts, from, from, true);
            oofrt_cell_taken_over(&leaf->counts[from]);
            leaf->counts[from] = OOFRT_ROOT_START;
        }
        size_t first_word = starts_here ? from / 64 + 1 : 0;
        if (first_word <= to / 64) {
            oofrt_set_heads(leaf, first_word, to / 64, start);
        }
    }
}

/* The number of granules of `leaf` from `from` on that belong to one root whose start is not among them: up to the
 * first granule that belongs to no root or starts another. */
static size_t oofrt_extent_in(const oofrt_leaf *leaf, size_t from) {
    size_t g = from;
    while (g < OOFRT_LEAF_GRANULES) {
        uint64_t covered = __atomic_load_n(&leaf->covered[g / 64], __ATOMIC_RELAXED);
        uint64_t starts = __atomic_load_n(&leaf->starts[g / 64], __ATOMIC_RELAXED);
        uint64_t ends = (~covered | starts) & oofrt_bits(g % 64, 63);
        if (ends) {
            return g - g % 64 + (size_t)__builtin_ctzll(ends) - from;
        }
        g = g - g % 64 + 64;
    }
    return OOFRT_LEAF_GRANULES - from;
}

/* The size of the root at `start` (rounded up to granules), leaf by leaf. `leave`: clears its granules, after its start
 * was cleared. */
static size_t oofrt_root_extent(const void *start, bool leave) {
    size_t index = (uintptr_t)start / OOFRT_LEAF_SPAN, first = oofrt_granule_of(start), g = first, granules = 0;
    oofrt_leaf *leaf = oofrt_leaf_of(start);
    for (;;) {
        /* (the start of the root ends no extent) */
        size_t head = !leave && granules == 0;
        size_t n = head + (g + head < OOFRT_LEAF_GRANULES ? oofrt_extent_in(leaf, g + head) : 0);
        if (leave && n > 0) {
            oofrt_mark(leaf->covered, g, g + n - 1, false);
        }
        granules += n;
        if (g + n < OOFRT_LEAF_GRANULES) {
            return granules * OOFRT_GRANULE;
        }
        leaf = __atomic_load_n(&oofrt_leaves[++index], __ATOMIC_ACQUIRE);
        if (!leaf || __atomic_load_n(&leaf->heads[0], __ATOMIC_RELAXED) != start) {
            return granules * OOFRT_GRANULE;
        }
        if (leave) {
            __atomic_store_n(&leaf->heads[0], NULL, __ATOMIC_RELAXED);
        }
        g = 0;
    }
}

size_t oofrt_root_leave_far(void *start) {
    oofrt_leaf *leaf = oofrt_leaf_of(start);
    size_t g = oofrt_granule_of(start);
    oofrt_root_clear(leaf, g);
    oofrt_mark(leaf->starts, g, g, false);
    return oofrt_root_extent(start, true);
}

oofrt_header *oofrt_root_inside(const oofrt_leaf *leaf, const void *addr) {
    size_t g = oofrt_granule_of(addr), w = g / 64;
    if (!(__atomic_load_n(&leaf->covered[w], __ATOMIC_RELAXED) >> (g % 64) & 1)) {
        return NULL;
    }
    /* The root starts at the last start at or below the granule, which no other root lies in between. Without one
     * in the granule's word, the root covers the word's first granule and starts before it: the word's head. */
    uint64_t starts = __atomic_load_n(&leaf->starts[w], __ATOMIC_RELAXED) & oofrt_bits(0, g % 64);
    if (!starts) {
        return (oofrt_header *)__atomic_load_n(&leaf->heads[w], __ATOMIC_RELAXED);
    }
    size_t first = w * 64 + 63 - (size_t)__builtin_clzll(starts);
    uintptr_t leaf_start = (uintptr_t)addr - (uintptr_t)addr % OOFRT_LEAF_SPAN;
    return (oofrt_header *)(leaf_start + first * OOFRT_GRANULE);
}

/* serializes the moves of atomic counts into the `wide` column */
static oofrt_mutex oofrt_wide_lock;

/* the counts per value whose place is the cell `cell` of the root `h`, created if there are none yet; NULL if the root
 * has none ("Blocks of values" in oofrt_table.h) */
static oofrt_value_links *oofrt_value_links_of(oofrt_header *h, uint64_t *cell) {
    uint64_t old = __atomic_load_n(cell, __ATOMIC_ACQUIRE);
    if (!(old & 1)) {
        return (oofrt_value_links *)(uintptr_t)old;
    }
    size_t size = old >> 1, len = oofrt_root_extent(h, false) / size;
    oofrt_value_links *links = oofrt_check_oom(oofport_zalloc(sizeof *links + len * sizeof *links->links));
    links->size = size;
    links->len = len;
    uint64_t new = (uint64_t)(uintptr_t)links;
    if (__atomic_compare_exchange_n(cell, &old, new, false, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) {
        return links;
    }
    /* another thread was first */
    oofport_free(links);
    return (oofrt_value_links *)(uintptr_t)old;
}

/* adds `change` to the links to the value at `addr` in the root `h`, if it counts them per value. Before the count of the
 * root changes: whoever reads that no link leads into the block may free it, with these counts. */
static void oofrt_value_count(oofrt_header *h, const void *addr, int change) {
    uint64_t *cells = oofrt_column(&oofrt_leaf_of(h)->values);
    oofrt_value_links *links = cells ? oofrt_value_links_of(h, &cells[oofrt_granule_of(h)]) : NULL;
    if (links) {
        size_t i = (size_t)((const char *)addr - (const char *)h) / links->size;
        if (i < links->len) {
            __atomic_add_fetch(&links->links[i], (uint32_t)change, __ATOMIC_RELAXED);
        }
    }
}

void oofrt_values_linked(oofrt_header *root, const void *addr, uint64_t size, const oofrt_site *site) {
    uint64_t *cells = oofrt_column(&oofrt_leaf_of(root)->values);
    oofrt_value_links *links = cells ? oofrt_value_links_of(root, &cells[oofrt_granule_of(root)]) : NULL;
    size_t at = (size_t)((const char *)addr - (const char *)root);
    bool linked = !links || (at + size - 1) / links->size >= links->len;
    for (size_t i = links ? at / links->size : 0; !linked && i <= (at + size - 1) / links->size; i++) {
        linked = __atomic_load_n(&links->links[i], __ATOMIC_RELAXED) != 0;
    }
    if (linked) {
        oofrt_fail(site, "the object is destroyed or relocated while links to it still exist");
    }
}

size_t oofrt_linked_block_size(const void *p) {
    oofrt_header *root = p ? oofrt_root_at(p) : NULL;
    if (!root || oofrt_count_atomic(root) == 0) {
        return 0;
    }
    /* (a pointer into another object is no block: then no link counts as its own) */
    return root == (const oofrt_header *)p ? oofrt_root_extent(p, false) : 1;
}

void oofrt_check_only_own_links(const void *p, uint64_t own, const oofrt_site *site) {
    if (oofrt_count_atomic(oofrt_root_at(p)) != own) {
        oofrt_fail(site, "the object is destroyed or relocated while links to it still exist");
    }
}

void oofrt_count_widen(oofrt_header *h, const void *addr, int change, bool atomic) {
    uint8_t *cell = oofrt_count_cell(h);
    uint64_t *wide = oofrt_wide_count(h);
    for (;;) {
        uint8_t old = __atomic_load_n(cell, __ATOMIC_SEQ_CST);
        if ((old & OOFRT_COUNT_WIDE) == OOFRT_COUNT_WIDE) {
            oofrt_value_count(h, addr, change);
            if (atomic) {
                __atomic_add_fetch(wide, (uint64_t)(int64_t)change, __ATOMIC_ACQ_REL);
            } else {
                *wide += (uint64_t)(int64_t)change;
            }
            return;
        }
        if (oofrt_count_stays(old, change)) { /* another thread changed the count meanwhile */
            uint8_t next = (uint8_t)(old + change);
            if (__atomic_compare_exchange_n(cell, &old, next, false, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST)) {
                return;
            }
            continue;
        }
        /* The count moves into the column with its new value: the column is written first, and nothing reads it
         * before the byte says so. If the byte changes in between, the move is abandoned and the operation starts
         * over. */
        oofrt_mutex_lock(&oofrt_wide_lock);
        bool moved = false;
        if (__atomic_load_n(cell, __ATOMIC_SEQ_CST) == old) { /* no other thread has moved it */
            uint64_t count = (uint64_t)(old & OOFRT_COUNT_WIDE) + (uint64_t)(int64_t)change;
            __atomic_store_n(wide, count, __ATOMIC_SEQ_CST);
            moved = __atomic_compare_exchange_n(cell, &old, old | OOFRT_COUNT_WIDE, false, __ATOMIC_SEQ_CST,
                                                __ATOMIC_SEQ_CST);
        }
        oofrt_mutex_unlock(&oofrt_wide_lock);
        if (moved) {
            return;
        }
    }
}
#endif

/* --------------------------------------------------------------------------------------------- */
/* destruction work list                                                                         */
/* --------------------------------------------------------------------------------------------- */

#define OOFRT_WORK_INLINE 32

static OOFPORT_TLS oofrt_work oofrt_work_inline[OOFRT_WORK_INLINE];
OOFPORT_TLS oofrt_work_list oofrt_works;

void oofrt_work_grow(void) {
    if (!oofrt_works.items) {
        oofrt_works.items = oofrt_work_inline;
        oofrt_works.cap = OOFRT_WORK_INLINE;
        return;
    }
    size_t cap = oofrt_works.cap * 2;
    oofrt_work *items;
    if (oofrt_works.items == oofrt_work_inline) {
        items = oofrt_check_oom(malloc(cap * sizeof *items));
        memcpy(items, oofrt_work_inline, sizeof oofrt_work_inline);
    } else {
        items = oofrt_check_oom(realloc(oofrt_works.items, cap * sizeof *items));
    }
    oofrt_works.items = items;
    oofrt_works.cap = cap;
}

#define OOFRT_TALLY_INLINE 8
static OOFPORT_TLS oofrt_header *oofrt_tally_inline[OOFRT_TALLY_INLINE];
OOFPORT_TLS oofrt_tally oofrt_group_tally;

void oofrt_tally_link(oofrt_header *root) {
    oofrt_tally *t = &oofrt_group_tally;
    if (!root) {
        return;
    }
    if (t->len == t->cap) {
        if (!t->roots) {
            t->roots = oofrt_tally_inline;
            t->cap = OOFRT_TALLY_INLINE;
        } else {
            size_t cap = t->cap * 2;
            oofrt_header **roots;
            if (t->roots == oofrt_tally_inline) {
                roots = oofrt_check_oom(malloc(cap * sizeof *roots));
                memcpy(roots, oofrt_tally_inline, sizeof oofrt_tally_inline);
            } else {
                roots = oofrt_check_oom(realloc(t->roots, cap * sizeof *roots));
            }
            t->roots = roots;
            t->cap = cap;
        }
    }
    t->roots[t->len++] = root;
}

void oofrt_tally_end(void) {
    oofrt_tally *t = &oofrt_group_tally;
    if (t->roots && t->roots != oofrt_tally_inline) {
        free(t->roots);
    }
    *t = (oofrt_tally){0};
}

void oofrt_work_run(size_t mark) {
    while (oofrt_works.len > mark) {
        /* copied out: running the item may push and grow the list */
        oofrt_work w = oofrt_works.items[--oofrt_works.len];
        w.run(w.p, w.aux, w.site);
    }
    if (oofrt_works.len == 0 && oofrt_works.items && oofrt_works.items != oofrt_work_inline) {
        free(oofrt_works.items);
        oofrt_works.items = oofrt_work_inline;
        oofrt_works.cap = OOFRT_WORK_INLINE;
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

/* The thread half of shared-mutable (`sync`) storage is its lock, which is not checked here: every access to such
 * storage holds the lock, which the compiler enforces in every mode (D-2026-12-21g; book: `concurrency.md`, "No
 * checks for the lock"). */
const char *oofrt_access_conflict(int64_t views, bool write) {
    int32_t lock = oofrt_lock_views(views), thread = oofrt_thread_views(views);
    if (lock != 0 && (write || lock == OOFRT_EXCLUSIVE)) {
        return "access conflicts with a held view";
    }
    if (thread >= OOFRT_SMU) {
        return NULL;
    }
    if (thread < 0) {
        if ((uint32_t)-thread != oofrt_thread_id()) {
            return "access conflicts with the exclusive view of a running task";
        }
    } else if (thread > 0 && write) {
        return "write conflicts with the shared view of a running task";
    }
    return NULL;
}

/* the views of the guards of the running thread, innermost first */
static OOFPORT_TLS oofrt_part_view *oofrt_part_views;

/* The number of guards of the thread that hold a view of a part of `root`, all of them outside of the `size` bytes at
 * `start`; -1 if a part overlaps the bytes. */
static int32_t oofrt_parts_beside(const oofrt_header *root, uintptr_t start, size_t size) {
    int32_t parts = 0;
    for (const oofrt_part_view *v = oofrt_part_views; v; v = v->outer) {
        if (v->root != root) {
            continue;
        }
        bool apart = start < v->start ? size <= v->start - start : start - v->start >= v->size;
        if (!apart) {
            return -1;
        }
        parts += 1;
    }
    return parts;
}

/* a view of a `lock` block or an arm to add: `beside` shared views on the root do not conflict with it */
typedef struct oofrt_lock_view {
    bool exclusive;
    int32_t beside;
} oofrt_lock_view;

static const char *oofrt_add_lock_view(int64_t old, int64_t *next, const void *arg) {
    const oofrt_lock_view *view = arg;
    bool exclusive = view->exclusive;
    int32_t lock = oofrt_lock_views(old), thread = oofrt_thread_views(old);
    /* a lock view conflicts with the views of contexts like an access through the place */
    const char *why = oofrt_access_conflict(oofrt_views(0, thread), exclusive);
    if (why) {
        return why;
    }
    if (exclusive) {
        if (lock != view->beside) {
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
    const oofrt_lock_view *view = arg;
    int32_t lock = oofrt_lock_views(old);
    *next = oofrt_views(view->exclusive ? view->beside : lock - 1, oofrt_thread_views(old));
    return NULL;
}

static void oofrt_enter_lock_view(oofrt_header *root, bool atomic, oofrt_lock_view view, const oofrt_site *site) {
    if (root) {
        const char *why = oofrt_update_views(root, atomic, oofrt_add_lock_view, &view);
        if (why) {
            oofrt_fail(site, why);
        }
    }
}

void oofrt_enter_view(oofrt_header *root, bool exclusive, bool atomic, const oofrt_site *site) {
    oofrt_enter_lock_view(root, atomic, (oofrt_lock_view){exclusive, 0}, site);
}

void oofrt_exit_view(oofrt_header *root, bool exclusive, bool atomic) {
    if (root) {
        /* (an exclusive view was added beside the views of the guards that are still held) */
        oofrt_lock_view view = {exclusive, exclusive ? oofrt_parts_beside(root, 0, 0) : 0};
        oofrt_update_views(root, atomic, oofrt_remove_lock_view, &view);
    }
}

void oofrt_enter_view_of_part(oofrt_header *root, bool atomic, const void *start, size_t size, const oofrt_site *site) {
    int32_t beside = oofrt_parts_beside(root, (uintptr_t)start, size);
    oofrt_enter_lock_view(root, atomic, (oofrt_lock_view){true, beside < 0 ? 0 : beside}, site);
}

void oofrt_enter_part(oofrt_part_view *view, oofrt_header *root, bool atomic, const void *start, size_t size,
                      const oofrt_site *site) {
    oofrt_enter_view(root, false, atomic, site);
    *view = (oofrt_part_view){oofrt_part_views, root, (uintptr_t)start, size};
    oofrt_part_views = view;
}

void oofrt_exit_part(oofrt_header *root, bool atomic) {
    oofrt_part_views = oofrt_part_views->outer;
    oofrt_exit_view(root, false, atomic);
}

void oofrt_check_write_of_part(oofrt_header *root, bool lent, uint32_t own, bool atomic, const void *start, size_t size,
                               const oofrt_site *site) {
    if (root) {
        int32_t beside = oofrt_parts_beside(root, (uintptr_t)start, size);
        if (beside < 0) {
            oofrt_fail(site, "access conflicts with a held view");
            return;
        }
        oofrt_check_access_beside(root, true, lent, own + (uint32_t)beside, atomic, site);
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
        return "a task cannot hold a view on `sync` storage";
    }
    if (lock != 0 && (v->exclusive || lock == OOFRT_EXCLUSIVE)) {
        return "the task's view conflicts with a held view";
    }
    if (v->exclusive) {
        if (thread != 0) {
            return "the task's exclusive view conflicts with the view of another task";
        }
        *next = oofrt_views(lock, -(int32_t)v->thread);
    } else {
        if (thread < 0) {
            return "the task's shared view conflicts with the exclusive view of another task";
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
/* The `lock` blocks on shared-mutable storage the running thread is inside of (D45: it must not wait for a context
 * while it holds a lock), each with the greatest key the thread holds in it (D142: it acquires locks only in
 * increasing order of their keys, so the last entry holds the greatest key the thread holds). */
typedef struct oofrt_lock_key {
    uint32_t level;
    uintptr_t root;
} oofrt_lock_key;
static OOFPORT_TLS uint32_t oofrt_held_locks;
/* the number of blocks of inner locks (D142) the running thread is inside of */
static OOFPORT_TLS uint32_t oofrt_inner_scope;
static OOFPORT_TLS oofrt_lock_key oofrt_held_keys[OOFRT_MAX_HELD];

static bool oofrt_key_less(oofrt_lock_key a, oofrt_lock_key b) {
    return a.level < b.level || (a.level == b.level && a.root < b.root);
}

/* enters a `lock` block that holds the locks up to `key` */
static void oofrt_push_held(oofrt_lock_key key) {
    if (oofrt_held_locks == OOFRT_MAX_HELD) {
        oofrt_panic("too many nested `lock` blocks", "<runtime>", 0, 0);
    }
    oofrt_held_keys[oofrt_held_locks++] = key;
}

/* the running thread leaves a `lock` block */
static void oofrt_pop_held(void) {
    oofrt_held_locks -= 1;
#ifdef OOFRT_ASSERTS
    if (oofrt_held_locks == 0 && oofrt_inner_scope != 0) {
        oofrt_panic("runtime assertion: the last `lock` block of a thread ends before its inner ones", "<runtime>", 0, 0);
    }
#endif
}

/* the greatest key the thread holds ({0, 0}, less than every key, if it holds none) */
static oofrt_lock_key oofrt_top_key(void) {
    return oofrt_held_locks ? oofrt_held_keys[oofrt_held_locks - 1] : (oofrt_lock_key){0, 0};
}

uint32_t oofrt_thread_id(void) {
    if (!oofrt_tid) {
        oofrt_tid = 1;
    }
    return oofrt_tid;
}

/* the ids of consumed tasks, for reuse (ids are 28-bit, and a pool may run any number of tasks); an id is free once
 * the task's future is consumed: its views are released then and it holds no lock */
static oofrt_mutex oofrt_free_tids_mutex;
static uint32_t *oofrt_free_tids;
static size_t oofrt_nfree_tids, oofrt_cap_free_tids;

static void *oofrt_xrealloc(void *p, size_t size);

static uint32_t oofrt_fresh_tid(void) {
    oofrt_mutex_lock(&oofrt_free_tids_mutex);
    uint32_t reused = oofrt_nfree_tids ? oofrt_free_tids[--oofrt_nfree_tids] : 0;
    oofrt_mutex_unlock(&oofrt_free_tids_mutex);
    if (reused) {
        return reused;
    }
    uint32_t id = __atomic_fetch_add(&oofrt_next_tid, 1, __ATOMIC_RELAXED);
    if (id > (uint32_t)OOFRT_SMU_COUNT) {
        oofrt_panic("too many tasks", "<runtime>", 0, 0);
    }
    return id;
}

static void oofrt_release_tid(uint32_t id) {
    oofrt_mutex_lock(&oofrt_free_tids_mutex);
    if (oofrt_nfree_tids == oofrt_cap_free_tids) {
        oofrt_cap_free_tids = oofrt_cap_free_tids ? oofrt_cap_free_tids * 2 : 16;
        oofrt_free_tids = oofrt_xrealloc(oofrt_free_tids, oofrt_cap_free_tids * sizeof *oofrt_free_tids);
    }
    oofrt_free_tids[oofrt_nfree_tids++] = id;
    oofrt_mutex_unlock(&oofrt_free_tids_mutex);
}

/* whether the running thread runs a task of a serial executor, which holds the executor like a lock (D232) */
static OOFPORT_TLS bool oofrt_in_serial_task;

void oofrt_check_no_locks(const oofrt_site *site) {
    if (oofrt_in_serial_task && oofrt_held_locks == 1) {
        oofrt_fail(site, "a task of a serial executor waits for another task, which could be queued behind it");
    }
    if (oofrt_held_locks) {
        oofrt_fail(site, "waiting while holding a lock could deadlock");
    }
}

/* The locks of roots the running thread holds, for the assertions: a thread releases only what it holds, and acquires only what
 * comes after everything it holds (the static rule of the compiler and its checks `D` guarantee both). */
#ifdef OOFRT_ASSERTS
#define OOFRT_MAX_OWNED (OOFRT_MAX_HELD * 4)
static OOFPORT_TLS oofrt_lock_key oofrt_owned[OOFRT_MAX_OWNED];
static OOFPORT_TLS uint32_t oofrt_nowned;

static void oofrt_own_lock(oofrt_lock_key key) {
    for (uint32_t i = 0; i < oofrt_nowned; i++) {
        if (!oofrt_key_less(oofrt_owned[i], key)) {
            oofrt_panic("runtime assertion: a lock is acquired that comes before a held one", "<runtime>", 0, 0);
        }
    }
    if (oofrt_nowned == OOFRT_MAX_OWNED) {
        oofrt_panic("runtime assertion: too many locks for the assertions", "<runtime>", 0, 0);
    }
    oofrt_owned[oofrt_nowned++] = key;
}

/* Inside the storage of `root` the thread waits while it holds all its roots, so `root` must be the last one. A root that the
 * thread did not lock (in the runtime's own tests) is not looked at. */
static void oofrt_assert_last_root(const oofrt_header *root) {
    for (uint32_t i = 0; i < oofrt_nowned; i++) {
        if (oofrt_owned[i].root == (uintptr_t)root && i + 1 != oofrt_nowned) {
            oofrt_panic("runtime assertion: an inner lock waits while a later root is held", "<runtime>", 0, 0);
        }
    }
}

static void oofrt_disown_lock(const oofrt_header *root) {
    for (uint32_t i = oofrt_nowned; i-- > 0;) {
        if (oofrt_owned[i].root == (uintptr_t)root) {
            memmove(&oofrt_owned[i], &oofrt_owned[i + 1], (oofrt_nowned - i - 1) * sizeof *oofrt_owned);
            oofrt_nowned--;
            return;
        }
    }
    oofrt_panic("runtime assertion: a lock is released that the thread does not hold", "<runtime>", 0, 0);
}
#else
#define oofrt_own_lock(key) ((void)(key))
#define oofrt_disown_lock(root) ((void)(root))
#endif

static void oofrt_fail_lock_order(const oofrt_site *site) {
    oofrt_fail(site, "acquiring a lock that comes before a held lock in the lock order could deadlock");
}

void oofrt_check_lock_order(uint32_t level, oofrt_header *root, const oofrt_site *site) {
    if (oofrt_held_locks && !oofrt_key_less(oofrt_top_key(), (oofrt_lock_key){level, (uintptr_t)root})) {
        oofrt_fail_lock_order(site);
    }
}

void oofrt_check_opened_root(oofrt_header *root, const oofrt_site *site) {
    if (oofrt_top_key().root != (uintptr_t)root) {
        oofrt_fail_lock_order(site);
    }
}

void oofrt_check_opened_element(const void *opened, const void *beside, const oofrt_site *site) {
    if ((uintptr_t)opened <= (uintptr_t)beside) {
        oofrt_fail_lock_order(site);
    }
}

void oofrt_check_distinct_locks(oofrt_header *a, oofrt_header *b, const oofrt_site *site) {
    if (a == b) {
        oofrt_fail(site, "two targets of the `lock` block are the same storage, and the block may write it");
    }
}

/* Fair reader-writer locks of shared-mutable roots (D183; the abstract protocol is proven in the concurrency
 * mechanisation of the research repository, `FairLock`: exclusion, no overtaking, every waiting thread gets the lock
 * after a bounded number of releases). The lock is the thread half of the root's view word: OOFRT_SMU, then either
 * OOFRT_SMU_WRITER or the number of readers, and OOFRT_SMU_PARKED while threads wait.
 *
 * - Fast paths, one compare-and-swap: a thread takes the lock if nobody waits and the lock is compatible; a holder
 *   gives it up if nobody waits, or if it is a reader and other readers remain.
 * - Waiting: a thread that cannot take the lock after a short spin locks the parking bucket of the root (a static
 *   table keyed by the root's address), sets the parked bit, appends a waiter record that lives in its own frame and
 *   waits on the record's state word (`oofport_wait`).
 * - Hand-off: the last holder that sees the parked bit does not free the lock. Under the bucket's mutex it grants
 *   the lock to the longest compatible prefix of the root's queue (one writer, or a run of readers), stores the new
 *   lock word (with the parked bit iff threads still wait) and wakes exactly the granted threads. While the parked
 *   bit is set, arriving threads queue behind the waiting ones, readers on a read-held lock too: a writer gets in
 *   while readers keep arriving.
 *
 * Acquiring a lock is not a cancellation point (D183): a cancelled context that waits for a lock takes it and runs
 * its block, which is short (it cannot wait, D45). Changes of the low half of the word (held views of match arms)
 * never make a lock available, so a wait needs no time bound. */

/* Whether a lock whose thread half (without the parked bit) is `held` can be taken in the mode `mode`. Readers
 * share the lock with readers, frames (OOFRT_LOCK_FRAME, D142: read locks whose blocks write inside the storage
 * through inner locks) with frames; a writer is alone. */
static bool oofrt_lock_free_for(int32_t held, oofrt_lock_mode mode) {
    int32_t count = held & OOFRT_SMU_COUNT;
    if (held & OOFRT_SMU_WRITER) {
        return false;
    }
    switch (mode) {
    case OOFRT_LOCK_WRITE:
        return count == 0;
    case OOFRT_LOCK_FRAME:
        return count == 0 || ((held & OOFRT_SMU_FRAME) && count < OOFRT_SMU_COUNT);
    default:
        return !(held & OOFRT_SMU_FRAME) && count < OOFRT_SMU_COUNT;
    }
}

/* the thread half of a lock in the state `held` after a thread took it in the mode `mode` */
static int32_t oofrt_lock_taken(int32_t held, oofrt_lock_mode mode) {
    switch (mode) {
    case OOFRT_LOCK_WRITE:
        return OOFRT_SMU | OOFRT_SMU_WRITER;
    case OOFRT_LOCK_FRAME:
        return (held + 1) | OOFRT_SMU_FRAME;
    default:
        return held + 1;
    }
}

/* the thread half of a lock in the state `held` (without the parked bit) after a holder in the mode `mode` left */
static int32_t oofrt_lock_left(int32_t held, oofrt_lock_mode mode) {
    if (mode == OOFRT_LOCK_WRITE || (held & OOFRT_SMU_COUNT) == 1) {
        return OOFRT_SMU;
    }
    return held - 1;
}

/* the mode of a root named by two targets of one block: the stronger one */
static oofrt_lock_mode oofrt_mode_join(oofrt_lock_mode a, oofrt_lock_mode b) {
    if (a == OOFRT_LOCK_WRITE || b == OOFRT_LOCK_WRITE) {
        return OOFRT_LOCK_WRITE;
    }
    return a == OOFRT_LOCK_FRAME || b == OOFRT_LOCK_FRAME ? OOFRT_LOCK_FRAME : OOFRT_LOCK_READ;
}

/* replaces the thread half of the view word `*old` of `root` by `thread` if the word is still `*old` */
static bool oofrt_lock_update(oofrt_header *root, int64_t *old, int32_t thread) {
    int64_t next = oofrt_views(oofrt_lock_views(*old), thread);
    return __atomic_compare_exchange_n(oofrt_views_of(root), old, next, true, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
}

typedef struct oofrt_lock_waiter {
    oofrt_header *root;
    oofrt_lock_mode mode;
    /* 0 while waiting, 1 once the lock has been handed over */
    uint32_t granted;
    struct oofrt_lock_waiter *next;
} oofrt_lock_waiter;

/* the waiting threads of the roots that hash to the bucket, in the order of their arrival */
typedef struct {
    oofrt_mutex mutex;
    oofrt_lock_waiter *head, *tail;
} oofrt_lock_bucket;

#define OOFRT_LOCK_BUCKETS 64
static oofrt_lock_bucket oofrt_lock_buckets[OOFRT_LOCK_BUCKETS];

static oofrt_lock_bucket *oofrt_lock_bucket_of(oofrt_header *root) {
    return &oofrt_lock_buckets[((uintptr_t)root >> 4) % OOFRT_LOCK_BUCKETS];
}

/* what the thread that hands a lock over gives up itself */
typedef enum { OOFRT_GIVES_NOTHING, OOFRT_GIVES_READ, OOFRT_GIVES_WRITE } oofrt_gives;

/* Grants the lock of `root` to the longest compatible prefix of its queue, after the caller gave up what `gives`
 * says, and wakes the granted threads. The bucket is locked. While the parked bit is set the lock word changes only
 * here and by readers that leave while others remain (a decrement), which the compare-and-swap loop absorbs. */
static void oofrt_hand_over(oofrt_lock_bucket *b, oofrt_header *root, oofrt_gives gives) {
    int64_t old = __atomic_load_n(oofrt_views_of(root), __ATOMIC_ACQUIRE);
    size_t take;
    for (;;) {
        int32_t held = oofrt_thread_views(old) & ~OOFRT_SMU_PARKED;
        if (gives == OOFRT_GIVES_WRITE) {
            held = OOFRT_SMU;
        } else if (gives == OOFRT_GIVES_READ) {
            held = oofrt_lock_left(held, OOFRT_LOCK_READ);
        }
        bool rest = false;
        take = 0;
        for (oofrt_lock_waiter *w = b->head; w; w = w->next) {
            if (w->root != root) {
                continue;
            }
            if (!rest && oofrt_lock_free_for(held, w->mode)) {
                held = oofrt_lock_taken(held, w->mode);
                take++;
            } else {
                rest = true;
            }
        }
        if (oofrt_lock_update(root, &old, held | (rest ? OOFRT_SMU_PARKED : 0))) {
            break;
        }
    }
    oofrt_lock_waiter *granted = NULL, **granted_tail = &granted, *prev = NULL;
    for (oofrt_lock_waiter *w = b->head; w && take;) {
        oofrt_lock_waiter *next = w->next;
        if (w->root == root) {
            *(prev ? &prev->next : &b->head) = next;
            if (b->tail == w) {
                b->tail = prev;
            }
            w->next = NULL;
            *granted_tail = w;
            granted_tail = &w->next;
            take--;
        } else {
            prev = w;
        }
        w = next;
    }
    while (granted) {
        oofrt_lock_waiter *w = granted;
        granted = w->next; /* read before the store: the waiter's frame may be gone right after it */
        __atomic_store_n(&w->granted, 1, __ATOMIC_RELEASE);
        oofport_wake(&w->granted, false);
    }
}

#define OOFRT_LOCK_SPINS 64

static void oofrt_acquire(oofrt_header *root, oofrt_lock_mode mode) {
    int64_t old = __atomic_load_n(oofrt_views_of(root), __ATOMIC_RELAXED);
    for (unsigned spins = 0; spins < OOFRT_LOCK_SPINS; spins++) {
        int32_t held = oofrt_thread_views(old);
        if (held & OOFRT_SMU_PARKED) {
            break; /* threads wait already: queue behind them */
        }
        if (oofrt_lock_free_for(held, mode)) {
            if (oofrt_lock_update(root, &old, oofrt_lock_taken(held, mode))) {
                return;
            }
        } else {
            old = __atomic_load_n(oofrt_views_of(root), __ATOMIC_RELAXED);
        }
    }
    oofrt_lock_bucket *b = oofrt_lock_bucket_of(root);
    oofrt_lock_waiter me = {root, mode, 0, NULL};
    oofrt_mutex_lock(&b->mutex);
    old = __atomic_load_n(oofrt_views_of(root), __ATOMIC_ACQUIRE);
    for (;;) {
        int32_t held = oofrt_thread_views(old);
        if (!(held & OOFRT_SMU_PARKED) && oofrt_lock_free_for(held, mode)) {
            /* the lock became free and nobody waits: take it (the queue of the root is empty) */
            if (oofrt_lock_update(root, &old, oofrt_lock_taken(held, mode))) {
                oofrt_mutex_unlock(&b->mutex);
                return;
            }
        } else if ((held & OOFRT_SMU_PARKED) || oofrt_lock_update(root, &old, held | OOFRT_SMU_PARKED)) {
            break;
        }
    }
    *(b->tail ? &b->tail->next : &b->head) = &me;
    b->tail = &me;
    /* a holder that gave the lock up before the parked bit was set did not hand it over: grant it now if possible */
    oofrt_hand_over(b, root, OOFRT_GIVES_NOTHING);
    oofrt_mutex_unlock(&b->mutex);
    while (!__atomic_load_n(&me.granted, __ATOMIC_ACQUIRE)) {
        oofport_wait(&me.granted, 0, 0);
    }
}

static void oofrt_release_lock(oofrt_header *root, oofrt_lock_mode mode) {
    bool exclusive = mode == OOFRT_LOCK_WRITE;
    int64_t old = __atomic_load_n(oofrt_views_of(root), __ATOMIC_RELAXED);
    for (;;) {
        int32_t held = oofrt_thread_views(old);
        if ((held & OOFRT_SMU_PARKED) && (exclusive || (held & OOFRT_SMU_COUNT) == 1)) {
            break; /* the last holder hands the lock over to the waiting threads */
        }
        if (oofrt_lock_update(root, &old, oofrt_lock_left(held, mode))) {
            return;
        }
    }
    oofrt_lock_bucket *b = oofrt_lock_bucket_of(root);
    oofrt_mutex_lock(&b->mutex);
    oofrt_hand_over(b, root, exclusive ? OOFRT_GIVES_WRITE : OOFRT_GIVES_READ);
    oofrt_mutex_unlock(&b->mutex);
}

/* The distinct roots of a lock block in the lock order (by level, then address; all levels 0 if `levels` is NULL),
 * each with its strongest mode (`oofrt_mode_join`) and its key. Returns their number. */
static size_t oofrt_lock_order(oofrt_header **roots, const oofrt_lock_mode *modes, const uint32_t *levels, size_t n,
                               oofrt_lock_key *out_keys, oofrt_lock_mode *out_modes) {
    size_t m = 0;
    for (size_t i = 0; i < n; i++) {
        oofrt_lock_key key = {levels ? levels[i] : 0, (uintptr_t)roots[i]};
        size_t j = 0;
        while (j < m && out_keys[j].root != key.root) {
            j++;
        }
        if (j < m) {
            out_modes[j] = oofrt_mode_join(out_modes[j], modes[i]);
            continue;
        }
        /* insertion into the sorted prefix */
        size_t k = m++;
        while (k > 0 && oofrt_key_less(key, out_keys[k - 1])) {
            out_keys[k] = out_keys[k - 1];
            out_modes[k] = out_modes[k - 1];
            k--;
        }
        out_keys[k] = key;
        out_modes[k] = modes[i];
    }
    return m;
}

#define OOFRT_MAX_LOCKS 64

void oofrt_lock(oofrt_header **roots, const oofrt_lock_mode *modes, size_t n, const uint32_t *levels,
                const oofrt_site *site) {
    oofrt_lock_key order[OOFRT_MAX_LOCKS];
    oofrt_lock_mode order_modes[OOFRT_MAX_LOCKS];
    if (n > OOFRT_MAX_LOCKS) {
        oofrt_fail(site, "too many locks in one `lock` block");
    }
    size_t m = oofrt_lock_order(roots, modes, levels, n, order, order_modes);
    for (size_t i = 0; i < m; i++) {
        oofrt_own_lock(order[i]);
        oofrt_acquire((oofrt_header *)order[i].root, order_modes[i]);
    }
    oofrt_push_held(order[m - 1]);
}

void oofrt_lock1(oofrt_header *root, oofrt_lock_mode mode, uint32_t level, const oofrt_site *site) {
    (void)site;
    oofrt_lock_key key = {level, (uintptr_t)root};
    oofrt_own_lock(key);
    oofrt_acquire(root, mode);
    oofrt_push_held(key);
}

void oofrt_unlock1(oofrt_header *root, oofrt_lock_mode mode) {
    oofrt_disown_lock(root);
    oofrt_release_lock(root, mode);
    oofrt_pop_held();
}

/* An erased block holds what the enclosing one holds, plus the keys of its erased targets (`oofrt_hold_key`): erased
 * locks keep their place in the lock order, so that a program fails a lock-order check whether or not its locks were
 * erased. */
void oofrt_hold(void) {
    oofrt_push_held(oofrt_top_key());
}

void oofrt_hold_key(uint32_t level, oofrt_header *root) {
    oofrt_lock_key key = {level, (uintptr_t)root};
    if (oofrt_held_locks && oofrt_key_less(oofrt_held_keys[oofrt_held_locks - 1], key)) {
        oofrt_held_keys[oofrt_held_locks - 1] = key;
    }
}

void oofrt_unhold(void) {
    oofrt_pop_held();
}

void oofrt_unlock(oofrt_header **roots, const oofrt_lock_mode *modes, size_t n) {
    oofrt_lock_key order[OOFRT_MAX_LOCKS];
    oofrt_lock_mode order_modes[OOFRT_MAX_LOCKS];
    size_t m = oofrt_lock_order(roots, modes, NULL, n, order, order_modes);
    for (size_t i = m; i-- > 0;) {
        oofrt_disown_lock((oofrt_header *)order[i].root);
        oofrt_release_lock((oofrt_header *)order[i].root, order_modes[i]);
    }
    oofrt_pop_held();
}

/* Inner locks (D142, book: `concurrency.md`, "Hierarchical locks"): under a frame lock on a shared-mutable root, the
 * places inside the root are locked in the root's *side table*. Every entry is a byte range [lo, hi) of the root's
 * ownership tree with its depth in the tree (two places with the same range are told apart by their depth: the
 * shallower one contains the deeper one) and a mode:
 *
 * - intention marks (OOFRT_INNER_IS / _IX) on the places a thread navigates through (growable arrays, owners,
 *   optionals whose contents it reads to find the place) and on inner locks whose blocks lock further inside;
 * - locks (OOFRT_INNER_S / _X) on the places a block reads or writes.
 *
 * Two entries of different threads conflict on the same place by the classic matrix (IS: all but X; IX: IS, IX;
 * S: IS, S; X: nothing); a lock on a place conflicts with every entry inside it that it excludes (S: IX, X; X: all),
 * and an intention mark never conflicts with what lies inside its place. A thread never conflicts with itself across
 * blocks (it nests inside what it holds), but two targets of one block that overlap are an error.
 *
 * A thread waits only for marks it navigates through (one at a time, top down) and for the targets of a block
 * (all together): the deadlock argument is in the module notes of the compiler (`hbc::concurrency`) and in the
 * research repository. The table of a root is the set of its entries in a striped global table; nothing is
 * allocated for a root that is never inner-locked. It is not fair: a waiting thread rechecks after every release. */

typedef struct oofrt_inner_entry {
    uintptr_t root, lo, hi;
    uint32_t depth, tid;
    /* the inner block that holds the entry: the outermost one of the thread is 1 (`oofrt_inner_scope`) */
    uint32_t scope;
    uint8_t mode;
    /* a target of its block, not a mark on the way to one */
    bool target;
} oofrt_inner_entry;

typedef struct {
    oofrt_mutex mutex;
    /* changes at every release; threads that wait for a release wait on it */
    uint32_t releases;
    uint32_t waiting;
    oofrt_inner_entry *items;
    size_t len, cap;
} oofrt_inner_stripe;

#define OOFRT_INNER_STRIPES 64
static oofrt_inner_stripe oofrt_inner_stripes[OOFRT_INNER_STRIPES];

static oofrt_inner_stripe *oofrt_inner_stripe_of(const void *root) {
    return &oofrt_inner_stripes[((uintptr_t)root >> 4) % OOFRT_INNER_STRIPES];
}

static bool oofrt_inner_intention(uint8_t mode) {
    return mode == OOFRT_INNER_IS || mode == OOFRT_INNER_IX;
}

/* whether the modes `a` and `b` can be held on the same place by different threads */
static bool oofrt_inner_compatible(uint8_t a, uint8_t b) {
    if (a == OOFRT_INNER_X || b == OOFRT_INNER_X) {
        return false;
    }
    if (a == OOFRT_INNER_IS || b == OOFRT_INNER_IS) {
        return true;
    }
    return a == b; /* IX with IX, S with S */
}

/* whether a holder in the mode `outer` excludes an entry in the mode `inner` on a place inside its own */
static bool oofrt_inner_covers(uint8_t outer, uint8_t inner) {
    return outer == OOFRT_INNER_X || (outer == OOFRT_INNER_S && (inner == OOFRT_INNER_IX || inner == OOFRT_INNER_X));
}

/* whether the entries `a` and `b` (of the same root, held by different threads) conflict */
static bool oofrt_inner_conflict(const oofrt_inner_entry *a, const oofrt_inner_entry *b) {
    if (a->lo == a->hi || b->lo == b->hi || a->hi <= b->lo || b->hi <= a->lo) {
        return false; /* disjoint, or a place without bytes */
    }
    bool a_in_b = b->lo <= a->lo && a->hi <= b->hi, b_in_a = a->lo <= b->lo && b->hi <= a->hi;
    if (a_in_b && b_in_a && a->depth == b->depth) {
        return !oofrt_inner_compatible(a->mode, b->mode);
    }
    if (a_in_b && (!b_in_a || b->depth < a->depth)) {
        return oofrt_inner_covers(b->mode, a->mode);
    }
    if (b_in_a && (!a_in_b || a->depth < b->depth)) {
        return oofrt_inner_covers(a->mode, b->mode);
    }
    /* ranges that overlap without nesting are not places of one tree: only marks may share them */
    return !(oofrt_inner_intention(a->mode) && oofrt_inner_intention(b->mode));
}

/* whether `e` conflicts with an entry of another thread; the stripe is locked */
static bool oofrt_inner_blocked(const oofrt_inner_stripe *s, const oofrt_inner_entry *e) {
    for (size_t i = 0; i < s->len; i++) {
        const oofrt_inner_entry *h = &s->items[i];
        if (h->root == e->root && h->tid != e->tid && oofrt_inner_conflict(h, e)) {
            return true;
        }
    }
    return false;
}

/* Asserts that the request `e` of an inner block comes after the targets of the block around it that the thread keeps while it
 * waits. The first request starts in the storage of the target it opens, so that target contains its address, and the targets
 * of a block lie in one piece of storage, whose addresses have the order of the places. A request that no target contains
 * (behind an owner) follows a mark that was asserted. Inside a target held for writing or for reading the thread doesn't wait. */
#ifdef OOFRT_ASSERTS
/* the number of the outermost block that lies inside a target held for writing or for reading (0: none) */
static OOFPORT_TLS uint32_t oofrt_covered_scope;

static void oofrt_inner_assert_order(const oofrt_inner_stripe *s, const oofrt_inner_entry *e) {
    if (!oofrt_covered_scope) {
        oofrt_assert_last_root(oofrt_header_of((void *)e->root));
    }
    const oofrt_inner_entry *opened = NULL;
    for (size_t i = 0; i < s->len; i++) {
        const oofrt_inner_entry *h = &s->items[i];
        if (h->root == e->root && h->tid == e->tid && h->scope + 1 == e->scope && h->target && e->lo < e->hi
            && h->lo <= e->lo && e->hi <= h->hi) {
            opened = h;
        }
    }
    if (opened && (opened->mode == OOFRT_INNER_X || opened->mode == OOFRT_INNER_S) && !oofrt_covered_scope) {
        oofrt_covered_scope = e->scope;
    }
    for (size_t i = 0; opened && !oofrt_covered_scope && i < s->len; i++) {
        const oofrt_inner_entry *h = &s->items[i];
        if (h->root == e->root && h->tid == e->tid && h->scope == opened->scope && h->target && h->lo > opened->lo) {
            oofrt_panic("runtime assertion: an inner lock waits while a later place is held", "<runtime>", 0, 0);
        }
    }
}

/* the running thread leaves its innermost block of inner locks */
static void oofrt_inner_assert_left(void) {
    if (oofrt_covered_scope == oofrt_inner_scope) {
        oofrt_covered_scope = 0;
    }
}
#else
#define oofrt_inner_assert_order(s, e) ((void)(s), (void)(e))
#define oofrt_inner_assert_left() ((void)0)
#endif

/* waits until an entry of the stripe is released; the stripe is locked before and after */
static void oofrt_inner_wait(oofrt_inner_stripe *s) {
    uint32_t seen = __atomic_load_n(&s->releases, __ATOMIC_RELAXED);
    s->waiting++;
    oofrt_mutex_unlock(&s->mutex);
    oofport_wait(&s->releases, seen, 0);
    oofrt_mutex_lock(&s->mutex);
    s->waiting--;
}

static void oofrt_inner_add(oofrt_inner_stripe *s, const oofrt_inner_entry *e) {
    if (s->len == s->cap) {
        s->cap = s->cap ? s->cap * 2 : 16;
        s->items = oofrt_check_oom(oofport_realloc(s->items, s->cap * sizeof *s->items));
    }
    s->items[s->len++] = *e;
}

static oofrt_inner_entry oofrt_inner_entry_of(const void *root, const void *addr, size_t size, uint32_t depth,
                                              uint8_t mode, bool target) {
    return (oofrt_inner_entry){(uintptr_t)root, (uintptr_t)addr, (uintptr_t)addr + size, depth, oofrt_thread_id(),
                               oofrt_inner_scope + 1, mode, target};
}

void oofrt_inner_mark(const void *root, const void *addr, size_t size, uint32_t depth, bool write) {
    oofrt_inner_entry e = oofrt_inner_entry_of(root, addr, size, depth, write ? OOFRT_INNER_IX : OOFRT_INNER_IS, false);
    oofrt_inner_stripe *s = oofrt_inner_stripe_of(root);
    oofrt_mutex_lock(&s->mutex);
    oofrt_inner_assert_order(s, &e);
    while (oofrt_inner_blocked(s, &e)) {
        oofrt_inner_wait(s);
    }
    oofrt_inner_add(s, &e);
    oofrt_mutex_unlock(&s->mutex);
}

void oofrt_inner_lock(const void *root, size_t n, void *const *addrs, const size_t *sizes, const uint32_t *depths,
                      const uint8_t *modes, const oofrt_site *site) {
    oofrt_inner_entry entries[OOFRT_MAX_LOCKS];
    if (n > OOFRT_MAX_LOCKS) {
        oofrt_fail(site, "too many locks in one `lock` block");
    }
    for (size_t i = 0; i < n; i++) {
        entries[i] = oofrt_inner_entry_of(root, addrs[i], sizes[i], depths[i], modes[i], true);
        for (size_t j = 0; j < i; j++) {
            if (oofrt_inner_conflict(&entries[j], &entries[i])) {
                oofrt_fail(site, "a `lock` block locks overlapping places inside `sync` storage");
            }
        }
    }
    oofrt_inner_stripe *s = oofrt_inner_stripe_of(root);
    oofrt_mutex_lock(&s->mutex);
    for (size_t i = 0; i < n; i++) {
        oofrt_inner_assert_order(s, &entries[i]);
    }
    for (size_t i = 0; i < n;) {
        if (oofrt_inner_blocked(s, &entries[i])) {
            oofrt_inner_wait(s);
            i = 0; /* all together: nothing is held while waiting, so every target is checked again */
        } else {
            i++;
        }
    }
    for (size_t i = 0; i < n; i++) {
        oofrt_inner_add(s, &entries[i]);
    }
    oofrt_mutex_unlock(&s->mutex);
    oofrt_inner_scope++; /* the block is open: its marks and locks have this number */
}

void oofrt_inner_exit(const void *root) {
    uint32_t tid = oofrt_thread_id();
    oofrt_inner_stripe *s = oofrt_inner_stripe_of(root);
    oofrt_mutex_lock(&s->mutex);
    size_t kept = 0;
    for (size_t i = 0; i < s->len; i++) {
        oofrt_inner_entry *e = &s->items[i];
        if (e->tid != tid || e->scope != oofrt_inner_scope || e->root != (uintptr_t)root) {
            s->items[kept++] = *e;
        }
    }
#ifdef OOFRT_ASSERTS
    if (oofrt_inner_scope == 0 || kept == s->len) {
        oofrt_panic("runtime assertion: an inner `lock` block ends that holds nothing", "<runtime>", 0, 0);
    }
#endif
    s->len = kept;
    __atomic_add_fetch(&s->releases, 1, __ATOMIC_RELEASE);
    bool wake = s->waiting != 0;
    oofrt_mutex_unlock(&s->mutex);
    if (wake) {
        oofport_wake(&s->releases, true);
    }
    oofrt_inner_assert_left();
    oofrt_inner_scope--;
}

/* --------------------------------------------------------------------------------------------- */
/* contexts                                                                                      */
/* --------------------------------------------------------------------------------------------- */

/* Task states (`oofrt_task::state`) of a task of an executor, changed under the executor's mutex: queued, taken by a
 * thread of the executor, or claimed by its joiner (D232, leapfrogging), which takes it out of the queue and runs it
 * on a thread of its own. */
enum { OOFRT_TASK_QUEUED, OOFRT_TASK_RUNNING, OOFRT_TASK_CLAIMED };

/* The record of a joiner waiting for a task of an executor, in the joiner's frame. */
typedef struct oofrt_waiter {
    uint32_t done;
} oofrt_waiter;

struct oofrt_task {
    uintptr_t thread;
    uint32_t id;
    /* set by `oofrt_task_cancel`, read by `thread::cancelled()` in the task */
    bool cancelled;
    /* a task of an executor (`oofrt_task_submit`), of a serial one */
    bool queued, serial;
    /* the executor of a task of one; the task holds a reference to it until it is freed */
    struct oofrt_executor *executor;
    /* the state of a task of an executor (OOFRT_TASK_*) */
    uint32_t state;
    /* a task of an executor: 0 until it finishes, then 1; while its joiner waits, the joiner's `oofrt_waiter` */
    uintptr_t finished;
    /* the next task in the queue of the executor */
    oofrt_task *next;
    /* the context that joins (or cancels) the task, NULL before the join or if `main` joins it. A join is a
     * cancellation point (D183): the task observes the cancellation of its joiner (`oofrt_cancelled`). The joiner
     * waits in the join until the task has finished, so it outlives every read of this field by the task */
    oofrt_task *joiner;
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

void oofrt_float_mode(void) {
#if defined(__x86_64__) || defined(__i386__)
    /* exceptions masked; the x87 unit, which the C library uses in places, with all its 64 bits */
    uint32_t sse = 0x1f80;
    uint16_t x87 = 0x037f;
    __asm__ volatile("ldmxcsr %0\n\tfldcw %1" : : "m"(sse), "m"(x87));
#elif defined(__aarch64__)
    uint64_t mode = 0;
    __asm__ volatile("msr fpcr, %0\n\tisb" : : "r"(mode));
#elif defined(__riscv_flen)
    __asm__ volatile("fsrm x0, x0");
#endif
}

/* set once by `main` before any context starts (thread creation orders the write before the reads) */
static void (*oofrt_thread_start)(void);
static void (*oofrt_thread_end)(void);

void oofrt_thread_hooks(void (*start)(void), void (*end)(void)) {
    oofrt_thread_start = start;
    oofrt_thread_end = end;
}

/* Runs the task on the running thread, as the task: with its id and with thread-local globals of its own, which the
 * hooks initialize and destroy (the port contract of `@tls` globals: every task starts with fresh ones). A task of a
 * serial executor holds the executor like a lock (D45). Then marks a task of an executor finished; the task must not
 * be touched afterwards, its joiner may free it. */
__attribute__((noinline)) static void oofrt_run_task(oofrt_task *t) {
    uint32_t tid = oofrt_tid;
    oofrt_task *current = oofrt_current_task;
    oofrt_tid = t->id;
    oofrt_current_task = t;
    if (t->serial) {
        oofrt_in_serial_task = true;
        oofrt_hold();
    }
    if (oofrt_thread_start) {
        oofrt_thread_start();
    }
    t->run(t->env);
    if (oofrt_thread_end) {
        oofrt_thread_end();
    }
    if (t->serial) {
        oofrt_unhold();
        oofrt_in_serial_task = false;
    }
    oofrt_tid = tid;
    oofrt_current_task = current;
    if (t->queued) {
        uintptr_t waiter = __atomic_exchange_n(&t->finished, 1, __ATOMIC_ACQ_REL);
        if (waiter > 1) {
            oofrt_waiter *w = (oofrt_waiter *)waiter;
            __atomic_store_n(&w->done, 1, __ATOMIC_RELEASE);
            oofport_wake(&w->done, false);
        }
    }
}

static void *oofrt_task_main(void *arg) {
    oofrt_float_mode();
    oofrt_run_task(arg);
    return NULL;
}

void oofrt_task_stack(oofrt_task *task, const size_t *bytes) {
    task->stack = *bytes;
}

static void oofrt_start_thread(oofrt_task *task) {
#ifndef OOFRT_HEADERS
    __atomic_store_n(&oofrt_concurrent, true, __ATOMIC_RELAXED);
#endif
    if (oofport_thread_start(&task->thread, oofrt_task_main, task, task->stack) != 0) {
        oofrt_panic("cannot start a thread for a task", "<runtime>", 0, 0);
    }
}

void oofrt_task_start(oofrt_task *task) {
    oofrt_start_thread(task);
}

/* Executors (D232): `thread::serial()` (one thread) and `thread::pool(n)` (n threads) share one FIFO queue each. The
 * handle of the program and every thread of the executor hold a reference; releasing the handle closes the queue,
 * and the threads end once it is empty. */
typedef struct oofrt_executor {
    oofrt_mutex mutex;
    oofrt_task *head, *tail;
    /* incremented under the mutex by every submission and by closing: the threads wait on it */
    uint32_t signal;
    bool closed, serial;
    uint32_t refs;
} oofrt_executor;

/* the stack a thread of an executor keeps for itself besides the frames of a task */
#define OOFRT_WORKER_RESERVE ((size_t)64 * 1024)

static void oofrt_executor_unref(oofrt_executor *ex) {
    if (__atomic_sub_fetch(&ex->refs, 1, __ATOMIC_ACQ_REL) == 0) {
        oofport_free(ex);
    }
}

/* Whether the running thread has the stack the frames of `t` need (unknown sizes fit). */
static bool oofrt_stack_fits(const oofrt_task *t) {
    uintptr_t low;
    size_t size;
    if (!t->stack || !oofport_stack_extent(&low, &size)) {
        return true;
    }
    uintptr_t here = (uintptr_t)__builtin_frame_address(0);
    return here > low && here - low > t->stack + OOFRT_WORKER_RESERVE;
}

/* The next task of the queue, taken (RUNNING); NULL once the queue is closed and empty. */
static oofrt_task *oofrt_executor_next(oofrt_executor *ex) {
    oofrt_mutex_lock(&ex->mutex);
    while (!ex->head && !ex->closed) {
        uint32_t seen = ex->signal;
        oofrt_mutex_unlock(&ex->mutex);
        oofport_wait(&ex->signal, seen, 0);
        oofrt_mutex_lock(&ex->mutex);
    }
    oofrt_task *t = ex->head;
    if (t) {
        ex->head = t->next;
        if (!ex->head) {
            ex->tail = NULL;
        }
        t->state = OOFRT_TASK_RUNNING;
    }
    oofrt_mutex_unlock(&ex->mutex);
    return t;
}

/* A thread of an executor: takes the tasks from the queue in order (claimed tasks have left it) and runs them. A
 * task whose stack does not fit runs on a thread of its own, which this one waits for (so a serial executor still
 * runs one task at a time). */
static void *oofrt_worker_main(void *arg) {
    oofrt_float_mode();
    oofrt_executor *ex = arg;
    oofrt_task *t;
    while ((t = oofrt_executor_next(ex))) {
        if (oofrt_stack_fits(t)) {
            oofrt_run_task(t);
        } else {
            oofrt_start_thread(t);
            if (oofport_thread_join(t->thread) != 0) {
                oofrt_panic("cannot join the thread of a task", "<runtime>", 0, 0);
            }
        }
    }
    oofrt_executor_unref(ex);
    return NULL;
}

void *oofrt_executor_new(size_t threads, bool serial) {
    if (threads == 0) {
        oofrt_panic("a thread pool needs at least one thread: `thread::pool(0)`", "<runtime>", 0, 0);
    }
    oofrt_executor *ex = oofrt_xrealloc(NULL, sizeof *ex);
    *ex = (oofrt_executor){.serial = serial, .refs = (uint32_t)threads + 1};
    for (size_t i = 0; i < threads; i++) {
        uintptr_t thread;
        if (oofport_thread_start(&thread, oofrt_worker_main, ex, 0) != 0 || oofport_thread_detach(thread) != 0) {
            oofrt_panic("cannot start a thread for an executor", "<runtime>", 0, 0);
        }
    }
    return ex;
}

void oofrt_executor_release(void *executor) {
    oofrt_executor *ex = executor;
    oofrt_mutex_lock(&ex->mutex);
    ex->closed = true;
    ex->signal += 1;
    oofrt_mutex_unlock(&ex->mutex);
    oofport_wake(&ex->signal, true);
    oofrt_executor_unref(ex);
}

void oofrt_task_submit(oofrt_task *task, void *executor) {
#ifndef OOFRT_HEADERS
    __atomic_store_n(&oofrt_concurrent, true, __ATOMIC_RELAXED);
#endif
    oofrt_executor *ex = executor;
    task->queued = true;
    task->serial = ex->serial;
    task->state = OOFRT_TASK_QUEUED;
    task->executor = ex;
    __atomic_add_fetch(&ex->refs, 1, __ATOMIC_RELAXED);
    oofrt_mutex_lock(&ex->mutex);
    if (ex->tail) {
        ex->tail->next = task;
    } else {
        ex->head = task;
    }
    ex->tail = task;
    ex->signal += 1;
    oofrt_mutex_unlock(&ex->mutex);
    oofport_wake(&ex->signal, false);
}

/* Takes the task out of its executor's queue if no thread of the executor has taken it yet; whether it did. */
static bool oofrt_claim(oofrt_task *task) {
    oofrt_executor *ex = task->executor;
    oofrt_mutex_lock(&ex->mutex);
    bool claimed = task->state == OOFRT_TASK_QUEUED;
    if (claimed) {
        oofrt_task *prev = NULL;
        for (oofrt_task *t = ex->head; t != task; t = t->next) {
            prev = t;
        }
        if (prev) {
            prev->next = task->next;
        } else {
            ex->head = task->next;
        }
        if (ex->tail == task) {
            ex->tail = prev;
        }
        task->state = OOFRT_TASK_CLAIMED;
    }
    oofrt_mutex_unlock(&ex->mutex);
    return claimed;
}

/* Waits for a task of an executor. A pool task that has not started is claimed and run at once on a thread of its
 * own (D183 leapfrogging: a joiner helps only with the task it waits for; it never runs other queued tasks). The
 * task runs on a new thread rather than the joiner's, which keeps the `@tls` port contract (fresh thread-local
 * globals per task; the joiner's frames may hold links into its own) and gives the task the stack its proven bound
 * asks for. A serial task is never run elsewhere: its executor runs it in order. */
static void oofrt_wait_queued(oofrt_task *task) {
    if (!task->serial && oofrt_claim(task)) {
        oofrt_start_thread(task);
        if (oofport_thread_join(task->thread) != 0) {
            oofrt_panic("cannot join the thread of a task", "<runtime>", 0, 0);
        }
        return;
    }
    oofrt_waiter w = {0};
    uintptr_t none = 0;
    if (!__atomic_compare_exchange_n(&task->finished, &none, (uintptr_t)&w, false, __ATOMIC_ACQ_REL,
                                     __ATOMIC_ACQUIRE)) {
        return; /* finished already */
    }
    while (!__atomic_load_n(&w.done, __ATOMIC_ACQUIRE)) {
        oofport_wait(&w.done, 0, 0);
    }
}

void oofrt_task_join(oofrt_task *task) {
    __atomic_store_n(&task->joiner, oofrt_current_task, __ATOMIC_RELEASE);
    if (task->queued) {
        oofrt_wait_queued(task);
    } else if (oofport_thread_join(task->thread) != 0) {
        oofrt_panic("cannot join the thread of a task", "<runtime>", 0, 0);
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
    if (task->executor) {
        oofrt_executor_unref(task->executor);
    }
    oofrt_release_tid(task->id);
    oofport_free(task->views);
    oofport_free(task->env);
    oofport_free(task);
}

bool oofrt_cancelled(void) {
    /* the chain of joiners: each one waits in its join for the one before, so all of them are alive */
    for (oofrt_task *t = oofrt_current_task; t; t = __atomic_load_n(&t->joiner, __ATOMIC_ACQUIRE)) {
        if (__atomic_load_n(&t->cancelled, __ATOMIC_RELAXED)) {
            return true;
        }
    }
    return false;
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
    /* a root without metadata has no counted links */
    if (root) {
        oofrt_push_header(&iso->roots, &iso->nroots, &iso->cap_roots, root);
    }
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

/* Whether running tasks hold shared views on the root `h` (ordinary storage). Such a view rules out mutable links from
 * outside into the objects the root owns: the start of its task found none (or they were proven absent), and the view
 * makes every later write through the root, which a new mutable link needs, conflict. Only links that read can
 * therefore point into those objects from outside, among them the links the readers hold while they run. */
static bool oofrt_is_read_by_tasks(oofrt_header *h) {
    int32_t thread = h ? oofrt_thread_views(oofrt_load_views(h, true)) : 0;
    return thread > 0 && thread < OOFRT_SMU;
}

/* The isolation check `T` of a value whose objects `iso` lists: fails at `site` if a link of the value points
 * outside of it, or if a counted link from outside points into one of its objects. A value used by link (`self`)
 * whose root running tasks read needs only the first part, whatever the mode of the start: a start that writes the
 * value never gets here, since the access check of its mutable link conflicts with the readers' views first; a start
 * that reads it is not disturbed by links from outside, which can only read. Their counts change while the check
 * runs, so comparing them would make the check depend on the schedule. */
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
    bool read_by_tasks = oofrt_is_read_by_tasks(iso->self);
    for (size_t i = 0; i < iso->nroots && !why && !read_by_tasks; i++) {
        if (oofrt_count_atomic(iso->roots[i]) != internal[i]) {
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

/* the next root on the way up the ownership parents: element storage continues at the holder of the array's handle
 * (its ownership word with the tag removed; other ownership words carry no tag) */
static oofrt_header *oofrt_parent_step(oofrt_header *h) {
    return oofrt_untag_storage(oofrt_owner_of(h));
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

#ifdef OOFRT_HEADERS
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

#endif

/* Moves the block of a root to one of `size` bytes, keeping its metadata; `payload` is NULL for a new root, whose
 * metadata is zero. `old_size` is the payload size of the block (0 for a new root). Returns the new payload; NULL
 * when no memory is left if `fallible`, the block and its metadata unchanged then (else it panics). The fallible
 * form copies into a fresh block instead of resizing in place, so that nothing is given up before the new block
 * exists. */
#ifdef OOFRT_HEADERS
static void *oofrt_realloc(void *payload, size_t old_size, size_t size, size_t align, unsigned header_words,
                           bool fallible) {
    size_t header = oofrt_header_size(header_words, align);
    char *old = payload ? (char *)payload - header : NULL;
    char *block;
    if (fallible) {
        block = oofport_alloc(header + size);
        if (!block) {
            return NULL;
        }
        if (old) {
            memcpy(block, old, header + old_size);
        }
    }
    if (payload && header_words) {
        oofrt_forget(payload, oofrt_header_at(payload, header_words));
    }
    if (fallible) {
        oofport_free(old);
    } else {
        /* realloc grows in place or remaps large blocks instead of copying */
        block = oofrt_check_oom(oofport_realloc(old, header + size));
    }
    if (!payload) {
        memset(block, 0, header);
    }
    return block + header;
}
#else
static void *oofrt_realloc(void *payload, size_t old_size, size_t size, size_t align, unsigned header_words,
                           bool fallible) {
    size = oofrt_block_size(size, align, header_words);
    char *fresh = NULL;
    if (fallible) {
        fresh = oofport_alloc(size);
        if (!fresh) {
            return NULL;
        }
        if (payload) {
            memcpy(fresh, payload, oofrt_block_size(old_size, align, header_words));
        }
    }
    if (!header_words) {
        if (fallible) {
            oofport_free(payload);
            return fresh;
        }
        return oofrt_check_oom(oofport_realloc(payload, size));
    }
    /* the metadata follows the root to its new address */
    oofrt_header *old = (oofrt_header *)payload;
    uint64_t count = old ? oofrt_count_atomic(old) : 0;
    int64_t views = old && oofrt_column(&oofrt_leaf_of(old)->views) ? *oofrt_views_of(old) : 0;
    oofrt_header *owner = old ? oofrt_owner_of(old) : NULL;
    if (old) {
        oofrt_root_leave(old);
    }
    oofrt_header *root;
    if (fallible) {
        oofport_free(payload);
        root = (oofrt_header *)fresh;
    } else {
        root = oofrt_check_oom(oofport_realloc(payload, size));
    }
    oofrt_root_enter(root, size);
    oofrt_count_set(root, count);
    if (views) {
        *oofrt_views_of(root) = views;
    }
    if (owner) {
        oofrt_set_owner(root, owner);
    }
    return root;
}
#endif

/* Heap blocks (`sal.heap`). A block is a root like an object that `new` creates, so links to the values in it are
 * counted; if a value of the block can end while its neighbours stay, `value` is its size and the links are counted per
 * value, too ("Blocks of values" in oofrt_table.h), otherwise it is 0. Memory of the block that holds no value is zero:
 * the check before the block is freed looks for links in all of its places. The checks before a block is moved or freed are
 * separate operations. Programs in which no check reads such a count use plain blocks (`RootHeaders::blocks`), and so do
 * programs with headers, where the block has no room for one. A block may also come from elsewhere (an owning pointer made
 * of memory of C): then it is no root. */
void *oofrt_plain_block_alloc(size_t size, size_t value) {
    (void)value;
    return oofport_alloc(size);
}

void *oofrt_plain_block_resize(void *p, size_t size, size_t value) {
    (void)value;
    return oofport_realloc(p, size);
}

void oofrt_plain_block_free(void *p) { oofport_free(p); }

#ifndef OOFRT_HEADERS
/* the block of `size` bytes at `p` becomes a root */
static void oofrt_block_enter(void *p, size_t size, size_t value) {
    oofrt_root_enter(p, size);
    if (value && size / value > 1) {
        oofrt_header *root = p;
        *oofrt_wide_count(root) = 0;
        *oofrt_column_cell(root, &oofrt_leaf_of(root)->values) = (uint64_t)value << 1 | 1;
        *oofrt_count_cell(root) |= OOFRT_COUNT_WIDE;
    }
}

/* ends the root of the block at `p`; returns its size, or 0 if the block is no root */
static size_t oofrt_block_leave(void *p) {
    if (!p || oofrt_root_at(p) != (oofrt_header *)p) {
        return 0;
    }
    uint64_t *cells = oofrt_column(&oofrt_leaf_of(p)->values);
    uint64_t *cell = cells ? &cells[oofrt_granule_of(p)] : NULL;
    if (cell && *cell) {
        if (!(*cell & 1)) {
            oofport_free((void *)(uintptr_t)*cell);
        }
        *cell = 0;
    }
    return oofrt_root_leave_far(p);
}

/* the size of a block with room for `size` bytes: at least one granule, and whole ones (`SIZE_MAX` if that is no size) */
static size_t oofrt_block_bytes(size_t size) {
    size_t granules = size ? (size - 1) / OOFRT_GRANULE + 1 : 1;
    return granules > SIZE_MAX / OOFRT_GRANULE ? SIZE_MAX : granules * OOFRT_GRANULE;
}

/* a block of `size` bytes that is a root, or NULL if no memory is left */
void *oofrt_block_alloc(size_t size, size_t value) {
    void *p = oofport_zalloc(oofrt_block_bytes(size));
    if (p) {
        oofrt_block_enter(p, size, value);
    }
    return p;
}

/* the block `p` with `size` bytes, or NULL (`p` stays as it is) if no memory is left. No link leads into the block:
 * its count starts at zero again. */
void *oofrt_block_resize(void *p, size_t size, size_t value) {
    size_t old = oofrt_block_leave(p), bytes = oofrt_block_bytes(size);
    char *q = oofport_realloc(p, bytes);
    if (!q) {
        if (old) {
            oofrt_block_enter(p, old, value);
        }
        return NULL;
    }
    if (old || !p) { /* (other memory may hold anything) */
        size_t kept = old < size ? old : size;
        memset(q + kept, 0, bytes - kept);
        oofrt_block_enter(q, size, value);
    }
    return q;
}

void oofrt_block_free(void *p) {
    oofrt_block_leave(p);
    oofport_free(p);
}
#endif

const oofrt_buffer oofrt_empty_buffer = {0};

/* The capacity that a full array of capacity `cap` grows to for one more element; none has more than `limit`. */
static uint64_t oofrt_next_cap(uint64_t cap, uint64_t limit) {
    if (cap == 0) {
        return limit < 4 ? limit : 4;
    }
    return cap > limit / 2 ? limit : cap * 2;
}

/* The relocation check of the array `buf`: panics if links reach its storage, which is about to move. No `site`: the
 * check was proven statically. */
static void oofrt_check_relocation(const oofrt_buffer *buf, unsigned header_words, const oofrt_site *site) {
    if (site && buf->data && header_words) {
        oofrt_check_unlinked_atomic(oofrt_header_at(buf->data, header_words), site);
    }
}

/* Gives the array `buf` room for `extra` more elements. Returns false if that is more than PTRDIFF_MAX bytes (or
 * elements), or, when `fallible`, if no memory is left; `buf` is unchanged then. Panics instead when not `fallible`.
 * The relocation check runs before the storage moves.
 *
 * The capacity tells which later push relocates the elements, so a program can observe it (a link into the array fails
 * that push's check). Not `fallible`, it is the one that `extra` single pushes reach: the compiler makes the pushes of
 * a loop at once, which must not change the program. The `fallible` growth is one that the program asked for: it at
 * least doubles the capacity and has room for `extra` elements. For one element, both are the same. */
static bool oofrt_buffer_grow(oofrt_buffer *buf, uint64_t extra, size_t elem_size, size_t elem_align,
                              unsigned header_words, oofrt_header *storage_owner, const oofrt_site *site,
                              bool fallible) {
    if (extra <= buf->cap - buf->len) {
        return true;
    }
    /* no buffer holds more than PTRDIFF_MAX bytes (nor elements): `cap * elem_size` and the doubling cannot wrap, and
       the length of an array stays at most PTRDIFF_MAX, which the overflow analyses rely on (`length_bound`) */
    uint64_t limit = (uint64_t)PTRDIFF_MAX / (elem_size ? elem_size : 1);
    if (extra > limit - buf->len) {
        if (!fallible) {
            /* the first of the single pushes would relocate the elements, long before one finds no memory */
            oofrt_check_relocation(buf, header_words, site);
            oofrt_check_oom(NULL);
        }
        return false;
    }
    uint64_t need = buf->len + extra;
    uint64_t cap = oofrt_next_cap(buf->cap, limit);
    if (fallible) {
        cap = cap < need ? need : cap;
    }
    while (cap < need) { /* ends: `need` is at most `limit`, which the capacity reaches */
        cap = oofrt_next_cap(cap, limit);
    }
    oofrt_check_relocation(buf, header_words, site);
    /* no link reaches the storage, so it may move. Elements beyond the length stay uninitialized: after a push they
       are written before being read. */
    void *data = oofrt_realloc(buf->data, buf->cap * elem_size, cap * elem_size, elem_align, header_words, fallible);
    if (!data) {
        return false;
    }
    buf->data = data;
    if (header_words >= OOFRT_PARENT_WORDS) {
        oofrt_set_owner(oofrt_header_at(buf->data, header_words), storage_owner);
    }
    buf->cap = cap;
    return true;
}

void oofrt_buffer_reserve(oofrt_buffer *buf, uint64_t extra, size_t elem_size, size_t elem_align,
                          unsigned header_words, oofrt_header *storage_owner, const oofrt_site *site) {
    oofrt_buffer_grow(buf, extra, elem_size, elem_align, header_words, storage_owner, site, false);
}

bool oofrt_buffer_try_reserve(oofrt_buffer *buf, uint64_t extra, size_t elem_size, size_t elem_align,
                              unsigned header_words, oofrt_header *storage_owner, const oofrt_site *site) {
    return oofrt_buffer_grow(buf, extra, elem_size, elem_align, header_words, storage_owner, site, true);
}

void oofrt_buffer_free(oofrt_buffer *buf, unsigned header_words) {
    oofrt_free(buf->data, header_words);
    *buf = (oofrt_buffer){0};
}

/* --------------------------------------------------------------------------------------------- */
/* inputs of test cases (`test::any()`)                                                          */
/* --------------------------------------------------------------------------------------------- */

/* the values of the globals a case starts with, each in its type (8 bytes are enough for every input type) */
static uint64_t oofrt_test_slots[OOFRT_TEST_SLOTS];
static uint32_t oofrt_test_slots_set, oofrt_test_slots_taken;

void *oofrt_test_slot(uint32_t k) {
    if (k >= OOFRT_TEST_SLOTS) {
        oofrt_panic("a test has more global inputs than the runtime holds", "<runtime>", 0, 0);
    }
    if (k + 1 > oofrt_test_slots_set) {
        oofrt_test_slots_set = k + 1;
    }
    return &oofrt_test_slots[k];
}

const void *oofrt_test_any(void) {
    if (oofrt_test_slots_taken >= oofrt_test_slots_set) {
        oofrt_panic("`test::any()` has a value only for a global of a parameterized test", "<runtime>", 0, 0);
    }
    return &oofrt_test_slots[oofrt_test_slots_taken++];
}

static bool oofrt_test_runs;

/* runs when the program exits */
static void oofrt_test_exit(void) {
    if (oofrt_test_runs) {
        fflush(stdout);
        fputs("the test ended the program (`process::exit`) before it returned\n", stderr);
        _Exit(1);
    }
}

void oofrt_test_started(void) {
    oofrt_test_runs = true;
    atexit(oofrt_test_exit);
}

void oofrt_test_returned(void) { oofrt_test_runs = false; }

/* --------------------------------------------------------------------------------------------- */
/* formatting                                                                                    */
/* --------------------------------------------------------------------------------------------- */

/* A text buffer. Writing to it never panics: when no memory is left it is marked `failed`, later writes are dropped,
 * and `oofrt_text_len` panics, so that the incomplete text is never seen (the `try_` prints are free of panics also
 * when a value's `Fmt` writes to a text buffer of its own, and so is every write of formatted text).
 *
 * Ported to oof (`liboof/rt/text.oof`, D-2026-12-22j): the runtime library's export of each `oofrt_text_*` replaces
 * the weak definition here, which serves builds with `OOFC_RUNTIME=c` (the oracle for one release) and calls the
 * reference version `oofrt_c_text_*`, against which the differential test `tests/programs/liboof_rt_text.oof` runs the port. */
typedef struct oofrt_text {
    char *data;
    size_t len;
    size_t cap;
    bool failed;
} oofrt_text;

void *oofrt_c_text_new(void) { return oofrt_check_oom(oofport_zalloc(sizeof(oofrt_text))); }

size_t oofrt_c_text_len(void *text) {
    oofrt_text *t = text;
    if (t->failed) {
        oofrt_check_oom(NULL);
    }
    return t->len;
}
const char *oofrt_c_text_data(void *text) { return ((oofrt_text *)text)->data; }

void oofrt_c_text_free(void *text) {
    oofport_free(((oofrt_text *)text)->data);
    oofport_free(text);
}

void oofrt_c_text_write(void *text, const char *bytes, size_t len) {
    oofrt_text *t = text;
    /* nothing to write: an empty text has no data yet and an empty slice may have no address, which memcpy must not
       be given even for no bytes */
    if (t->failed || len == 0) {
        return;
    }
    if (t->len + len > t->cap) {
        /* a text, like a buffer, holds at most PTRDIFF_MAX bytes: its length is the length of the array it becomes.
           Callers pass the length of an existing object (at most PTRDIFF_MAX bytes: obligation 10 of the unsafe
           chapter for handles made by unsafe code), so `t->len + len` does not wrap; a larger `len` could make it
           wrap and pass the test below */
        size_t need = t->len + len;
        size_t cap = need <= ((size_t)PTRDIFF_MAX - 16) / 2 ? need * 2 + 16 : (size_t)PTRDIFF_MAX;
        char *data = need > (size_t)PTRDIFF_MAX ? NULL : oofport_realloc(t->data, cap);
        if (!data) {
            t->failed = true; /* `oofrt_text_len` panics */
            return;
        }
        t->data = data;
        t->cap = cap;
    }
    memcpy(t->data + t->len, bytes, len);
    t->len += len;
}

OOFRT_WEAK void *oofrt_text_new(void) { return oofrt_c_text_new(); }
OOFRT_WEAK size_t oofrt_text_len(void *text) { return oofrt_c_text_len(text); }
OOFRT_WEAK const char *oofrt_text_data(void *text) { return oofrt_c_text_data(text); }
OOFRT_WEAK void oofrt_text_free(void *text) { oofrt_c_text_free(text); }
OOFRT_WEAK void oofrt_text_write(void *text, const char *bytes, size_t len) { oofrt_c_text_write(text, bytes, len); }

/* The first write error of the `try_` prints of this thread (a negative portable code) since the last call of
 * `oofrt_console_print_error`, 0 if there was none. Once set, the `try_` prints write nothing more. */
static OOFPORT_TLS int64_t oofrt_print_error;

/* Writes all of `bytes` to the console stream `fd` for a `try_` print, unless an earlier write failed; records the
 * first error. */
static void oofrt_out_try(int32_t fd, const char *bytes, size_t len) {
    if (fd == 2) {
        fflush(stdout); /* what was printed before comes first */
    }
    while (len > 0 && oofrt_print_error == 0) {
        int64_t n = oofrt_console_write(fd, (const uint8_t *)bytes, len);
        if (n <= 0) {
            oofrt_print_error = n < 0 ? n : -(int64_t)OOFSAL_EOTHER;
            return;
        }
        bytes += n;
        len -= (size_t)n;
    }
}

int64_t oofrt_console_print_error(void) {
    int64_t e = oofrt_print_error;
    oofrt_print_error = 0;
    return e;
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
    if (sink == OOFRT_STDOUT_TRY_SINK || sink == OOFRT_STDERR_TRY_SINK) {
        oofrt_out_try(sink == OOFRT_STDERR_TRY_SINK ? 2 : 1, bytes, len);
        return;
    }
    oofrt_text_write(sink, bytes, len);
}

static void oofrt_fill(void *sink, uint8_t fill, size_t n) {
    char c = (char)fill;
    for (size_t i = 0; i < n; i++) {
        oofrt_out(sink, &c, 1);
    }
}

/* the prefix of an integer written in the alternate form of another radix (`{x:#x}`), or NULL */
static const char *oofrt_radix_prefix(const oofrt_spec *spec) {
    if (!spec || !spec->alternate) {
        return NULL;
    }
    switch (spec->radix) {
    case OOFRT_RADIX_HEX:
    case OOFRT_RADIX_HEX_UPPER: return "0x";
    case OOFRT_RADIX_OCTAL: return "0o";
    case OOFRT_RADIX_BINARY: return "0b";
    default: return NULL;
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
        /* the zeros go after the sign and the radix prefix */
        size_t lead = len > 0 && (bytes[0] == '-' || bytes[0] == '+');
        lead += oofrt_radix_prefix(spec) ? 2 : 0;
        oofrt_out(sink, bytes, lead);
        oofrt_fill(sink, '0', pad);
        oofrt_out(sink, bytes + lead, len - lead);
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

void oofrt_c_fmt_u64(void *sink, uint64_t v, const oofrt_spec *spec) {
    char buf[66];
    char *p = oofrt_digits(v, spec, buf + sizeof buf);
    const char *prefix = oofrt_radix_prefix(spec);
    if (prefix) {
        p -= 2;
        memcpy(p, prefix, 2);
    }
    oofrt_out_padded(sink, p, (size_t)(buf + sizeof buf - p), spec, true);
}

void oofrt_c_fmt_i64(void *sink, int64_t v, const oofrt_spec *spec) {
    char buf[66];
    uint64_t magnitude = v < 0 ? 0 - (uint64_t)v : (uint64_t)v;
    char *p = oofrt_digits(magnitude, spec, buf + sizeof buf);
    if (v < 0) {
        *--p = '-';
    }
    oofrt_out_padded(sink, p, (size_t)(buf + sizeof buf - p), spec, true);
}

/* Writes the shortest `%g` form of `v` with at least 6 significant digits that reads back as exactly `v` (as a
 * float if `single`) into `buf`: `0.1`, `0.30000000000000004`, `1e+15`, `inf`. 17 significant digits always suffice
 * for a double and 9 for a float. Returns what snprintf returns. Leaves `errno` as it was (strtod sets it for
 * subnormal values). */
static int oofrt_format_shortest(char *buf, size_t cap, double v, bool single) {
    if (!isfinite(v)) {
        return snprintf(buf, cap, "%g", v);
    }
    int saved = errno;
    int max = single ? 9 : 17;
    int n = 0;
    for (int digits = 6; digits <= max; digits++) {
        n = snprintf(buf, cap, "%.*g", digits, v);
        if (single ? strtof(buf, NULL) == (float)v : strtod(buf, NULL) == v) {
            break;
        }
    }
    errno = saved;
    return n;
}

/* Writes the floating point number `v` (a float if `single`): with a precision, that many digits after the point;
 * otherwise in its shortest form that reads back as the same value (`oofrt_format_shortest`). NaN is always `nan`: its
 * sign, which `snprintf` would show, is unspecified. */
static void oofrt_fmt_float(void *sink, double v, bool single, const oofrt_spec *spec) {
    if (isnan(v)) {
        oofrt_out_padded(sink, "nan", 3, spec, true);
        return;
    }
    char buf[512];
    int n = spec && spec->precision >= 0 ? snprintf(buf, sizeof buf, "%.*f", (int)spec->precision, v)
                                         : oofrt_format_shortest(buf, sizeof buf, v, single);
    size_t len = n < 0 ? 0 : (size_t)n < sizeof buf ? (size_t)n : sizeof buf - 1;
    oofrt_out_padded(sink, buf, len, spec, true);
}

void oofrt_fmt_f64(void *sink, double v, const oofrt_spec *spec) { oofrt_fmt_float(sink, v, false, spec); }
void oofrt_fmt_f32(void *sink, float v, const oofrt_spec *spec) { oofrt_fmt_float(sink, v, true, spec); }

void oofrt_c_fmt_bool(void *sink, bool v, const oofrt_spec *spec) {
    oofrt_out_padded(sink, v ? "true" : "false", v ? 4 : 5, spec, false);
}

void oofrt_c_fmt_char(void *sink, uint8_t c, const oofrt_spec *spec) {
    char b = (char)c;
    oofrt_out_padded(sink, &b, 1, spec, false);
}

void oofrt_c_fmt_str(void *sink, const uint8_t *bytes, size_t len, const oofrt_spec *spec) {
    if (spec && spec->precision >= 0 && (size_t)spec->precision < len) {
        len = (size_t)spec->precision;
    }
    oofrt_out_padded(sink, (const char *)bytes, len, spec, false);
}

void oofrt_c_fmt_cstr(void *sink, const char *s, const oofrt_spec *spec) {
    oofrt_c_fmt_str(sink, (const uint8_t *)s, strlen(s), spec);
}

/* The integer, `bool`, `char` and string formats are ported to oof (`liboof/rt/fmt.oof`, D-2026-12-22j): the runtime
 * library's exports replace these weak definitions, which serve builds with `OOFC_RUNTIME=c` (the oracle for one
 * release) and call the reference versions above, against which the differential test `tests/programs/liboof_rt_fmt.oof` runs the port. */
OOFRT_WEAK void oofrt_fmt_u64(void *sink, uint64_t v, const oofrt_spec *spec) { oofrt_c_fmt_u64(sink, v, spec); }
OOFRT_WEAK void oofrt_fmt_i64(void *sink, int64_t v, const oofrt_spec *spec) { oofrt_c_fmt_i64(sink, v, spec); }
OOFRT_WEAK void oofrt_fmt_bool(void *sink, bool v, const oofrt_spec *spec) { oofrt_c_fmt_bool(sink, v, spec); }
OOFRT_WEAK void oofrt_fmt_char(void *sink, uint8_t c, const oofrt_spec *spec) { oofrt_c_fmt_char(sink, c, spec); }
OOFRT_WEAK void oofrt_fmt_str(void *sink, const uint8_t *bytes, size_t len, const oofrt_spec *spec) {
    oofrt_c_fmt_str(sink, bytes, len, spec);
}
OOFRT_WEAK void oofrt_fmt_cstr(void *sink, const char *s, const oofrt_spec *spec) { oofrt_c_fmt_cstr(sink, s, spec); }

/* ---- parsing floating point numbers (`f64::parse`, `f32::parse` of `std.num`) ----------------------------- */

/* `std.num` parses with the port of this section to oof, `liboof/rt/decimal.oof` (D-2026-12-22j); this version stays
 * as the reference of the differential test `tests/programs/liboof_rt_decimal.oof` until the C runtime is gone. */

/* The most significant digits passed on to strtod. Every point halfway between two adjacent doubles (or floats) has
 * at most 767 significant digits, so the first 800 digits followed by one nonzero digit standing for all dropped
 * nonzero digits round exactly like the whole significand. */
#define OOFRT_PARSE_DIGITS 800
/* the decimal exponent passed on is clamped to +-OOFRT_PARSE_EXP: beyond it every value overflows or underflows */
#define OOFRT_PARSE_EXP 99999
/* "-0." + digits + sticky digit + "e-99999" + NUL */
#define OOFRT_PARSE_BUF (OOFRT_PARSE_DIGITS + 16)

/* Rewrites the decimal number `text[0..len)` as `[-]0.<digits>e<exponent>` in `out` (OOFRT_PARSE_BUF bytes), with at
 * most OOFRT_PARSE_DIGITS significant digits and a sticky digit, so that strtod reads it from a NUL-terminated buffer
 * of bounded size whatever the length of the text. The caller (`std.num`) has validated the syntax: an optional
 * sign, digits with at most one `.` and at least one digit, and an optional exponent `e`/`E` with an optional sign
 * and at least one digit. Returns false if the number is zero, with its sign in `*negative`. */
static bool oofrt_decimal_normalize(const char *text, size_t len, char *out, bool *negative) {
    size_t i = 0;
    *negative = len > 0 && text[0] == '-';
    if (len > 0 && (text[0] == '-' || text[0] == '+')) {
        i++;
    }
    char *p = out;
    if (*negative) {
        *p++ = '-';
    }
    *p++ = '0';
    *p++ = '.';
    size_t kept = 0;
    bool dropped_nonzero = false, seen_point = false, seen_nonzero = false;
    int64_t point = 0; /* the value is 0.<digits> times 10^(point + exponent) */
    for (; i < len && text[i] != 'e' && text[i] != 'E'; i++) {
        char c = text[i];
        if (c == '.') {
            seen_point = true;
        } else if (!seen_nonzero && c == '0') {
            point -= seen_point; /* a leading zero after the point */
        } else {
            seen_nonzero = true;
            point += !seen_point;
            if (kept < OOFRT_PARSE_DIGITS) {
                *p++ = c;
                kept++;
            } else if (c != '0') {
                dropped_nonzero = true;
            }
        }
    }
    if (!seen_nonzero) {
        return false;
    }
    if (dropped_nonzero) {
        *p++ = '1';
    }
    int64_t exponent = 0;
    bool exponent_negative = false;
    if (i < len) {
        i++; /* the `e` */
        if (i < len && (text[i] == '-' || text[i] == '+')) {
            exponent_negative = text[i] == '-';
            i++;
        }
        for (; i < len; i++) {
            if (exponent < 1000000000) {
                exponent = exponent * 10 + (text[i] - '0');
            }
        }
    }
    int64_t e = point + (exponent_negative ? -exponent : exponent);
    e = e > OOFRT_PARSE_EXP ? OOFRT_PARSE_EXP : e < -OOFRT_PARSE_EXP ? -OOFRT_PARSE_EXP : e;
    snprintf(p, (size_t)(out + OOFRT_PARSE_BUF - p), "e%d", (int)e);
    return true;
}

/* The double nearest to the decimal number `text[0..len)` (validated as for `oofrt_decimal_normalize`), ties to even:
 * strtod rounds correctly on glibc and macOS. Values beyond the range are infinite, values below half the smallest
 * subnormal zero. The decimal point is `.` because the runtime never calls setlocale, so the "C" locale applies.
 * Leaves `errno` as it was. */
double oofrt_parse_f64(const char *text, size_t len) {
    char buf[OOFRT_PARSE_BUF];
    bool negative;
    if (!oofrt_decimal_normalize(text, len, buf, &negative)) {
        return negative ? -0.0 : 0.0;
    }
    int saved = errno;
    double v = strtod(buf, NULL);
    errno = saved;
    return v;
}

/* The float nearest to the decimal number `text[0..len)`, like `oofrt_parse_f64`; strtof rounds once, directly to
 * float. */
float oofrt_parse_f32(const char *text, size_t len) {
    char buf[OOFRT_PARSE_BUF];
    bool negative;
    if (!oofrt_decimal_normalize(text, len, buf, &negative)) {
        return negative ? -0.0f : 0.0f;
    }
    int saved = errno;
    float v = strtof(buf, NULL);
    errno = saved;
    return v;
}

/* ---- the SAL port: error codes and the console ------------------------------------------- */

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
    case ECONNREFUSED: return OOFSAL_EREFUSED;
    case ECONNRESET: return OOFSAL_ERESET;
    case ECONNABORTED: return OOFSAL_EABORTED;
    case ETIMEDOUT: return OOFSAL_ETIMED_OUT;
    case EADDRINUSE: return OOFSAL_EADDR_IN_USE;
    case EADDRNOTAVAIL: return OOFSAL_EADDR_NOT_AVAILABLE;
    case ENETUNREACH:
    case ENETDOWN:
    case EHOSTUNREACH:
#ifdef EHOSTDOWN
    case EHOSTDOWN:
#endif
        return OOFSAL_EUNREACHABLE;
    case ENOTCONN: return OOFSAL_ENOT_CONNECTED;
    case EAGAIN:
#if defined(EWOULDBLOCK) && EWOULDBLOCK != EAGAIN
    case EWOULDBLOCK:
#endif
        return OOFSAL_EWOULD_BLOCK;
    case ENOTTY: return OOFSAL_ENOT_TERMINAL;
    case EAFNOSUPPORT:
    case EPROTONOSUPPORT: return OOFSAL_EUNSUPPORTED;
    case EISCONN:
    case EALREADY:
    case EDESTADDRREQ:
    case EMSGSIZE:
    case ENOTSOCK: return OOFSAL_EINVALID;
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

/* reading standard input, and the terminal */
#if defined(_WIN32)
#include "oofrt_console_windows.c"
#else
#include "oofrt_console_posix.c"
#endif
