/* oofrt — runtime support for programs compiled by oofc.
 *
 * Hybrid borrow checking keeps metadata per storage root (a heap allocation made by `new`, the
 * element storage of a growable array, a variable). The compiler decides per root type which of
 * it the remaining runtime operations use (`header_words` below: the number of leading fields
 * of link count, view state, ownership word); a root that uses none has no metadata, and the
 * `oofrt_header *` naming it is NULL everywhere.
 *
 * Runtime checks call oofrt_fail with the stable instrumentation id of the check (e.g. "L0003"
 * in function "list::remove"), which also appears in the instrumentation report. A check can also
 * run as the *test* of a memory predicate (`unlinked(x)`): its site then has a `result`, and
 * oofrt_fail clears the result and returns instead of panicking.
 */
#ifndef OOFRT_H
#define OOFRT_H

#include <errno.h>
#include <math.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

/* Workaround for a miscompilation by GCC 15.2 at -O1 (not at -O2/-O3, not with clang); the generated C is valid.
 * Pattern: `f` passes the address of a local inside an aggregate that is passed in memory (more than two words,
 * like a slice) to `g`, and `g` only reads through that address in a callee inlined into it. IPA mod/ref then loses
 * the loads of the inlined callee, declares `g` const and dead-store elimination removes the stores to the local
 * before the call (`x in a` on a local array: `std.cmp::slice_contains` inlines `Eq::eq`); it reproduces in
 * plain C without the runtime. Switching off IPA mod/ref avoids it; the pragma is limited to GCC proper (clang defines
 * `__GNUC__` too but has no such pass). */
#if defined(__GNUC__) && !defined(__clang__)
#pragma GCC optimize("no-ipa-modref")
#endif

/* Helpers of the C lowering of the `cix` intrinsics (`passes/09_c_parts/body/cix.rs`). */

/* `llvm.bitreverse` of 64 bits (narrower types shift the result right); GCC has no `__builtin_bitreverse64`. */
static inline uint64_t oofrt_bitreverse64(uint64_t x) {
#if defined(__has_builtin)
#if __has_builtin(__builtin_bitreverse64)
    return __builtin_bitreverse64(x);
#endif
#endif
    x = ((x >> 1) & 0x5555555555555555ULL) | ((x & 0x5555555555555555ULL) << 1);
    x = ((x >> 2) & 0x3333333333333333ULL) | ((x & 0x3333333333333333ULL) << 2);
    x = ((x >> 4) & 0x0F0F0F0F0F0F0F0FULL) | ((x & 0x0F0F0F0F0F0F0F0FULL) << 4);
    return __builtin_bswap64(x);
}

/* The functions of the C math library that may round their results differently on every machine (sin, exp, pow, ..). An
 * optimizer that computes such a call with constant arguments uses the library of the machine that builds the program, or
 * replaces it (`pow(x, 2)` by `x * x`), so the same arguments could give two results in one run; conditions of
 * functions and the checks they save rely on one. The empty `asm` hides the argument, and `noinline` keeps the call
 * apart from others (`sin` and `cos` of one argument become `sincos` on some systems). The optimizer may still merge equal
 * calls and move them out of loops, which cannot change a result: `const` says that they depend on the arguments only. For
 * that, they leave `errno` as it was. */
#define OOFRT_LIBM_CALL static __attribute__((noinline, unused, const))
#define OOFRT_LIBM_UNARY(f, T) \
    OOFRT_LIBM_CALL T oofrt_##f(T x) { \
        __asm__("" : "+m"(x)); \
        int saved = errno; \
        T result = f(x); \
        errno = saved; \
        return result; \
    }
#define OOFRT_LIBM_POW(f, T) \
    OOFRT_LIBM_CALL T oofrt_##f(T x, T y) { \
        __asm__("" : "+m"(x), "+m"(y)); \
        int saved = errno; \
        T result = f(x, y); \
        errno = saved; \
        return result; \
    }
OOFRT_LIBM_UNARY(sin, double)
OOFRT_LIBM_UNARY(sinf, float)
OOFRT_LIBM_UNARY(cos, double)
OOFRT_LIBM_UNARY(cosf, float)
OOFRT_LIBM_UNARY(tan, double)
OOFRT_LIBM_UNARY(tanf, float)
OOFRT_LIBM_UNARY(exp, double)
OOFRT_LIBM_UNARY(expf, float)
OOFRT_LIBM_UNARY(exp2, double)
OOFRT_LIBM_UNARY(exp2f, float)
OOFRT_LIBM_UNARY(log, double)
OOFRT_LIBM_UNARY(logf, float)
OOFRT_LIBM_UNARY(log2, double)
OOFRT_LIBM_UNARY(log2f, float)
OOFRT_LIBM_UNARY(log10, double)
OOFRT_LIBM_UNARY(log10f, float)
OOFRT_LIBM_POW(pow, double)
OOFRT_LIBM_POW(powf, float)

/* `cix.math::min` / `max` of floating point numbers: the other one if one is NaN, and -0.0 is smaller than 0.0, IEEE 754's
 * `minimumNumber`. The comparison alone decides for two different numbers; the rare rest is in a branch of its own: equal
 * numbers differ at most in the sign of a zero, which the `ZEROS` of the bits combines. Not `fmin`, whose result for zeros
 * of different signs is unspecified, and not `__builtin_elementwise_minimumnum`: with clang 23, a loop with vector
 * instructions orders the zeros wrongly. */
#define OOFRT_EXTREME(f, T, BITS, BEFORE, ZEROS) \
    static inline T f(T a, T b) { \
        T result = b BEFORE a ? b : a; \
        if (__builtin_expect(!(a < b || b < a), 0)) { \
            if (a == b) { \
                BITS x, y; \
                memcpy(&x, &a, sizeof x); \
                memcpy(&y, &b, sizeof y); \
                x ZEROS y; \
                memcpy(&result, &x, sizeof x); \
            } else { \
                result = a != a ? b : a; \
            } \
        } \
        return result; \
    }
OOFRT_EXTREME(oofrt_fmin, double, uint64_t, <, |=)
OOFRT_EXTREME(oofrt_fminf, float, uint32_t, <, |=)
OOFRT_EXTREME(oofrt_fmax, double, uint64_t, >, &=)
OOFRT_EXTREME(oofrt_fmaxf, float, uint32_t, >, &=)

/* `cix.math::powi`: `x` to the power `n` by repeated squaring. Not `__builtin_powi`, whose order of multiplications,
 * and so the result, differs between constant and other arguments. */
#define OOFRT_POWI(f, T) \
    static inline T f(T x, int32_t n) { \
        uint32_t left = n < 0 ? 0u - (uint32_t)n : (uint32_t)n; \
        T result = 1; \
        for (;;) { \
            if (left & 1) { \
                result *= x; \
            } \
            left >>= 1; \
            if (left == 0) { \
                return n < 0 ? 1 / result : result; \
            } \
            x *= x; \
        } \
    }
OOFRT_POWI(oofrt_powi, double)
OOFRT_POWI(oofrt_powif, float)

/* `cix.hint::spin_loop`: the processor's busy-wait hint. */
#if defined(__x86_64__) || defined(__i386__)
#define OOFRT_SPIN_LOOP() __builtin_ia32_pause()
#elif defined(__aarch64__) || defined(__arm__)
#define OOFRT_SPIN_LOOP() __asm__ volatile("yield")
#else
#define OOFRT_SPIN_LOOP() ((void)0)
#endif

/* `cix.hint::debug_trap`: stops in an attached debugger; without `__builtin_debugtrap` (GCC) a breakpoint
 * instruction. */
#if defined(__has_builtin) && __has_builtin(__builtin_debugtrap)
#define OOFRT_DEBUG_TRAP() __builtin_debugtrap()
#elif defined(__x86_64__) || defined(__i386__)
#define OOFRT_DEBUG_TRAP() __asm__ volatile("int3")
#elif defined(__aarch64__)
#define OOFRT_DEBUG_TRAP() __asm__ volatile("brk #0xf000")
#else
#define OOFRT_DEBUG_TRAP() __builtin_trap()
#endif

/* The assembler name of the C symbol `name` (a string literal). Functions declared in an `extern "C"` block are
 * declared under a private C name bound to their symbol with `__asm__(OOFRT_SYMBOL("name"))`, so that their oof
 * signature cannot conflict with a declaration of the same function in a system header. */
#define OOFRT_STR_(x) #x
#define OOFRT_STR(x) OOFRT_STR_(x)
#define OOFRT_SYMBOL(name) OOFRT_STR(__USER_LABEL_PREFIX__) name
/* A definition of the runtime that the runtime library replaces with the export of its port to oof (`@export`,
 * D-2026-12-22j); it serves builds with `OOFC_RUNTIME=c`, the oracle for one release. */
#define OOFRT_WEAK __attribute__((weak))

/* --------------------------------------------------------------------------------------------- */
/* panics                                                                                        */
/* --------------------------------------------------------------------------------------------- */

/* source location of an instrumented operation */
typedef struct oofrt_site {
    const char *id;       /* e.g. "L0003" */
    const char *item;     /* e.g. "list::remove" */
    const char *file;
    uint32_t line;
    uint32_t column;
    /* NULL for a check; for the test of a memory predicate the result, cleared if the check fails */
    bool *result;
    /* what a failure says about its cause: further lines of the message, each with its line break */
    const char *note;
} oofrt_site;

_Noreturn void oofrt_panic(const char *msg, const char *file, uint32_t line, uint32_t column);
/* panics with a variant named `name` (`Enum::V`): "error <name>" for `oof e!!`, or "unhandled error <name> from call
 * to <callee>" for a failed call handled by `!!` (callee not NULL); then prints the error trace of the running thread
 * if it is one of the error with the variant id `traced` (0: the error is a new one, `oof::E!!`, and has no trace) */
_Noreturn void oofrt_panic_error(uint32_t traced, const char *name, const char *callee, const char *file,
                                 uint32_t line, uint32_t column);
/* like `oofrt_panic_error`, for an error held as a value (D228): `name` describes it ("of type `T`"), and its text
 * (`text`, `len` bytes, its `Fmt`) follows the message: "unhandled error of type `T` from call to f: <text>" */
_Noreturn void oofrt_panic_error_text(uint32_t traced, const char *name, const uint8_t *text, uint64_t len,
                                      const char *callee, const char *file, uint32_t line, uint32_t column);
/* panics naming the failed check, or, for the site of a test, clears its result and returns */
void oofrt_fail(const oofrt_site *site, const char *msg);

/* `block` unless it is NULL (allocation failure, which panics) */
void *oofrt_check_oom(void *block);

/* the SAL port: what the runtime needs of the environment (oofrt_port_<port>.h / .c) */
#include "oofrt_port.h"

/* --------------------------------------------------------------------------------------------- */
/* error traces                                                                                  */
/* --------------------------------------------------------------------------------------------- */

/* Error traces (D227, book: errors.md#error-traces). In a build with error traces, every site where an error leaves a
 * function records its number in the trace of the running thread: `oof::E` starts a new trace, `oof e` and `f()!`
 * extend the trace of their error. The generated code numbers the sites and defines their table `oofrt_traces`; a
 * build without traces records nothing and defines no table. Recording neither allocates nor blocks nor fails. */

/* how an error leaves a function at a site */
enum { OOFRT_TRACE_RAISE, OOFRT_TRACE_RETHROW, OOFRT_TRACE_FORWARD };

/* a site of the table */
typedef struct oofrt_trace_site {
    const char *file;
    const char *item; /* the function, e.g. "parser::parse_operator" */
    uint32_t line;
    uint32_t column;
    uint32_t kind; /* OOFRT_TRACE_* */
} oofrt_trace_site;

typedef struct oofrt_trace_table {
    const oofrt_trace_site *sites;
    uint32_t len;
} oofrt_trace_table;

/* the table of the sites (NULL in a build without error traces); not `const`, so that the compiler cannot fold the
 * weak default of the runtime */
extern const oofrt_trace_table *oofrt_traces;

/* the number of sites a trace keeps: the first one and a ring of the latest ones */
#define OOFRT_TRACE_CAP 32

/* what a copied trace holds (`oofrt_trace_copy`) */
enum {
    OOFRT_TRACE_OFF,      /* the build records no traces */
    OOFRT_TRACE_COMPLETE, /* from the site that raised the error on */
    OOFRT_TRACE_PARTIAL,  /* another error replaced the start of the trace meanwhile */
    OOFRT_TRACE_OTHER,    /* the trace of the running thread belongs to another error */
};

/* the key of every error carried as a value (D228: no variant id, which count up from 1): the trace of the thread
 * belongs to the value error in flight whatever its type */
#define OOFRT_TRACE_VALUE UINT32_MAX

/* the error trace of a thread */
typedef struct oofrt_trace {
    uint32_t error; /* the key of the error: its variant id, or OOFRT_TRACE_VALUE (0: no error yet) */
    uint32_t len;   /* the number of sites recorded, which may exceed OOFRT_TRACE_CAP */
    bool partial;   /* the trace does not start where the error was raised */
    /* the site numbers: sites[0] is the first site, the others a ring of the latest ones */
    uint32_t sites[OOFRT_TRACE_CAP];
} oofrt_trace;

extern OOFPORT_TLS oofrt_trace oofrt_trace_now;

static inline void oofrt_trace_record(oofrt_trace *t, uint32_t site) {
    uint32_t n = t->len++;
    t->sites[n < OOFRT_TRACE_CAP ? n : 1 + (n - 1) % (OOFRT_TRACE_CAP - 1)] = site;
}

/* `oof::E` at `site`: the error starts a new trace */
static inline void oofrt_trace_raise(uint32_t error, uint32_t site) {
    oofrt_trace *t = &oofrt_trace_now;
    t->error = error;
    t->len = 0;
    t->partial = false;
    oofrt_trace_record(t, site);
}

/* `f()!` or `oof e` at `site`: the error passes the site. If the trace is of another error (one raised and handled
 * meanwhile, e.g. by a destructor on the error path, or a rethrown value), a partial trace starts here. */
static inline void oofrt_trace_pass(uint32_t error, uint32_t site) {
    oofrt_trace *t = &oofrt_trace_now;
    if (t->error != error || t->len == 0) {
        t->error = error;
        t->len = 0;
        t->partial = true;
    }
    oofrt_trace_record(t, site);
}

/* `f()!` at `site` whose error was converted to another error type (to the key `error`): the same error goes on, so the
 * trace goes on under the new key; a partial trace starts here if the thread has none. */
static inline void oofrt_trace_convert(uint32_t error, uint32_t site) {
    oofrt_trace *t = &oofrt_trace_now;
    if (t->len == 0) {
        t->partial = true;
    }
    t->error = error;
    oofrt_trace_record(t, site);
}

/* Copies the trace of the running thread into `sites` (OOFRT_TRACE_CAP numbers, oldest first) if it is one of the
 * error with the key `error`; returns the number of sites recorded (the omitted ones included) and stores into `state` what the
 * copy holds (OOFRT_TRACE_*). Used by `std.fmt` (`e.trace()`). */
uint32_t oofrt_trace_copy(uint32_t error, uint32_t *sites, uint32_t cap, uint8_t *state);
/* Writes a copied trace to `sink`, one site per line ("raised at file:line:col in item"), without a final line break.
 */
void oofrt_trace_fmt(void *sink, const uint32_t *sites, uint32_t len, uint8_t state);

/* --------------------------------------------------------------------------------------------- */
/* metadata of roots                                                                             */
/* --------------------------------------------------------------------------------------------- */

/* Measurement hook of link counting, a no-op unless defined before this header is included (the benchmark tooling
 * counts with it): once per retain or release of a link that is counted (its target lies in a root with metadata). */
#ifndef OOFRT_LINK_COUNT
#define OOFRT_LINK_COUNT() ((void)0)
#endif

/* Hybrid borrow checking records three things per storage root: the number of counted links into it, its view state
 * and its place in the ownership forest. An `oofrt_header *` names the root these belong to. Where they are kept is
 * chosen when the program is built (`--metadata`, book: `hbc/runtime-checks.md`, "Where the metadata lives"):
 *
 * - in a table outside of the roots, indexed by their addresses (the default; `oofrt_table.h`): roots have the layout
 *   of their types;
 * - in a header in front of every heap root and next to every variable that is a root (`OOFRT_HEADERS`, below).
 *
 * Both provide the same operations: `oofrt_header_at`, the link count (`oofrt_count*`), `oofrt_views_of`,
 * `oofrt_owner_of` / `oofrt_set_owner`, and the allocation functions of the next section.
 *
 * Metadata shared between threads. The owner of a `sync` object may move or destroy it while other threads hold
 * counted links to it and use them in `lock` blocks, which the owner does not take. Two rules keep that free of data
 * races:
 * - the ownership word is read and written with relaxed atomics: a thread locking the object reads it (the
 *   storage parent of a growing array, `oofrt_storage_parent_of`) while the owner's thread rewrites it (moving the
 *   owner into a task or another object). Every value a reader may see leads it to the same root, since moving an
 *   object never turns it into a frame root or element storage.
 * - atomic link counts are released with release and checked with acquire order: a lifetime check that finds the
 *   count zero happens after every access made through the links released before, and the destruction glue checks
 *   a root before it reads the root's fields (book: `hbc/runtime-checks.md`). */
#ifdef OOFRT_HEADERS

/* A header is a sequence of words; `oofrt_header *` points to its first word. A heap root may carry only the first
 * `header_words` fields (0 to OOFRT_HEADER_WORDS): operations are only generated for fields the header of every root
 * they may reach has. Link counting (through the root word of any link) needs the first field alone. The fields are
 * read and written as single words through the accessors below, never as parts of a larger object, so a short
 * header is a complete object for every access made to it. */
typedef uint64_t oofrt_header;

enum {
    /* number of counted links into this root */
    OOFRT_LINKS,
    /* view state, two 32-bit halves (see OOFRT_EXCLUSIVE and OOFRT_SMU below) */
    OOFRT_VIEWS,
    /* ownership forest, in the representation chosen at compile time (`--ownership-repr`, book:
     * `hbc/ownership-forest.md`, "Representations"): the ownership parent (header of the owning root) or the
     * ownership root (header of the root of the object's ownership tree); NULL for ownership roots in both */
    OOFRT_OWNER,
    /* number of words of a full header */
    OOFRT_HEADER_WORDS
};
/* number of words of the shortest header with an ownership parent / root label */
#define OOFRT_PARENT_WORDS (OOFRT_OWNER + 1)

static inline int64_t *oofrt_views_of(oofrt_header *h) { return (int64_t *)&h[OOFRT_VIEWS]; }
/* the ownership parent or root label (stored as an integer word; atomic, see "Metadata shared between threads") */
static inline oofrt_header *oofrt_owner_of(const oofrt_header *h) {
    return (oofrt_header *)(uintptr_t)__atomic_load_n(&h[OOFRT_OWNER], __ATOMIC_RELAXED);
}
static inline void oofrt_set_owner(oofrt_header *h, oofrt_header *owner) {
    __atomic_store_n(&h[OOFRT_OWNER], (uintptr_t)owner, __ATOMIC_RELAXED);
}

/* the link count: one link more or less, and its value; the atomic forms are for roots that several threads may
 * access */
static inline void oofrt_count_up(oofrt_header *h) {
    h[OOFRT_LINKS] += 1;
    if (h[OOFRT_LINKS] == 0) {
        oofrt_panic("link count overflow", "<runtime>", 0, 0);
    }
}
static inline void oofrt_count_down(oofrt_header *h) { h[OOFRT_LINKS] -= 1; }
static inline uint64_t oofrt_count(oofrt_header *h) { return h[OOFRT_LINKS]; }
static inline void oofrt_count_up_atomic(oofrt_header *h) {
    if (__atomic_add_fetch(&h[OOFRT_LINKS], 1, __ATOMIC_RELAXED) == 0) {
        oofrt_panic("link count overflow", "<runtime>", 0, 0);
    }
}
/* release / acquire order, see "Metadata shared between threads" */
static inline void oofrt_count_down_atomic(oofrt_header *h) { __atomic_sub_fetch(&h[OOFRT_LINKS], 1, __ATOMIC_RELEASE); }
static inline uint64_t oofrt_count_atomic(oofrt_header *h) { return __atomic_load_n(&h[OOFRT_LINKS], __ATOMIC_ACQUIRE); }

/* a full header as an object of its own: the header of a local or global variable */
typedef struct oofrt_frame_header {
    oofrt_header words[OOFRT_HEADER_WORDS];
} oofrt_frame_header;

/* header of the heap root whose payload starts at `payload` and whose header has `header_words` (> 0) fields */
static inline oofrt_header *oofrt_header_at(void *payload, unsigned header_words) {
    return (oofrt_header *)((char *)payload - header_words * sizeof(uint64_t));
}

#else
#include "oofrt_table.h"
#endif

/* the metadata of a heap root that uses all of it */
static inline oofrt_header *oofrt_header_of(void *payload) {
    return oofrt_header_at(payload, OOFRT_HEADER_WORDS);
}

/* The view state of a root (`views`, book: `hbc/links-views.md` and `concurrency.md`) has two halves:
 *
 * - low half, *lock views*: held views of `lock` blocks on ordinary storage, 0 = none, n > 0 = n shared views,
 *   OOFRT_EXCLUSIVE = one exclusive view. A conflict with a lock view is a bug of the thread holding it.
 * - high half, *thread views*: on ordinary storage, the views contexts hold on the roots they use by link for as long
 *   as they run: 0 = none, n > 0 = n shared views, -id = an exclusive view of the thread with id `id` (accesses from
 *   that thread pass). On shared-mutable (`sync`) storage, the reader-writer lock: OOFRT_SMU is always set, then
 *   either OOFRT_SMU_WRITER or the number of readers, with OOFRT_SMU_FRAME if they hold it as frames of inner locks
 *   (D142); OOFRT_SMU_PARKED while threads wait for the lock (see `oofrt_lock`).
 *
 * Roots that several threads may access (decided statically, see `docs/language-reference/src/concurrency.md`, "Atomic
 * bookkeeping") are updated with atomic operations; the `atomic` parameters below select them. */
#define OOFRT_EXCLUSIVE (-1)
#define OOFRT_SMU ((int32_t)1 << 30)
#define OOFRT_SMU_WRITER ((int32_t)1 << 29)
#define OOFRT_SMU_PARKED ((int32_t)1 << 28)
#define OOFRT_SMU_FRAME ((int32_t)1 << 27)
#define OOFRT_SMU_COUNT (OOFRT_SMU_FRAME - 1)
/* the view state of unlocked shared-mutable storage */
#define OOFRT_SMU_UNLOCKED ((uint64_t)OOFRT_SMU << 32)

static inline int32_t oofrt_lock_views(int64_t views) { return (int32_t)(uint32_t)(uint64_t)views; }
static inline int32_t oofrt_thread_views(int64_t views) { return (int32_t)(uint32_t)((uint64_t)views >> 32); }
static inline int64_t oofrt_views(int32_t lock_views, int32_t thread_views) {
    return (int64_t)(((uint64_t)(uint32_t)thread_views << 32) | (uint64_t)(uint32_t)lock_views);
}

/* the id of the running thread (1 for the main thread; every context runs on a thread with a fresh id) */
uint32_t oofrt_thread_id(void);

/* The ownership word of a local variable (a *frame root*). Frames are ownership roots: an owner stored in a frame
 * (reached through a link into it) gets no parent (and becomes a root), and the ancestor walk of `O` stops at a
 * frame. */
#define OOFRT_FRAME_ROOT ((oofrt_header *)1)

#ifdef OOFRT_HEADERS
/* A link that may be counted: the address of the target and the header of the root containing it.
 * `root` is NULL for links into roots that carry no header. (With the table a link is the address alone.) */
typedef struct oofrt_link {
    void *ptr;
    oofrt_header *root;
} oofrt_link;

/* initial header of a local variable that carries one */
#define OOFRT_FRAME_HEADER ((oofrt_frame_header){{[OOFRT_OWNER] = 1}})
/* initial header of a shared-mutable local variable: unlocked */
#define OOFRT_SMU_FRAME_HEADER ((oofrt_frame_header){{[OOFRT_VIEWS] = OOFRT_SMU_UNLOCKED, [OOFRT_OWNER] = 1}})
/* initial header of a shared-mutable global variable (globals are no ownership roots of any frame) */
#define OOFRT_SMU_GLOBAL_HEADER {{[OOFRT_VIEWS] = OOFRT_SMU_UNLOCKED}}
#else
/* A variable that is a root (a local, or a shared-mutable global) is registered at `start`, a multiple of 16, for as
 * long as it exists: `oofrt_variable_enter` gives its `size` bytes the initial metadata of a variable — unlocked if it is
 * shared-mutable, a frame root if it is a local — and `oofrt_root_leave` ends it. Entering it again resets it. */
static inline void oofrt_variable_enter(void *start, size_t size, bool smu, bool local) {
    oofrt_root_enter(start, size);
    oofrt_header *h = (oofrt_header *)start;
    if (smu || oofrt_column(&oofrt_leaf_of(h)->views)) {
        *oofrt_views_of(h) = smu ? (int64_t)OOFRT_SMU_UNLOCKED : 0;
    }
    if (local || oofrt_column(&oofrt_leaf_of(h)->owners)) {
        oofrt_set_owner(h, local ? OOFRT_FRAME_ROOT : NULL);
    }
}
#endif

/* --------------------------------------------------------------------------------------------- */
/* stack                                                                                         */
/* --------------------------------------------------------------------------------------------- */

/* The stack checks `P` (book: `hbc/stack.md`). The compiler bounds the stack every piece of code needs between two
 * checks; the largest such need is the *reserve*. A check passes if at least the reserve remains below the frame of
 * the checking function, so the code after a passing check cannot leave the stack before it reaches the next check.
 *
 * `oofrt_stack_limit` is the lowest address a checking function's frame may start at: the low end of the thread's
 * stack plus the reserve. It is set by the first stack check of a thread (nothing runs before `main` or when a
 * thread starts): until then it is `UINTPTR_MAX`, so that the first check takes the slow path; it is 0 where the
 * port does not know the stack (the checks then pass). The reserve is computed after code generation, from the
 * frame sizes and the call graph of the generated code; every build links a unit that defines it (the computed
 * reserve, else `OOFRT_STACK_DEFAULT_RESERVE`). The runtime only declares it: a definition in this unit — even a
 * weak one that the build overrides — would let GCC fold its initializer into the reads here, so that the runtime
 * kept the default whatever reserve the build computed. */
extern OOFPORT_TLS uintptr_t oofrt_stack_limit;
/* bytes that must remain below the frame of a function whose stack check passes */
extern const size_t oofrt_stack_reserve;
/* the reserve where the build computed none: enough for the runtime's own failure path and deep call chains */
#define OOFRT_STACK_DEFAULT_RESERVE ((size_t)64 * 1024)

/* the slow path of the stack check of the site, in a function whose frame is at `frame`: sets the limit of the
 * thread at its first check, else (or if the check fails then as well) panics */
void oofrt_stack_slow(uintptr_t frame, const oofrt_site *site);

/* P before a call that enters a recursion whose depth a cursor measure bounds by the input (book: `hbc/stack.md`,
 * "Measures over fields"): below `frame`, the frame of the calling function, the stack holds `len - pos + 1` rounds of
 * the recursion (one round if `pos > len`) of `budget[0]` bytes each, `budget[1]` bytes for the caller and what the
 * recursion calls, and the reserve; otherwise panics. The budget is computed after code generation like the reserve
 * (read through the pointer: the build replaces a weak default). */
void oofrt_stack_need(uintptr_t frame, uint64_t len, uint64_t pos, const size_t *budget, const oofrt_site *site);

/* P: at least the reserve remains below the frame of the function that contains the check. A macro: the frame
 * must be that of the function, never the one of an inlined helper's caller's caller. */
#define OOFRT_STACK_CHECK(site) \
    do { \
        uintptr_t oof_frame = (uintptr_t)__builtin_frame_address(0); \
        if (__builtin_expect(oof_frame < oofrt_stack_limit, 0)) { \
            oofrt_stack_slow(oof_frame, site); \
        } \
    } while (0)
/* --------------------------------------------------------------------------------------------- */
/* allocation                                                                                    */
/* --------------------------------------------------------------------------------------------- */

#ifdef OOFRT_HEADERS

/* Exposed objects (book: `unsafe.md`, "Links created from raw pointers"). A raw pointer is a plain address, so a
 * link that unsafe code creates from one (`&*p`) cannot copy the root of the link the pointer was made from.
 * Converting a link with a root to a raw pointer therefore *exposes* its target: the registry records the address
 * range of the target with the root containing it (one range per root, the hull of all its exposed objects, which
 * stays inside the root's storage). A link created from a raw pointer counts against the root whose range contains
 * its address; an address outside every range (memory of C, or never converted) gives an uncounted link. A root
 * leaves the registry when its storage ends (freed, relocated, or the end of the function for a local), before the
 * memory can be reused, so no range names a dead root.
 *
 * Only headers need the registry: the table finds the root of any address (`oofrt_root_at`). */

/* number of exposed roots: everything below costs one load when nothing is exposed */
extern size_t oofrt_exposed_roots;
/* records the object at `addr` of `size` bytes, contained in `root` (NULL: nothing to record) */
void oofrt_expose(const void *addr, size_t size, oofrt_header *root);
/* the root of the exposed object containing `addr`, or NULL */
oofrt_header *oofrt_exposed_root_slow(const void *addr);
static inline oofrt_header *oofrt_exposed_root(const void *addr) {
    return __atomic_load_n(&oofrt_exposed_roots, __ATOMIC_RELAXED) ? oofrt_exposed_root_slow(addr) : NULL;
}
/* the storage of `root`, which starts at `payload`, ends: it leaves the registry */
void oofrt_forget_slow(const void *payload, oofrt_header *root);
static inline void oofrt_forget(const void *payload, oofrt_header *root) {
    if (__atomic_load_n(&oofrt_exposed_roots, __ATOMIC_RELAXED)) {
        oofrt_forget_slow(payload, root);
    }
}

/* The size of a header of `header_words` fields in front of a payload aligned to `align`. malloc-compatible
 * alignment is all the allocation functions provide, so a header of an odd number of words cannot precede a 16-byte
 * aligned payload (no type the compiler generates needs that). */
static inline size_t oofrt_header_size(unsigned header_words, size_t align) {
    if (align > 16 || (align > 8 && header_words % 2 != 0)) {
        oofrt_panic("over-aligned allocations are not supported", "<runtime>", 0, 0);
    }
    return header_words * sizeof(uint64_t);
}

/* allocates a root with a zeroed header of `header_words` fields (0: none); returns the payload address. Inline:
 * the layout is a constant at every allocation site. */
static inline void *oofrt_alloc(size_t size, size_t align, unsigned header_words) {
    size_t header = oofrt_header_size(header_words, align);
    size_t total = header + (size ? size : 1);
    /* a header starts zeroed; without one nothing needs to be */
    char *block = oofrt_check_oom(header ? oofport_zalloc(total) : oofport_alloc(total));
    return block + header;
}

/* frees a root allocated with oofrt_alloc and the same `header_words` (no checks: they are separate operations) */
static inline void oofrt_free(void *payload, unsigned header_words) {
    if (payload) {
        char *block = (char *)payload - header_words * sizeof(uint64_t);
        if (header_words) {
            oofrt_forget(payload, (oofrt_header *)block);
        }
        oofport_free(block);
    }
}

#else

/* The size of the block of a root of `size` bytes aligned to `align`. A root with metadata (`header_words` > 0) is
 * registered in the table and so must not share a granule with another root: malloc aligns blocks of at least 16
 * bytes to 16. */
static inline size_t oofrt_block_size(size_t size, size_t align, unsigned header_words) {
    _Static_assert(OOFPORT_MALLOC_ALIGN >= OOFRT_GRANULE, "malloc must align roots to granules");
    if (align > OOFRT_GRANULE) {
        oofrt_panic("over-aligned allocations are not supported", "<runtime>", 0, 0);
    }
    size_t least = header_words ? OOFRT_GRANULE : 1;
    return size > least ? size : least;
}

/* allocates a root of exactly the layout of its type; with metadata if `header_words` > 0 (zero to begin with) */
static inline void *oofrt_alloc(size_t size, size_t align, unsigned header_words) {
    void *payload = oofrt_check_oom(oofport_alloc(oofrt_block_size(size, align, header_words)));
    if (header_words) {
        oofrt_root_enter(payload, size);
    }
    return payload;
}

/* frees a root allocated with oofrt_alloc and the same `header_words` (no checks: they are separate operations) */
static inline void oofrt_free(void *payload, unsigned header_words) {
    if (payload) {
        if (header_words) {
            oofrt_root_leave(payload);
        }
        oofport_free(payload);
    }
}

/* allocates a start root: a root with a link count and nothing else, into which no counted link points except to its
 * first byte (hybrid borrow checking decides this per type). It is not registered in the bitmaps of the table. */
static inline void *oofrt_alloc_start(size_t size, size_t align) {
    void *payload = oofrt_check_oom(oofport_alloc(oofrt_block_size(size, align, 1)));
    oofrt_start_enter(payload);
    return payload;
}

/* frees a root allocated with oofrt_alloc_start */
static inline void oofrt_free_start(void *payload) {
    if (payload) {
        oofrt_start_leave(payload);
        oofport_free(payload);
    }
}

/* the blocks of `sal.heap` as roots (oofrt.c, "Heap blocks") */
void *oofrt_block_alloc(size_t size, size_t value);
void *oofrt_block_resize(void *p, size_t size, size_t value);
void oofrt_block_free(void *p);

#endif

/* --------------------------------------------------------------------------------------------- */
/* destruction work list                                                                         */
/* --------------------------------------------------------------------------------------------- */

/* Destroying a recursive structure (a list, a tree) takes stack space independent of its depth (book:
 * `hbc/destruction.md`, "Stack usage"): the destruction glue of a recursive type does not destroy the values it reaches
 * through owners and growable arrays in nested calls, it pushes them onto a per-thread work list instead, and the
 * outermost glue call drains the list down to the mark it took on entry. Nested destructions (in destructors) take
 * marks of their own above the pending items. The first items fit into thread-local storage; more grow a heap
 * block (allocation failure panics), which is released when the list is empty again. */
typedef void (*oofrt_work_fn)(void *p, uintptr_t aux, const oofrt_site *site);

/* A deferred call `run(p, aux, site)`. */
typedef struct oofrt_work {
    oofrt_work_fn run;
    void *p;
    uintptr_t aux;
    const oofrt_site *site;
} oofrt_work;

/* The work list of the running thread; `items` is NULL until the first push, then the inline array or a heap block.
 * Pushing and taking marks are inline (they run once per destroyed node); growing and running the items are not. */
typedef struct oofrt_work_list {
    oofrt_work *items;
    size_t len;
    size_t cap;
} oofrt_work_list;

extern OOFPORT_TLS oofrt_work_list oofrt_works;

/* makes room for one more item (allocation failure panics) */
void oofrt_work_grow(void);
/* runs the most recently pushed item until the list is back at `mark`, then releases a heap block if the list is
 * empty; the only place that calls work items (through a pointer) */
void oofrt_work_run(size_t mark);

/* the current height of the work list */
static inline size_t oofrt_work_mark(void) {
    return oofrt_works.len;
}

/* defers `run(p, aux, site)` */
static inline void oofrt_work_push(oofrt_work_fn run, void *p, uintptr_t aux, const oofrt_site *site) {
    if (__builtin_expect(oofrt_works.len == oofrt_works.cap, 0)) {
        oofrt_work_grow();
    }
    oofrt_works.items[oofrt_works.len++] = (oofrt_work){run, p, aux, site};
}

/* runs the pending items until the list is back at `mark` (items may push further items). Most entries of recursive
 * glue push nothing (an empty owner), so the call is skipped then: the list is exactly as the last run left it. */
static inline void oofrt_work_drain(size_t mark) {
    if (oofrt_works.len > mark) {
        oofrt_work_run(mark);
    }
}

/* --------------------------------------------------------------------------------------------- */
/* hybrid borrow checking                                                                        */
/* --------------------------------------------------------------------------------------------- */

/* l: retain / release the contribution of a link to the root containing its target (NULL: a root without metadata,
 * the link is not counted) */
static inline void oofrt_retain(oofrt_header *root) {
    if (root) {
        OOFRT_LINK_COUNT();
        oofrt_count_up(root);
    }
}

static inline void oofrt_release(oofrt_header *root) {
    if (root) {
        OOFRT_LINK_COUNT();
        oofrt_count_down(root);
    }
}

/* l on a root that several threads may access */
static inline void oofrt_retain_atomic(oofrt_header *root) {
    if (root) {
        OOFRT_LINK_COUNT();
        oofrt_count_up_atomic(root);
    }
}

static inline void oofrt_release_atomic(oofrt_header *root) {
    if (root) {
        OOFRT_LINK_COUNT();
        oofrt_count_down_atomic(root);
    }
}

#ifndef OOFRT_HEADERS
/* l for a link given by the address of its target (NULL: no link): `oofrt_retain(oofrt_root_at(addr))` and so on,
 * with one walk through the table instead of two. Always inlined: the tests of `none` and of the pin of a pinned
 * window (`oofrt_pinned`) are compares at the update, only the update of the table may be a call. */
static inline __attribute__((always_inline)) void oofrt_retain_at(const void *addr) {
    if (addr && !oofrt_pinned(addr, 1)) {
        oofrt_count_at(addr, 1, false);
    }
}
static inline __attribute__((always_inline)) void oofrt_release_at(const void *addr) {
    if (addr && !oofrt_pinned(addr, -1)) {
        oofrt_count_at(addr, -1, false);
    }
}
/* l for a link that is NULL or points to the first byte of a live start root (`oofrt_count_start`) */
static inline __attribute__((always_inline)) void oofrt_retain_start(const void *addr) {
    if (addr && !oofrt_pinned(addr, 1)) {
        oofrt_count_start(addr, 1);
    }
}
static inline __attribute__((always_inline)) void oofrt_release_start(const void *addr) {
    if (addr && !oofrt_pinned(addr, -1)) {
        oofrt_count_start(addr, -1);
    }
}
static inline void oofrt_retain_at_atomic(const void *addr) { oofrt_count_at(addr, 1, true); }
static inline void oofrt_release_at_atomic(const void *addr) { oofrt_count_at(addr, -1, true); }
#endif

/* L / R: no counted link may point into the root */
static inline void oofrt_check_unlinked(oofrt_header *root, const oofrt_site *site) {
    if (root && oofrt_count(root) != 0) {
        oofrt_fail(site, "the object is destroyed or relocated while links to it still exist");
    }
}

static inline void oofrt_check_unlinked_atomic(oofrt_header *root, const oofrt_site *site) {
    if (root && oofrt_count_atomic(root) != 0) {
        oofrt_fail(site, "the object is destroyed or relocated while links to it still exist");
    }
}

/* The tally of a destruction group (book: `hbc/destruction.md`, "`sync` objects"): the roots of the counted links to
 * `sync` objects the group stores outside of `sync` objects, recorded before the group's precheck, which allows
 * exactly these links into its `sync` objects; emptied before the destructors of the group run. Up to
 * OOFRT_TALLY_INLINE roots are kept without allocating. */
typedef struct oofrt_tally {
    oofrt_header **roots;
    size_t len;
    size_t cap;
} oofrt_tally;

extern OOFPORT_TLS oofrt_tally oofrt_group_tally;

/* records a link into `root` (NULL: none) */
void oofrt_tally_link(oofrt_header *root);
/* empties the tally */
void oofrt_tally_end(void);

/* the links into `root` the tally recorded */
static inline uint64_t oofrt_tallied(oofrt_header *root) {
    uint64_t n = 0;
    for (size_t i = 0; i < oofrt_group_tally.len; i++) {
        n += oofrt_group_tally.roots[i] == root;
    }
    return n;
}

/* L before the destructors of a `sync` object's parts run: no counted links but those of the group's tally */
static inline void oofrt_precheck_unlinked(oofrt_header *root, const oofrt_site *site) {
    if (root && oofrt_count(root) != oofrt_tallied(root)) {
        oofrt_fail(site, "the object is destroyed or relocated while links to it still exist");
    }
}

static inline void oofrt_precheck_unlinked_atomic(oofrt_header *root, const oofrt_site *site) {
    if (root && oofrt_count_atomic(root) != oofrt_tallied(root)) {
        oofrt_fail(site, "the object is destroyed or relocated while links to it still exist");
    }
}

/* the test of `unlinked(p)` for a place reached through a counted link (D130): that link is the access path itself,
 * so up to `path` links may point into the root */
static inline void oofrt_check_linked_at_most(oofrt_header *root, uint64_t path, const oofrt_site *site) {
    if (root && oofrt_count(root) > path) {
        oofrt_fail(site, "the object is destroyed or relocated while links to it still exist");
    }
}

static inline void oofrt_check_linked_at_most_atomic(oofrt_header *root, uint64_t path, const oofrt_site *site) {
    if (root && oofrt_count_atomic(root) > path) {
        oofrt_fail(site, "the object is destroyed or relocated while links to it still exist");
    }
}

static inline int64_t oofrt_load_views(oofrt_header *root, bool atomic) {
    return atomic ? __atomic_load_n(oofrt_views_of(root), __ATOMIC_RELAXED) : *oofrt_views_of(root);
}

/* a: held views of `lock` blocks */
void oofrt_enter_view(oofrt_header *root, bool exclusive, bool atomic, const oofrt_site *site);
void oofrt_exit_view(oofrt_header *root, bool exclusive, bool atomic);

/* The view that a guard holds of a part of a root, the matched value, while it links into it. It counts as a shared view of
 * the root, and the thread lists it with its range, innermost first: what goes beside it does not conflict. */
typedef struct oofrt_part_view {
    struct oofrt_part_view *outer;
    oofrt_header *root;
    uintptr_t start;
    size_t size;
} oofrt_part_view;

/* `view` is storage of the caller until the matching `oofrt_exit_part`. The views end in the reverse order. */
void oofrt_enter_part(oofrt_part_view *view, oofrt_header *root, bool atomic, const void *start, size_t size,
                      const oofrt_site *site);
void oofrt_exit_part(oofrt_header *root, bool atomic);
/* `oofrt_enter_view` of an exclusive view on the `size` bytes at `start` in the root */
void oofrt_enter_view_of_part(oofrt_header *root, bool atomic, const void *start, size_t size, const oofrt_site *site);
/* `oofrt_check_access_beside` of a write to the `size` bytes at `start` (SIZE_MAX: not known) */
void oofrt_check_write_of_part(oofrt_header *root, bool lent, uint32_t own, bool atomic, const void *start, size_t size,
                               const oofrt_site *site);

/* Why an access to a root with the view state `views` by the running thread conflicts (NULL: it does not). */
const char *oofrt_access_conflict(int64_t views, bool write);

/* A: an access conflicting with a held view or a context's view (the lock of `sync` storage is not checked) */
static inline void oofrt_check_access(oofrt_header *root, bool write, bool atomic, const oofrt_site *site) {
    if (root) {
        int64_t views = oofrt_load_views(root, atomic);
        const char *why = views ? oofrt_access_conflict(views, write) : NULL;
        if (why) {
            oofrt_fail(site, why);
        }
    }
}

/* A through a link that may be lent by the holder of a held view (D193, book: `hbc/links-views.md`, "Lending the
 * binding"): if `lent`, every lock view that can be held on the root along with the holder's is the holder's own or
 * does not conflict with the access (a conflicting one fails when it is registered), so only the views of contexts
 * are checked. `lent` is a constant, or the lending flag a caller passed with the parameter the link comes from. */
static inline void oofrt_check_access_lent(oofrt_header *root, bool write, bool lent, bool atomic,
                                           const oofrt_site *site) {
    if (root) {
        int64_t views = oofrt_load_views(root, atomic);
        if (lent) {
            views = oofrt_views(0, oofrt_thread_views(views));
        }
        const char *why = views ? oofrt_access_conflict(views, write) : NULL;
        if (why) {
            oofrt_fail(site, why);
        }
    }
}

/* A beside `own` shared views on the root that arms of the accessing function hold on other fields: only the other views
 * are checked (none of `lock` blocks and arms if `lent`, see above) */
static inline void oofrt_check_access_beside(oofrt_header *root, bool write, bool lent, uint32_t own, bool atomic,
                                             const oofrt_site *site) {
    if (root) {
        int64_t views = oofrt_load_views(root, atomic);
        int32_t lock = lent ? 0 : oofrt_lock_views(views) - (int32_t)own;
        views = oofrt_views(lock, oofrt_thread_views(views));
        const char *why = views ? oofrt_access_conflict(views, write) : NULL;
        if (why) {
            oofrt_fail(site, why);
        }
    }
}

/* --------------------------------------------------------------------------------------------- */
/* concurrency (book: `concurrency.md`)                                                          */
/* --------------------------------------------------------------------------------------------- */

/* a shared-mutable heap object: its header starts unlocked */
static inline void oofrt_init_smu(void *payload) {
    *oofrt_views_of(oofrt_header_of(payload)) = (int64_t)OOFRT_SMU_UNLOCKED;
}

/* The lock order (D142, book: `concurrency.md`, "Nested locks"): a thread acquires locks only in increasing order of
 * their keys (level, root address), which rules out deadlocks between `lock` blocks. The compiler gives every
 * shared-mutable global a level; all other shared-mutable storage has the level OOFRT_LEVEL_UNNAMED. */
#define OOFRT_LEVEL_UNNAMED UINT32_MAX
/* the number of `lock` blocks a thread can be inside of at the same time */
#define OOFRT_MAX_HELD 64

/* The mode in which a `lock` block holds the reader-writer lock of a shared-mutable root: shared with other readers,
 * exclusively, or as a *frame* (D142): a read lock whose block writes parts of the storage through inner locks
 * (`oofrt_inner_*`). Frames share the lock with frames, never with readers, which read the storage directly. */
typedef uint8_t oofrt_lock_mode;
#define OOFRT_LOCK_READ 0
#define OOFRT_LOCK_WRITE 1
#define OOFRT_LOCK_FRAME 2

/* K: acquires the reader-writer locks of the shared-mutable roots `roots[0..n]` in the modes `modes[0..n]` with the
 * levels `levels[0..n]`, all together, in the lock order; waits while another thread holds a conflicting lock. A
 * root locked twice is locked once (in the stronger mode). The locks are fair: waiting threads get a lock in the
 * order in which they arrived, so neither readers nor writers starve. Acquiring a lock is not a cancellation point:
 * a cancelled context that waits for a lock takes it. */
void oofrt_lock(oofrt_header **roots, const oofrt_lock_mode *modes, size_t n, const uint32_t *levels,
                const oofrt_site *site);
/* releases the locks acquired by `oofrt_lock` with the same roots and modes */
void oofrt_unlock(oofrt_header **roots, const oofrt_lock_mode *modes, size_t n);
/* `oofrt_lock` / `oofrt_unlock` for a single root */
void oofrt_lock1(oofrt_header *root, oofrt_lock_mode mode, uint32_t level, const oofrt_site *site);
void oofrt_unlock1(oofrt_header *root, oofrt_lock_mode mode);
/* Inner locks (D142): places inside a shared-mutable root locked under a frame lock on it (`OOFRT_LOCK_FRAME`), in
 * the side table of the root (`root`: the address of its storage). A place is a byte range with its depth in the
 * root's ownership tree. A block of inner locks runs
 *
 *     oofrt_inner_mark(..)...; oofrt_inner_lock(..); <body> oofrt_inner_exit(root);
 *
 * where the marks are the intention marks on the places the block navigates through to reach its targets (taken
 * one at a time, before reading them), and `oofrt_inner_lock` acquires all targets together. Both wait while
 * another thread holds a conflicting entry. `oofrt_inner_lock` opens the block and `oofrt_inner_exit` ends the innermost
 * open one of the thread: it releases what that block acquired, and nothing of the blocks around it. */
#define OOFRT_INNER_IS 0
#define OOFRT_INNER_IX 1
#define OOFRT_INNER_S 2
#define OOFRT_INNER_X 3
void oofrt_inner_mark(const void *root, const void *addr, size_t size, uint32_t depth, bool write);
void oofrt_inner_lock(const void *root, size_t n, void *const *addrs, const size_t *sizes, const uint32_t *depths,
                      const uint8_t *modes, const oofrt_site *site);
void oofrt_inner_exit(const void *root);
/* a `lock` block whose locks were erased at compile time (no other thread can contend for them) still counts as a
 * held lock while a deadlock check of the program remains */
void oofrt_hold(void);
void oofrt_unhold(void);
/* an erased target of the innermost `lock` block keeps its place in the lock order: the block holds the locks up to
 * the key of `root` (with the level `level`) too */
void oofrt_hold_key(uint32_t level, oofrt_header *root);

/* D: the running thread is about to wait for a context (join, cancel) and must not hold a lock */
void oofrt_check_no_locks(const oofrt_site *site);
/* D: the running thread is about to acquire the lock of `root` with the level `level`, which must come after every
 * lock it holds in the lock order */
void oofrt_check_lock_order(uint32_t level, oofrt_header *root, const oofrt_site *site);
/* D: the running thread is about to take locks inside the storage of `root`, which it holds as a frame: `root` must be the
 * last lock it holds in the lock order */
void oofrt_check_opened_root(oofrt_header *root, const oofrt_site *site);
/* D: the running thread is about to take locks inside `opened` while it holds `beside`, two places in one piece of the
 * same storage: `opened` must come after `beside` (two places without bytes at one address have no order: this fails) */
void oofrt_check_opened_element(const void *opened, const void *beside, const oofrt_site *site);
/* A: two targets of a `lock` block, of which at least one is not only read, must be different roots: a root named
 * twice is locked once, and the block's bindings would alias */
void oofrt_check_distinct_locks(oofrt_header *a, oofrt_header *b, const oofrt_site *site);

/* A context (book: `concurrency.md`, "Context blocks") runs `run(env)` on a thread of its own; `result` points to
 * where `run` stores the context's value. `env` is allocated with `oofrt_env_alloc` and freed with the task. */
typedef struct oofrt_task oofrt_task;
void *oofrt_env_alloc(size_t size);
oofrt_task *oofrt_task_new(void (*run)(void *env), void *env, void *result);
/* a: the task holds a view on `root` (exclusive: only its thread may access the root) until it is joined */
void oofrt_task_view(oofrt_task *task, oofrt_header *root, bool exclusive, const oofrt_site *site);
/* the thread of the task gets a stack for `*bytes` of frames of the program (0: the default size of the system),
 * plus what the thread itself needs outside of them. A pointer: `bytes` is the bound of the context, a constant with
 * a weak default in the generated code that the bound the build computed overrides at link time; read here, in
 * another unit, the read sees the linked value (GCC folds the initializer of a weak constant into reads in its own
 * unit). */
void oofrt_task_stack(oofrt_task *task, const size_t *bytes);
void oofrt_task_start(oofrt_task *task);
/* Executors (D232, `std.thread`): `oofrt_executor_new(1, true)` is a `thread::serial()` (one thread, tasks in order),
 * `oofrt_executor_new(n, false)` a `thread::pool(n)` (n threads, one FIFO queue; panics for n = 0). Releasing the
 * handle never blocks: the threads finish the queued tasks and end. `oofrt_task_submit` queues the task instead of
 * starting a thread for it; its join claims it if it has not started (pools only) and runs it on a thread of its own,
 * and a task of a serial executor holds the executor like a lock (it must not wait, D45). */
void *oofrt_executor_new(size_t threads, bool serial);
void oofrt_executor_release(void *executor);
void oofrt_task_submit(oofrt_task *task, void *executor);
/* Sets the floating point mode of the running thread: rounding to nearest, subnormal numbers as they are. The compiler
 * computes operations with constant arguments in this mode, so the others must run in it as well, but a library can
 * change it before `main` starts (`crtfastmath.o`), and a thread inherits it. The first thing the generated `main` and
 * every thread of the runtime do. */
void oofrt_float_mode(void);
/* the functions every task runs when it starts and before it ends, on whichever thread runs it: they initialize and
 * destroy its `@tls` globals (port contract: every task starts with fresh thread-local globals). Set by the generated
 * `main` before the first task starts. */
void oofrt_thread_hooks(void (*start)(void), void (*end)(void));
/* waits for the task and releases its views; the result is then at `oofrt_task_result` until `oofrt_task_free`.
 * A join is a cancellation point: while a cancelled context joins a task, the task counts as cancelled too (and so do
 * the tasks it joins), and the join still waits for it to finish. */
void oofrt_task_join(oofrt_task *task);
/* requests cancellation (`thread::cancelled()` returns true in the task from then on), then joins */
void oofrt_task_cancel(oofrt_task *task);
void *oofrt_task_result(oofrt_task *task);
void oofrt_task_free(oofrt_task *task);
/* `thread::cancelled()`: whether the task running on this thread has been cancelled, or is joined by a context
 * that has been cancelled (false on the main thread) */
bool oofrt_cancelled(void);

/* T: isolation of a value used by a context (book: `concurrency.md`, "Isolation"), or of a value that moves into
 * shared-mutable storage (no `self`; such a value stores no links to other storage). The generated glue reports every
 * heap root of the value's ownership subtree (`oofrt_iso_root`) and the root of every link stored in it
 * (`oofrt_iso_link`); `oofrt_iso_finish` then checks that no counted link from outside points into a heap root of
 * the subtree and that no stored link points outside of it, except into shared-mutable storage, into `self` (the
 * frame root of a value used by link, which the context's view protects) and links without root (static data).
 * Links from outside are not counted while running tasks hold shared views on `self` (see `oofrt_iso_finish`). */
typedef struct oofrt_iso {
    oofrt_header *self;
    oofrt_header **roots;
    size_t nroots, cap_roots;
    oofrt_header **links;
    size_t nlinks, cap_links;
} oofrt_iso;
void oofrt_iso_root(oofrt_iso *iso, oofrt_header *root);
void oofrt_iso_link(oofrt_iso *iso, oofrt_header *root);
void oofrt_iso_finish(oofrt_iso *iso, const oofrt_site *site);

/* Element storage of growable arrays (book: `hbc/ownership-forest.md`, "Ownership parents"). The storage is a root
 * of its own, but it is relocated when the array grows, so no object uses it as its parent: owners stored in the
 * elements belong to the root holding the array's handle (the *holder*). The storage header itself records the
 * holder (parent representation) or the root of the holder's tree (label representation), tagged with
 * OOFRT_STORAGE_TAG, so that an ownership check whose destination lies in the storage (reached through a link into
 * an element) continues at the holder. NULL (tagged): the holder is a frame or a global. */
#define OOFRT_STORAGE_TAG ((uintptr_t)2)

static inline bool oofrt_is_storage(oofrt_header *h) {
    return ((uintptr_t)oofrt_owner_of(h) & OOFRT_STORAGE_TAG) != 0;
}

static inline oofrt_header *oofrt_tag_storage(oofrt_header *p) {
    return (oofrt_header *)((uintptr_t)p | OOFRT_STORAGE_TAG);
}

static inline oofrt_header *oofrt_untag_storage(oofrt_header *p) {
    return (oofrt_header *)((uintptr_t)p & ~OOFRT_STORAGE_TAG);
}

/* Measurement hooks of the ownership forest, no-ops unless defined before this header is included (tooling counts with
 * them, through a wrapper of clang in `OOFC_CLANG` that adds `-include`): OOFRT_OWNERSHIP_CHECK once per executed
 * ownership check (`O`; the generated code calls it), OOFRT_OWNERSHIP_STEP once per step of its walk (per ancestor
 * visited with ownership parents, per object relabelled with root labels, per root visited by a descent),
 * OOFRT_OWNERSHIP_UPDATE once per object whose parent or root label a bookkeeping operation (`o`) writes. */
#ifndef OOFRT_OWNERSHIP_CHECK
#define OOFRT_OWNERSHIP_CHECK() ((void)0)
#endif
#ifndef OOFRT_OWNERSHIP_STEP
#define OOFRT_OWNERSHIP_STEP() ((void)0)
#endif
#ifndef OOFRT_OWNERSHIP_UPDATE
#define OOFRT_OWNERSHIP_UPDATE() ((void)0)
#endif

/* The ownership parent an owner stored in the root `container` gets: none for frames and globals (NULL or a frame
 * header), the holder for element storage, the container itself otherwise. */
static inline oofrt_header *oofrt_owning_root(oofrt_header *container) {
    oofrt_header *owner = container ? oofrt_owner_of(container) : OOFRT_FRAME_ROOT;
    if (owner == OOFRT_FRAME_ROOT) {
        return NULL;
    }
    return (uintptr_t)owner & OOFRT_STORAGE_TAG ? oofrt_untag_storage(owner) : container;
}

/* o: ownership parent; `parent` is the header of the root containing the owner (NULL for globals and frames
 * without a header; frame headers are mapped to NULL as well, element storage to its holder) */
static inline void oofrt_set_parent(oofrt_header *child, oofrt_header *parent) {
    if (child) {
        OOFRT_OWNERSHIP_UPDATE();
        oofrt_set_owner(child, oofrt_owning_root(parent));
    }
}

/* o for the element storage `storage` of an array whose handle has been stored into the root `container` */
static inline void oofrt_set_storage_parent(oofrt_header *storage, oofrt_header *container) {
    OOFRT_OWNERSHIP_UPDATE();
    oofrt_set_owner(storage, oofrt_tag_storage(oofrt_owning_root(container)));
}

/* O: `owned` must not be `destination` or one of its ownership ancestors */
void oofrt_check_not_ancestor(oofrt_header *owned, oofrt_header *destination, const oofrt_site *site);

/* Descent (`--ownership-repr=descent`, `interleaved`). An `O` check lowered as a descent visits the heap roots the
 * moved value owns, transitively, and fails if the destination lies inside one of them. It reads no header. The
 * traversal is type-specific; the compiler generates it (`oof_within_S_N`) and calls this function per root: the
 * address `destination` must not lie in the `size` bytes of storage at `storage` (size 0: a root whose type cannot
 * contain the destination, visited for the roots it owns). */
static inline void oofrt_check_outside(const void *storage, size_t size, uintptr_t destination,
                                       const oofrt_site *site) {
    OOFRT_OWNERSHIP_STEP();
    if (destination - (uintptr_t)storage < size) {
        oofrt_fail(site, "moving the owner here would make the object own itself");
    }
}

/* a descent that gives up after a number of visits (the interleaved walk) */
typedef struct oofrt_descent {
    uintptr_t destination;
    uint64_t budget; /* visits left */
    const oofrt_site *site;
    /* the budget ran out: the parts of the descent still on the work list stop at once */
    bool exhausted;
} oofrt_descent;

/* one root visited by a bounded descent, see oofrt_check_outside; returns true if the budget is used up: the
 * descent stops without a result */
static inline bool oofrt_descent_visit(oofrt_descent *walk, const void *storage, size_t size) {
    if (walk->budget == 0) {
        return true;
    }
    walk->budget -= 1;
    oofrt_check_outside(storage, size, walk->destination, walk->site);
    return false;
}

/* generated bounded descent of everything a value owns; returns true if the budget ran out */
typedef bool (*oofrt_descend_fn)(void *value, oofrt_descent *walk);

/* the budget of the first round of an interleaved walk */
#define OOFRT_INTERLEAVE_BUDGET 8

/* O, interleaved: the heap object `object` (header `owned`, `size` bytes, 0 if the destination cannot lie in an
 * object of its type) is about to be installed at the address `destination` inside the root `destination_root`. Fails
 * if the destination lies inside the object or a root it owns. Two exact tests run in turn with doubling budgets, and
 * the first to finish decides: the walk up the ownership parents from `destination_root` (looking for `owned`) and
 * the descent `below` of the roots the object owns (NULL: it owns none that can contain the destination). The cost
 * is O(min(depth of the destination, size of the subtree of the object)). */
void oofrt_check_interleaved(oofrt_header *owned, void *object, size_t size, oofrt_descend_fn below,
                             oofrt_header *destination_root, uintptr_t destination, const oofrt_site *site);

/* Root labels (`--ownership-repr=label`). Invariant: the `root` field of every object whose label some remaining `O`
 * check may read is the header of the root of its ownership tree, or NULL if the object is a root itself. Relabelling
 * the objects below an object is type-specific; the compiler generates that traversal (`oof_relabel_N`). */

/* the root of the ownership tree containing the heap object `h` */
static inline oofrt_header *oofrt_root_of(oofrt_header *h) {
    return oofrt_owner_of(h) ? oofrt_owner_of(h) : h;
}

/* The root of the tree an owner stored in the root `container` belongs to: none for frames and globals, the
 * holder's root for element storage. */
static inline oofrt_header *oofrt_container_root(oofrt_header *container) {
    oofrt_header *owner = container ? oofrt_owner_of(container) : OOFRT_FRAME_ROOT;
    if (owner == OOFRT_FRAME_ROOT) {
        return NULL;
    }
    if ((uintptr_t)owner & OOFRT_STORAGE_TAG) {
        return oofrt_untag_storage(owner);
    }
    return owner ? owner : container;
}

/* o for the element storage `storage` of an array whose handle has been stored into the root `container` */
static inline void oofrt_set_storage_root(oofrt_header *storage, oofrt_header *container) {
    OOFRT_OWNERSHIP_UPDATE();
    oofrt_set_owner(storage, oofrt_tag_storage(oofrt_container_root(container)));
}

/* o: `child` has been stored into the root `container` (NULL or a frame: `child` becomes an ownership root). Updates
 * the label of `child` and returns the root its descendants must be relabelled with, or NULL if the root of the moved
 * subtree did not change (then the descendants' labels are still valid). */
static inline oofrt_header *oofrt_set_root(oofrt_header *child, oofrt_header *container) {
    OOFRT_OWNERSHIP_UPDATE();
    oofrt_header *root = oofrt_container_root(container);
    oofrt_header *target = root ? root : child;
    if (oofrt_root_of(child) == target) {
        return NULL;
    }
    oofrt_set_owner(child, root);
    return target;
}

/* O: `owned`, an ownership root, must not be the root of `destination`'s tree (then `destination` would lie in the
 * subtree of `owned`). Frames and roots without header cannot be owned. */
static inline void oofrt_check_not_root(oofrt_header *owned, oofrt_header *destination, const oofrt_site *site) {
    if (destination && (destination == owned || oofrt_container_root(destination) == owned)) {
        oofrt_fail(site, "moving the owner here would make the object own itself");
    }
}

/* the test of `owns` (O as a test): fails if `owned`, an object or element storage owned by the value, is `h` */
static inline void oofrt_check_not_same(oofrt_header *owned, oofrt_header *h, const oofrt_site *site) {
    if (owned == h) {
        oofrt_fail(site, "the value owns the destination");
    }
}

/* B: fails with `index i out of range for length n` */
void oofrt_fail_bounds(uint64_t index, uint64_t len, const oofrt_site *site);
static inline void oofrt_check_bounds(uint64_t index, uint64_t len, const oofrt_site *site) {
    if (index >= len) {
        oofrt_fail_bounds(index, len, site);
    }
}

/* M: fails with `the measure did not decrease (from o to n)` unless the measure decreased */
void oofrt_fail_measure(uint64_t now, uint64_t before, const oofrt_site *site);
static inline void oofrt_check_measure(uint64_t now, uint64_t before, const oofrt_site *site) {
    if (now >= before) {
        oofrt_fail_measure(now, before, site);
    }
}

/* --------------------------------------------------------------------------------------------- */
/* growable arrays                                                                               */
/* --------------------------------------------------------------------------------------------- */

/* The handle of a `*[T]`. The element storage is a root of its own (with the header its type needs). */
typedef struct oofrt_buffer {
    void *data; /* payload of the element root, NULL if capacity == 0 */
    uint64_t len;
    uint64_t cap;
} oofrt_buffer;

/* the empty growable array that a read-only link `&[T]` made from the empty list `[]` points to; never written */
extern const oofrt_buffer oofrt_empty_buffer;

#ifndef OOFRT_HEADERS
/* F of a change of the growable array `b` with elements of `elem_size` bytes (`hbc/destruction.md`, "Frozen
 * storage"): neither its handle nor its elements may be frozen. A walk may have frozen a single element (destroyed
 * in place as a member of a destruction group) that `pop`, `push` or the destruction of the array would move or
 * destroy as well. The old value of an assignment is moved out of its place before it is destroyed, so it is never
 * frozen in the array. */
static inline void oofrt_check_not_frozen_buffer(const oofrt_buffer *b, size_t elem_size, const oofrt_site *site) {
    oofrt_check_not_frozen(b, site);
    const char *what = b->len && elem_size ? oofrt_frozen_range(b->data, b->len * elem_size) : NULL;
    if (what) {
        oofrt_frozen_failed(site, what);
    }
}
#endif

/* ensures capacity for `extra` more elements of an array whose storage has a header of `header_words` fields (0: none).
 * If the storage has to grow, it gets the capacity that `extra` single pushes would reach. Panics if no memory is left
 * (`buf` is unchanged then). Checks that no link points into the old storage if it has to be relocated (`site` not NULL;
 * needs a header). `storage_owner` is the (tagged) parent or root label the storage gets, see oofrt_storage_parent_of /
 * oofrt_storage_root_of; it is ignored for headers without that field. */
void oofrt_buffer_reserve(oofrt_buffer *buf, uint64_t extra, size_t elem_size, size_t elem_align,
                          unsigned header_words, oofrt_header *storage_owner, const oofrt_site *site);
/* ensures capacity for `extra` more elements like oofrt_buffer_reserve, but returns false instead of panicking when no
 * memory is left or the storage would exceed PTRDIFF_MAX bytes; `buf` is unchanged then. If the storage has to grow, its
 * capacity at least doubles and is at least the length plus `extra`. The fallible growth of `try_push` /
 * `try_reserve`. */
bool oofrt_buffer_try_reserve(oofrt_buffer *buf, uint64_t extra, size_t elem_size, size_t elem_align,
                              unsigned header_words, oofrt_header *storage_owner, const oofrt_site *site);

/* `storage_owner` of a buffer whose handle lies in the root `holder` (parent / label representation) */
static inline oofrt_header *oofrt_storage_parent_of(oofrt_header *holder) {
    return oofrt_tag_storage(oofrt_owning_root(holder));
}

static inline oofrt_header *oofrt_storage_root_of(oofrt_header *holder) {
    return oofrt_tag_storage(oofrt_container_root(holder));
}
void oofrt_buffer_free(oofrt_buffer *buf, unsigned header_words);

/* --------------------------------------------------------------------------------------------- */
/* formatting                                                                                    */
/* --------------------------------------------------------------------------------------------- */

/* Formatted text goes to a sink: standard output (NULL) or a text buffer made by oofrt_text_new (the `sink` of a
 * `std.fmt::Formatter`). The format specification of a hole (`{x:>8}`, book: `expr/format.md`); NULL is the default
 * one. */
typedef struct oofrt_spec {
    uint8_t fill;
    uint8_t align;  /* OOFRT_ALIGN_* */
    uint8_t zero;   /* pad numbers with zeros after the sign */
    uint8_t radix;  /* OOFRT_RADIX_* */
    uint8_t alternate; /* `#`: an integer in another radix is written with its prefix `0x`, `0o` or `0b` */
    uint32_t width;
    int32_t precision; /* -1: none */
} oofrt_spec;

enum { OOFRT_ALIGN_AUTO, OOFRT_ALIGN_LEFT, OOFRT_ALIGN_RIGHT, OOFRT_ALIGN_CENTER };
enum { OOFRT_RADIX_DECIMAL, OOFRT_RADIX_HEX, OOFRT_RADIX_HEX_UPPER, OOFRT_RADIX_OCTAL, OOFRT_RADIX_BINARY };

/* The sink of formatted output: NULL writes to standard output, OOFRT_STDERR_SINK to standard error (`io::eprint`),
 * both ignoring write errors; OOFRT_STDOUT_TRY_SINK and OOFRT_STDERR_TRY_SINK write to them for the `try_` prints
 * (`io::try_println`), which keep the first write error for `oofrt_console_print_error`; anything else is a text
 * buffer (`oofrt_text_new`). Writing never panics. */
#define OOFRT_STDERR_SINK ((void *)1)
#define OOFRT_STDOUT_TRY_SINK ((void *)2)
#define OOFRT_STDERR_TRY_SINK ((void *)3)
void oofrt_out(void *sink, const char *bytes, size_t len);
void oofrt_fmt_i64(void *sink, int64_t v, const oofrt_spec *spec);
void oofrt_fmt_u64(void *sink, uint64_t v, const oofrt_spec *spec);
void oofrt_fmt_f64(void *sink, double v, const oofrt_spec *spec);
void oofrt_fmt_f32(void *sink, float v, const oofrt_spec *spec);
void oofrt_fmt_bool(void *sink, bool v, const oofrt_spec *spec);
void oofrt_fmt_char(void *sink, uint8_t c, const oofrt_spec *spec);
void oofrt_fmt_str(void *sink, const uint8_t *bytes, size_t len, const oofrt_spec *spec);
/* a NUL-terminated name, e.g. of a variant */
void oofrt_fmt_cstr(void *sink, const char *s, const oofrt_spec *spec);
/* the reference versions of the formats ported to oof (`rt.fmt`), whose runtime library defines the ones above; the
 * runtime's weak definitions serve `OOFC_RUNTIME=c` */
void oofrt_c_fmt_i64(void *sink, int64_t v, const oofrt_spec *spec);
void oofrt_c_fmt_u64(void *sink, uint64_t v, const oofrt_spec *spec);
void oofrt_c_fmt_bool(void *sink, bool v, const oofrt_spec *spec);
void oofrt_c_fmt_char(void *sink, uint8_t c, const oofrt_spec *spec);
void oofrt_c_fmt_str(void *sink, const uint8_t *bytes, size_t len, const oofrt_spec *spec);
void oofrt_c_fmt_cstr(void *sink, const char *s, const oofrt_spec *spec);

/* text buffers (`.to_str()`, used by `std.fmt`); `oofrt_text_len` panics if memory ran out while writing; writing
 * appends `len` bytes and never panics. Defined by the runtime library (`rt.text`) or, with `OOFC_RUNTIME=c`, by
 * the runtime (`oofrt.c`); the
 * `oofrt_c_text_*` functions are the runtime's reference versions. */
void *oofrt_text_new(void);
size_t oofrt_text_len(void *text);
const char *oofrt_text_data(void *text);
void oofrt_text_free(void *text);
void oofrt_text_write(void *text, const char *bytes, size_t len);
void *oofrt_c_text_new(void);
size_t oofrt_c_text_len(void *text);
const char *oofrt_c_text_data(void *text);
void oofrt_c_text_free(void *text);
void oofrt_c_text_write(void *text, const char *bytes, size_t len);

/* the inputs of a case of a parameterized test for its globals (`test::any()` of `std.test`): the test runner stores
 * the value of the `k`-th in its type at `oofrt_test_slot(k)` before the case runs; each `test::any()` takes the next
 * one (and panics if there is none: outside of a case) */
#define OOFRT_TEST_SLOTS 16
void *oofrt_test_slot(uint32_t k);
const void *oofrt_test_any(void);

/* a test (or a case of one) starts, and it returned: a program that exits in between has not passed the test */
void oofrt_test_started(void);
void oofrt_test_returned(void);

/* the nearest double or float to a validated decimal number (`f64::parse`, `f32::parse` of `std.num`) */
double oofrt_parse_f64(const char *text, size_t len);
float oofrt_parse_f32(const char *text, size_t len);

/* ---- SAL port `posix` ---------------------------------------------------------------------- */

/* The portable error codes of the helpers of the SAL port `posix` (oofrt.c, sal_posix.c): a helper that can fail
 * returns `-code`. This enum is their only definition: compiler/build.rs generates the oof constants of the module
 * `sal.codes` from it (one line `OOFSAL_E<NAME> = <n>,` per code); each SAL module maps them to its variants. */
enum {
    OOFSAL_EOTHER = 1,
    OOFSAL_ENOT_FOUND = 2,
    OOFSAL_EDENIED = 3,
    OOFSAL_EEXISTS = 4,
    OOFSAL_EIS_DIR = 5,
    OOFSAL_ENOT_DIR = 6,
    OOFSAL_ENO_SPACE = 7,
    OOFSAL_EINTERRUPTED = 8,
    OOFSAL_EINVALID = 9,
    OOFSAL_EUNSUPPORTED = 10,
    OOFSAL_ENOT_EMPTY = 11,
    OOFSAL_EBROKEN_PIPE = 12,
    OOFSAL_EBUSY = 13,
    OOFSAL_ETOO_MANY = 14,
    OOFSAL_EREFUSED = 15,
    OOFSAL_ERESET = 16,
    OOFSAL_EABORTED = 17,
    OOFSAL_ETIMED_OUT = 18,
    OOFSAL_EADDR_IN_USE = 19,
    OOFSAL_EADDR_NOT_AVAILABLE = 20,
    OOFSAL_EUNREACHABLE = 21,
    OOFSAL_ENOT_CONNECTED = 22,
    OOFSAL_EWOULD_BLOCK = 23,
    OOFSAL_ENOT_TERMINAL = 24,
};

/* The portable code of the error `e` (an `errno` value). */
int32_t oofrt_error_code(int e);

/* The console (`sal.console`): standard output shares the C library's buffer with `oofrt_out`, so that `print` and
 * the console keep their order. */
int64_t oofrt_console_write(int32_t fd, const uint8_t *bytes, size_t len);
int64_t oofrt_console_flush(void);
/* The first write error of the `try_` prints of this thread since the last call (`-code`), or 0; forgets it. */
int64_t oofrt_console_print_error(void);
int64_t oofrt_console_read(uint8_t *buf, size_t len);
#if defined(_WIN32)
bool oofrt_read_ended(void *h);
#endif

/* Terminal control (`sal.console`, D233): whether standard input and output are terminals; the size of the terminal
 * (columns and rows); raw mode, entered with the bytes `leave` (at most OOFRT_TERM_LEAVE_CAP, e.g. the sequence that
 * leaves an alternate screen), which the runtime writes and after which it restores the saved mode whenever raw mode
 * ends: by `oofrt_term_leave_raw`, at exit, before a panic message and on a terminating signal; waiting for input with
 * a timeout (1 ready, 0 not ready or interrupted by a signal); and the flag set by a change of the terminal's size. */
#define OOFRT_TERM_LEAVE_CAP 256
uint8_t oofrt_term_is_terminal(void);
int64_t oofrt_term_size(uint16_t *cols, uint16_t *rows);
int64_t oofrt_term_enter_raw(const uint8_t *leave, size_t len);
int64_t oofrt_term_leave_raw(void);
int64_t oofrt_term_wait_input(int64_t timeout_ns);
uint8_t oofrt_term_take_resized(void);

#endif
