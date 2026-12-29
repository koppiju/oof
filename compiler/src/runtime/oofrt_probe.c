/* The runner of the test runs of preconditions (`oofc --report=panics`, book: items/capabilities.md, "Test runs of
 * preconditions") and of the cases of parameterized tests (`oofc test`, book: items/functions.md, "Parameterized
 * tests"). The compiler builds a probe executable (or a program for testing) whose C `main` calls `oofrt_probe_main`
 * with two generated functions: one that sets the program up like its `main` would (entry hooks, globals), and one
 * that calls a probed oof function (or a test, by its number) for one input. This file is compiled only into such
 * executables.
 *
 * Command line: `<exe> <probe> <arity> <timeout-ms> <budget-ms> <values...>`: the values are the inputs, `arity`
 * values each, as the decimal bit patterns of 64-bit words (the generated call converts each to its parameter type).
 *
 * The probed functions are pure: they change no global and do no I/O, so the order of the calls does not matter
 * and one process may run many inputs. The setup runs once, in this process; a child process then runs the inputs
 * one after another and reports each call that returned through a pipe. When a call panics (or is stopped after
 * `timeout-ms`), the child ends; this process records the input and starts a new child at the next one. A process
 * is forked per failing input, not per input. No input is started once `budget-ms` have passed since the start.
 *
 * The cases of a test (`fresh`) run differently: a test may change globals and do I/O, so every case runs in a child
 * of its own, which sets the program up itself (each case starts with the initial values of the globals) and whose
 * standard output is discarded.
 *
 * Windows cannot fork: a child there is the same executable started again, which sets the program up itself.
 *
 * For each input that ran, one record is written to standard output, in the order of the inputs:
 *
 *     <status> <length>\n<length bytes: what the run wrote to standard error>
 *
 * with the status `pass` (the call returned), `panic` (the run panicked: the bytes are the runtime's panic message),
 * `timeout` (stopped after `timeout-ms`) or `crash` (ended otherwise). */

#if defined(_WIN32)
#define _WIN32_WINNT 0x0A00 /* Windows 10: the functions that the headers declare */
#elif !defined(__APPLE__)
#define _DEFAULT_SOURCE 1
#define _POSIX_C_SOURCE 200809L
#endif

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* the inputs of one probe are at most this many words */
#define OOFRT_PROBE_MAX_ARITY 16
/* at most this much of what a failing run writes to standard error is kept */
#define OOFRT_PROBE_MAX_OUTPUT 4096

/* sets the program up: entry hooks, globals */
typedef void (*oofrt_probe_setup)(int argc, char **argv);
/* calls the probed function `probe` for the input `args` */
typedef void (*oofrt_probe_call)(uint32_t probe, const uint64_t *args);

/* the inputs of one probe and how long they may run */
typedef struct {
    oofrt_probe_setup setup;
    oofrt_probe_call call;
    int argc;
    char **argv;
    /* one child per input, which sets the program up itself (the cases of a test) */
    int fresh;
    uint32_t probe;
    int arity;
    char **values;
    size_t count;
    uint64_t timeout_ms;
    uint64_t deadline_ms;
} oofrt_probe_job;

/* the panic message among what a failing run wrote to standard error (a test may have written more before it): from
 * the last line that starts with `panic` on; `NULL` if there is none */
static const char *oofrt_probe_panic(const char *text, size_t len, size_t *rest) {
    const char *found = NULL;
    for (size_t i = 0; i + 5 <= len; i++) {
        if ((i == 0 || text[i - 1] == '\n') && memcmp(text + i, "panic", 5) == 0) {
            found = text + i;
        }
    }
    if (found) {
        *rest = len - (size_t)(found - text);
    }
    return found;
}

/* writes the record of one run */
static void oofrt_probe_record(const char *status, const char *text, size_t len) {
    printf("%s %zu\n", status, len);
    fwrite(text, 1, len, stdout);
}

/* The input `i` of the job, converted from its decimal words, in `args`. */
static void oofrt_probe_args(const oofrt_probe_job *job, size_t i, uint64_t *args) {
    for (int k = 0; k < job->arity; k++) {
        args[k] = strtoull(job->values[i * (size_t)job->arity + (size_t)k], NULL, 10);
    }
}

/* how a child ended */
typedef enum { OOFRT_PROBE_DONE, OOFRT_PROBE_TIMEOUT, OOFRT_PROBE_FAILED } oofrt_probe_end;

static uint64_t oofrt_probe_now_ms(void);

/* Writes the records of a child that ran the inputs from `first` on: `passes` of them returned, then it ended as `end` says,
 * having written `text`/`len` to standard error. Returns the index of the next input to run, `job->count` when the inputs or
 * the budget are used up. */
static size_t oofrt_probe_records(const oofrt_probe_job *job, size_t first, size_t passes, oofrt_probe_end end,
                                  const char *text, size_t len) {
    for (size_t i = 0; i < passes; i++) {
        oofrt_probe_record("pass", "", 0);
    }
    size_t failed = first + passes;
    if (end == OOFRT_PROBE_DONE) {
        /* every input ran or the budget is used up; a fresh child ran its one input */
        if (!job->fresh || (passes == 0 && oofrt_probe_now_ms() >= job->deadline_ms)) {
            return job->count;
        }
        if (passes > 0) {
            return failed;
        }
        /* the case ended the program without an error before it returned */
        end = OOFRT_PROBE_FAILED;
    }
    if (failed >= job->count) {
        return job->count;
    }
    size_t panic_len = 0;
    const char *panic = oofrt_probe_panic(text, len, &panic_len);
    if (panic) {
        oofrt_probe_record("panic", panic, panic_len);
    } else {
        oofrt_probe_record(end == OOFRT_PROBE_TIMEOUT ? "timeout" : "crash", text, len);
    }
    return failed + 1;
}

/* the clock, and running a batch of inputs in a child */
#if defined(_WIN32)
#include "oofrt_probe_windows.h"
#else
#include "oofrt_probe_posix.h"
#endif

/* the input of the one case a program built for testing runs (`OOF_TEST_ARGS`: `count` decimal words separated by
 * blanks) into `out`; 0 if the variable is missing or malformed */
int oofrt_test_args(uint64_t *out, int count) {
    const char *text = getenv("OOF_TEST_ARGS");
    if (!text) {
        return 0;
    }
    for (int k = 0; k < count; k++) {
        char *end = NULL;
        out[k] = strtoull(text, &end, 10);
        if (end == text) {
            return 0;
        }
        text = end;
    }
    while (*text == ' ') {
        text++;
    }
    return *text == '\0';
}

/* `fresh`: the inputs are the cases of a test, each run in a child of its own that sets the program up */
int oofrt_probe_main(int argc, char **argv, oofrt_probe_setup setup, oofrt_probe_call call, int fresh) {
    if (argc < 5) {
        return 2;
    }
    int arity = atoi(argv[2]);
    if (arity < 1 || arity > OOFRT_PROBE_MAX_ARITY || (argc - 5) % arity != 0) {
        return 2;
    }
    uint64_t start = oofrt_probe_now_ms();
    oofrt_probe_job job = {
        .setup = setup,
        .call = call,
        .argc = argc,
        .argv = argv,
        .fresh = fresh,
        .probe = (uint32_t)strtoul(argv[1], NULL, 10),
        .arity = arity,
        .values = argv + 5,
        .count = (size_t)(argc - 5) / (size_t)arity,
        .timeout_ms = strtoull(argv[3], NULL, 10),
        .deadline_ms = start + strtoull(argv[4], NULL, 10),
    };
    oofrt_probe_prepare(&job);
    size_t next = 0;
    while (next < job.count && oofrt_probe_now_ms() < job.deadline_ms) {
        next = oofrt_probe_batch(&job, next);
        if (next == (size_t)-1) {
            return 1;
        }
    }
    fflush(stdout);
    return 0;
}
