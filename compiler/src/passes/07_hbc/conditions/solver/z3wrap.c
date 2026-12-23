// The solver of the WebAssembly build's host (the website's compiler shim): the native backend `backend.rs` as a small
// C API, compiled with Emscripten together with z3 of the version in `z3-version.txt` (single-threaded). The shim
// answers the imports of `host_backend.rs` with these functions.
//
// Every function repeats the calls of the native backend (the z3 crate's calls) one by one and in the same order, so
// that z3's deterministic resource limit counts the same steps and the verdicts agree: a fresh context per query, the
// `rlimit` solver parameter (validated as the crate does), the query loaded with Z3_solver_from_string, and the
// obligation as the Boolean constant `goal_name` checked by assumptions. Keep it in step with `backend.rs`.
//
// The results follow `host_backend.rs`: 0 always means "no answer".
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "z3.h"

static Z3_context fresh_context(int model) {
    Z3_config cfg = Z3_mk_config();
    Z3_set_param_value(cfg, "model", model ? "true" : "false");
    Z3_context ctx = Z3_mk_context_rc(cfg);
    Z3_set_error_handler(ctx, NULL);
    Z3_del_config(cfg);
    return ctx;
}

static int ok(Z3_context ctx) { return Z3_get_error_code(ctx) == Z3_OK; }

/// backend.rs `loaded`: a solver with the resource limit and the query; NULL if either is rejected.
static Z3_solver loaded(Z3_context ctx, const char *text, unsigned rlimit) {
    Z3_solver s = Z3_mk_solver(ctx);
    Z3_solver_inc_ref(ctx, s);
    Z3_params p = Z3_mk_params(ctx);
    Z3_params_inc_ref(ctx, p);
    Z3_params_set_uint(ctx, p, Z3_mk_string_symbol(ctx, "rlimit"), rlimit);
    int good = 0;
    Z3_set_error(ctx, Z3_OK);
    Z3_param_descrs d = Z3_solver_get_param_descrs(ctx, s);
    if (ok(ctx)) {
        Z3_param_descrs_inc_ref(ctx, d);
        Z3_set_error(ctx, Z3_OK);
        Z3_params_validate(ctx, p, d);
        if (ok(ctx)) {
            Z3_set_error(ctx, Z3_OK);
            Z3_solver_set_params(ctx, s, p);
            if (ok(ctx)) {
                Z3_set_error(ctx, Z3_OK);
                Z3_solver_from_string(ctx, s, text);
                good = ok(ctx);
            }
        }
        Z3_param_descrs_dec_ref(ctx, d);
    }
    Z3_params_dec_ref(ctx, p);
    if (!good) { Z3_solver_dec_ref(ctx, s); return NULL; }
    return s;
}

static Z3_ast bool_const(Z3_context ctx, const char *name) {
    Z3_sort sort = Z3_mk_bool_sort(ctx);
    Z3_ast a = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, name), sort);
    Z3_inc_ref(ctx, a);
    return a;
}

static Z3_ast not_(Z3_context ctx, Z3_ast a) {
    Z3_ast n = Z3_mk_not(ctx, a);
    Z3_inc_ref(ctx, n);
    return n;
}

static Z3_lbool check1(Z3_context ctx, Z3_solver s, Z3_ast a) { return Z3_solver_check_assumptions(ctx, s, 1, &a); }

/// backend.rs `decide`: 1 holds, 2 fails, 3 unknown.
int oofz3_decide(const char *text, unsigned rlimit, const char *goal_name) {
    Z3_context ctx = fresh_context(0);
    int r = 3;
    Z3_solver s = loaded(ctx, text, rlimit);
    if (s) {
        Z3_ast goal = bool_const(ctx, goal_name);
        Z3_ast neg = not_(ctx, goal);
        switch (check1(ctx, s, neg)) {
            case Z3_L_FALSE: r = 1; break;
            case Z3_L_UNDEF: r = 3; break;
            case Z3_L_TRUE: r = check1(ctx, s, goal) == Z3_L_FALSE ? 2 : 3; break;
        }
        Z3_dec_ref(ctx, neg);
        Z3_dec_ref(ctx, goal);
        Z3_solver_dec_ref(ctx, s);
    }
    Z3_del_context(ctx);
    return r;
}

/// backend.rs `refuting_model`: the values of the constants `names` (separated by '\n'; an integer by its name, a
/// bit-vector as `name:width`) in a model with the goal false, written as decimal numbers separated by '\n' into `out`
/// (capacity `cap`). Returns the number of bytes written plus one, or 0 if there is no such model (or a value is not
/// a numeral or does not fit).
int oofz3_model(const char *text, unsigned rlimit, const char *goal_name, const char *names, char *out, int cap) {
    Z3_context ctx = fresh_context(1);
    int r = 0;
    Z3_solver s = loaded(ctx, text, rlimit);
    if (s) {
        Z3_ast goal = bool_const(ctx, goal_name);
        Z3_ast neg = not_(ctx, goal);
        if (check1(ctx, s, neg) == Z3_L_TRUE) {
            Z3_model m = Z3_solver_get_model(ctx, s);
            if (m) {
                Z3_model_inc_ref(ctx, m);
                int len = 0, good = 1;
                const char *n = names;
                while (good && *n) {
                    const char *end = strchr(n, '\n');
                    size_t k = end ? (size_t)(end - n) : strlen(n);
                    char *name = strndup(n, k);
                    char *colon = strchr(name, ':');
                    Z3_sort sort = colon ? Z3_mk_bv_sort(ctx, (unsigned)atoi(colon + 1)) : Z3_mk_int_sort(ctx);
                    if (colon) *colon = '\0';
                    Z3_ast c = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, name), sort);
                    Z3_inc_ref(ctx, c);
                    Z3_ast v = NULL;
                    good = Z3_model_eval(ctx, m, c, true, &v) && v && Z3_is_numeral_ast(ctx, v);
                    if (good) {
                        Z3_inc_ref(ctx, v);
                        const char *digits = Z3_get_numeral_string(ctx, v);
                        int w = digits ? snprintf(out + len, cap > len ? cap - len : 0, "%s%s", len ? "\n" : "", digits) : -1;
                        good = w >= 0 && len + w < cap;
                        len += good ? w : 0;
                        Z3_dec_ref(ctx, v);
                    }
                    Z3_dec_ref(ctx, c);
                    free(name);
                    n = end ? end + 1 : n + k;
                }
                if (good) r = len + 1;
                Z3_model_dec_ref(ctx, m);
            }
        }
        Z3_dec_ref(ctx, neg);
        Z3_dec_ref(ctx, goal);
        Z3_solver_dec_ref(ctx, s);
    }
    Z3_del_context(ctx);
    return r;
}

/// backend.rs `unsatisfiable` (the extra assertions already appended to `text`): `goal` 0 = nothing assumed,
/// 1 = goal assumed false, 2 = goal assumed true. Returns 1 if unsatisfiable, 2 if not (or not shown), 0 never.
int oofz3_unsat(const char *text, unsigned rlimit, const char *goal_name, int goal) {
    Z3_context ctx = fresh_context(0);
    int r = 2;
    Z3_solver s = loaded(ctx, text, rlimit);
    if (s) {
        Z3_ast a = NULL, g = NULL;
        if (goal) {
            g = bool_const(ctx, goal_name);
            a = goal == 2 ? g : not_(ctx, g);
        }
        r = Z3_solver_check_assumptions(ctx, s, a ? 1 : 0, a ? &a : NULL) == Z3_L_FALSE ? 1 : 2;
        if (a && a != g) Z3_dec_ref(ctx, a);
        if (g) Z3_dec_ref(ctx, g);
        Z3_solver_dec_ref(ctx, s);
    }
    Z3_del_context(ctx);
    return r;
}

/// The z3 version string (to check it equals the native one).
const char *oofz3_version(void) {
    static char buf[64];
    unsigned a, b, c, d;
    Z3_get_version(&a, &b, &c, &d);
    snprintf(buf, sizeof buf, "%u.%u.%u.%u", a, b, c, d);
    return buf;
}
