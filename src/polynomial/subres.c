/**
 * Copyright 2015, SRI International.
 *
 * This file is part of LibPoly.
 *
 * LibPoly is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published by
 * the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * LibPoly is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with LibPoly.  If not, see <http://www.gnu.org/licenses/>.
 */

#include "polynomial/coefficient.h"
#include "polynomial/output.h"

#include "number/integer.h"
#include "utils/debug_trace.h"
#include "utils/statistics.h"

#include <assert.h>

#ifdef UNOPTIMIZED_SUBRESULTANT

/**
 * (non-optimized) Subresultant algorithm, as described in
 *
 * [2000] Ducos - Optimizations of the subresultant algorithm.
 */
static
void subres(const lp_polynomial_context_t* ctx, coefficient_t* S, const coefficient_t* P, const coefficient_t* Q, int psc_only) {

  TRACE("coefficient", "coefficient_psc()\n");
  STAT_INCR(coefficient, psc)

  if (trace_is_enabled("coefficient::resultant")) {
    tracef("coefficient_psc()\n");
    tracef("P = "); coefficient_print(ctx, P, trace_out); tracef("\n");
    tracef("Q = "); coefficient_print(ctx, Q, trace_out); tracef("\n");
  }

  assert(P->type == COEFFICIENT_POLYNOMIAL);
  assert(Q->type == COEFFICIENT_POLYNOMIAL);

  lp_variable_t x = VAR(P);
  assert(VAR(Q) == x);

  size_t P_deg = coefficient_degree(P);
  size_t Q_deg = coefficient_degree(Q);
  assert(P_deg >= Q_deg);

  // s = lc(Q)^(deg(P) - deg(Q)
  coefficient_t s;
  coefficient_construct(ctx, &s);
  coefficient_pow(ctx, &s, coefficient_lc(Q), P_deg - Q_deg);

  if (trace_is_enabled("coefficient::resultant")) {
    tracef("s = "); coefficient_print(ctx, &s, trace_out); tracef("\n");
  }

  // Set the final position
  if (psc_only) {
    coefficient_assign(ctx, S + Q_deg, &s);
  } else {
    if (P_deg > Q_deg) {
      coefficient_t tmp;
      coefficient_construct(ctx, &tmp);
      coefficient_pow(ctx, &tmp, coefficient_lc(Q), P_deg - Q_deg - 1);
      coefficient_mul(ctx, &tmp, &tmp, Q);
      coefficient_assign(ctx, S + Q_deg, &tmp);
      coefficient_destruct(&tmp);
    } else {
      coefficient_assign(ctx, S + Q_deg, Q);
    }
  }

  // A = Q, B = prem(P, -Q)
  coefficient_t A, B;
  coefficient_construct_copy(ctx, &A, Q);
  coefficient_construct_copy(ctx, &B, Q);
  coefficient_neg(ctx, &B, &B);
  coefficient_prem(ctx, &B, P, &B);

  if (trace_is_enabled("coefficient::resultant")) {
    tracef("A = "); coefficient_print(ctx, &A, trace_out); tracef("\n");
    tracef("B = "); coefficient_print(ctx, &B, trace_out); tracef("\n");
  }

  // Some temporaries
  coefficient_t C, pow;
  coefficient_construct(ctx, &C);
  coefficient_construct(ctx, &pow);

  for (;;) {

    if (trace_is_enabled("coefficient::resultant")) {
      tracef("A = "); coefficient_print(ctx, &A, trace_out); tracef("\n");
      tracef("B = "); coefficient_print(ctx, &B, trace_out); tracef("\n");
    }

    // d = deg(A); e = deg(B)
    int d = coefficient_degree_safe(ctx, &A, x);
    int e = coefficient_degree_safe(ctx, &B, x);
    assert(d > e);

    // Holds:
    //   A ~ S_d   if d = deg(Q)
    //   A = S_d   if d < deg(Q)
    //   B = S_d-1, s = lc(S_d) for d <= deg(Q)

    if (coefficient_is_zero(ctx, &B)) {
      break;
    }

    // S = [B; S]
    // we only collect the principal coefficients
    assert(d > 0);
    coefficient_assign(ctx, S + (d-1), psc_only ? coefficient_get_coefficient_safe(ctx, &B, d-1, x) : &B);
    if (trace_is_enabled("coefficient::resultant")) {
      tracef("S[%d] = ", d-1); coefficient_print(ctx, S + (d-1), trace_out); tracef("\n");
    }

    // Holds:
    //   S = [S_d-1, S_d, ...]

    int delta = d - e;
    if (delta > 1) {
      // C = (lc(B)^(delta-1)*B)/(s^(delta-1))
      coefficient_pow(ctx, &pow, coefficient_lc_safe(ctx, &B, x), delta-1);
      coefficient_mul(ctx, &C, &pow, &B);
      coefficient_pow(ctx, &pow, &s, delta-1);
      coefficient_div(ctx, &C, &C, &pow);
      // S = [C; S]
      coefficient_assign(ctx, S + e, psc_only ? coefficient_get_coefficient_safe(ctx, &C, e, x) : &C);
      if (trace_is_enabled("coefficient::resultant")) {
        tracef("C = "); coefficient_print(ctx, &C, trace_out); tracef("\n");
        tracef("S[%d] = ", e); coefficient_print(ctx, S + e, trace_out); tracef("\n");
      }
    } else {
      // C = B
      coefficient_assign(ctx, &C, &B);
    }

    // Holds:
    //   C = S_e, S = [S_e, ...]

    if (e == 0) {
      break;
    }

    if (trace_is_enabled("coefficient::resultant")) {
      tracef("A = "); coefficient_print(ctx, &A, trace_out); tracef("\n");
      tracef("lc(A) = "); coefficient_print(ctx, coefficient_lc_safe(ctx, &A, x), trace_out); tracef("\n");
      tracef("B = "); coefficient_print(ctx, &B, trace_out); tracef("\n");
      tracef("s = "); coefficient_print(ctx, &s, trace_out); tracef("\n");
      tracef("delta = %d\n", delta);
    }

    // B = prem(A, -B)/(s^delta*lc(A))
    coefficient_neg(ctx, &B, &B);
    coefficient_prem(ctx, &B, &A, &B);
    coefficient_pow(ctx, &pow, &s, delta);
    coefficient_mul(ctx, &pow, &pow, coefficient_lc_safe(ctx, &A, x));
    coefficient_div(ctx, &B, &B, &pow);

    if (trace_is_enabled("coefficient::resultant")) {
      tracef("B = "); coefficient_print(ctx, &B, trace_out); tracef("\n");
    }

    // Holds:
    //   B = S_e-1

    if (trace_is_enabled("coefficient::resultant")) {
      tracef("C = "); coefficient_print(ctx, &C, trace_out); tracef("\n");
      tracef("lc(A) = "); coefficient_print(ctx, coefficient_lc_safe(ctx, &A, x), trace_out); tracef("\n");
    }

    // A = C, s = lc(A)
    coefficient_swap(&A, &C);
    coefficient_assign(ctx, &s, coefficient_lc_safe(ctx, &A, x));

    if (trace_is_enabled("coefficient::resultant")) {
      tracef("A = "); coefficient_print(ctx, &A, trace_out); tracef("\n");
      tracef("s = "); coefficient_print(ctx, &s, trace_out); tracef("\n");
    }
  }

  // Remove temps
  coefficient_destruct(&A);
  coefficient_destruct(&B);
  coefficient_destruct(&C);
  coefficient_destruct(&pow);
  coefficient_destruct(&s);
}

#else

static
void S_e_optimized(const lp_polynomial_context_t* ctx, const coefficient_t* S_d, const coefficient_t* S_d_1, coefficient_t* S_e, lp_variable_t X) {

  if (trace_is_enabled("coefficient::resultant")) {
    tracef("S_d = "); coefficient_print(ctx, S_d, trace_out); tracef("\n");
    tracef("S_d_1 = "); coefficient_print(ctx, S_d_1, trace_out); tracef("\n");
  }

  // n = deg(S_d) - deg(S_d_1) - 1
  assert(coefficient_degree_safe(ctx, S_d, X) > coefficient_degree_safe(ctx, S_d_1, X));
  size_t n = coefficient_degree_safe(ctx, S_d, X) - coefficient_degree_safe(ctx, S_d_1, X) - 1;
  // if n == 0 then return S_d_1
  if (n == 0) {
    coefficient_assign(ctx, S_e, S_d_1);
    return;
  }
  // (x, y) = (lc(S_d-1), lc(S_d))
  const coefficient_t* x = coefficient_lc_safe(ctx, S_d_1, X);
  const coefficient_t* y = coefficient_lc_safe(ctx, S_d, X);
  if (trace_is_enabled("coefficient::resultant")) {
    tracef("x = "); coefficient_print(ctx, S_d, trace_out); tracef("\n");
    tracef("y = "); coefficient_print(ctx, S_d_1, trace_out); tracef("\n");
  }

  // a = 2^floor(log2(n)), a <= n < 2*a
  size_t a = 1;
  while ((a << 1) <= n) { a <<= 1; }
  if (trace_is_enabled("coefficient::resultant")) {
    tracef("n = %zu\n", n);
    tracef("a = %zu\n", a);
  }

  // c = x
  coefficient_t c;
  coefficient_construct_copy(ctx, &c, x);
  if (trace_is_enabled("coefficient::resultant")) {
    tracef("c = "); coefficient_print(ctx, &c, trace_out); tracef("\n");
  }

  // n = n - a
  n = n - a;
  // loop
  for (;;) {
    // exit when a = 1
    if (a == 1) { break; }
    // a = a/2, c = c^2/y
    a = a / 2;
    coefficient_mul(ctx, &c, &c, &c);
    coefficient_div(ctx, &c, &c, y);
    if (trace_is_enabled("coefficient::resultant")) {
      tracef("a = %zu\n", a);
      tracef("c = "); coefficient_print(ctx, &c, trace_out); tracef("\n");
    }
    // if n >= a then c = (c*x)/y; n = n - a
    if (n >= a) {
      coefficient_mul(ctx, &c, &c, x);
      coefficient_div(ctx, &c, &c, y);
      n = n - a;
    }
    if (trace_is_enabled("coefficient::resultant")) {
      tracef("n = %zu\n", n);
      tracef("a = %zu\n", a);
      tracef("c = "); coefficient_print(ctx, &c, trace_out); tracef("\n");
    }
  }
  // Return (c*S_d-1)/y
  coefficient_mul(ctx, &c, &c, S_d_1);
  coefficient_div(ctx, S_e, &c, y);
  if (trace_is_enabled("coefficient::resultant")) {
    tracef("S_e = "); coefficient_print(ctx, S_e, trace_out); tracef("\n");
  }
  // Remove temps
  coefficient_destruct(&c);
}

static
void S_e_1_optimized(const lp_polynomial_context_t* ctx, const coefficient_t* A, const coefficient_t* S_d_1, const coefficient_t* S_e, const coefficient_t* s_d, coefficient_t* S_e_1, lp_variable_t X) {
  // (d, e) = (deg(A), deg(S_d-1))
  size_t d = coefficient_degree_safe(ctx, A, X);
  size_t e = coefficient_degree_safe(ctx, S_d_1, X);
  // (c_d-1, s_e) = (lc(S_d-1), lc(S_e)
  const coefficient_t* c_d_1;
  const coefficient_t* s_e;
  c_d_1 = coefficient_lc_safe(ctx, S_d_1, X);
  s_e = coefficient_lc_safe(ctx, S_e, X);
  // for j in 0...e-1 loop
  //   H_j = s_e X^j
  assert(e > 0);
  size_t j;
  coefficient_t* H = malloc(sizeof(coefficient_t)*d);
  assert(e <= d);
  for (j = 0; j < e; j ++) {
    coefficient_construct_copy(ctx, H + j, s_e);
    coefficient_shl(ctx, H + j, H + j, X, j);
  }
  // H_e  = s_e * X^e - S_e
  coefficient_construct_copy(ctx, H + e, s_e);
  coefficient_shl(ctx, H + e, H + e, X, e);
  coefficient_sub(ctx, H + e, H + e, S_e);
  // for j in e + 1 ... d - 1
  //    H_j = x*H_j-1 - pi_e(X*H_j-1)*S_d-1/c_d-1
  coefficient_t tmp;
  coefficient_construct(ctx, &tmp);
  for (j = e + 1; j < d; ++ j) {
    // H_j = x*H_j-1
    coefficient_construct_copy(ctx, H + j, H + j - 1);
    coefficient_shl(ctx, H + j, H + j, X, 1);
    // pi_e = e-th coefficient
    const coefficient_t* pi_e = coefficient_get_coefficient_safe(ctx, H + j, e, X);
    // second term
    coefficient_mul(ctx, &tmp, pi_e, S_d_1);
    coefficient_div(ctx, &tmp, &tmp, c_d_1);
    // Do the subtraction
    coefficient_sub(ctx, H + j, H + j, &tmp);
  }
  // D = sum{j < d} pi_j(A)*H_j / lc(A)
  coefficient_t D;
  coefficient_construct(ctx, &D);
  for (j = 0; j < d; ++ j) {
    coefficient_add_mul(ctx, &D, coefficient_get_coefficient_safe(ctx, A, j, X), H + j);
  }
  coefficient_div(ctx, &D, &D, coefficient_lc_safe(ctx, A, X));
  // Finial result = (-1)^(d-e+1) * (c_d-1)(x*H_d-1+D)-pi_e(x*H_d-1)S_d-1)/s_d
  coefficient_t result;
  coefficient_construct(ctx, &result);
  // tmp = X*H_d-1
  coefficient_shl(ctx, &tmp, H + d - 1, X, 1);
  // result = pi_e(X*H_d-1)*S_d-1
  coefficient_mul(ctx, &result, coefficient_get_coefficient_safe(ctx, &tmp, e, X), S_d_1);
  // tmp = X*H_d-1+D
  coefficient_add(ctx, &tmp, &tmp, &D);
  // tmp = (c_d-1)*(X*H_d-1+D)
  coefficient_mul(ctx, &tmp, &tmp, c_d_1);
  // result = (c_d-1)(x*H_d-1+D)-pi_e(x*H_d-1)S_d-1)
  coefficient_sub(ctx, &result, &tmp, &result);
  // result = (c_d-1)(x*H_d-1+D)-pi_e(x*H_d-1)S_d-1)/s_d
  coefficient_div(ctx, &result, &result, s_d);
  // negate, i.e. (-1)^(d-e+1)
  if ((d - e + 1) % 2) {
    coefficient_neg(ctx, &result, &result);
  }
  coefficient_swap(&result, S_e_1);
  // Remove temps
  coefficient_destruct(&result);
  coefficient_destruct(&D);
  coefficient_destruct(&tmp);
  for (j = 0; j < d; ++ j) {
    coefficient_destruct(H + j);
  }
  free(H);
}

/**
 * (optimized) Subresultant algorithm, as described in
 *
 * [2000] Ducos - Optimizations of the subresultant algorithm.
 */
static
void subres(const lp_polynomial_context_t* ctx, coefficient_t* S, const coefficient_t* P, const coefficient_t* Q, int psc_only) {

  if (trace_is_enabled("coefficient::resultant")) {
    tracef("coefficient_psc()\n");
    tracef("P = "); coefficient_print(ctx, P, trace_out); tracef("\n");
    tracef("Q = "); coefficient_print(ctx, Q, trace_out); tracef("\n");
  }

  assert(P->type == COEFFICIENT_POLYNOMIAL);
  assert(Q->type == COEFFICIENT_POLYNOMIAL);

  lp_variable_t x = VAR(P);
  assert(VAR(Q) == x);

  size_t P_deg = coefficient_degree(P);
  size_t Q_deg = coefficient_degree(Q);
  assert(P_deg >= Q_deg);

  if (trace_is_enabled("coefficient::resultant")) {
    tracef("P_deg = %zu\n", P_deg);
    tracef("Q_deg = %zu\n", Q_deg);
  }

  // s = lc(Q)^(deg(P) - deg(Q)
  coefficient_t s;
  coefficient_construct(ctx, &s);
  coefficient_pow(ctx, &s, coefficient_lc(Q), P_deg - Q_deg);

  if (trace_is_enabled("coefficient::resultant")) {
    tracef("s = "); coefficient_print(ctx, &s, trace_out); tracef("\n");
  }

  // Set the final position
  if (psc_only) {
    coefficient_assign(ctx, S + Q_deg, &s);
  } else {
    if (P_deg > Q_deg) {
      coefficient_t tmp;
      coefficient_construct(ctx, &tmp);
      coefficient_pow(ctx, &tmp, coefficient_lc(Q), P_deg - Q_deg - 1);
      coefficient_mul(ctx, &tmp, &tmp, Q);
      coefficient_assign(ctx, S + Q_deg, &tmp);
      coefficient_destruct(&tmp);
    } else {
      coefficient_assign(ctx, S + Q_deg, Q);
    }
  }

  // A = Q, B = prem(P, -Q)
  coefficient_t A, B;
  coefficient_construct_copy(ctx, &A, Q);
  coefficient_construct_copy(ctx, &B, Q);
  coefficient_neg(ctx, &B, &B);
  coefficient_prem(ctx, &B, P, &B);

  if (trace_is_enabled("coefficient::resultant")) {
    tracef("A = "); coefficient_print(ctx, &A, trace_out); tracef("\n");
    tracef("B = "); coefficient_print(ctx, &B, trace_out); tracef("\n");
  }

  // Some temporaries
  coefficient_t C, pow;
  coefficient_construct(ctx, &C);
  coefficient_construct(ctx, &pow);

  for (;;) {

    if (trace_is_enabled("coefficient::resultant")) {
      tracef("A = "); coefficient_print(ctx, &A, trace_out); tracef("\n");
      tracef("B = "); coefficient_print(ctx, &B, trace_out); tracef("\n");
    }

    // d = deg(A); e = deg(B)
    int d = coefficient_degree_safe(ctx, &A, x);
    int e = coefficient_degree_safe(ctx, &B, x);
    assert(d > e);

    if (trace_is_enabled("coefficient::resultant")) {
      tracef("d = %d\n", d);
      tracef("e = %d\n", e);
    }

    // Holds:
    //   A ~ S_d   if d = deg(Q)
    //   A = S_d   if d < deg(Q)
    //   B = S_d-1, s = lc(S_d) for d <= deg(Q)

    if (coefficient_is_zero(ctx, &B)) {
      break;
    }

    // S = [B; S]
    assert(d > 0);
    coefficient_assign(ctx, S + (d-1), psc_only ? coefficient_get_coefficient_safe(ctx, &B, d-1, x) : &B);
    if (trace_is_enabled("coefficient::resultant")) {
      tracef("S[%d] = ", d-1); coefficient_print(ctx, S + (d-1), trace_out); tracef("\n");
    }

    // Holds:
    //   S = [S_d-1, S_d, ...]

    assert(d >= e);
    int delta = d - e;
    if (delta > 1) {
      if (d < (int) Q_deg) {
        // Optimized calculation of S_e into C
        // S_e_optimized(ctx, S_d, S_d_1, S_e, X)
        S_e_optimized(ctx, &A, &B, &C, x);
      } else {
        // C = (lc(B)^(delta-1)*B)/(s^(delta-1))
        coefficient_pow(ctx, &pow, coefficient_lc_safe(ctx, &B, x), delta-1);
        coefficient_mul(ctx, &C, &pow, &B);
        coefficient_pow(ctx, &pow, &s, delta-1);
        coefficient_div(ctx, &C, &C, &pow);
      }
      // S = [C; S]
      coefficient_assign(ctx, S + e, psc_only ? coefficient_get_coefficient_safe(ctx, &C, e, x) : &C);
      if (trace_is_enabled("coefficient::resultant")) {
        tracef("S[%d] = ", e); coefficient_print(ctx, S + e, trace_out); tracef("\n");
      }
    } else {
      // C = B
      coefficient_assign(ctx, &C, &B);
    }

    // Holds:
    //   C = S_e, S = [S_e, ...]

    if (e == 0) {
      break;
    }

    if (trace_is_enabled("coefficient::resultant")) {
      tracef("A = "); coefficient_print(ctx, &A, trace_out); tracef("\n");
      tracef("lc(A) = "); coefficient_print(ctx, coefficient_lc_safe(ctx, &A, x), trace_out); tracef("\n");
      tracef("B = "); coefficient_print(ctx, &B, trace_out); tracef("\n");
      tracef("s = "); coefficient_print(ctx, &s, trace_out); tracef("\n");
      tracef("delta = %d\n", delta);
    }

    // B = Optimized calculation of S_e-1
    // at this point C = S_e, B = S_d-1,
    S_e_1_optimized(ctx, &A, &B, &C, &s, &B, x);

    if (trace_is_enabled("coefficient::resultant")) {
      tracef("B = "); coefficient_print(ctx, &B, trace_out); tracef("\n");
    }

    // Holds:
    //   B = S_e-1

    if (trace_is_enabled("coefficient::resultant")) {
      tracef("C = "); coefficient_print(ctx, &C, trace_out); tracef("\n");
      tracef("lc(A) = "); coefficient_print(ctx, coefficient_lc_safe(ctx, &A, x), trace_out); tracef("\n");
    }

    // A = C, s = lc(A)
    coefficient_swap(&A, &C);
    coefficient_assign(ctx, &s, coefficient_lc_safe(ctx, &A, x));

    if (trace_is_enabled("coefficient::resultant")) {
      tracef("A = "); coefficient_print(ctx, &A, trace_out); tracef("\n");
      tracef("s = "); coefficient_print(ctx, &s, trace_out); tracef("\n");
    }
  }

  // Remove temps
  coefficient_destruct(&A);
  coefficient_destruct(&B);
  coefficient_destruct(&C);
  coefficient_destruct(&pow);
  coefficient_destruct(&s);
}

#endif

STAT_DECLARE(int, coefficient, subres)
STAT_DECLARE(int, coefficient, psc)

void coefficient_subres(const lp_polynomial_context_t* ctx, coefficient_t* sr, const coefficient_t* C1, const coefficient_t* C2) {
  STAT_INCR(coefficient, subres)
  subres(ctx, sr, C1, C2, 0);
}

void coefficient_psc(const lp_polynomial_context_t* ctx, coefficient_t* psc, const coefficient_t* C1, const coefficient_t* C2) {
  STAT_INCR(coefficient, psc)
  subres(ctx, psc, C1, C2, 1);
}

STAT_DECLARE(int, coefficient, resultant_cofactors)

/**
 * Resultant of P and Q together with its cofactors, for deg(P) >= deg(Q).
 *
 * We follow the same subresultant chain as subres() above. Every element S of
 * the chain is a combination S = U*P + V*Q and every step of the chain is
 * linear in its elements, so we apply the same steps to U. Only U is tracked
 * along the chain, at the end we recover V = (res - U*P)/Q. All the divisions
 * are exact: the cofactors of the subresultants are, as the subresultants
 * themselves, determinants in the coefficients of P and Q.
 */
static
void resultant_cofactors(const lp_polynomial_context_t* ctx, coefficient_t* res, coefficient_t* U, coefficient_t* V, const coefficient_t* P, const coefficient_t* Q) {

  assert(P->type == COEFFICIENT_POLYNOMIAL);
  assert(Q->type == COEFFICIENT_POLYNOMIAL);

  lp_variable_t x = VAR(P);
  assert(VAR(Q) == x);

  size_t P_deg = coefficient_degree(P);
  size_t Q_deg = coefficient_degree(Q);
  assert(P_deg >= Q_deg);

  // The chain (as in subres()), and the cofactors of P for A, B, C
  coefficient_t s, A, B, C, U_A, U_B, U_C;
  coefficient_construct(ctx, &s);
  coefficient_construct(ctx, &A);
  coefficient_construct(ctx, &B);
  coefficient_construct(ctx, &C);
  coefficient_construct(ctx, &U_A);
  coefficient_construct(ctx, &U_B);
  coefficient_construct(ctx, &U_C);

  // Some temporaries
  coefficient_t B_neg, A_top, B_top, D, R, a, tmp1, tmp2;
  coefficient_construct(ctx, &B_neg);
  coefficient_construct(ctx, &A_top);
  coefficient_construct(ctx, &B_top);
  coefficient_construct(ctx, &D);
  coefficient_construct(ctx, &R);
  coefficient_construct(ctx, &a);
  coefficient_construct(ctx, &tmp1);
  coefficient_construct(ctx, &tmp2);

  // s = lc(Q)^(deg(P) - deg(Q))
  coefficient_pow(ctx, &s, coefficient_lc(Q), P_deg - Q_deg);

  // A = Q = 0*P + 1*Q
  coefficient_assign(ctx, &A, Q);

  // B = prem(P, -Q) = (-lc(Q))^(deg(P) - deg(Q) + 1)*P + D*Q
  coefficient_neg(ctx, &B_neg, Q);
  coefficient_prem(ctx, &B, P, &B_neg);
  coefficient_pow(ctx, &U_B, coefficient_lc(&B_neg), P_deg - Q_deg + 1);

  int is_zero = 0;

  for (;;) {

    // Holds (see subres()):
    //   A ~ S_d, B = S_d-1, s = lc(S_d)
    //   A = U_A*P + V_A*Q, B = U_B*P + V_B*Q

    if (coefficient_is_zero(ctx, &B)) {
      // P and Q have a common factor, the resultant is 0
      is_zero = 1;
      break;
    }

    // d = deg(A); e = deg(B)
    size_t d = coefficient_degree_safe(ctx, &A, x);
    size_t e = coefficient_degree_safe(ctx, &B, x);
    assert(d > e);
    size_t delta = d - e;

    // C = S_e = (lc(B)^(delta-1)*B)/(s^(delta-1)), same for the cofactor
    coefficient_assign(ctx, &C, &B);
    coefficient_assign(ctx, &U_C, &U_B);
    if (delta > 1) {
      coefficient_pow(ctx, &tmp1, coefficient_lc_safe(ctx, &B, x), delta-1);
      coefficient_pow(ctx, &tmp2, &s, delta-1);
      coefficient_mul(ctx, &C, &C, &tmp1);
      coefficient_div(ctx, &C, &C, &tmp2);
      coefficient_mul(ctx, &U_C, &U_C, &tmp1);
      coefficient_div(ctx, &U_C, &U_C, &tmp2);
    }

    // Holds:
    //   C = S_e = U_C*P + V_C*Q

    if (e == 0) {
      break;
    }

    // The next element of the chain is
    //
    //   S_e-1 = prem(A, -B)/(s^delta*lc(A))
    //
    // with prem(A, -B) = a*A + D*B, where a = (-lc(B))^(delta+1) and D is the
    // pseudo-quotient. The cofactor of S_e-1 is then
    //
    //   (a*U_A + D*U_B)/(s^delta*lc(A))
    //
    // which we compute into U_B.
    if (delta == 1) {
      // The regular case. Here a = lc(B)^2 and
      //
      //   D = -lc(B)*lc(A)*x + (lc(A)*B[e-1] - lc(B)*A[d-1])
      //
      // so that
      //
      //   a*U_A + D*U_B = lc(B)*W + lc(A)*(B[e-1] - lc(B)*x)*U_B
      //   W = lc(B)*U_A - A[d-1]*U_B
      //
      // Since lc(A) divides the sum it also divides W (lc(A) and lc(B) have
      // no common factors for generic P and Q), and we divide early to keep
      // the intermediate results small.
      const coefficient_t* A_lc = coefficient_lc_safe(ctx, &A, x);
      const coefficient_t* B_lc = coefficient_lc_safe(ctx, &B, x);
      // U_A = W/lc(A)
      coefficient_mul(ctx, &U_A, &U_A, B_lc);
      coefficient_sub_mul(ctx, &U_A, coefficient_get_coefficient_safe(ctx, &A, d-1, x), &U_B);
      coefficient_div(ctx, &U_A, &U_A, A_lc);
      // tmp1 = B[e-1] - lc(B)*x
      coefficient_neg(ctx, &tmp1, B_lc);
      coefficient_shl(ctx, &tmp1, &tmp1, x, 1);
      coefficient_add(ctx, &tmp1, &tmp1, coefficient_get_coefficient_safe(ctx, &B, e-1, x));
      // U_B = (lc(B)*U_A + tmp1*U_B)/s
      coefficient_mul(ctx, &U_A, &U_A, B_lc);
      coefficient_add_mul(ctx, &U_A, &tmp1, &U_B);
      coefficient_div(ctx, &U_B, &U_A, &s);
    } else {
      // The quotient D depends only on the top delta+1 coefficients of A and
      // B, so we get it by pseudo-division of the top parts
      size_t k = e > delta ? e - delta : 0;
      coefficient_neg(ctx, &B_neg, &B);
      coefficient_pow(ctx, &a, coefficient_lc_safe(ctx, &B_neg, x), delta+1);
      coefficient_shr(ctx, &A_top, &A, x, k);
      coefficient_shr(ctx, &B_top, &B_neg, x, k);
      coefficient_pdivrem(ctx, &D, &R, &A_top, &B_top);
      // tmp1 = s^delta*lc(A)
      coefficient_pow(ctx, &tmp1, &s, delta);
      coefficient_mul(ctx, &tmp1, &tmp1, coefficient_lc_safe(ctx, &A, x));
      // U_B = (a*U_A + D*U_B)/(s^delta*lc(A))
      coefficient_mul(ctx, &U_A, &U_A, &a);
      coefficient_add_mul(ctx, &U_A, &D, &U_B);
      coefficient_div(ctx, &U_B, &U_A, &tmp1);
    }

    // B = S_e-1
#ifdef UNOPTIMIZED_SUBRESULTANT
    coefficient_neg(ctx, &B_neg, &B);
    coefficient_prem(ctx, &B, &A, &B_neg);
    coefficient_pow(ctx, &tmp1, &s, delta);
    coefficient_mul(ctx, &tmp1, &tmp1, coefficient_lc_safe(ctx, &A, x));
    coefficient_div(ctx, &B, &B, &tmp1);
#else
    S_e_1_optimized(ctx, &A, &B, &C, &s, &B, x);
#endif

    // A = C, s = lc(A)
    coefficient_swap(&A, &C);
    coefficient_swap(&U_A, &U_C);
    coefficient_assign(ctx, &s, coefficient_lc_safe(ctx, &A, x));
  }

  if (is_zero) {
    coefficient_assign_int(ctx, &C, 0);
    coefficient_assign_int(ctx, &U_C, 0);
    coefficient_assign_int(ctx, &D, 0);
  } else {
    // C = S_0 = U_C*P + V*Q, so V = (C - U_C*P)/Q
    coefficient_mul(ctx, &tmp1, &U_C, P);
    coefficient_sub(ctx, &tmp1, &C, &tmp1);
    coefficient_div(ctx, &D, &tmp1, Q);
  }

  // Move the result out (only now, the output can be the same as the input)
  coefficient_swap(res, &C);
  coefficient_swap(U, &U_C);
  coefficient_swap(V, &D);

  // Remove temps
  coefficient_destruct(&s);
  coefficient_destruct(&A);
  coefficient_destruct(&B);
  coefficient_destruct(&C);
  coefficient_destruct(&U_A);
  coefficient_destruct(&U_B);
  coefficient_destruct(&U_C);
  coefficient_destruct(&B_neg);
  coefficient_destruct(&A_top);
  coefficient_destruct(&B_top);
  coefficient_destruct(&D);
  coefficient_destruct(&R);
  coefficient_destruct(&a);
  coefficient_destruct(&tmp1);
  coefficient_destruct(&tmp2);
}

void coefficient_resultant_cofactors(const lp_polynomial_context_t* ctx, coefficient_t* res, coefficient_t* U1, coefficient_t* U2, const coefficient_t* C1, const coefficient_t* C2) {

  if (trace_is_enabled("coefficient")) {
    tracef("coefficient_resultant_cofactors("); coefficient_print(ctx, C1, trace_out); tracef(", "); coefficient_print(ctx, C2, trace_out); tracef(")\n");
  }
  STAT_INCR(coefficient, resultant_cofactors)

  assert(C1->type == COEFFICIENT_POLYNOMIAL);
  assert(C2->type == COEFFICIENT_POLYNOMIAL);
  assert(VAR(C1) == VAR(C2));
  assert(res != U1 && res != U2 && U1 != U2);

  size_t C1_deg = coefficient_degree(C1);
  size_t C2_deg = coefficient_degree(C2);

  if (C1_deg >= C2_deg) {
    resultant_cofactors(ctx, res, U1, U2, C1, C2);
  } else {
    // res(C1, C2) = (-1)^(deg(C1)*deg(C2)) * res(C2, C1)
    resultant_cofactors(ctx, res, U2, U1, C2, C1);
    if ((C1_deg % 2) && (C2_deg % 2)) {
      coefficient_neg(ctx, res, res);
      coefficient_neg(ctx, U1, U1);
      coefficient_neg(ctx, U2, U2);
    }
  }

  if (trace_is_enabled("coefficient")) {
    tracef("coefficient_resultant_cofactors() => "); coefficient_print(ctx, res, trace_out); tracef("\n");
    tracef("U1 = "); coefficient_print(ctx, U1, trace_out); tracef("\n");
    tracef("U2 = "); coefficient_print(ctx, U2, trace_out); tracef("\n");
  }
}
