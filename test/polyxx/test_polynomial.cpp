#define DOCTEST_CONFIG_IMPLEMENT_WITH_MAIN
#include <polyxx.h>

#include "doctest.h"

#include <stdexcept>
#include <vector>

using namespace poly;

TEST_CASE("polynomial::properties") {
  Variable x("x");
  Variable y("y");
  Polynomial p1;
  Polynomial p2(Integer(5));
  Polynomial p3 = 3*x;
  Polynomial p4 = 3*x*y*y + 7*x;

  CHECK(is_zero(p1));
  CHECK_FALSE(is_zero(p2));
  CHECK_FALSE(is_zero(p3));
  CHECK_FALSE(is_zero(p4));

  CHECK(is_constant(p1));
  CHECK(is_constant(p2));
  CHECK_FALSE(is_constant(p3));
  CHECK_FALSE(is_constant(p4));

  CHECK_FALSE(is_linear(p1));
  CHECK_FALSE(is_linear(p2));
  CHECK(is_linear(p3));
  CHECK_FALSE(is_linear(p4));

  CHECK(is_lc_constant(p1));
  CHECK(is_lc_constant(p2));
  CHECK(is_lc_constant(p3));
  CHECK_FALSE(is_lc_constant(p4));

  CHECK(degree(p1) == 0);
  CHECK(degree(p2) == 0);
  CHECK(degree(p3) == 1);
  CHECK(degree(p4) == 2);

  CHECK(is_univariate(p3));
}

TEST_CASE("polynomial::resultant") {
  Variable y("y");
  Variable x("x");
  Polynomial p = 1 * pow(x, 6) + 2 * pow(x, 5) + 3 * y - 1;
  Polynomial q = 7 * pow(x, 5) + 5 * pow(x, 4);
  Polynomial r = resultant(p, q);
  CHECK(r == 28588707 * pow(y, 5) - 49925970 * pow(y, 4) + 34802730 * pow(y, 3) - 12107160 * pow(y, 2) + 2102235 * y - 145774);
}

TEST_CASE("polynomial::discriminant") {
  Variable y("y");
  Variable x("x");
  Polynomial p = 1 * pow(x, 6) + 2 * pow(x, 5) + 3 * y - 1;
  Polynomial d = discriminant(p);
  CHECK(d == 11337408 * pow(y, 5) - 35095680 * pow(y, 4) + 34197120 * pow(y, 3) - 14999040 * pow(y, 2) + 3099840 * y - 246656);
}

/** Degree of p in x (0 if x is not the main variable of p) */
static std::size_t degree_in(const Polynomial& p, const Variable& x) {
  return (!is_constant(p) && main_variable(p) == x) ? degree(p) : 0;
}

/** Check resultant_cofactors(p, q) in both orders, with x the main variable */
static void check_resultant_cofactors(const Polynomial& p, const Polynomial& q, const Variable& x) {
  for (int swap = 0; swap < 2; ++swap) {
    const Polynomial& f = swap ? q : p;
    const Polynomial& g = swap ? p : q;
    Cofactors c = resultant_cofactors(f, g);
    CHECK(c.value == resultant(f, g));
    CHECK(c.a * f + c.b * g == c.value);
    CHECK(degree_in(c.a, x) < degree(g));
    CHECK(degree_in(c.b, x) < degree(f));
  }
}

TEST_CASE("polynomial::resultant_cofactors") {
  Variable z("z");
  Variable y("y");
  Variable x("x");

  // Simple case with known cofactors
  {
    Polynomial p = pow(x, 2) + y;
    Polynomial q = x + z;
    Cofactors c = resultant_cofactors(p, q);
    CHECK(c.value == pow(z, 2) + y);
    CHECK(c.a == Polynomial(Integer(1)));
    CHECK(c.b == z - x);
  }
  // Degree gaps in the subresultant chain
  check_resultant_cofactors(
      1 * pow(x, 6) + 2 * pow(x, 5) + 3 * y - 1,
      7 * pow(x, 5) + 5 * pow(x, 4), x);
  // Both degrees odd (sign change when swapping)
  check_resultant_cofactors(
      y * pow(x, 5) + 3 * z * pow(x, 2) - x + y * z,
      (z + 1) * pow(x, 3) + y * y * x - 2, x);
  // Same degree
  check_resultant_cofactors(
      (y - z) * pow(x, 4) + pow(x, 3) + y * x + 7,
      3 * pow(x, 4) - z * pow(x, 2) + y * y, x);
  // Dense, regular chain
  check_resultant_cofactors(
      (y + 2) * pow(x, 4) + z * pow(x, 3) - 3 * pow(x, 2) + (y - z) * x + 5,
      2 * pow(x, 3) + (z - 1) * pow(x, 2) + y * x - z, x);
  // Linear polynomials
  check_resultant_cofactors(y * x + z, (z + 1) * x - y, x);
  check_resultant_cofactors(pow(x, 4) + y * x + z, 2 * x - y, x);
  // Univariate
  check_resultant_cofactors(pow(x, 3) - 2 * x + 5, 3 * pow(x, 2) + x - 1, x);
  // Common factor: resultant and cofactors are zero
  {
    Polynomial h = y * pow(x, 2) + x - z;
    Polynomial p = h * (x + y);
    Polynomial q = h * (pow(x, 2) - z * x + 1);
    check_resultant_cofactors(p, q, x);
    Cofactors c = resultant_cofactors(p, q);
    CHECK(is_zero(c.value));
    CHECK(is_zero(c.a));
    CHECK(is_zero(c.b));
  }
}

TEST_CASE("polynomial::discriminant_cofactors") {
  Variable z("z");
  Variable y("y");
  Variable x("x");

  // Known cofactors
  {
    Polynomial p = pow(x, 2) + y * x + z;
    Cofactors c = discriminant_cofactors(p);
    CHECK(c.value == 4 * z - pow(y, 2));
    CHECK(c.a == Polynomial(Integer(4)));
    CHECK(c.b == -2 * x - y);
  }
  // Non-constant leading coefficients, sparse and dense
  std::vector<Polynomial> ps = {
      1 * pow(x, 6) + 2 * pow(x, 5) + 3 * y - 1,
      y * pow(x, 2) + z * x + 3,
      (y + z) * pow(x, 3) + y * pow(x, 2) - z * x + 2,
      3 * z * pow(x, 4) - y * pow(x, 2) + x + y * z,
      2 * pow(x, 5) - 3 * pow(x, 3) + x + 7,
  };
  for (const Polynomial& p : ps) {
    Cofactors c = discriminant_cofactors(p);
    CHECK(c.value == discriminant(p));
    CHECK(c.a * p + c.b * derivative(p) == c.value);
  }
  // Repeated root: discriminant is zero
  {
    Polynomial p = pow(x + y, 2) * (x - z);
    Cofactors c = discriminant_cofactors(p);
    CHECK(is_zero(c.value));
    CHECK(c.a * p + c.b * derivative(p) == c.value);
  }
  // No cofactors for degree < 2
  CHECK_THROWS_AS(discriminant_cofactors(2 * x + y), std::invalid_argument);
  CHECK_THROWS_AS(discriminant_cofactors(Polynomial(Integer(3))), std::invalid_argument);
}

TEST_CASE("polynomial::psc") {
  Variable y("y");
  Variable x("x");
  Polynomial p = 1 * pow(x, 6) + 2 * pow(x, 5) + 3 * y - 1;
  Polynomial q = 7 * pow(x, 5) + 5 * pow(x, 4);
  auto tmp = psc(p, q);

  CHECK(tmp.size() == 6);
  CHECK(tmp[0] == 28588707 * pow(y, 5) - 49925970 * pow(y, 4) + 34802730 * pow(y, 3) - 12107160 * pow(y, 2) + 2102235 * y - 145774);
  CHECK(tmp[1] == 416745 * y * y * y - 416745 * y * y + 138915 * y - 15435);
  CHECK(tmp[2] == Integer(0));
  CHECK(tmp[3] == Integer(0));
  CHECK(tmp[4] == Integer(-45));
  CHECK(tmp[5] == Integer(7));
}

TEST_CASE("polynomial::operator<<") {
  Variable y("y");
  Variable x("x");
  Polynomial p = 1 * pow(x, 6) + 2 * pow(x, 5) + 3 * y - 1;
  std::stringstream out;
  out << p;
  CHECK(out.str() == "1*x^6 + 2*x^5 + (3*y - 1)");
}

TEST_CASE("polynomial::constructor") {
  Variable y("y");
  Variable x("x");
  Polynomial p = 1 * pow(x, 6) + 2 * pow(x, 5) + 3 * y - 1;
  lp_polynomial_t* ptr = p.get_internal();

  Polynomial p_cp(p);
  Polynomial p_mv(std::move(p));
  CHECK(ptr == p_mv.get_internal());
  CHECK(ptr != p_cp.get_internal());
  CHECK(p_cp == p_mv);

  Polynomial p_mv_a, p_cp_a;
  p_cp_a = p_cp;
  p_mv_a = std::move(p_mv);
  CHECK(p_cp == p_cp_a);
  CHECK(ptr == p_mv_a.get_internal());
}

TEST_CASE("polynomial::evaluate") {
  Variable x("x");
  Variable y("y");
  Polynomial p1 = 1 * pow(x, 6) + 2 * pow(x, 5) + 3 * y - 1;
  Polynomial p2 = 1 * y * pow(x + 1, 4);

  // full assignment
  Assignment a;
  a.set(x, -1);
  a.set(y, 2);
  CHECK(a.has(x));
  CHECK(a.has(y));

  CHECK(evaluate(p1, a) == Value(4));
  CHECK(evaluate_constraint(p1, a, SignCondition::GE) == true);
  CHECK(evaluate_constraint(p1, a, SignCondition::LT) == false);
  CHECK(evaluate_constraint(p1, a, SignCondition::EQ) == false);
  CHECK(evaluate_constraint_subs(p1, a, SignCondition::GE) == 1);
  CHECK(evaluate_constraint_subs(p1, a, SignCondition::LT) == 0);
  CHECK(evaluate_constraint_subs(p1, a, SignCondition::EQ) == 0);

  CHECK(evaluate(p2, a) == Value(0));
  CHECK(evaluate_constraint(p2, a, SignCondition::GE) == true);
  CHECK(evaluate_constraint(p2, a, SignCondition::LT) == false);
  CHECK(evaluate_constraint(p2, a, SignCondition::EQ) == true);
  CHECK(evaluate_constraint_subs(p2, a, SignCondition::GE) == 1);
  CHECK(evaluate_constraint_subs(p2, a, SignCondition::LT) == 0);
  CHECK(evaluate_constraint_subs(p2, a, SignCondition::EQ) == 1);

  // partial assignment
  a.unset(y);
  CHECK(a.has(x));
  CHECK(!a.has(y));

  CHECK(evaluate_constraint_subs(p1, a, SignCondition::GE) == -1);
  CHECK(evaluate_constraint_subs(p1, a, SignCondition::LT) == -1);
  CHECK(evaluate_constraint_subs(p1, a, SignCondition::EQ) == -1);

  CHECK(evaluate_constraint(p2, a, SignCondition::GE) == true);
  CHECK(evaluate_constraint(p2, a, SignCondition::LT) == false);
  CHECK(evaluate_constraint(p2, a, SignCondition::EQ) == true);
  CHECK(evaluate_constraint_subs(p2, a, SignCondition::GE) == 1);
  CHECK(evaluate_constraint_subs(p2, a, SignCondition::LT) == 0);
  CHECK(evaluate_constraint_subs(p2, a, SignCondition::EQ) == 1);
}
