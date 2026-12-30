import GuptaParkingUniform
import Mathlib.Algebra.Polynomial.Taylor

namespace GuptaParkingStop

open Polynomial Finset
open scoped BigOperators

noncomputable def requestPolynomial (k : ℕ) : Polynomial ℤ :=
  ∑ f ∈ parkingVectors k, X ^ totalRequest f

theorem request_polynomial_moment (k : ℕ) :
    (taylor 1 (requestPolynomial k)).coeff 1 = (∑ f ∈ parkingVectors k, totalRequest f : ℕ) := by
  unfold requestPolynomial
  simp only [map_sum, finsetSum_coeff, taylor_coeff_one, derivative_X_pow, eval_mul, eval_X,
    eval_C, eval_pow, one_pow, mul_one, Nat.cast_sum]

end GuptaParkingStop
