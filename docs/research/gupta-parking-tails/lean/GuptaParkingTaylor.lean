import GuptaParkingRequestPolynomial
import GuptaCoefficientBounds
import Mathlib.Algebra.Polynomial.Roots

namespace GuptaParkingStop

open Polynomial Finset GuptaComponentIntegral
open scoped BigOperators

theorem connected_eq_request_polynomial {k : ℕ} (hk : 0 < k) :
    connectedPolynomial k = (1-X)^(k-1) * requestPolynomial k := by
  let r := Int.castRingHom ℝ
  apply Polynomial.map_injective r Int.cast_injective
  apply Polynomial.eq_of_infinite_eval_eq
  have h : {x : ℝ | eval x ((connectedPolynomial k).map r) =
      eval x (((1-X)^(k-1) * requestPolynomial k).map r)} = Set.univ := by
    ext u
    simp only [Set.mem_ofPred_eq,Set.mem_univ,iff_true]
    rw [Polynomial.eval_map, Polynomial.eval_map, connectedPolynomial_eval]
    rw [← parkingPolynomial_eq_connectivity k hk u, parkingPolynomial_eq_numerator]
    simp only [requestPolynomial,eval₂_mul,eval₂_pow,eval₂_sub,eval₂_one,eval₂_X,eval₂_finsetSum]
  rw [h]
  exact Set.infinite_univ

theorem connected_taylor_parking_moment {k : ℕ} (hk : 0 < k) :
    (taylor 1 (connectedPolynomial k)).coeff k =
      (-1 : ℤ)^(k-1) * (∑ f ∈ parkingVectors k, totalRequest f : ℕ) := by
  rw [connected_eq_request_polynomial hk]
  have hk' : 1+(k-1) = k := by omega
  have hTaylor : taylor 1 ((1-X)^(k-1) * requestPolynomial k) =
      C ((-1 : ℤ)^(k-1)) * X^(k-1) * taylor 1 (requestPolynomial k) := by
    rw [taylor_apply,mul_comp,pow_comp,sub_comp,one_comp,X_comp]
    simp only [C_1,sub_add_eq_sub_sub_swap,sub_self,zero_sub]
    rw [show -(X : Polynomial ℤ) = C (-1) * X by simp, mul_pow, ← C_pow]
    rfl
  rw [hTaylor, mul_assoc, coeff_C_mul]
  conv_lhs => arg 2; arg 2; rw [← hk']
  rw [coeff_X_pow_mul, request_polynomial_moment]

theorem connected_taylor_coeff_sum (k : ℕ) :
    (taylor (1 : ℤ) (connectedPolynomial k)).coeff k =
      ∑ j ∈ Finset.range (k.choose 2+1),
        (j.choose k : ℤ) * (connectedPolynomial k).coeff j := by
  rw [taylor_coeff, hasseDeriv_apply]
  unfold Polynomial.sum
  simp only [eval_finsetSum,eval_monomial,one_pow,mul_one]
  apply Finset.sum_subset
  · intro j hj
    refine Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
    have hDeg := le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hj)
    exact hDeg.trans (connected_degree_le k)
  · intro j _ hj
    rw [Polynomial.notMem_support_iff.mp hj, mul_zero]

end GuptaParkingStop
