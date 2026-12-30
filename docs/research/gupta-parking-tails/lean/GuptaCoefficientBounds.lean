import GuptaCoefficientIntegral
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.Polynomial.Degree.Support

namespace GuptaComponentIntegral

open Finset Polynomial GuptaSizeExpectation
open scoped BigOperators

theorem connected_coeff_recurrence (n d : ℕ) (hn : 0 < n) :
    (connectedPolynomial n).coeff d =
      (if d = 0 then 1 else 0) -
        ∑ k ∈ Finset.Ico 1 n, ((n-1).choose (k-1) : ℤ) *
          (if k*(n-k) ≤ d then (connectedPolynomial k).coeff (d-k*(n-k)) else 0) := by
  rw [connectedPolynomial_recurrence n hn, coeff_sub, coeff_one, finsetSum_coeff]
  simp only [mul_assoc, coeff_C_mul, coeff_X_pow_mul']

theorem weighted_coeff (n d : ℕ) :
    (weightedPolynomial n).coeff d =
      ∑ k ∈ Finset.Ico 2 n, ((n-1).choose k : ℤ) *
        (if k*(n-k) ≤ d then (connectedPolynomial k).coeff (d-k*(n-k)) else 0) := by
  simp only [weightedPolynomial, finsetSum_coeff, mul_assoc, coeff_C_mul, coeff_X_pow_mul']

private theorem shift_degree_le (n k : ℕ) (hk : k ≤ n) :
    k*(n-k) + k.choose 2 ≤ n.choose 2 := by
  have h := Nat.add_choose_eq k (n-k) 2
  rw [Nat.add_sub_of_le hk, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  norm_num [Finset.sum_range_succ] at h
  omega

private theorem degree_bound_sum (n : ℕ) (coefficients : ℕ → ℤ) (s : Finset ℕ)
    (hs : ∀ k ∈ s, k ≤ n) (hDegree : ∀ k ∈ s, (connectedPolynomial k).natDegree ≤ k.choose 2) :
    (∑ k ∈ s, C (coefficients k) * X^(k*(n-k)) * connectedPolynomial k).natDegree ≤ n.choose 2 := by
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  apply Finset.sup_le
  intro k hk
  change (C (coefficients k) * X^(k*(n-k)) * connectedPolynomial k).natDegree ≤ n.choose 2
  rw [mul_assoc]
  exact (natDegree_C_mul_le _ _).trans
    ((natDegree_mul_le_of_le (natDegree_X_pow_le _) (hDegree k hk)).trans (shift_degree_le n k (hs k hk)))

theorem connected_degree_le (n : ℕ) :
    (connectedPolynomial n).natDegree ≤ n.choose 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 0 < n
    · rw [connectedPolynomial_recurrence n hn]
      exact (natDegree_sub_le_of_le (by simp)
        (degree_bound_sum n _ _ (fun k hk => (Finset.mem_Ico.mp hk).2.le)
          (fun k hk => ih k (Finset.mem_Ico.mp hk).2))).trans (max_self _).le
    · have hz : n = 0 := by omega
      subst n
      simp [connectedPolynomial, Nat.strongRecOn_eq]

theorem weighted_degree_le (n : ℕ) :
    (weightedPolynomial n).natDegree ≤ n.choose 2 := by
  unfold weightedPolynomial
  exact degree_bound_sum n _ _ (fun _ hk => (Finset.mem_Ico.mp hk).2.le)
    (fun k _ => connected_degree_le k)

theorem rankWeight_eq_weighted_coeff (n : ℕ) :
    rankWeight n = 1 + ∑ j ∈ Finset.range (n.choose 2),
      ((weightedPolynomial n).coeff (j+1) : ℚ) / ((j+1 : ℕ) : ℚ) := by
  rw [rankWeight_eq_coefficients]
  congr 1
  have he (j : ℕ) : (weightedPolynomial n).coeff (j+1) = (integrandPolynomial n).coeff j := by
    rw [weightedPolynomial_eq_X_mul, coeff_X_mul]
  simp_rw [he]
  apply Finset.sum_subset
  · intro j hj
    apply Finset.mem_range.mpr
    by_contra hh
    have hdeg : (weightedPolynomial n).natDegree < j+1 := by
      have := weighted_degree_le n
      omega
    exact (Polynomial.mem_support_iff.mp hj) (he j ▸ Polynomial.coeff_eq_zero_of_natDegree_lt hdeg)
  · intro j _ hnot
    rw [Polynomial.notMem_support_iff.mp hnot, Int.cast_zero, zero_div]

end GuptaComponentIntegral
