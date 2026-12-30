import GuptaMergerCount
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace GuptaSizeExpectation

open Finset
open scoped BigOperators

/-- The rank-based expression for `W_n` in the written solution, before
identifying it with the expected total of the exponential edge weights. -/
noncomputable def rankWeight (n : ℕ) : ℚ := 1 + ∑ k ∈ Finset.Ico 2 n, sizeFrequency n k

/-- Equation (A) of the existing written solution, for the rank expression.
The stochastic identification of that expression is a separate step. -/
theorem rankWeight_difference (n : ℕ) (hn : 2 ≤ n) :
    rankWeight n - rankWeight (n+1) =
      (∑ k ∈ Finset.Ico 2 n, (1-(k : ℚ)/(n : ℚ)) *
        (sizeFrequency n k - sizeFrequency (n+1) k)) - 2/((n : ℚ)^2*((n : ℚ)+1)) := by
  classical
  have hRange : Finset.Ico 2 (n+1) = insert n (Finset.Ico 2 n) := by
    ext k
    simp only [mem_Ico, mem_insert]
    omega
  have hEnd : n ∉ Finset.Ico 2 n := by simp
  have hN : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (n : ℚ)+1 ≠ 0 := by positivity
  let d := fun k => sizeFrequency n k - sizeFrequency (n+1) k
  have hA := sum_sizeFrequency_nonfinal hn
  have hB := sum_sizeFrequency_nonfinal (n := n+1) (by omega)
  rw [hRange, Finset.sum_insert hEnd, Nat.cast_add, Nat.cast_one] at hB
  have hDiff : ∑ k ∈ Finset.Ico 2 n, (k : ℚ)*d k =
      (n : ℚ)*sizeFrequency (n+1) n - 2/((n : ℚ)*((n : ℚ)+1)) := by
    simp only [d, mul_sub, Finset.sum_sub_distrib]
    rw [hA, eq_sub_of_add_eq' hB]
    field_simp [hN, hN1]
    ring
  have hLeft : rankWeight n - rankWeight (n+1) =
      (∑ k ∈ Finset.Ico 2 n, d k) - sizeFrequency (n+1) n := by
    unfold rankWeight
    rw [hRange, Finset.sum_insert hEnd]
    simp only [d, Finset.sum_sub_distrib]
    ring
  have hRight : (∑ k ∈ Finset.Ico 2 n, (1-(k : ℚ)/(n : ℚ)) * d k) =
      (∑ k ∈ Finset.Ico 2 n, d k) - (∑ k ∈ Finset.Ico 2 n, (k : ℚ)*d k)/(n : ℚ) := by
    simp only [sub_mul, one_mul, Finset.sum_sub_distrib, div_mul_eq_mul_div₀, Finset.sum_div]
  rw [hLeft]
  change _ = (∑ k ∈ Finset.Ico 2 n, (1-(k : ℚ)/(n : ℚ))*d k) - _
  rw [hRight, hDiff]
  field_simp [hN, hN1]
  ring

end GuptaSizeExpectation
