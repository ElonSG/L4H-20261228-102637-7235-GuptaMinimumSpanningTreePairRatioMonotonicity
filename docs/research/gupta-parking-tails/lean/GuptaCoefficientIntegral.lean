import GuptaConnectivityRecurrence
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Topology.Algebra.Polynomial

namespace GuptaComponentIntegral

open Finset Polynomial
open GuptaSizeExpectation
open scoped BigOperators

/-- Integer connectivity polynomial built from the fixed-root recurrence. -/
noncomputable def connectedPolynomial (n : ℕ) : Polynomial ℤ :=
  Nat.strongRecOn n fun n lower =>
    if n = 0 then 0 else
      1 - ∑ k ∈ (Finset.Ico 1 n).attach,
        C ((n-1).choose (k.val-1) : ℤ) * X ^ (k.val*(n-k.val)) *
          lower k.val (Finset.mem_Ico.mp k.property).2

theorem connectedPolynomial_recurrence (n : ℕ) (hn : 0 < n) :
    connectedPolynomial n =
      1 - ∑ k ∈ Finset.Ico 1 n,
        C ((n-1).choose (k-1) : ℤ) * X^(k*(n-k)) * connectedPolynomial k := by
  unfold connectedPolynomial
  rw [Nat.strongRecOn_eq, ite_eq_right (Nat.ne_of_gt hn)]
  change 1 - (∑ k ∈ (Finset.Ico 1 n).attach,
    C ((n-1).choose (k.val-1) : ℤ) * X^(k.val*(n-k.val)) * connectedPolynomial k.val) = _
  congr 1
  exact Finset.sum_attach _ (fun k =>
    C ((n-1).choose (k-1) : ℤ) * X^(k*(n-k)) * connectedPolynomial k)

theorem connectedPolynomial_eval (n : ℕ) (q : ℝ) :
    (connectedPolynomial n).eval₂ (Int.castRingHom ℝ) q = standardPolynomial n q := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simp [connectedPolynomial, Nat.strongRecOn_eq, standardPolynomial]
    · rw [connectedPolynomial_recurrence n (Nat.pos_of_ne_zero hn),
        standardPolynomial_recurrence n (Nat.pos_of_ne_zero hn)]
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_finsetSum,
        Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
        Int.coe_castRingHom, Int.cast_natCast]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      rw [ih k (Finset.mem_Ico.mp hk).2]

/-- The integral of the component polynomial with one exponent subtracted. -/
noncomputable def integrandPolynomial (n : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.Ico 2 n, C ((n-1).choose k : ℤ) * X^(k*(n-k)-1) * connectedPolynomial k

theorem integrand_eval (n : ℕ) (q : ℝ) :
    (integrandPolynomial n).eval₂ (Int.castRingHom ℝ) q =
      ∑ k ∈ Finset.Ico 2 n, ((n-1).choose k : ℝ) *
        q^(k*(n-k)-1) * standardPolynomial k q := by
  unfold integrandPolynomial
  simp only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C, connectedPolynomial_eval,
    Int.coe_castRingHom, Int.cast_natCast]

/-- The coefficient recurrence used for the weighted polynomial, before
the shift accounting for division by q in its integral. -/
noncomputable def weightedPolynomial (n : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.Ico 2 n, C ((n-1).choose k : ℤ) * X^(k*(n-k)) * connectedPolynomial k

theorem weightedPolynomial_eq_X_mul (n : ℕ) :
    weightedPolynomial n = X * integrandPolynomial n := by
  unfold weightedPolynomial integrandPolynomial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hp : 0 < k*(n-k) := Nat.mul_pos (by have := (Finset.mem_Ico.mp hk).1; omega)
    (Nat.sub_pos_of_lt (Finset.mem_Ico.mp hk).2)
  have hExp : k*(n-k) = 1+(k*(n-k)-1) := by omega
  nth_rw 1 [hExp]
  rw [pow_add, pow_one]
  ring

theorem integral_polynomial (p : Polynomial ℤ) :
    (∫ q in (0 : ℝ)..1, p.eval₂ (Int.castRingHom ℝ) q) =
      ∑ j ∈ p.support, (p.coeff j : ℝ) / ((j+1 : ℕ) : ℝ) := by
  simp only [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  rw [intervalIntegral.integral_finsetSum (fun i _ => Continuous.intervalIntegrable
    (by fun_prop) _ _)]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Int.coe_castRingHom]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp [div_eq_mul_inv]

theorem rankWeight_eq_coefficients (n : ℕ) :
    rankWeight n = 1 + ∑ j ∈ (integrandPolynomial n).support,
      ((integrandPolynomial n).coeff j : ℚ) / ((j+1 : ℕ) : ℚ) := by
  apply Rat.cast_injective (α := ℝ)
  simp only [Rat.cast_add, Rat.cast_one, Rat.cast_sum, Rat.cast_intCast, Rat.cast_div, Rat.cast_natCast]
  rw [← integral_polynomial, rankWeight_integral]
  congr 1
  have hC (k : ℕ) : Continuous (standardPolynomial k) := by
    rw [← funext (connectedPolynomial_eval k)]
    exact (connectedPolynomial k).continuous_eval₂ (Int.castRingHom ℝ)
  simp_rw [integrand_eval, mul_assoc]
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    Continuous.intervalIntegrable (by have := hC i; fun_prop) _ _)]
  apply Finset.sum_congr rfl
  intro k _
  rw [intervalIntegral.integral_const_mul]

end GuptaComponentIntegral
