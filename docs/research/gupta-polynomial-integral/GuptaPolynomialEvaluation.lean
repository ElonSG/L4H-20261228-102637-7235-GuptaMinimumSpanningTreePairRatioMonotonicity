import GuptaComponentIntegral

namespace GuptaComponentIntegral

open GuptaComponentCount GuptaSizeExpectation
open Finset
open scoped BigOperators Classical

variable {n : ℕ}

noncomputable def signedCoefficient (m j : ℕ) : ℤ :=
  (-1 : ℤ)^j * (m.choose j : ℤ)

theorem integral_expansion (d m : ℕ) :
    (∫ q in (0 : ℝ)..1, q^d * (1-q)^m) =
      ∑ j ∈ Finset.range (m+1), (signedCoefficient m j : ℝ) / ((d+j+1 : ℕ) : ℝ) := by
  have hPoly (q : ℝ) : q^d * (1-q)^m =
      ∑ j ∈ Finset.range (m+1), (signedCoefficient m j : ℝ) * q^(d+j) := by
    rw [sub_eq_add_neg, add_comm, add_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold signedCoefficient
    push_cast
    rw [one_pow, mul_one, neg_pow, pow_add]
    ring
  simp_rw [hPoly]
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    Continuous.intervalIntegrable (by fun_prop) _ _)]
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp [div_eq_mul_inv]

noncomputable def rationalAppearance (x : Fin n) (s : Finset (Fin n)) : ℚ :=
  (crossing s : ℚ) * ∑ es ∈ connectedSets x s,
    ∑ j ∈ Finset.range (es.card+1), (signedCoefficient es.card j : ℚ) /
      ((crossing s-1+((internalEdges (· ∈ s)).card-es.card)+j+1 : ℕ) : ℚ)

/-- The exact, signed-monomial evaluation of the fixed-set probability.
Only rational arithmetic is required on the right. -/
theorem fixedCount_eq_rationalAppearance {s : Finset (Fin n)} {x y : Fin n}
    (hx : x ∈ s) (hy : y ∉ s) :
    (fixedCount s : ℚ)/(orderCount n : ℚ) = rationalAppearance x s := by
  apply Rat.cast_injective (α := ℝ)
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, fixedCount_integral hx hy]
  unfold rationalAppearance
  simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_sum, Rat.cast_div, Rat.cast_intCast]
  have hIntegral :
      (∫ q in (0 : ℝ)..1, q^(crossing s-1)*connectivity x s q) =
        ∑ es ∈ connectedSets x s,
          ∫ q in (0 : ℝ)..1, q^(crossing s-1) *
            (q^((internalEdges (· ∈ s)).card-es.card) * (1-q)^es.card) := by
    simp_rw [connectivity, Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum (fun i _ =>
      Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [hIntegral]
  congr 1
  apply Finset.sum_congr rfl
  intro es _
  simp_rw [← mul_assoc, ← pow_add, integral_expansion]

end GuptaComponentIntegral
