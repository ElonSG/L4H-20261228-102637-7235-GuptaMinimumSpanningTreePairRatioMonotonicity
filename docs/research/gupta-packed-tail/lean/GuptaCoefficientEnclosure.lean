import GuptaCoefficientBounds
import Mathlib.Data.Rat.Floor

namespace GuptaComponentIntegral

open Finset Polynomial GuptaSizeExpectation
open scoped BigOperators

/-- Lower floor applied to one scaled signed coefficient. -/
def floorTerm (scale c : ℤ) (d : ℕ) : ℤ := scale * c / (d : ℤ)

/-- The upper floor bound leaves zero coefficients unchanged, as in the
sparse implementation. -/
def upperTerm (scale c : ℤ) (d : ℕ) : ℤ :=
  if c = 0 then 0 else floorTerm scale c d + 1

private theorem term_enclosure (scale c : ℤ) (d : ℕ) :
    (floorTerm scale c d : ℚ) ≤ (scale : ℚ) * (c : ℚ) / (d : ℚ) ∧
      (scale : ℚ) * (c : ℚ) / (d : ℚ) ≤ (upperTerm scale c d : ℚ) := by
  have h : (floorTerm scale c d : ℤ) = ⌊(scale : ℚ) * (c : ℚ) / (d : ℚ)⌋ := by
    rw [← Int.cast_mul, Rat.floor_intCast_div_natCast]
    rfl
  constructor
  · rw [h]
    exact Int.floor_le _
  · by_cases hc : c = 0
    · simp [hc,upperTerm]
    · rw [upperTerm, ite_eq_right hc, Int.cast_add, Int.cast_one, h]
      exact (Int.lt_floor_add_one _).le

/-- Certification rule for the finite program's integer enclosures.
Any sequence that returns the exact weighted coefficients on the indicated
range may be used in the sum. -/
theorem coefficient_enclosure (n : ℕ) (scale : ℤ) (coeff : ℕ → ℤ)
    (hCoeff : ∀ j ∈ Finset.range (n.choose 2), coeff (j+1) = (weightedPolynomial n).coeff (j+1)) :
    ((scale + ∑ j ∈ Finset.range (n.choose 2), floorTerm scale (coeff (j+1)) (j+1) : ℤ) : ℚ) ≤
      (scale : ℚ) * rankWeight n ∧
    (scale : ℚ) * rankWeight n ≤
      ((scale + ∑ j ∈ Finset.range (n.choose 2), upperTerm scale (coeff (j+1)) (j+1) : ℤ) : ℚ) := by
  rw [rankWeight_eq_weighted_coeff, mul_add, mul_one, Finset.mul_sum]
  push_cast
  constructor
  · apply add_le_add_right
    apply Finset.sum_le_sum
    intro j hj
    rw [← hCoeff j hj, ← mul_div_assoc]
    simpa using (term_enclosure scale (coeff (j+1)) (j+1)).1
  · apply add_le_add_right
    apply Finset.sum_le_sum
    intro j hj
    rw [← hCoeff j hj, ← mul_div_assoc]
    simpa using (term_enclosure scale (coeff (j+1)) (j+1)).2

end GuptaComponentIntegral
