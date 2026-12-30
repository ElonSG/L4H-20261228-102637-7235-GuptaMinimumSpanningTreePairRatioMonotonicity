import GuptaParkingDisjointTail
import GuptaRationalTail

namespace GuptaParkingStop

open Finset GuptaSizeExpectation GuptaEdgeRatios
open scoped BigOperators

theorem rational_tail_of_parking_moments
    (hSlope : (4712 : ℝ)/10000 ≤ ∑ k ∈ Ico (2 : ℕ) 91, parkingSlope k)
    (hWeighted : (∑ k ∈ Ico (2 : ℕ) 91, (k : ℝ)*parkingSlope k) ≤ (7725 : ℝ)/1000)
    (hAnchor : rankWeight 250 ≤ (1357759184592604 : ℚ)/1125899906842624) :
    ∀ n : ℕ, 250 ≤ n →
      ratio n 0 2 < ratio (n+1) 0 2 ∧ ratio n 2 3 < ratio (n+1) 2 3 := by
  apply GuptaRationalTail.strict_tail _ _ _ hAnchor
  · intro n hn
    have hFloor := rankWeight_floor (n := n) (by omega)
    have hAnchorR : (rankWeight 250 : ℝ) ≤ (1357759184592604 : ℝ)/1125899906842624 := by
      simpa using (Rat.cast_le (K := ℝ)).2 hAnchor
    have hCeil := rankWeight_ceiling_of_anchor hn hAnchorR
    constructor
    · apply (Rat.cast_le (K := ℝ)).1
      simpa using hFloor
    · apply (Rat.cast_le (K := ℝ)).1
      simpa using hCeil
  · intro n hn
    apply (Rat.cast_le (K := ℝ)).1
    simpa using rankWeight_adjacent_tail_of_moments hn hSlope hWeighted
  · intro n hn
    apply (Rat.cast_le (K := ℝ)).1
    simpa using rankWeight_disjoint_tail hn

theorem frozen_target_of_parking_moments_and_finite
    (hSlope : (4712 : ℝ)/10000 ≤ ∑ k ∈ Ico (2 : ℕ) 91, parkingSlope k)
    (hWeighted : (∑ k ∈ Ico (2 : ℕ) 91, (k : ℝ)*parkingSlope k) ≤ (7725 : ℝ)/1000)
    (hFiniteAdj : ∀ n : ℕ, 3 ≤ n → n < 250 → ratioIncreases n 0 2)
    (hFiniteDis : ∀ n : ℕ, 4 ≤ n → n < 250 → ratioIncreases n 2 3)
    (hAnchor : rankWeight 250 ≤ (1357759184592604 : ℚ)/1125899906842624) :
    wishpool_target_prop := by
  have hTail := rational_tail_of_parking_moments hSlope hWeighted hAnchor
  constructor
  · intro n hn
    by_cases h : n < 250
    · exact hFiniteAdj n hn h
    · exact (ratioIncreases_iff n 0 2).mpr (hTail n (Nat.le_of_not_gt h)).1.le
  · intro n hn
    by_cases h : n < 250
    · exact hFiniteDis n hn h
    · exact (ratioIncreases_iff n 2 3).mpr (hTail n (Nat.le_of_not_gt h)).2.le

end GuptaParkingStop
