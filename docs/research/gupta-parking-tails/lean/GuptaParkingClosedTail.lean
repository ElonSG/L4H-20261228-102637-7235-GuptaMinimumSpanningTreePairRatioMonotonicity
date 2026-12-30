import GuptaParkingMomentJoin
import GuptaParkingMomentBounds
import GuptaParkingTailJoin

namespace GuptaParkingStop

open Finset GuptaSizeExpectation GuptaEdgeRatios
open scoped BigOperators

theorem certifiedParkingSlopeBounds :
    ((4712 : ℝ)/10000 ≤ ∑ k ∈ Ico (2 : ℕ) 91, parkingSlope k) ∧
      (∑ k ∈ Ico (2 : ℕ) 91, (k : ℝ)*parkingSlope k) ≤ (7725 : ℝ)/1000 :=
  parkingSlope_bounds_of_firstStopMoments firstStopMoment_at_ninety

theorem rational_tail_of_anchor
    (hAnchor : rankWeight 250 ≤ (1357759184592604 : ℚ)/1125899906842624) :
    ∀ n : ℕ, 250 ≤ n →
      ratio n 0 2 < ratio (n+1) 0 2 ∧ ratio n 2 3 < ratio (n+1) 2 3 :=
  rational_tail_of_parking_moments certifiedParkingSlopeBounds.1 certifiedParkingSlopeBounds.2 hAnchor

theorem frozen_target_of_certified_tails
    (hFiniteAdj : ∀ n : ℕ, 3 ≤ n → n < 250 → ratioIncreases n 0 2)
    (hFiniteDis : ∀ n : ℕ, 4 ≤ n → n < 250 → ratioIncreases n 2 3)
    (hAnchor : rankWeight 250 ≤ (1357759184592604 : ℚ)/1125899906842624) :
    wishpool_target_prop :=
  frozen_target_of_parking_moments_and_finite
    certifiedParkingSlopeBounds.1 certifiedParkingSlopeBounds.2 hFiniteAdj hFiniteDis hAnchor

end GuptaParkingStop
