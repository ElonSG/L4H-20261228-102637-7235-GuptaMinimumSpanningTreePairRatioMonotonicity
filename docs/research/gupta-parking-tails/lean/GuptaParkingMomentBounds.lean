import GuptaParkingFirstStopReplay
import GuptaUniformParkingMoment
import GuptaParkingBetaBounds

namespace GuptaParkingStop

open Finset
open scoped BigOperators

private theorem count_eq_circular (k : ℕ) (hk : 2 ≤ k) :
    (parkingVectors k).card = countFromCircularParking k := by
  let _ : NeZero k := ⟨by omega⟩
  have h : (parkingVectors k).card * k = k ^ (k-1) := parking_card k
  have hPow : k^(k-1) = k^(k-2)*k := by
    conv_lhs => rw [show k-1 = (k-2)+1 by omega, pow_succ]
  exact Nat.eq_of_mul_eq_mul_right (by omega) (h.trans hPow)

private theorem floor_le_ratio (a d : ℕ) (hd : 0 < d) :
    ((a / d : ℕ) : ℝ) ≤ (a : ℝ) / d := by
  apply (le_div_iff₀ (Nat.cast_pos.mpr hd)).mpr
  exact_mod_cast Nat.div_mul_le_self a d

private theorem ratio_le_ceil (a d : ℕ) (hd : 0 < d) :
    (a : ℝ) / d ≤ (((a+d-1) / d : ℕ) : ℝ) := by
  apply (div_le_iff₀ (Nat.cast_pos.mpr hd)).mpr
  have h := Nat.lt_mul_div_succ (a+d-1) hd
  rw [Nat.mul_add, Nat.mul_one] at h
  have hdvd : a ≤ ((a+d-1) / d) * d := by
    rw [mul_comm]
    omega
  exact_mod_cast hdvd

private theorem parkingSlope_eq_momentRatio (moments : Array ℕ) (k : ℕ) (hk : 2 ≤ k)
    (hMoment : (∑ f ∈ parkingVectors k, totalRequest f) = moments[k]!)
    (hp : 2 * moments[k]! ≤ momentMaximum k) :
    parkingSlope k = (momentNumerator moments k : ℝ) / (momentDenominator k : ℝ) := by
  rw [parkingSlope, conditionalMean_zero_eq, hMoment, count_eq_circular k hk]
  unfold momentNumerator momentDenominator momentMaximum at *
  rw [Nat.cast_sub hp]
  push_cast
  have hkSub : ((k-1 : ℕ) : ℝ) = (k : ℝ)-1 := by
    exact_mod_cast (Nat.cast_sub (R := ℝ) (show 1 ≤ k by omega))
  rw [hkSub]
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hC : (countFromCircularParking k : ℝ) ≠ 0 := by
    unfold countFromCircularParking
    positivity
  field_simp [hkR, hC]

theorem parkingSlope_bounds_of_firstStopMoments
    (hMoment : ∀ k ∈ Ico (2 : ℕ) 91,
        (∑ f ∈ parkingVectors k, totalRequest f) = (firstStopMoments 90)[k]!) :
    ((4712 : ℝ)/10000 ≤ ∑ k ∈ Ico (2 : ℕ) 91, parkingSlope k) ∧
      (∑ k ∈ Ico (2 : ℕ) 91, (k : ℝ)*parkingSlope k) ≤ (7725 : ℝ)/1000 := by
  let moments := firstStopMoments 90
  have hLower := congrArg (fun t : ℕ × ℕ × Bool => t.1) replayMomentBounds_ninety
  have hUpper := congrArg (fun t : ℕ × ℕ × Bool => t.2.1) replayMomentBounds_ninety
  have hOK := congrArg (fun t : ℕ × ℕ × Bool => t.2.2) replayMomentBounds_ninety
  simp only [replayMomentBounds] at hLower hUpper hOK
  have hNonneg : ∀ k ∈ Ico 2 91, 2 * moments[k]! ≤ momentMaximum k :=
    of_decide_eq_true hOK
  have hScale : 0 < (momentScale : ℝ) := by norm_num [momentScale]
  have hTerm (k : ℕ) (hk : k ∈ Ico 2 91) :
      (roundedLower moments k : ℝ) ≤ (momentScale : ℝ) * parkingSlope k ∧
      (momentScale : ℝ) * ((k : ℝ) * parkingSlope k) ≤ (roundedWeightedUpper moments k : ℝ) := by
    have hk2 := (mem_Ico.mp hk).1
    have hk0 : 0 < k := by omega
    have hd : 0 < momentDenominator k := by
      unfold momentDenominator countFromCircularParking
      positivity
    rw [parkingSlope_eq_momentRatio moments k hk2 (hMoment k hk) (hNonneg k hk)]
    constructor
    · unfold roundedLower
      simpa only [Nat.cast_mul, mul_div_assoc] using
        (floor_le_ratio (momentScale * momentNumerator moments k) (momentDenominator k) hd)
    · unfold roundedWeightedUpper
      simpa only [Nat.cast_mul, mul_assoc, mul_div_assoc] using
        (ratio_le_ceil (momentScale*k*momentNumerator moments k) (momentDenominator k) hd)
  have hl : (471200346 : ℝ) ≤ (momentScale : ℝ) * ∑ k ∈ Ico 2 91, parkingSlope k := by
    rw [mul_sum]
    have h : (∑ k ∈ Ico 2 91, (roundedLower moments k : ℝ)) = 471200346 := by
      exact_mod_cast hLower
    rw [← h]
    exact sum_le_sum fun k hk => (hTerm k hk).1
  have hu : (momentScale : ℝ) * (∑ k ∈ Ico (2 : ℕ) 91, (k : ℝ) * parkingSlope k) ≤ 7724175301 := by
    rw [mul_sum]
    have h : (∑ k ∈ Ico 2 91, (roundedWeightedUpper moments k : ℝ)) = 7724175301 := by
      exact_mod_cast hUpper
    rw [← h]
    exact sum_le_sum fun k hk => (hTerm k hk).2
  norm_num [momentScale] at hl hu
  constructor <;> linarith

end GuptaParkingStop

#print axioms GuptaParkingStop.parkingSlope_bounds_of_firstStopMoments
