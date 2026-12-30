import GuptaParkingBetaBounds

namespace GuptaParkingStop

open Finset GuptaBetaDifference GuptaSizeExpectation
open scoped BigOperators

theorem rankWeight_drop_real (n : ℕ) (hn : 2 ≤ n) :
    (rankWeight n : ℝ) - (rankWeight (n+1) : ℝ) =
      (∑ k ∈ Ico 2 n, (1-(k : ℝ)/n)*sizeDrop n k) -
        2/((n : ℝ)^2*((n : ℝ)+1)) := by
  have h := congrArg (fun x : ℚ => (x : ℝ)) (rankWeight_difference n hn)
  push_cast at h
  simpa only [sizeDrop] using h

theorem rankWeight_adjacent_tail_of_moments {n : ℕ} (hn : 250 ≤ n)
    (hSlope : (4712 : ℝ)/10000 ≤ ∑ k ∈ Ico (2 : ℕ) 91, parkingSlope k)
    (hWeighted : (∑ k ∈ Ico (2 : ℕ) 91, (k : ℝ)*parkingSlope k) ≤ (7725 : ℝ)/1000) :
    (4712 : ℝ)/10000 - ((7725 : ℝ)/1000+89/12+2)/n ≤
      (n : ℝ)*((n : ℝ)+1)*((rankWeight n : ℝ)-(rankWeight (n+1) : ℝ)) := by
  let scale : ℝ := (n : ℝ)*((n : ℝ)+1)
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hSub : Ico (2 : ℕ) 91 ⊆ Ico 2 n := by
    intro k hk
    simp only [mem_Ico] at hk ⊢
    omega
  have hSmall :
      (∑ k ∈ Ico (2 : ℕ) 91, scale*((1-(k : ℝ)/n)*sizeDrop n k)) ≤
        ∑ k ∈ Ico 2 n, scale*((1-(k : ℝ)/n)*sizeDrop n k) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hSub
    intro k hk _
    have hkR := Finset.mem_Ico.mp hk
    have hWeight : 0 ≤ 1-(k : ℝ)/n := sub_nonneg.mpr ((div_le_one hN).mpr (Nat.cast_le.mpr hkR.2.le))
    exact mul_nonneg (by dsimp [scale]; positivity)
      (mul_nonneg hWeight (sizeDrop_nonneg (by omega) hkR.2))
  have hLower :
      (∑ k ∈ Ico (2 : ℕ) 91, ((1-(k : ℝ)/n)*parkingSlope k - 1/(12*(n : ℝ)))) ≤
        ∑ k ∈ Ico (2 : ℕ) 91, scale*((1-(k : ℝ)/n)*sizeDrop n k) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hkR := Finset.mem_Ico.mp hk
    rw [← mul_assoc]
    exact sizeDrop_weighted_lower (by omega) (by omega)
  have hSum :
      (∑ k ∈ Ico (2 : ℕ) 91, ((1-(k : ℝ)/n)*parkingSlope k - 1/(12*(n : ℝ)))) =
      (∑ k ∈ Ico (2 : ℕ) 91, parkingSlope k) -
        (∑ k ∈ Ico (2 : ℕ) 91, (k : ℝ)*parkingSlope k)/n - 89/(12*(n : ℝ)) := by
    simp_rw [sub_mul,div_mul_eq_mul_div]
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_div,Finset.sum_const]
    norm_num [Nat.card_Ico]
    ring
  have hScale : scale*(2/((n : ℝ)^2*((n : ℝ)+1))) = 2/(n : ℝ) := by
    dsimp [scale]
    field_simp [hN.ne',show (n : ℝ)+1 ≠ 0 by positivity]
  have hUpper := div_le_div_of_nonneg_right hWeighted hN.le
  have hComb := hLower.trans hSmall
  rw [hSum, ← Finset.mul_sum] at hComb
  rw [rankWeight_drop_real n (by omega)]
  change _ ≤ scale*((∑ k ∈ Ico 2 n, (1-(k : ℝ)/n)*sizeDrop n k) - 2/((n : ℝ)^2*((n : ℝ)+1)))
  rw [mul_sub,hScale]
  have he : ((7725 : ℝ)/1000+89/12+2)/n = (7725/1000)/n+89/(12*(n : ℝ))+2/n := by ring
  rw [he]
  linarith

end GuptaParkingStop
