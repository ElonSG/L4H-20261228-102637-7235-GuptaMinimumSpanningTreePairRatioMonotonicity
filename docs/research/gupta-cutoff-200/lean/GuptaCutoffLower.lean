import GuptaCutoffBeta
import GuptaParkingClosedTail
import GuptaShortcutWeight

namespace GuptaParkingStop

open Set GuptaExponentialMoments GuptaGeometricVariance GuptaSizeExpectation GuptaBetaDifference
open scoped BigOperators

theorem negative_derivative_scaled_bound {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (((k-1 : ℕ) : ℝ)*((k : ℝ)-1)/2 - conditionalMean k 0) / (k : ℝ)^2 -
      ((((k-1 : ℕ) : ℝ)*((k : ℝ)^2-1))/(12*(k : ℝ)^3)) * (-Real.log x) ≤
      x*(-deriv (analyticParking k) x) := by
  let t := Real.log x/(k : ℝ)
  have hK : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have ht : t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hx.1.le hx.2.le) hK.le
  have hShift := mean_shift_bound hk ht
  rw [geoMean_zero hk] at hShift
  have hMean : conditionalMean k t ≤ conditionalMean k 0 :=
    tiltedMean_monotone _ (parking_nonempty hk) _ ht
  have hDer := (analyticParking_hasDerivAt hk hx.1).deriv
  change deriv (analyticParking k) x = analyticParking k x *
    (conditionalMean k t-((k-1 : ℕ) : ℝ)*geoMean k t)/((k : ℝ)*x) at hDer
  let D := ((k-1 : ℕ) : ℝ)*geoMean k t-conditionalMean k t
  have hSgn : 0 ≤ D := by
    have h := analyticParking_deriv_nonpos hk hx
    rw [hDer] at h
    have hMul : analyticParking k x *
        (conditionalMean k t - ((k-1 : ℕ) : ℝ)*geoMean k t) ≤ 0 := by
      have h' := (div_le_iff₀ (mul_pos hK hx.1)).mp h
      simpa only [zero_mul] using h'
    have hP : 0 < analyticParking k x :=
      lt_of_lt_of_le (one_div_pos.mpr hK) (analyticParking_lower hk hx)
    exact sub_nonneg.mpr (sub_nonpos.mp (nonpos_of_mul_nonpos_right hMul hP))
  have hRatio : 1/(k : ℝ)^2 ≤ analyticParking k x / (k : ℝ) := by
    have h := div_le_div_of_nonneg_right (analyticParking_lower hk hx) hK.le
    simpa only [div_div, pow_two] using h
  have hLower : (((k-1 : ℕ) : ℝ)*((k : ℝ)-1)/2-conditionalMean k 0) -
      (((k-1 : ℕ) : ℝ)*((k : ℝ)^2-1)/12)*(-t) ≤ D := by
    dsimp [D]
    have h := mul_le_mul_of_nonneg_left hShift (Nat.cast_nonneg (k-1) : (0 : ℝ) ≤ ↑(k-1))
    linarith
  calc
    _ = (1/(k : ℝ)^2) * ((((k-1 : ℕ) : ℝ)*((k : ℝ)-1)/2-conditionalMean k 0) -
        (((k-1 : ℕ) : ℝ)*((k : ℝ)^2-1)/12)*(-t)) := by
      unfold t
      ring
    _ ≤ (1/(k : ℝ)^2)*D := mul_le_mul_of_nonneg_left hLower (by positivity)
    _ ≤ (analyticParking k x/(k : ℝ))*D := mul_le_mul_of_nonneg_right hRatio hSgn
    _ = _ := by
      rw [hDer]
      unfold D
      field_simp [hK.ne',hx.1.ne']
      ring



theorem sizeDrop_weighted_lower_scaled {n k : ℕ} (hk : 0 < k) (hn : k+1 < n) :
    parkingSlope k - 1/(12*((n : ℝ)-k-1)) ≤
      (n : ℝ)^2*(1-(k : ℝ)/n)*sizeDrop n k := by
  have hK : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hK1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnkr : (k : ℝ) + 1 < n := by exact_mod_cast hn
  have hA : 1 < (n : ℝ)-k := by linarith
  have hB : 0 < (n : ℝ)-k-1 := by linarith
  have hW : 0 ≤ 1-(k : ℝ)/n := sub_nonneg.mpr ((div_le_one hN).mpr (by linarith))
  have hLoss : 0 ≤ slopeLoss k := by
    unfold slopeLoss
    apply div_nonneg (mul_nonneg (Nat.cast_nonneg _) _) (by positivity)
    nlinarith
  have hLower := average_difference_lower_scaled hA hK hLoss (analyticParking_continuous_on hk)
    (fun _ hx => (analyticParking_hasDerivAt hk hx.1).deriv ▸ analyticParking_hasDerivAt hk hx.1)
    (analyticParking_deriv_integrable hk) (fun _ hx => negative_derivative_scaled_bound hk hx)
  rw [sub_add_cancel] at hLower
  have h2 := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hLower (sq_nonneg (k : ℝ)))
    (show 0 ≤ (n : ℝ)^2*(1-(k : ℝ)/n) by positivity)
  rw [← sizeDrop_eq_beta hk (by omega)] at h2
  have hLossSmall : slopeLoss k * (((k : ℝ)+1)/k) ≤ 1/12 := by
    have hcast : ((k-1 : ℕ) : ℝ) = (k : ℝ)-1 := by
      rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
    have hnonneg : 0 ≤ (k : ℝ)^2-1 := by nlinarith
    unfold slopeLoss
    rw [hcast]
    field_simp [hK.ne']
    nlinarith [mul_le_mul (show (k : ℝ)^2-1 ≤ (k : ℝ)^2 by linarith)
      (show (k : ℝ)^2-1 ≤ (k : ℝ)^2 by linarith) hnonneg (sq_nonneg (k : ℝ))]
  have hRearrange :
      (n : ℝ)^2*(1-(k : ℝ)/n)*
        (((k : ℝ)/(((n : ℝ)-k)*(n : ℝ))) *
          (((((k-1 : ℕ) : ℝ)*((k : ℝ)-1)/2 - conditionalMean k 0) / (k : ℝ)^2) -
            slopeLoss k * (((k : ℝ)+1)/((n : ℝ)-k-1))) / (k : ℝ)^2) =
      parkingSlope k - (slopeLoss k * (((k : ℝ)+1)/k)) / ((n : ℝ)-k-1) := by
    unfold parkingSlope
    field_simp [hN.ne',hK.ne',hB.ne',show (n : ℝ)-k ≠ 0 by linarith]
  rw [hRearrange] at h2
  refine le_trans ?_ h2
  have h₃ := div_le_div_of_nonneg_right hLossSmall hB.le
  linarith [show (1 : ℝ)/(12*((n : ℝ)-k-1)) = (1/12)/((n : ℝ)-k-1) by rw [div_div]]

open Finset
open scoped BigOperators

theorem rankWeight_lower_twoHundred {n : ℕ} (hn : 200 ≤ n) :
    (2 : ℝ)/5 < (n : ℝ)^2 * ((rankWeight n : ℝ)-(rankWeight (n+1) : ℝ)) := by
  let scale : ℝ := (n : ℝ)^2
  have hN : (200 : ℝ) ≤ n := by exact_mod_cast hn
  have hN0 : 0 < (n : ℝ) := by linarith
  have hSub : Finset.Ico (2 : ℕ) 91 ⊆ Finset.Ico 2 n := by
    intro k hk
    simp only [Finset.mem_Ico] at hk ⊢
    omega
  have hSmall :
      (∑ k ∈ Finset.Ico (2 : ℕ) 91, scale*((1-(k : ℝ)/n)*sizeDrop n k)) ≤
        ∑ k ∈ Finset.Ico 2 n, scale*((1-(k : ℝ)/n)*sizeDrop n k) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hSub
    intro k hk _
    have hkR := Finset.mem_Ico.mp hk
    have hWeight : 0 ≤ 1-(k : ℝ)/n := sub_nonneg.mpr ((div_le_one hN0).mpr (Nat.cast_le.mpr hkR.2.le))
    exact mul_nonneg (sq_nonneg _) (mul_nonneg hWeight (sizeDrop_nonneg (by omega) hkR.2))
  have hLower :
      (∑ k ∈ Finset.Ico (2 : ℕ) 91, (parkingSlope k - 1/(12*((n : ℝ)-k-1)))) ≤
        ∑ k ∈ Finset.Ico (2 : ℕ) 91, scale*((1-(k : ℝ)/n)*sizeDrop n k) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hkR := Finset.mem_Ico.mp hk
    rw [← mul_assoc]
    exact sizeDrop_weighted_lower_scaled (by omega) (by omega)
  have hPenalty :
      (∑ k ∈ Finset.Ico (2 : ℕ) 91, 1/(12*((n : ℝ)-k-1))) ≤ 1/20 := by
    refine le_trans (b := ∑ k ∈ Finset.Ico (2 : ℕ) 91, 1/(12*(200-(k : ℝ)-1)))
      (Finset.sum_le_sum fun k hk => ?_) ?_
    · have hk90 : (k : ℝ) ≤ 90 := by exact_mod_cast (show k ≤ 90 by
        have := (Finset.mem_Ico.mp hk).2
        omega)
      exact one_div_le_one_div_of_le (by linarith : 0 < 12*(200-(k : ℝ)-1)) (by linarith)
    · rw [← Finset.sum_Ico_add' _ 0 89 2, Nat.Ico_zero_eq_range]
      norm_num [Finset.sum_range_succ]
  have hScale : scale*(2/((n : ℝ)^2*((n : ℝ)+1))) = 2/((n : ℝ)+1) := by
    dsimp [scale]
    field_simp [hN0.ne',show (n : ℝ)+1 ≠ 0 by positivity]
  have hDrop := hLower.trans hSmall
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hDrop
  rw [rankWeight_drop_real n (by omega)]
  change _ < scale*((∑ k ∈ Finset.Ico 2 n, (1-(k : ℝ)/n)*sizeDrop n k) - 2/((n : ℝ)^2*((n : ℝ)+1)))
  rw [mul_sub,hScale]
  have hConst := certifiedParkingSlopeBounds.1
  have hp : 2/((n : ℝ)+1) ≤ 1/100 := by
    apply (div_le_iff₀ (show 0 < (n : ℝ)+1 by positivity)).mpr
    linarith
  linarith

end GuptaParkingStop
