import GuptaParkingDerivative
import GuptaBetaBounds

namespace GuptaParkingStop

open Set Finset GuptaBetaDifference GuptaSizeExpectation
open scoped BigOperators

noncomputable def parkingSlope (k : ℕ) : ℝ :=
  ((((k-1 : ℕ) : ℝ)*((k : ℝ)-1)/2) - conditionalMean k 0) / (k : ℝ)^3

noncomputable def slopeLoss (k : ℕ) : ℝ :=
  (((k-1 : ℕ) : ℝ)*((k : ℝ)^2-1))/(12*(k : ℝ)^3)

noncomputable def sizeDrop (n k : ℕ) : ℝ :=
  (sizeFrequency n k : ℝ) - (sizeFrequency (n+1) k : ℝ)

theorem sizeDrop_eq_beta {n k : ℕ} (hk : 0 < k) (hn : k < n) :
    sizeDrop n k =
    (betaAverage ((n : ℝ)-k) k (analyticParking k) -
      betaAverage ((n : ℝ)-k+1) k (analyticParking k)) / (k : ℝ)^2 := by
  unfold sizeDrop
  rw [sizeFrequency_eq_parking_beta hk hn, sizeFrequency_eq_parking_beta hk (by omega)]
  push_cast [Nat.cast_sub hn.le, Nat.cast_sub (show k ≤ n+1 by omega)]
  rw [show (n : ℝ)+1-k = (n : ℝ)-k+1 by ring, sub_div]

theorem sizeDrop_nonneg {n k : ℕ} (hk : 0 < k) (hn : k < n) : 0 ≤ sizeDrop n k := by
  have hK : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hA : 0 < (n : ℝ)-k := sub_pos.mpr (Nat.cast_lt.mpr hn)
  rw [sizeDrop_eq_beta hk hn]
  exact div_nonneg (average_difference_nonneg hA hK (analyticParking_continuous_on hk)
    (fun _ hx => (analyticParking_hasDerivAt hk hx.1).deriv ▸ analyticParking_hasDerivAt hk hx.1)
    (analyticParking_deriv_integrable hk) (fun _ hx => analyticParking_deriv_nonpos hk hx))
    (sq_nonneg _)

theorem sizeDrop_weighted_lower {n k : ℕ} (hk : 0 < k) (hn : k < n) :
    (1-(k : ℝ)/n)*parkingSlope k - 1/(12*(n : ℝ)) ≤
      (n : ℝ)*((n : ℝ)+1)*(1-(k : ℝ)/n)*sizeDrop n k := by
  have hK : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hK1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnkr : (k : ℝ) < n := Nat.cast_lt.mpr hn
  have hA : 0 < (n : ℝ)-k := sub_pos.mpr hnkr
  have hW : 0 ≤ 1-(k : ℝ)/n := sub_nonneg.mpr ((div_le_one hN).mpr hnkr.le)
  have hLoss : 0 ≤ slopeLoss k := by
    unfold slopeLoss
    apply div_nonneg (mul_nonneg (Nat.cast_nonneg _) _) (by positivity)
    nlinarith
  have hLower := average_difference_lower hA hK hLoss (analyticParking_continuous_on hk)
    (fun _ hx => (analyticParking_hasDerivAt hk hx.1).deriv ▸ analyticParking_hasDerivAt hk hx.1)
    (analyticParking_deriv_integrable hk) (fun _ hx => negative_derivative_bound hk hx)
  rw [sub_add_cancel] at hLower
  have h2 := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hLower (sq_nonneg (k : ℝ)))
    (show 0 ≤ (n : ℝ)*((n : ℝ)+1)*(1-(k : ℝ)/n) by positivity)
  rw [← sizeDrop_eq_beta hk hn] at h2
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
      (n : ℝ)*((n : ℝ)+1)*(1-(k : ℝ)/n)*
        (((k : ℝ)/((n : ℝ)*((n : ℝ)+1))) *
          (((((k-1 : ℕ) : ℝ)*((k : ℝ)-1)/2 - conditionalMean k 0) / (k : ℝ)^2) -
            slopeLoss k * (((k : ℝ)+1)/((n : ℝ)-k))) / (k : ℝ)^2) =
      (1-(k : ℝ)/n)*parkingSlope k - (slopeLoss k * (((k : ℝ)+1)/k)) / n := by
    unfold parkingSlope
    field_simp [hN.ne', hK.ne', hA.ne', show (n : ℝ)+1 ≠ 0 by positivity]
  rw [hRearrange] at h2
  refine le_trans ?_ h2
  have h₃ := div_le_div_of_nonneg_right hLossSmall hN.le
  linarith [show (1 : ℝ)/(12*(n : ℝ)) = (1/12)/n by ring]

end GuptaParkingStop
