import GuptaParkingAdjacentTail

namespace GuptaParkingStop

open Finset MeasureTheory GuptaBetaDifference GuptaSizeExpectation
open scoped BigOperators Interval

theorem sizeFrequency_lower {n k : ℕ} (hk : 0 < k) (hn : k < n) :
    1/(k : ℝ)^3 ≤ (sizeFrequency n k : ℝ) := by
  have hK : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  let a := ((n-k : ℕ) : ℝ)
  let b := (k : ℝ)
  have ha : 0 < a := Nat.cast_pos.mpr (by omega)
  have hβ := ProbabilityTheory.beta_pos ha hK
  rw [sizeFrequency_eq_parking_beta hk hn]
  change 1/b^3 ≤ betaAverage a b (analyticParking k) / b^2
  have hI := density_integrable ha hK
  have hJ := hI.mul_continuousOn (by
    simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using analyticParking_continuous_on hk)
  have h := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) (by norm_num)
    (hI.mul_const (1/b)) hJ
    (fun x hx => mul_le_mul_of_nonneg_left (analyticParking_lower hk hx)
      (mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)))
  simp only [intervalIntegral.integral_mul_const,integral_density ha hK] at h
  have hc : 1/b ≤ betaAverage a b (analyticParking k) := by
    unfold betaAverage
    exact (le_div_iff₀ hβ).mpr ((mul_comm _ _).trans_le h)
  have hr := div_le_div_of_nonneg_right hc (sq_nonneg b)
  simpa only [div_div, ← pow_succ'] using hr

private theorem rankWeight_sum_real (n : ℕ) :
    (rankWeight n : ℝ) = 1 + ∑ k ∈ Ico 2 n, (sizeFrequency n k : ℝ) := by
  unfold rankWeight
  push_cast
  rfl

private theorem weightZetaLower :
    (6 : ℝ)/5 ≤ 1 + ∑ k ∈ Ico (2 : ℕ) 17, 1/(k : ℝ)^3 := by
  rw [← Finset.sum_Ico_add' _ 0 15 2, Nat.Ico_zero_eq_range]
  norm_num [Finset.sum_range_succ]

theorem rankWeight_floor {n : ℕ} (hn : 17 ≤ n) : (6 : ℝ)/5 ≤ (rankWeight n : ℝ) := by
  rw [rankWeight_sum_real]
  have h : (∑ k ∈ Ico (2 : ℕ) 17, 1/(k : ℝ)^3) ≤
      ∑ k ∈ Ico (2 : ℕ) 17, (sizeFrequency n k : ℝ) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hr := mem_Ico.mp hk
    exact sizeFrequency_lower (by omega) (by omega)
  apply weightZetaLower.trans (add_le_add_right (h.trans ?_) _)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    exact mem_Ico.mpr ⟨(mem_Ico.mp hk).1, (mem_Ico.mp hk).2.trans_le hn⟩
  · intro k hk _
    have hk' := mem_Ico.mp hk
    exact (show 0 ≤ 1/(k : ℝ)^3 by positivity).trans (sizeFrequency_lower (by omega) hk'.2)

private theorem rankWeight_corrected_step {n : ℕ} (hn : 2 ≤ n) :
    (rankWeight (n+1) : ℝ) + 2/((n : ℝ)+1)^2 ≤
      (rankWeight n : ℝ) + 2/(n : ℝ)^2 := by
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h := rankWeight_drop_real n hn
  have hSum : 0 ≤ ∑ k ∈ Ico 2 n, (1-(k : ℝ)/n)*sizeDrop n k := by
    refine Finset.sum_nonneg fun k hk => ?_
    have hr := mem_Ico.mp hk
    have hW := sub_nonneg.mpr ((div_le_one hN).mpr (Nat.cast_le.mpr hr.2.le))
    exact mul_nonneg hW (sizeDrop_nonneg (by omega) hr.2)
  have hE : 2/((n : ℝ)^2*((n : ℝ)+1)) + 2/((n : ℝ)+1)^2 ≤ 2/(n : ℝ)^2 := by
    have hp : 0 < (n : ℝ)+1 := by positivity
    field_simp [hN.ne',hp.ne']
    nlinarith
  linarith

theorem rankWeight_ceiling_of_anchor {n : ℕ} (hn : 250 ≤ n)
    (hAnchor : (rankWeight 250 : ℝ) ≤ (1357759184592604 : ℝ)/1125899906842624) :
    (rankWeight n : ℝ) ≤ 13/10 := by
  let F (j : ℕ) := (rankWeight j : ℝ) + 2/(j : ℝ)^2
  have hMono : AntitoneOn F (Set.Ici (250 : ℕ)) := by
    apply antitoneOn_nat_Ici_of_succ_le
    intro j hj
    have he := rankWeight_corrected_step (n := j) (by
      have : 250 ≤ j := hj
      omega)
    simpa only [F,Nat.cast_succ] using he
  have h := hMono (show 250 ∈ Set.Ici (250 : ℕ) by simp) (show n ∈ Set.Ici (250 : ℕ) from hn) hn
  dsimp [F] at h
  norm_num at h
  have hPos : 0 ≤ (2 : ℝ)/(n : ℝ)^2 := by positivity
  linarith

end GuptaParkingStop
