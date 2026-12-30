import GuptaParkingBetaBounds

namespace GuptaBetaDifference

open MeasureTheory Set
open scoped Interval

private theorem density_positive {a b x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 ≤ density a b x :=
  mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)

private theorem log_density_on {a b : ℝ} (ha : 1 < a) (hb : 0 < b) :
    IntervalIntegrable (fun x => density a b x * (-Real.log x)) volume 0 1 := by
  have hi := density_integrable (sub_pos.mpr ha) (show 0 < b+1 by positivity)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hi ⊢
  refine Integrable.mono' hi (by unfold density; fun_prop) ?_
  apply ae_restrict_of_forall_mem measurableSet_Ioo
  intro x hx
  have hlog : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2.le)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (density_positive hx) hlog)]
  have hEq : density a b x = x * density (a-1) b x := by
    simpa only [sub_add_cancel] using (density_mul_x (a := a-1) (b := b) hx)
  rw [hEq,density_mul_one_sub hx]
  have hBound : x * (-Real.log x) ≤ 1-x := by
    have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hx.1) hx.1.le
    rw [mul_sub,mul_one,mul_inv_cancel₀ hx.1.ne'] at h
    linarith
  have hPos : 0 ≤ density (a-1) b x := density_positive hx
  linear_combination density (a-1) b x * hBound

theorem average_difference_lower_scaled {a b c L : ℝ} (ha : 1 < a) (hb : 0 < b) (hL : 0 ≤ L)
    {H H' : ℝ → ℝ} (hC : ContinuousOn H (Icc 0 1))
    (hD : ∀ x ∈ Ioo 0 1, HasDerivAt H (H' x) x)
    (hInt : IntervalIntegrable H' volume 0 1)
    (hSlope : ∀ x ∈ Ioo 0 1, c-L*(-Real.log x) ≤ x*(-H' x)) :
    b/(a*(a+b))*(c-L*((b+1)/(a-1))) ≤
      betaAverage a b H - betaAverage (a+1) b H := by
  have ha₀ : 0 < a := by linarith
  have hb₁ : 0 < b+1 := by positivity
  have hIntD := density_integrable ha₀ hb₁
  have hIntL := log_density_on ha hb₁
  have hEq (x : ℝ) (hx : x ∈ Ioo 0 1) :
      primitive a b x = x*density a (b+1) x := by
    have h := density_mul_x (a := a) (b := b+1) hx
    simpa [density,primitive] using h
  have hContinuous : ContinuousOn (primitive a b) (Icc 0 1) :=
    ((Real.continuous_rpow_const ha₀.le).comp continuous_id).continuousOn.mul
      ((Real.continuous_rpow_const hb.le).comp (continuous_const.sub continuous_id)).continuousOn
  have hIntR := hInt.neg.continuousOn_mul (g := primitive a b) (by
    simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hContinuous)
  have hCmp := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) (by norm_num)
    ((hIntD.const_mul c).sub (hIntL.const_mul L)) hIntR
    (fun x hx => by
      rw [hEq x hx]
      simp only [Pi.neg_apply]
      have hp : 0 ≤ density a (b+1) x := density_positive hx
      linear_combination density a (b+1) x * hSlope x hx)
  rw [intervalIntegral.integral_sub (hIntD.const_mul c) (hIntL.const_mul L),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_density ha₀ hb₁] at hCmp
  rw [average_sub_succ ha₀ hb hC hD hInt]
  have hβ := ProbabilityTheory.beta_pos ha₀ hb
  apply (le_div_iff₀ (mul_pos ha₀ hβ)).mpr
  have hLog := log_average_upper ha hb₁
  unfold betaAverage at hLog
  have hJ := (div_le_iff₀ (ProbabilityTheory.beta_pos ha₀ hb₁)).mp hLog
  rw [beta_succ_right ha₀ hb] at hCmp hJ
  have hK := mul_le_mul_of_nonneg_left hJ hL
  calc
    _ = c*(b/(a+b)*ProbabilityTheory.beta a b) -
        L*(((b+1)/(a-1))*(b/(a+b)*ProbabilityTheory.beta a b)) := by
      field_simp [ha₀.ne', (add_pos ha₀ hb).ne']
    _ ≤ c*(b/(a+b)*ProbabilityTheory.beta a b) -
        L*(∫ x in (0 : ℝ)..1, density a (b+1) x*(-Real.log x)) := sub_le_sub_left hK _
    _ ≤ _ := hCmp

end GuptaBetaDifference
