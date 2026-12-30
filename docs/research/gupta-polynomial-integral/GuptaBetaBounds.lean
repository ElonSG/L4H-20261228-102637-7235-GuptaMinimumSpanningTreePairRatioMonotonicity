import GuptaBetaDifference
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace GuptaBetaDifference

open MeasureTheory Set
open scoped Interval

private theorem integral_compare {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1) (h : ∀ x ∈ Ioo (0 : ℝ) 1, f x ≤ g x) :
    ∫ x in (0 : ℝ)..1, f x ≤ ∫ x in (0 : ℝ)..1, g x :=
  intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) hf hg h

private theorem primitive_eq_density {a b x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    primitive a b x = x*(1-x)*density a b x := by
  have he : primitive a b x = density (a+1) (b+1) x := by
    simp [primitive, density]
  rw [he, density_mul_x hx, density_mul_one_sub hx]
  ring

private theorem primitive_continuous {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (primitive a b) (Set.uIcc 0 1) := by
  exact ((Real.continuous_rpow_const ha.le).comp continuous_id).continuousOn.mul
    ((Real.continuous_rpow_const hb.le).comp (continuous_const.sub continuous_id)).continuousOn

private theorem density_nonneg {a b x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 ≤ density a b x :=
  mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)

/-- The upper tail bound follows directly by integrating the pointwise
elasticity bound. This avoids a separate stochastic dominance argument. -/
theorem average_difference_upper {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : s < a+b)
    {H H' : ℝ → ℝ} (hC : ContinuousOn H (Icc 0 1))
    (hD : ∀ x ∈ Ioo 0 1, HasDerivAt H (H' x) x)
    (hInt : IntervalIntegrable H' volume 0 1)
    (hSlope : ∀ x ∈ Ioo 0 1, x * (-H' x) ≤ s * H x) :
    a * (betaAverage a b H - betaAverage (a+1) b H) ≤
      (s/(a+b-s)) * b * betaAverage a b H := by
  have hβ := ProbabilityTheory.beta_pos ha hb
  have ha' : 0 < a+1 := by positivity
  have hIntP : IntervalIntegrable (fun x => primitive a b x * (-H' x)) volume 0 1 :=
    hInt.neg.continuousOn_mul (primitive_continuous ha hb)
  have hInt₁ := (density_integrable ha hb).mul_continuousOn
    (by simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hC)
  have hInt₂ := (density_integrable ha' hb).mul_continuousOn
    (by simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hC)
  have hComp := integral_compare hIntP ((hInt₁.sub hInt₂).const_mul s)
    (fun x hx => by
      rw [primitive_eq_density hx, density_mul_x hx]
      have hp : 0 ≤ (1-x)*density a b x :=
        mul_nonneg (sub_nonneg.mpr hx.2.le) (density_nonneg hx)
      linear_combination (1-x)*density a b x * hSlope x hx)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hInt₁ hInt₂] at hComp
  have hDiff := average_sub_succ ha hb hC hD hInt
  let J := ∫ x in (0 : ℝ)..1, density a b x * H x
  let K := ∫ x in (0 : ℝ)..1, density (a+1) b x * H x
  let D := ∫ x in (0 : ℝ)..1, primitive a b x * (-H' x)
  change D ≤ s * (J-K) at hComp
  have hDJK : D = a * J - (a+b) * K := by
    unfold betaAverage at hDiff
    rw [beta_succ_left ha hb] at hDiff
    field_simp [ha.ne', hβ.ne', (add_pos ha hb).ne'] at hDiff
    simpa [D,J,K,mul_neg,mul_comm] using hDiff.symm
  rw [average_sub_succ ha hb hC hD hInt]
  change a * (D / (a * ProbabilityTheory.beta a b)) ≤ (s / (a+b-s)) * b * (J / ProbabilityTheory.beta a b)
  have hpos : 0 < a+b-s := sub_pos.mpr hs
  field_simp [ha, hβ, hpos]
  linear_combination (a+b) * hComp - s * hDJK

/-- Nonnegative difference for a decreasing test function under the two
consecutive beta laws. -/
theorem average_difference_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {H H' : ℝ → ℝ} (hC : ContinuousOn H (Icc 0 1))
    (hD : ∀ x ∈ Ioo 0 1, HasDerivAt H (H' x) x)
    (hInt : IntervalIntegrable H' volume 0 1)
    (hSlope : ∀ x ∈ Ioo 0 1, H' x ≤ 0) :
    0 ≤ betaAverage a b H - betaAverage (a+1) b H := by
  rw [average_sub_succ ha hb hC hD hInt]
  apply div_nonneg _ (mul_nonneg ha.le (ProbabilityTheory.beta_pos ha hb).le)
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo]
  apply setIntegral_nonneg measurableSet_Ioo
  intro x hx
  rw [primitive_eq_density hx]
  exact mul_nonneg (mul_nonneg (mul_nonneg hx.1.le (sub_nonneg.mpr hx.2.le)) (density_nonneg hx))
    (neg_nonneg.mpr (hSlope x hx))

private theorem log_density_compare {a b x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    density a b x * (-Real.log x) ≤ density (a-1) (b+1) x := by
  have h := Real.one_sub_inv_le_log_of_pos hx.1
  have hEq : density a b x = x * density (a-1) b x := by
    simpa only [sub_add_cancel] using (density_mul_x (a := a-1) (b := b) hx)
  rw [hEq, density_mul_one_sub hx]
  have hBound : x * (-Real.log x) ≤ 1 - x := by
    have hh := mul_le_mul_of_nonneg_left h hx.1.le
    rw [mul_sub, mul_one, mul_inv_cancel₀ hx.1.ne'] at hh
    linarith
  have hp : 0 ≤ density (a-1) b x := density_nonneg hx
  linear_combination density (a-1) b x * hBound

private theorem log_density_integrable {a b : ℝ} (ha : 1 < a) (hb : 0 < b) :
    IntervalIntegrable (fun x => density a b x * (-Real.log x)) volume 0 1 := by
  have hi := density_integrable (sub_pos.mpr ha) (show 0 < b+1 by positivity)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hi ⊢
  apply Integrable.mono' hi (by unfold density; fun_prop)
  apply ae_restrict_of_forall_mem measurableSet_Ioo
  intro x hx
  have hlog : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2.le)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (density_nonneg hx) hlog)]
  exact log_density_compare hx

/-- Sufficient logarithmic moment estimate for the adjacent-ratio tail.
The bound from ( -log x le 1/x-1) has denominator (a-1). -/
theorem log_average_upper {a b : ℝ} (ha : 1 < a) (hb : 0 < b) :
    betaAverage a b (fun x => -Real.log x) ≤ b/(a-1) := by
  have ha0 : 0 < a := by linarith
  apply (div_le_iff₀ (ProbabilityTheory.beta_pos ha0 hb)).mpr
  have h := integral_compare (log_density_integrable ha hb)
    (density_integrable (sub_pos.mpr ha) (show 0 < b+1 by positivity))
    (fun _ hx => log_density_compare hx)
  rw [integral_density (sub_pos.mpr ha) (show 0 < b+1 by positivity),
    beta_succ_right (sub_pos.mpr ha) hb] at h
  have hs := beta_succ_left (sub_pos.mpr ha) hb
  rw [sub_add_cancel] at hs
  rw [hs]
  convert h using 1
  field_simp [show a-1 ≠ 0 by linarith, show a-1+b ≠ 0 by linarith]

theorem average_difference_lower {a b c L : ℝ} (ha : 0 < a) (hb : 0 < b) (hL : 0 ≤ L)
    {H H' : ℝ → ℝ} (hC : ContinuousOn H (Icc 0 1))
    (hD : ∀ x ∈ Ioo 0 1, HasDerivAt H (H' x) x)
    (hInt : IntervalIntegrable H' volume 0 1)
    (hSlope : ∀ x ∈ Ioo 0 1, c - L * (-Real.log x) ≤ -H' x) :
    b/((a+b)*(a+b+1)) * (c - L * ((b+1)/a)) ≤
      betaAverage a b H - betaAverage (a+1) b H := by
  have ha' : 0 < a+1 := by positivity
  have hb' : 0 < b+1 := by positivity
  have ha1 : 1 < a+1 := by linarith
  have hLow := log_average_upper ha1 hb'
  have hIntD := density_integrable ha' hb'
  have hIntL := log_density_integrable ha1 hb'
  have hIntR : IntervalIntegrable (fun x => density (a+1) (b+1) x * (-H' x)) volume 0 1 := by
    have hEq : density (a+1) (b+1) = primitive a b := by
      funext x
      simp [density, primitive]
    rw [hEq]
    exact hInt.neg.continuousOn_mul (primitive_continuous ha hb)
  have hCmp := integral_compare ((hIntD.const_mul c).sub (hIntL.const_mul L)) hIntR
    (fun x hx => by
      have hp : 0 ≤ density (a+1) (b+1) x := density_nonneg hx
      linear_combination density (a+1) (b+1) x * hSlope x hx)
  rw [intervalIntegral.integral_sub (hIntD.const_mul c) (hIntL.const_mul L),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_density ha' hb'] at hCmp
  have hβ := ProbabilityTheory.beta_pos ha' hb'
  have hCompare : c - L * betaAverage (a+1) (b+1) (fun x => -Real.log x) ≤
      betaAverage (a+1) (b+1) (fun x => -H' x) := by
    unfold betaAverage
    field_simp [hβ]
    simp_rw [mul_neg] at hCmp
    linear_combination hCmp
  rw [show a+1-1 = a by ring] at hLow
  rw [average_sub_succ_eq_shifted ha hb hC hD hInt]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hLow hL) c).trans hCompare

end GuptaBetaDifference
