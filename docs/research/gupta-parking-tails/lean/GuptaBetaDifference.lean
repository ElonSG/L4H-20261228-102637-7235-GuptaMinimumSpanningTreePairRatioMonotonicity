import Mathlib.Probability.Distributions.Beta
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace GuptaBetaDifference

open MeasureTheory Set
open scoped Interval

/-- Unnormalized beta density on the open unit interval. -/
noncomputable def density (a b x : ℝ) : ℝ :=
  x ^ (a - 1) * (1 - x) ^ (b - 1)

private theorem complex_density_re (a b x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) :
    (((x : ℂ) ^ ((a : ℂ) - 1)) * (1 - (x : ℂ)) ^ ((b : ℂ) - 1)).re =
      density a b x := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
    ← Complex.ofReal_cpow hx.1.le, ← Complex.ofReal_cpow (sub_nonneg.mpr hx.2),
    ← Complex.ofReal_mul, Complex.ofReal_re]
  rfl

theorem density_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (density a b) volume 0 1 := by
  have h := Complex.betaIntegral_convergent (u := (a : ℂ)) (v := (b : ℂ)) (by simpa) (by simpa)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at h ⊢
  have hRe := h.re
  exact hRe.congr (ae_restrict_of_forall_mem measurableSet_Ioc (complex_density_re a b))

theorem integral_density {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x in (0 : ℝ)..1, density a b x) = ProbabilityTheory.beta a b := by
  rw [ProbabilityTheory.beta_eq_betaIntegralReal a b ha hb, Complex.betaIntegral,
    intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num),
    ← RCLike.re_to_complex, ← integral_re]
  · exact setIntegral_congr_fun measurableSet_Ioc (fun x hx => (complex_density_re a b x hx).symm)
  · change IntegrableOn _ (Ioc (0 : ℝ) 1)
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact Complex.betaIntegral_convergent (u := (a : ℂ)) (v := (b : ℂ)) (by simpa) (by simpa)

theorem beta_succ_left {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ProbabilityTheory.beta (a+1) b = (a/(a+b)) * ProbabilityTheory.beta a b := by
  unfold ProbabilityTheory.beta
  rw [show a+1+b = (a+b)+1 by ring, Real.Gamma_add_one ha.ne',
    Real.Gamma_add_one (add_pos ha hb).ne']
  have h : Real.Gamma (a+b) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'
  field_simp

theorem beta_succ_right {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ProbabilityTheory.beta a (b+1) = (b/(a+b)) * ProbabilityTheory.beta a b := by
  unfold ProbabilityTheory.beta
  rw [show a+(b+1) = (a+b)+1 by ring, Real.Gamma_add_one hb.ne',
    Real.Gamma_add_one (add_pos ha hb).ne']
  have h : Real.Gamma (a+b) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'
  field_simp

noncomputable def betaAverage (a b : ℝ) (H : ℝ → ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..1, density a b x * H x) / ProbabilityTheory.beta a b

theorem density_mul_x {a b x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    density (a+1) b x = x * density a b x := by
  unfold density
  rw [show a+1-1 = (a-1)+1 by ring, Real.rpow_add hx.1, Real.rpow_one]
  ring

theorem density_mul_one_sub {a b x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    density a (b+1) x = (1-x) * density a b x := by
  unfold density
  rw [show b+1-1 = (b-1)+1 by ring, Real.rpow_add (sub_pos.mpr hx.2), Real.rpow_one]
  ring

theorem betaAverage_zero_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    betaAverage a b (fun x => 1-x) = b/(a+b) := by
  unfold betaAverage
  change (∫ x in (0 : ℝ)..1, density a b x * (1-x)) / _ = _
  have hEq : (∫ x in (0 : ℝ)..1, density a b x * (1-x)) =
      ∫ x in (0 : ℝ)..1, density a (b+1) x := by
    simp only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo
      (fun x hx => (mul_comm _ _).trans (density_mul_one_sub hx).symm)
  rw [hEq]
  rw [integral_density ha (by positivity), beta_succ_right ha hb,
    mul_div_cancel_right₀ _ (ProbabilityTheory.beta_pos ha hb).ne']

noncomputable def primitive (a b x : ℝ) : ℝ :=
  x ^ a * (1-x) ^ b

private theorem primitive_hasDeriv {a b x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (primitive a b) ((a - (a+b)*x) * density a b x) x := by
  have h₁ := (hasDerivAt_id x).rpow_const (p := a) (Or.inl hx.1.ne')
  have h₂ := ((hasDerivAt_id x).const_sub 1).rpow_const (p := b) (Or.inl (sub_pos.mpr hx.2).ne')
  convert h₁.mul h₂ using 1
  · rfl
  · simp only [id_eq]
    unfold density
    rw [show a = (a-1)+1 by ring, Real.rpow_add hx.1, Real.rpow_one]
    rw [show b = (b-1)+1 by ring, Real.rpow_add (sub_pos.mpr hx.2), Real.rpow_one]
    ring

private theorem primitive_derivative_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun x => (a - (a+b)*x) * density a b x) volume 0 1 :=
  (density_integrable ha hb).continuousOn_mul (by fun_prop)

/-- Integration by parts for adjacent beta laws. If a bounded smooth test
function is decreasing, the formula shows its average decreases as the
first beta parameter increases by one. -/
theorem average_sub_succ {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {H H' : ℝ → ℝ} (hC : ContinuousOn H (Icc 0 1))
    (hD : ∀ x ∈ Ioo 0 1, HasDerivAt H (H' x) x)
    (hInt : IntervalIntegrable H' volume 0 1) :
    betaAverage a b H - betaAverage (a+1) b H =
      (∫ x in (0 : ℝ)..1, primitive a b x * (-H' x)) / (a * ProbabilityTheory.beta a b) := by
  have hP : ContinuousOn (primitive a b) (Icc 0 1) := by
    exact ((Real.continuous_rpow_const ha.le).comp continuous_id).continuousOn.mul
      ((Real.continuous_rpow_const hb.le).comp (continuous_const.sub continuous_id)).continuousOn
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (u := H) (v := primitive a b)
    (u' := H') (v' := fun x => (a-(a+b)*x)*density a b x)
    (by simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hC)
    (by simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hP)
    (by simpa using hD)
    (by simpa using (fun x hx => primitive_hasDeriv (a := a) (b := b) (x := x) hx))
    hInt (primitive_derivative_integrable ha hb)
  have hInt₁ := (density_integrable ha hb).mul_continuousOn
    (by simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hC)
  have hInt₂ := (density_integrable (show 0 < a+1 by positivity) hb).mul_continuousOn
    (by simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hC)
  have hLeft :
      (∫ x in (0 : ℝ)..1, H x * ((a-(a+b)*x)*density a b x)) =
      a * (∫ x in (0 : ℝ)..1, density a b x * H x) -
        (a+b) * (∫ x in (0 : ℝ)..1, density (a+1) b x * H x) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hInt₁.const_mul _) (hInt₂.const_mul _)]
    simp only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    dsimp only
    rw [density_mul_x hx]
    ring
  rw [hLeft] at hIBP
  have hP0 : primitive a b 0 = 0 := by simp [primitive, Real.zero_rpow ha.ne']
  have hP1 : primitive a b 1 = 0 := by simp [primitive, Real.zero_rpow hb.ne']
  simp only [hP0, hP1, mul_zero, sub_self, zero_sub] at hIBP
  unfold betaAverage
  rw [beta_succ_left ha hb]
  simp_rw [mul_neg, intervalIntegral.integral_neg, mul_comm (primitive a b _) _]
  have hβ := (ProbabilityTheory.beta_pos ha hb).ne'
  field_simp [ha.ne', hβ, (add_pos ha hb).ne']
  linear_combination hIBP

theorem average_sub_succ_eq_shifted {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {H H' : ℝ → ℝ} (hC : ContinuousOn H (Icc 0 1))
    (hD : ∀ x ∈ Ioo 0 1, HasDerivAt H (H' x) x)
    (hInt : IntervalIntegrable H' volume 0 1) :
    betaAverage a b H - betaAverage (a+1) b H =
      b / ((a+b)*(a+b+1)) * betaAverage (a+1) (b+1) (fun x => -H' x) := by
  rw [average_sub_succ ha hb hC hD hInt]
  have hEq : density (a+1) (b+1) = primitive a b := by
    funext x
    unfold density primitive
    congr 2 <;> ring
  unfold betaAverage
  rw [hEq, beta_succ_right (show 0 < a+1 by positivity) hb, beta_succ_left ha hb]
  have hβ := (ProbabilityTheory.beta_pos ha hb).ne'
  field_simp [ha.ne', hb.ne', (add_pos ha hb).ne', hβ, show a+b+1 ≠ 0 by positivity,
    show a+1+b ≠ 0 by positivity]
  ring

end GuptaBetaDifference
