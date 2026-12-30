import GuptaHyperbolicInequality
import GuptaExponentialMoments
import Mathlib.Algebra.Ring.GeomSum

namespace GuptaGeometricVariance

open Set Real Finset GuptaExponentialMoments
open scoped BigOperators

noncomputable def geoMean (k : ℕ) : ℝ → ℝ := tiltedMean (Finset.range k) (fun j => (j : ℝ))
noncomputable def geoVariance (k : ℕ) : ℝ → ℝ := tiltedVariance (Finset.range k) (fun j => (j : ℝ))

private theorem geoNonempty {k : ℕ} (hk : 0 < k) : (Finset.range k).Nonempty :=
  ⟨0,Finset.mem_range.mpr hk⟩

private theorem hasDerivAt_geoMean {k : ℕ} (hk : 0 < k) (t : ℝ) :
    HasDerivAt (geoMean k) (geoVariance k t) t :=
  hasDerivAt_mean _ (geoNonempty hk) _ t

private theorem sum_nat_real (k : ℕ) :
    (∑ j ∈ Finset.range k, (j : ℝ)) = (k : ℝ)*((k : ℝ)-1)/2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,ih,Nat.cast_succ]
    ring

private theorem sum_squares_real (k : ℕ) :
    (∑ j ∈ Finset.range k, (j : ℝ)^2) = (k : ℝ)*((k : ℝ)-1)*(2*(k : ℝ)-1)/6 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,ih,Nat.cast_succ]
    ring

theorem geoVariance_zero {k : ℕ} (hk : 0 < k) :
    geoVariance k 0 = ((k : ℝ)^2-1)/12 := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  unfold geoVariance tiltedVariance tiltedMean moment
  norm_num [sum_nat_real,sum_squares_real]
  field_simp [hk']
  ring

private noncomputable def rationalTerm (t : ℝ) : ℝ := Real.exp t / (Real.exp t - 1)

private theorem exp_sub_one_ne_zero {t : ℝ} (ht : t ≠ 0) : Real.exp t-1 ≠ 0 := by
  exact sub_ne_zero.mpr (fun h => ht (Real.exp_injective (h.trans Real.exp_zero.symm)))

private theorem rationalTerm_deriv {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt rationalTerm (-(Real.exp t)/(Real.exp t-1)^2) t := by
  have he := exp_sub_one_ne_zero ht
  have h := (Real.hasDerivAt_exp t).div ((Real.hasDerivAt_exp t).sub_const 1) he
  convert h using 1
  · rfl
  · ring

private theorem geoMean_closed {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : t ≠ 0) :
    geoMean k t = (k : ℝ)*rationalTerm ((k : ℝ)*t) - rationalTerm t := by
  let M := moment (Finset.range k) (fun j : ℕ => (j : ℝ))
  have heZ (t : ℝ) : M 0 t * (Real.exp t-1) = Real.exp ((k : ℝ)*t)-1 := by
    unfold M moment
    simp only [pow_zero,one_mul,show ∀ j : ℕ, Real.exp (t*(j : ℝ)) = (Real.exp t)^j by
      intro j; rw [mul_comm,Real.exp_nat_mul]]
    rw [geom_sum_mul, Real.exp_nat_mul]
  have hL := (hasDerivAt_moment (Finset.range k) (fun j => (j : ℝ)) 0 t).mul
    ((Real.hasDerivAt_exp t).sub_const 1)
  have hR := (((hasDerivAt_id t).const_mul (k : ℝ)).exp).sub_const 1
  have hEq := hL.unique (hR.congr_of_eventuallyEq (Filter.Eventually.of_forall heZ))
  change M 1 t * (Real.exp t-1) + M 0 t * Real.exp t =
    Real.exp ((k : ℝ)*t)*((k : ℝ)*1) at hEq
  have hM : M 0 t ≠ 0 := (moment_zero_pos _ (geoNonempty hk) (fun j => (j : ℝ)) t).ne'
  have he := exp_sub_one_ne_zero ht
  change M 1 t / M 0 t = _
  unfold rationalTerm
  rw [show Real.exp ((k : ℝ)*t)-1 = M 0 t*(Real.exp t-1) from (heZ t).symm]
  field_simp [hM,he]
  linear_combination hEq

private theorem exp_ratio_sinh {t : ℝ} (ht : t ≠ 0) :
    Real.exp t / (Real.exp t-1)^2 = 1/(4*(Real.sinh (t/2))^2) := by
  have he := exp_sub_one_ne_zero ht
  have hs : Real.sinh (t/2) ≠ 0 := fun h => ht (by simpa using (Real.sinh_eq_zero.mp h))
  field_simp [he,hs]
  rw [Real.sinh_eq,Real.exp_neg,show Real.exp t = (Real.exp (t/2))^2 by
    rw [← Real.exp_nat_mul]; congr 1; ring]
  field_simp [Real.exp_ne_zero]
  ring

theorem geoVariance_closed {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : t ≠ 0) :
    geoVariance k t =
      1/(4*(Real.sinh (t/2))^2) - (k : ℝ)^2/(4*(Real.sinh ((k : ℝ)*t/2))^2) := by
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have ht' : (k : ℝ)*t ≠ 0 := mul_ne_zero hkR ht
  have hL := hasDerivAt_geoMean hk t
  have hR := ((((rationalTerm_deriv ht').comp t ((hasDerivAt_id t).const_mul (k : ℝ))).const_mul (k : ℝ))).sub
    (rationalTerm_deriv ht)
  have hEq : geoMean k =ᶠ[nhds t] (fun s => (k : ℝ)*rationalTerm ((k : ℝ)*s)-rationalTerm s) := by
    have ht0 : {s : ℝ | s ≠ 0} ∈ nhds t := isOpen_ne.mem_nhds ht
    filter_upwards [ht0] with s hs
    exact geoMean_closed hk hs
  have hh := hL.unique (hR.congr_of_eventuallyEq hEq)
  simp only [mul_one] at hh
  rw [hh]
  have h₁ := exp_ratio_sinh ht
  have h₂ := exp_ratio_sinh ht'
  linear_combination h₁ - (k : ℝ)^2*h₂

noncomputable def varianceCurve (k : ℕ) (s : ℝ) : ℝ :=
  1/(4*(Real.sinh (s/2))^2) - (k : ℝ)^2/(4*(Real.sinh ((k : ℝ)*s/2))^2)

private noncomputable def F (s : ℝ) : ℝ := 1/(4*(Real.sinh (s/2))^2)

private theorem deriv_F {s : ℝ} (hs : 0 < s) :
    HasDerivAt F (-(Real.cosh (s/2))/(4*(Real.sinh (s/2))^3)) s := by
  have hS : Real.sinh (s/2) ≠ 0 := Real.sinh_ne_zero.mpr (by linarith)
  have h := (hasDerivAt_const s (1 : ℝ)).div
    ((((hasDerivAt_id s).div_const 2).sinh.pow 2).const_mul 4)
    (mul_ne_zero (by norm_num) (pow_ne_zero _ hS))
  convert h using 1
  · rfl
  · norm_num [Pi.pow_apply,id_eq]
    field_simp [hS]

private theorem varianceCurve_deriv {k : ℕ} (hk : 0 < k) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (varianceCurve k)
      ((comparisonKernel ((k : ℝ)*s/2)-comparisonKernel (s/2)) /(4*(s/2)^3)) s := by
  have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have h := (deriv_F hs).sub ((((deriv_F (show 0 < (k : ℝ)*s by positivity)).comp s
    ((hasDerivAt_id s).const_mul (k : ℝ)))).const_mul ((k : ℝ)^2))
  convert h using 1
  · funext x
    simp only [Pi.sub_apply,Function.comp_apply,varianceCurve,F]
    ring
  · simp only [mul_one,comparisonKernel]
    field_simp [hs.ne',Real.sinh_ne_zero.mpr (by positivity : 0 < s/2).ne',
      Real.sinh_ne_zero.mpr (by positivity : 0 < (k : ℝ)*s/2).ne']
    ring

theorem varianceCurve_antitone {k : ℕ} (hk : 0 < k) : AntitoneOn (varianceCurve k) (Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · exact fun s hs => (varianceCurve_deriv hk hs).continuousAt.continuousWithinAt
  · exact fun s hs => (varianceCurve_deriv hk (interior_subset hs)).differentiableAt.differentiableWithinAt
  · intro s hs
    have hs' : 0 < s := interior_subset hs
    rw [(varianceCurve_deriv hk hs').deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    apply sub_nonpos.mpr
    exact comparisonKernel_antitone (show 0 < s/2 by positivity)
      (show 0 < (k : ℝ)*s/2 from div_pos (mul_pos (Nat.cast_pos.mpr hk) hs') (by norm_num))
      (by
        have h : (1 : ℝ) ≤ k := by exact_mod_cast hk
        nlinarith [mul_nonneg (sub_nonneg.mpr h) hs'.le])

private theorem geoVariance_continuous {k : ℕ} (hk : 0 < k) : Continuous (geoVariance k) := by
  have h0 (j : ℕ) : Continuous (moment (Finset.range k) (fun i => (i : ℝ)) j) := by
    unfold moment
    fun_prop
  have hn (t : ℝ) : moment (Finset.range k) (fun i => (i : ℝ)) 0 t ≠ 0 :=
    (moment_zero_pos _ (geoNonempty hk) _ t).ne'
  unfold geoVariance tiltedVariance tiltedMean
  exact ((h0 2).div (h0 0) hn).sub (((h0 1).div (h0 0) hn).pow 2)

theorem geoVariance_bound {k : ℕ} (hk : 0 < k) (t : ℝ) :
    geoVariance k t ≤ ((k : ℝ)^2-1)/12 := by
  have hCurve {s : ℝ} (hs : 0 < s) : geoVariance k s = varianceCurve k s :=
    geoVariance_closed hk hs.ne'
  have hNonneg {s : ℝ} (hs : 0 < s) : geoVariance k s ≤ geoVariance k 0 := by
    have hCl : (0 : ℝ) ∈ closure (Ioo 0 s) := by
      rw [closure_Ioo hs.ne]
      exact ⟨le_rfl,hs.le⟩
    apply ContinuousWithinAt.closure_le hCl continuousWithinAt_const
      (geoVariance_continuous hk).continuousAt.continuousWithinAt
    intro a ha
    rw [hCurve hs,hCurve ha.1]
    exact varianceCurve_antitone hk ha.1 hs ha.2.le
  have hEven {s : ℝ} (hs : 0 < s) : geoVariance k (-s) = geoVariance k s := by
    rw [geoVariance_closed hk (neg_ne_zero.mpr hs.ne'),hCurve hs]
    unfold varianceCurve
    rw [show -s/2 = -(s/2) by ring,show (k : ℝ)*(-s)/2 = -((k : ℝ)*s/2) by ring]
    simp [Real.sinh_neg]
  rw [← geoVariance_zero hk]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h := hEven (neg_pos.mpr ht)
    rw [neg_neg] at h
    exact h.trans_le (hNonneg (neg_pos.mpr ht))
  · exact le_rfl
  · exact hNonneg ht

theorem geoMean_zero {k : ℕ} (hk : 0 < k) : geoMean k 0 = ((k : ℝ)-1)/2 := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  unfold geoMean tiltedMean moment
  norm_num [sum_nat_real]
  field_simp [hk']

theorem mean_shift_bound {k : ℕ} (hk : 0 < k) {a b : ℝ} (h : a ≤ b) :
    geoMean k b - geoMean k a ≤ (((k : ℝ)^2-1)/12)*(b-a) := by
  let c := ((k : ℝ)^2-1)/12
  have hm : Monotone (fun t => c*t - geoMean k t) := by
    apply monotone_of_hasDerivAt_nonneg
    · intro t
      exact ((hasDerivAt_id t).const_mul c).sub (hasDerivAt_geoMean hk t)
    · intro t
      exact sub_nonneg.mpr (by simpa [c] using geoVariance_bound hk t)
  have hh := hm h
  dsimp [c] at hh
  linarith

end GuptaGeometricVariance
