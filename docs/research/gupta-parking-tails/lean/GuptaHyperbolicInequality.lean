import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace GuptaGeometricVariance

open Set Real

private noncomputable def F (x : ℝ) := x * (2 + cosh x) - 3 * sinh x
private noncomputable def F₁ (x : ℝ) := 2 - 2 * cosh x + x * sinh x
private noncomputable def F₂ (x : ℝ) := x * cosh x - sinh x
private noncomputable def F₃ (x : ℝ) := x * sinh x

private theorem deriv_F (x : ℝ) : HasDerivAt F (F₁ x) x := by
  have h := ((hasDerivAt_id x).mul ((Real.hasDerivAt_cosh x).const_add 2)).sub
    ((Real.hasDerivAt_sinh x).const_mul 3)
  convert h using 1
  · rfl
  · unfold F₁
    simp only [id_eq]
    ring

private theorem deriv_F₁ (x : ℝ) : HasDerivAt F₁ (F₂ x) x := by
  have h := (((Real.hasDerivAt_cosh x).const_mul 2).const_sub 2).add
    ((hasDerivAt_id x).mul (Real.hasDerivAt_sinh x))
  convert h using 1
  · rfl
  · unfold F₂
    simp only [id_eq]
    ring

private theorem deriv_F₂ (x : ℝ) : HasDerivAt F₂ (F₃ x) x := by
  have h := ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)
  convert h using 1
  · rfl
  · unfold F₃
    simp only [id_eq]
    ring

private theorem nonnegative_of_hasDerivAt {f g : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    (h0 : f 0 = 0) (hg : ∀ x, 0 ≤ x → 0 ≤ g x) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f x := by
  have hMono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (fun x _ => (hf x).continuousAt.continuousWithinAt)
    · exact fun x _ => (hf x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hf x).deriv]
      exact hg x (interior_subset hx)
  rw [← h0]
  exact hMono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx

theorem sinh_cosh_inequality {x : ℝ} (hx : 0 ≤ x) :
    3 * Real.sinh x ≤ x * (2+Real.cosh x) := by
  have h₂ (x : ℝ) (hx : 0 ≤ x) : 0 ≤ F₂ x :=
    nonnegative_of_hasDerivAt deriv_F₂ (by simp [F₂])
      (fun x h => mul_nonneg h (Real.sinh_nonneg_iff.mpr h)) x hx
  have h₁ (x : ℝ) (hx : 0 ≤ x) : 0 ≤ F₁ x :=
    nonnegative_of_hasDerivAt deriv_F₁ (by norm_num [F₁]) h₂ x hx
  exact sub_nonneg.mp (nonnegative_of_hasDerivAt deriv_F (by simp [F]) h₁ x hx)

noncomputable def comparisonKernel (x : ℝ) := x^3 * Real.cosh x / (Real.sinh x)^3

private theorem comparisonKernel_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt comparisonKernel
      (x^2 * (3*Real.sinh x*Real.cosh x - x*(2*(Real.cosh x)^2+1)) / (Real.sinh x)^4) x := by
  have hs : Real.sinh x ≠ 0 := (Real.sinh_pos_iff.mpr hx).ne'
  have h := (((hasDerivAt_id x).pow 3).mul (Real.hasDerivAt_cosh x)).div
    ((Real.hasDerivAt_sinh x).pow 3) (pow_ne_zero _ hs)
  convert h using 1
  · rfl
  · simp only [Pi.pow_apply,Pi.mul_apply,id_eq,mul_one,Nat.cast_ofNat,show 3-1=2 by decide]
    change x^2 * (3*sinh x*cosh x - x*(2*(cosh x)^2+1)) / (sinh x)^4 =
      ((3*x^2*cosh x + x^3*sinh x)*(sinh x)^3 -
        (x^3*cosh x)*(3*(sinh x)^2*cosh x)) / ((sinh x)^3)^2
    have hSq := Real.cosh_sq_sub_sinh_sq x
    have he : 3*sinh x*cosh x - x*(2*(cosh x)^2+1) =
        3*sinh x*cosh x + x*(sinh x)^2 - 3*x*(cosh x)^2 := by
      linear_combination x*hSq
    rw [he]
    field_simp [hs]

theorem comparisonKernel_antitone : AntitoneOn comparisonKernel (Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · exact fun x hx => (comparisonKernel_deriv hx).continuousAt.continuousWithinAt
  · exact fun x hx => (comparisonKernel_deriv (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : 0 < x := interior_subset hx
    rw [(comparisonKernel_deriv hx').deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    apply mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    have h := sinh_cosh_inequality (show 0 ≤ 2*x by positivity)
    rw [two_mul, Real.sinh_add, Real.cosh_add] at h
    have hSq := Real.cosh_sq_sub_sinh_sq x
    have he : 0 ≤ x * (2*(Real.cosh x)^2+1) - 3*Real.sinh x*Real.cosh x := by
      linear_combination h / 2 - x*hSq
    linarith

end GuptaGeometricVariance
