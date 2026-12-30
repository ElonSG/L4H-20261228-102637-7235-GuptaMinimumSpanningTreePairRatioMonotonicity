import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace GuptaExponentialMoments

open Finset
open scoped BigOperators

variable {V : Type*}

noncomputable def moment (s : Finset V) (T : V → ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  ∑ a ∈ s, (T a)^j * Real.exp (t*T a)

noncomputable def tiltedMean (s : Finset V) (T : V → ℝ) (t : ℝ) : ℝ :=
  moment s T 1 t / moment s T 0 t

noncomputable def tiltedVariance (s : Finset V) (T : V → ℝ) (t : ℝ) : ℝ :=
  moment s T 2 t / moment s T 0 t - (tiltedMean s T t)^2

theorem moment_zero_pos (s : Finset V) (hs : s.Nonempty) (T : V → ℝ) (t : ℝ) :
    0 < moment s T 0 t := by
  simp only [moment,pow_zero,one_mul]
  exact Finset.sum_pos (fun a _ => Real.exp_pos _) hs

theorem hasDerivAt_moment (s : Finset V) (T : V → ℝ) (j : ℕ) (t : ℝ) :
    HasDerivAt (moment s T j) (moment s T (j+1) t) t := by
  unfold moment
  apply HasDerivAt.fun_sum
  intro a _
  have h := (((hasDerivAt_id t).mul_const (T a)).exp).const_mul ((T a)^j)
  convert h using 1
  · rfl
  · simp only [id_eq, one_mul, pow_succ]
    ring

theorem hasDerivAt_mean (s : Finset V) (hs : s.Nonempty) (T : V → ℝ) (t : ℝ) :
    HasDerivAt (tiltedMean s T) (tiltedVariance s T t) t := by
  have h0 := (moment_zero_pos s hs T t).ne'
  have h := (hasDerivAt_moment s T 1 t).div (hasDerivAt_moment s T 0 t) h0
  convert h using 1
  · rfl
  · unfold tiltedVariance tiltedMean
    field_simp [h0]

theorem variance_nonnegative (s : Finset V) (hs : s.Nonempty) (T : V → ℝ) (t : ℝ) :
    0 ≤ tiltedVariance s T t := by
  let m := tiltedMean s T t
  have hp := moment_zero_pos s hs T t
  have h : (∑ a ∈ s, (T a-m)^2 * Real.exp (t*T a)) =
      moment s T 2 t - 2*m*moment s T 1 t + m^2*moment s T 0 t := by
    unfold moment
    simp only [pow_zero,one_mul,Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    ring
  have he : tiltedVariance s T t = (∑ a ∈ s, (T a-m)^2 * Real.exp (t*T a)) / moment s T 0 t := by
    rw [h]
    unfold m tiltedVariance tiltedMean
    field_simp [hp.ne']
    ring
  rw [he]
  exact div_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)) hp.le

/-- Exponential tilting makes the mean of the tilting statistic increase.
This applies also after restricting to a nonempty parking event. -/
theorem tiltedMean_monotone (s : Finset V) (hs : s.Nonempty) (T : V → ℝ) :
    Monotone (tiltedMean s T) := by
  apply monotone_of_deriv_nonneg (fun t => (hasDerivAt_mean s hs T t).differentiableAt)
  intro t
  rw [(hasDerivAt_mean s hs T t).deriv]
  exact variance_nonnegative s hs T t

end GuptaExponentialMoments
