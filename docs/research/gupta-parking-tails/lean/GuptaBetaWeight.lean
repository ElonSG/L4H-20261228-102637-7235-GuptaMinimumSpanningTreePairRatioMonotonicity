import GuptaWeightIntegral
import Mathlib.Data.Nat.Choose.Cast

namespace GuptaComponentIntegral

open GuptaSizeExpectation GuptaBetaDifference
open MeasureTheory Set
open scoped Interval

/-- Analytic function in the beta expression for the component frequency.
Its value at either integration endpoint is immaterial here. -/
noncomputable def normalizedConnectivity (k : ℕ) (x : ℝ) : ℝ :=
  standardPolynomial k (x ^ ((k : ℝ)⁻¹)) / (1-x)^(k-1)

private theorem scaled_integral (a k : ℕ) (ha : 0 < a) (hk : 0 < k) :
    (k : ℝ) * (∫ q in (0 : ℝ)..1, q^(k*a-1) * standardPolynomial k q) =
      ∫ x in (0 : ℝ)..1, density (a : ℝ) (k : ℝ) x * normalizedConnectivity k x := by
  let g := fun x : ℝ => density (a : ℝ) (k : ℝ) x * normalizedConnectivity k x
  have h0 : (0 : ℝ)^k = 0 := zero_pow hk.ne'
  have h1 : (1 : ℝ)^k = 1 := one_pow _
  have hOrder : (0 : ℝ) ≤ 1 := by norm_num
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0 : ℝ)) (b := 1) (f := fun q : ℝ => q^k) (f' := fun q => (k : ℝ)*q^(k-1)) (g := g)
    ((continuous_id.pow k).continuousOn)
    (fun q _ => hasDerivAt_pow k q)
    (fun q hq => by
      have hq0 : 0 ≤ q := by simpa only [min_eq_left hOrder] using hq.1.le
      positivity)
  rw [h0,h1] at h
  rw [← h, ← intervalIntegral.integral_const_mul]
  simp only [intervalIntegral.integral_of_le hOrder, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro q hq
  dsimp [g,Function.comp_def]
  unfold density normalizedConnectivity
  have hsuba : (a : ℝ) - 1 = ((a-1 : ℕ) : ℝ) := by rw [Nat.cast_sub ha, Nat.cast_one]
  have hsubk : (k : ℝ) - 1 = ((k-1 : ℕ) : ℝ) := by rw [Nat.cast_sub hk, Nat.cast_one]
  rw [hsuba,hsubk,Real.rpow_natCast,Real.rpow_natCast,
    Real.pow_rpow_inv_natCast hq.1.le hk.ne', ← pow_mul]
  have hq1 : q^k < 1 := pow_lt_one₀ hq.1.le hq.2 hk.ne'
  have hne : (1-q^k)^(k-1) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hq1.ne')
  have he : k*a-1 = k*(a-1)+(k-1) := by
    have hm := Nat.mul_sub_left_distrib k a 1
    rw [Nat.mul_one] at hm
    have hp : k ≤ k*a := by simpa using Nat.mul_le_mul_left k ha
    omega
  rw [he, pow_add]
  field_simp [hne]

private theorem beta_nat_normalization (a k : ℕ) (ha : 0 < a) (hk : 0 < k) :
    (k : ℝ) * ((a+k-1).choose k : ℝ) * ProbabilityTheory.beta (a : ℝ) (k : ℝ) = 1 := by
  have ha' : (a : ℝ) = ((a-1 : ℕ) : ℝ)+1 := by rw [Nat.cast_sub ha, Nat.cast_one]; ring
  have hk' : (k : ℝ) = ((k-1 : ℕ) : ℝ)+1 := by rw [Nat.cast_sub hk, Nat.cast_one]; ring
  have hsum : (a+k : ℝ) = ((a+k-1 : ℕ) : ℝ)+1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ a+k), Nat.cast_one, Nat.cast_add]
    ring
  have hA : Real.Gamma (a : ℝ) = ((a-1).factorial : ℝ) := by
    rw [ha', Real.Gamma_nat_eq_factorial]
  have hK : Real.Gamma (k : ℝ) = ((k-1).factorial : ℝ) := by
    rw [hk', Real.Gamma_nat_eq_factorial]
  have hSum : Real.Gamma ((a : ℝ)+(k : ℝ)) = ((a+k-1).factorial : ℝ) := by
    rw [hsum, Real.Gamma_nat_eq_factorial]
  have hFact : (k.factorial : ℝ) = (k : ℝ) * ((k-1).factorial : ℝ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, Nat.factorial_succ]
    push_cast
    rw [Nat.cast_sub hk]
    ring
  have he : a+k-1-k = a-1 := by omega
  unfold ProbabilityTheory.beta
  rw [hA,hK,hSum,Nat.cast_choose ℝ (by omega : k ≤ a+k-1),he,hFact]
  field_simp

/-- The frozen size frequency is precisely the normalized beta average
used by the analytic tail argument. -/
theorem sizeFrequency_eq_beta {n k : ℕ} (hk : 0 < k) (hn : k < n) :
    (sizeFrequency n k : ℝ) =
      betaAverage ((n-k : ℕ) : ℝ) (k : ℝ) (normalizedConnectivity k) / (k : ℝ)^2 := by
  rw [sizeFrequency_standard_integral hk hn]
  let a := n-k
  have ha : 0 < a := by dsimp [a]; omega
  have hs : a+k = n := Nat.sub_add_cancel hn.le
  have h := scaled_integral a k ha hk
  have hNorm := beta_nat_normalization a k ha hk
  rw [hs] at hNorm
  unfold betaAverage
  rw [← h]
  have hβ : 0 < ProbabilityTheory.beta (a : ℝ) (k : ℝ) :=
    ProbabilityTheory.beta_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hk)
  have hK : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  let I := ∫ q in (0 : ℝ)..1, q^(k*a-1) * standardPolynomial k q
  change ((n-1).choose k : ℝ) * I =
    ((k : ℝ) * I / ProbabilityTheory.beta (a : ℝ) (k : ℝ)) / (k : ℝ)^2
  field_simp [hβ.ne',hK.ne']
  linear_combination I * hNorm

end GuptaComponentIntegral
