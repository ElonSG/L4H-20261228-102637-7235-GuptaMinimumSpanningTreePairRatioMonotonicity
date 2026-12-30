import GuptaParkingRecurrence
import GuptaBetaWeight
import Mathlib.Algebra.Ring.GeomSum

namespace GuptaParkingStop

open Finset Set MeasureTheory
open GuptaComponentIntegral GuptaBetaDifference GuptaSizeExpectation
open scoped BigOperators Interval Classical

noncomputable def totalRequest {k : ℕ} (f : Fin (k-1) → Fin k) : ℕ :=
  ∑ v, (f v).val

noncomputable def parkingVectors (k : ℕ) : Finset (Fin (k-1) → Fin k) :=
  Finset.univ.filter (fun f => fullParking f k)

noncomputable def geometricNorm (k : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range k, u^j

noncomputable def tiltProbability (k : ℕ) (u : ℝ) : ℝ :=
  (∑ f ∈ parkingVectors k, u^totalRequest f) / (geometricNorm k u)^(k-1)

noncomputable def analyticParking (k : ℕ) (x : ℝ) : ℝ :=
  tiltProbability k (x^((k : ℝ)⁻¹))

theorem parkingPolynomial_eq_numerator (k : ℕ) (u : ℝ) :
    parkingPolynomial k u = (1-u)^(k-1) * ∑ f ∈ parkingVectors k, u^totalRequest f := by
  unfold parkingPolynomial
  rw [← Finset.sum_filter]
  unfold parkingVectors
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  simp only [regularMass,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum, totalRequest]

theorem geometricNorm_pos (k : ℕ) (hk : 0 < k) {u : ℝ} (hu : 0 ≤ u) :
    0 < geometricNorm k u := by
  unfold geometricNorm
  exact Finset.sum_pos' (fun j _ => pow_nonneg hu _) ⟨0,Finset.mem_range.mpr hk,by simp⟩

theorem analyticParking_eq_normalized {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    analyticParking k x = normalizedConnectivity k x := by
  let u := x^((k : ℝ)⁻¹)
  have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hu : 0 ≤ u := Real.rpow_nonneg hx.1.le _
  have hu1 : u < 1 := Real.rpow_lt_one hx.1.le hx.2 (inv_pos.mpr hkR)
  have hup : u^k = x := Real.rpow_inv_natCast_pow hx.1.le hk.ne'
  unfold analyticParking normalizedConnectivity
  change tiltProbability k u = standardPolynomial k u / (1-x)^(k-1)
  rw [← parkingPolynomial_eq_connectivity k hk u, parkingPolynomial_eq_numerator]
  have hGeo : 1-x = geometricNorm k u * (1-u) := by
    rw [← hup]
    exact (geom_sum_mul_neg u k).symm
  unfold tiltProbability
  rw [hGeo, mul_pow]
  field_simp [pow_ne_zero _ (sub_ne_zero.mpr hu1.ne'),pow_ne_zero _ (geometricNorm_pos k hk hu).ne']

theorem analyticParking_continuous_on {k : ℕ} (hk : 0 < k) :
    ContinuousOn (analyticParking k) (Icc (0 : ℝ) 1) := by
  have hNum : Continuous (fun u : ℝ => ∑ f ∈ parkingVectors k, u^totalRequest f) := by fun_prop
  have hDen : Continuous (fun u : ℝ => (geometricNorm k u)^(k-1)) := by
    unfold geometricNorm
    fun_prop
  have hRatio : ContinuousOn (tiltProbability k) (Ici 0) := by
    unfold tiltProbability
    exact hNum.continuousOn.div hDen.continuousOn (fun u hu =>
      pow_ne_zero _ (geometricNorm_pos k hk hu).ne')
  have hPow : Continuous (fun x : ℝ => x^((k : ℝ)⁻¹)) :=
    Real.continuous_rpow_const (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact hRatio.comp hPow.continuousOn (fun x hx => Real.rpow_nonneg hx.1 _)

theorem sizeFrequency_eq_parking_beta {n k : ℕ} (hk : 0 < k) (hn : k < n) :
    (sizeFrequency n k : ℝ) =
      betaAverage ((n-k : ℕ) : ℝ) (k : ℝ) (analyticParking k) / (k : ℝ)^2 := by
  rw [sizeFrequency_eq_beta hk hn]
  unfold betaAverage
  simp only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo]
  have hEq : (∫ x in Ioo (0 : ℝ) 1, density ((n-k : ℕ) : ℝ) (k : ℝ) x * normalizedConnectivity k x) =
      ∫ x in Ioo (0 : ℝ) 1, density ((n-k : ℕ) : ℝ) (k : ℝ) x * analyticParking k x :=
    setIntegral_congr_fun measurableSet_Ioo (fun x hx =>
      congrArg (fun y => density ((n-k : ℕ) : ℝ) (k : ℝ) x * y) (analyticParking_eq_normalized hk hx).symm)
  rw [hEq]

end GuptaParkingStop
