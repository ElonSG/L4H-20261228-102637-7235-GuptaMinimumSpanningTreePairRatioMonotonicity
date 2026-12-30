import GuptaParkingDerivative

namespace GuptaParkingStop

open Set GuptaExponentialMoments GuptaGeometricVariance
open scoped BigOperators

private noncomputable def geoPartition (k : ℕ) : ℝ → ℝ :=
  moment (Finset.range k) (fun j => (j : ℝ)) 0

private noncomputable def parkingPartition (k : ℕ) : ℝ → ℝ :=
  moment (parkingVectors k) (requestStatistic k) 0

private theorem geoPartition_pos {k : ℕ} (hk : 0 < k) (t : ℝ) :
    0 < geoPartition k t :=
  moment_zero_pos _ ⟨0,Finset.mem_range.mpr hk⟩ _ t

private theorem parkingPartition_pos {k : ℕ} (hk : 0 < k) (t : ℝ) :
    0 < parkingPartition k t := moment_zero_pos _ (parking_nonempty hk) _ t

private theorem hasDerivAt_log_geoPartition {k : ℕ} (hk : 0 < k) (t : ℝ) :
    HasDerivAt (fun x => Real.log (geoPartition k x)) (geoMean k t) t := by
  simpa [geoPartition, geoMean, tiltedMean] using
    (hasDerivAt_moment (Finset.range k) (fun j => (j : ℝ)) 0 t).log (geoPartition_pos hk t).ne'

private theorem hasDerivAt_log_parkingPartition {k : ℕ} (hk : 0 < k) (t : ℝ) :
    HasDerivAt (fun x => Real.log (parkingPartition k x)) (conditionalMean k t) t := by
  simpa [parkingPartition, conditionalMean, tiltedMean] using
    (hasDerivAt_moment (parkingVectors k) (requestStatistic k) 0 t).log (parkingPartition_pos hk t).ne'

theorem geo_log_mgf_bound {k : ℕ} (hk : 0 < k) (t : ℝ) {l : ℝ} (hl : 0 ≤ l) :
    Real.log (geoPartition k (t-l)) - Real.log (geoPartition k t) + l*geoMean k t ≤
      ((k : ℝ)^2-1)/12*l^2/2 := by
  let C := ((k : ℝ)^2-1)/12
  let G (x : ℝ) := C*x^2/2 - Real.log (geoPartition k (t-x)) - x*geoMean k t
  have hd (x : ℝ) : HasDerivAt G (C*x + geoMean k (t-x) - geoMean k t) x := by
    have hShift := (hasDerivAt_const x t).sub (hasDerivAt_id x)
    have hd₁ := (((hasDerivAt_id x).pow 2).const_mul C).div_const 2
    have hd₂ := (hasDerivAt_log_geoPartition hk (t-x)).comp x hShift
    have hd₃ := (hasDerivAt_id x).mul_const (geoMean k t)
    convert (hd₁.sub hd₂).sub hd₃ using 1
    · rfl
    · simp
      ring
  have hMono : MonotoneOn G (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      ((show Differentiable ℝ G from fun x => (hd x).differentiableAt).continuous.continuousOn)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [interior_Ici,mem_Ioi] at hx
    rw [(hd x).deriv]
    have hShift := mean_shift_bound hk (show t-x ≤ t by linarith)
    have hEq : t-(t-x) = x := by ring
    rw [hEq] at hShift
    change geoMean k t - geoMean k (t-x) ≤ C*x at hShift
    linarith
  have h := hMono (show (0 : ℝ) ∈ Ici 0 by simp) (show l ∈ Ici 0 from hl) hl
  norm_num [G, C] at h
  linarith

private theorem parking_log_tangent {k : ℕ} (hk : 0 < k) (t : ℝ) {l : ℝ} (hl : 0 ≤ l) :
    Real.log (parkingPartition k t) - l*conditionalMean k t ≤
      Real.log (parkingPartition k (t-l)) := by
  let F (x : ℝ) := x*conditionalMean k t - Real.log (parkingPartition k x)
  have hd (x : ℝ) : HasDerivAt F (conditionalMean k t - conditionalMean k x) x := by
    convert
      ((hasDerivAt_id x).mul_const (conditionalMean k t)).sub (hasDerivAt_log_parkingPartition hk x)
      using 1
    · rfl
    · rw [one_mul]
  have hm : MonotoneOn F (Iic t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iic _)
      ((show Differentiable ℝ F from fun x => (hd x).differentiableAt).continuous.continuousOn)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(hd x).deriv]
    have hxt : x ∈ Iic t := interior_subset hx
    exact sub_nonneg.mpr (tiltedMean_monotone _ (parking_nonempty hk) _ hxt)
  have hs : t-l ≤ t := sub_le_self t hl
  have h := hm (show t-l ∈ Iic t from hs) (by simp) hs
  dsimp [F] at h
  nlinarith

private theorem parkingPartition_le {k : ℕ} (t : ℝ) :
    parkingPartition k t ≤ (geoPartition k t)^(k-1) := by
  classical
  have hSubset : parkingVectors k ⊆ Finset.univ := Finset.subset_univ _
  unfold parkingPartition geoPartition moment
  simp only [pow_zero,one_mul]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSubset
    (fun _ _ _ => (Real.exp_pos _).le)) (le_of_eq ?_)
  rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ => Real.exp (t*(j : ℝ)))]
  have hProd : (∏ _ : Fin (k-1), ∑ j : Fin k, Real.exp (t*(j.val : ℝ))) =
      (∑ j : Fin k, Real.exp (t*(j.val : ℝ)))^(k-1) := by simp
  rw [← hProd]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro f _
  unfold requestStatistic totalRequest
  rw [Nat.cast_sum,Finset.mul_sum,Real.exp_sum]

private theorem tilt_log_eq {k : ℕ} (hk : 0 < k) (t : ℝ) :
    Real.log (logTiltParking k t) =
      Real.log (parkingPartition k t) - ((k-1 : ℕ) : ℝ)*Real.log (geoPartition k t) := by
  rw [logTilt_eq]
  exact (Real.log_div (parkingPartition_pos hk t).ne'
    (pow_ne_zero _ (geoPartition_pos hk t).ne')).trans (by rw [Real.log_pow])

private theorem conditional_deficit_mgf {k : ℕ} (hk : 0 < k) (t : ℝ) {l : ℝ} (hl : 0 ≤ l) :
    l*(((k-1 : ℕ) : ℝ)*geoMean k t - conditionalMean k t) ≤
      ((k-1 : ℕ) : ℝ)*(((k : ℝ)^2-1)/12)*l^2/2 - Real.log (logTiltParking k t) := by
  have hp := parking_log_tangent hk t hl
  have hπ := Real.log_le_log (parkingPartition_pos hk (t-l)) (parkingPartition_le (t-l) (k := k))
  rw [Real.log_pow] at hπ
  have hg := mul_le_mul_of_nonneg_left (geo_log_mgf_bound hk t hl)
    (Nat.cast_nonneg (k-1) : (0 : ℝ) ≤ ↑(k-1))
  rw [tilt_log_eq hk]
  linarith

noncomputable def elasticityLimit (k : ℕ) : ℝ :=
  Real.sqrt ((k : ℝ)*Real.log k/6)

theorem elasticityLimit_nonneg (k : ℕ) : 0 ≤ elasticityLimit k := Real.sqrt_nonneg _

theorem analyticParking_elasticity {k : ℕ} (hk : 1 < k) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    x*(-deriv (analyticParking k) x) ≤ elasticityLimit k * analyticParking k x := by
  let t := Real.log x/(k : ℝ)
  let m := ((k-1 : ℕ) : ℝ)
  let C := m*(((k : ℝ)^2-1)/12)
  let D := m*geoMean k t - conditionalMean k t
  have hk' : 0 < k := by omega
  have hK : 1 < (k : ℝ) := Nat.one_lt_cast.mpr hk
  have hK0 : 0 < (k : ℝ) := by linarith
  have hLog : 0 < Real.log (k : ℝ) := Real.log_pos hK
  have hS : 0 ≤ elasticityLimit k := elasticityLimit_nonneg k
  have hSS : elasticityLimit k ^ 2 = (k : ℝ)*Real.log k/6 := by
    exact Real.sq_sqrt (by positivity)
  have hA := analyticParking_lower hk' hx
  have hP : 0 < analyticParking k x := (one_div_pos.mpr hK0).trans_le hA
  have hPLog := Real.log_le_log (one_div_pos.mpr hK0) hA
  rw [one_div,Real.log_inv,analyticParking_log hx.1] at hPLog
  have hd : D ≤ (k : ℝ)*elasticityLimit k := by
    by_cases hD : 0 < D
    · have hC : 0 < C := by
        have hm : 0 < m := Nat.cast_pos.mpr (by omega)
        have hsq : 0 < (k : ℝ)^2-1 := by nlinarith
        exact mul_pos hm (div_pos hsq (by norm_num))
      have hMgf := conditional_deficit_mgf hk' t (div_nonneg hD.le hC.le)
      change D/C*D ≤ C*(D/C)^2/2 - Real.log (logTiltParking k t) at hMgf
      have hSquare : D^2 ≤ 2*C*Real.log k := by
        have h := mul_le_mul_of_nonneg_right hMgf hC.le
        field_simp [hC.ne'] at h
        nlinarith [mul_le_mul_of_nonneg_left hPLog hC.le]
      have hCbound : 2*C ≤ (k : ℝ)^3/6 := by
        have hm : m ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
        have hh := mul_le_mul hm (show (((k : ℝ)^2-1)/12) ≤ (k : ℝ)^2/12 by linarith)
          (show 0 ≤ ((k : ℝ)^2-1)/12 by nlinarith) hK0.le
        change 2*(m * (((k : ℝ)^2-1)/12)) ≤ _
        linarith [show (k : ℝ)*((k : ℝ)^2/12) = (k : ℝ)^3/12 by ring]
      have hb := mul_le_mul_of_nonneg_right hCbound hLog.le
      have hsquare : D^2 ≤ ((k : ℝ)*elasticityLimit k)^2 := by
        rw [mul_pow,hSS]
        linarith [show (k : ℝ)^2*((k : ℝ)*Real.log k/6)=(k : ℝ)^3/6*Real.log k by ring]
      exact (sq_le_sq₀ hD.le (mul_nonneg hK0.le hS)).mp hsquare
    · exact (le_of_not_gt hD).trans (mul_nonneg hK0.le hS)
  rw [(analyticParking_hasDerivAt hk' hx.1).deriv]
  have hEq :
      x * (-(analyticParking k x *
        (conditionalMean k t - m*geoMean k t) / ((k : ℝ)*x))) =
      (D/(k : ℝ))*analyticParking k x := by
    unfold D
    field_simp [hx.1.ne',hK0.ne']
    ring
  change x * (-(analyticParking k x *
    (conditionalMean k t - m*geoMean k t) / ((k : ℝ)*x))) ≤ _
  rw [hEq]
  exact mul_le_mul_of_nonneg_right
    ((div_le_iff₀ hK0).mpr (by rw [mul_comm]; exact hd)) hP.le

end GuptaParkingStop
