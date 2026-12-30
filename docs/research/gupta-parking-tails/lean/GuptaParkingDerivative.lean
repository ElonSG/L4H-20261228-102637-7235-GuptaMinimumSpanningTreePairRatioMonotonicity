import GuptaParkingMoments

namespace GuptaParkingStop

open Set Finset GuptaExponentialMoments GuptaGeometricVariance
open scoped BigOperators Classical

noncomputable def requestStatistic (k : ℕ) (f : Fin (k-1) → Fin k) : ℝ :=
  totalRequest f

noncomputable def conditionalMean (k : ℕ) : ℝ → ℝ :=
  tiltedMean (parkingVectors k) (requestStatistic k)

noncomputable def logTiltParking (k : ℕ) (t : ℝ) : ℝ :=
  tiltProbability k (Real.exp t)

theorem parking_nonempty {k : ℕ} (hk : 0 < k) : (parkingVectors k).Nonempty := by
  classical
  let f : Fin (k-1) → Fin k := fun _ => ⟨0,hk⟩
  refine ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  intro j hj hjk
  change j ≤ (Finset.univ.filter (fun _ : Fin (k-1) => 0 < j)).card
  simp [hj,show j ≤ k-1 by omega]

private theorem geoZ_relation (k : ℕ) (t : ℝ) :
    geometricNorm k (Real.exp t) = moment (Finset.range k) (fun j => (j : ℝ)) 0 t := by
  unfold geometricNorm moment
  apply Finset.sum_congr rfl
  intro j _
  simp only [pow_zero,one_mul]
  rw [mul_comm,Real.exp_nat_mul]

theorem logTilt_eq (k : ℕ) (t : ℝ) :
    logTiltParking k t =
      moment (parkingVectors k) (requestStatistic k) 0 t /
        (moment (Finset.range k) (fun j => (j : ℝ)) 0 t)^(k-1) := by
  unfold logTiltParking tiltProbability
  rw [geoZ_relation]
  congr 1
  unfold moment requestStatistic
  apply Finset.sum_congr rfl
  intro f _
  simp only [pow_zero,one_mul]
  rw [mul_comm,Real.exp_nat_mul]

private theorem hasDerivAt_logTiltParking {k : ℕ} (hk : 0 < k) (t : ℝ) :
    HasDerivAt (logTiltParking k)
      (logTiltParking k t * (conditionalMean k t - ((k-1 : ℕ) : ℝ)*geoMean k t)) t := by
  let Z := moment (Finset.range k) (fun j : ℕ => (j : ℝ))
  let A := moment (parkingVectors k) (requestStatistic k)
  have hZ : Z 0 t ≠ 0 := (moment_zero_pos _ ⟨0,Finset.mem_range.mpr hk⟩ _ t).ne'
  have hA : A 0 t ≠ 0 := (moment_zero_pos _ (parking_nonempty hk) _ t).ne'
  have h := (hasDerivAt_moment (parkingVectors k) (requestStatistic k) 0 t).div
    ((hasDerivAt_moment (Finset.range k) (fun j => (j : ℝ)) 0 t).pow (k-1))
    (pow_ne_zero _ hZ)
  convert h using 1
  · exact funext (logTilt_eq k)
  · rw [logTilt_eq]
    change A 0 t / Z 0 t^(k-1) * (A 1 t/A 0 t - ((k-1 : ℕ) : ℝ)*(Z 1 t/Z 0 t)) =
      (A 1 t*(Z 0 t)^(k-1) - A 0 t*(((k-1 : ℕ) : ℝ)*(Z 0 t)^(k-1-1)*Z 1 t)) /
        ((Z 0 t)^(k-1))^2
    generalize hm : k-1 = m
    cases m with
    | zero =>
      simp only [Nat.cast_zero, pow_zero, div_one, zero_mul, mul_zero, sub_zero, one_pow, mul_one]
      exact mul_div_cancel₀ _ hA
    | succ m =>
      rw [show m.succ-1=m by omega,pow_succ]
      field_simp [hA,hZ]

theorem analyticParking_log {k : ℕ} {x : ℝ} (hx : 0 < x) :
    analyticParking k x = logTiltParking k (Real.log x/(k : ℝ)) := by
  unfold analyticParking logTiltParking
  rw [Real.rpow_def_of_pos hx,div_eq_mul_inv,mul_comm]

theorem analyticParking_hasDerivAt {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (analyticParking k)
      (analyticParking k x *
        (conditionalMean k (Real.log x/(k : ℝ)) - ((k-1 : ℕ) : ℝ)*geoMean k (Real.log x/(k : ℝ))) /
        ((k : ℝ)*x)) x := by
  have hK : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hD := (hasDerivAt_logTiltParking hk (Real.log x/(k : ℝ))).comp x
    ((Real.hasDerivAt_log hx.ne').div_const (k : ℝ))
  have hE : analyticParking k =ᶠ[nhds x] logTiltParking k ∘ (fun y => Real.log y/(k : ℝ)) := by
    have hx0 : Set.Ioi (0 : ℝ) ∈ nhds x := isOpen_Ioi.mem_nhds hx
    filter_upwards [hx0] with y hy
    exact analyticParking_log hy
  convert hD.congr_of_eventuallyEq hE using 1
  rw [analyticParking_log hx]
  field_simp [hx.ne',hK]

theorem negative_derivative_bound {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (((k-1 : ℕ) : ℝ)*((k : ℝ)-1)/2 - conditionalMean k 0) / (k : ℝ)^2 -
      ((((k-1 : ℕ) : ℝ)*((k : ℝ)^2-1))/(12*(k : ℝ)^3)) * (-Real.log x) ≤
      -deriv (analyticParking k) x := by
  let t := Real.log x/(k : ℝ)
  have hK : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have ht : t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hx.1.le hx.2.le) hK.le
  have hShift := mean_shift_bound hk ht
  rw [geoMean_zero hk] at hShift
  have hMean : conditionalMean k t ≤ conditionalMean k 0 :=
    tiltedMean_monotone _ (parking_nonempty hk) _ ht
  have hDer := (analyticParking_hasDerivAt hk hx.1).deriv
  change deriv (analyticParking k) x = analyticParking k x *
    (conditionalMean k t-((k-1 : ℕ) : ℝ)*geoMean k t)/((k : ℝ)*x) at hDer
  let D := ((k-1 : ℕ) : ℝ)*geoMean k t-conditionalMean k t
  have hSgn : 0 ≤ D := by
    have h := analyticParking_deriv_nonpos hk hx
    rw [hDer] at h
    have hMul : analyticParking k x *
        (conditionalMean k t - ((k-1 : ℕ) : ℝ)*geoMean k t) ≤ 0 := by
      have h' := (div_le_iff₀ (mul_pos hK hx.1)).mp h
      simpa only [zero_mul] using h'
    have hP : 0 < analyticParking k x :=
      lt_of_lt_of_le (one_div_pos.mpr hK) (analyticParking_lower hk hx)
    exact sub_nonneg.mpr (sub_nonpos.mp (nonpos_of_mul_nonpos_right hMul hP))
  have hRatio : 1/(k : ℝ)^2 ≤ analyticParking k x / ((k : ℝ)*x) := by
    have h₁ := analyticParking_lower hk hx
    apply (le_div_iff₀ (mul_pos hK hx.1)).mpr
    apply le_trans _ h₁
    field_simp [hK]
    nlinarith [mul_nonneg hK.le (sub_nonneg.mpr hx.2.le)]
  have hLower : (((k-1 : ℕ) : ℝ)*((k : ℝ)-1)/2-conditionalMean k 0) -
      (((k-1 : ℕ) : ℝ)*((k : ℝ)^2-1)/12)*(-t) ≤ D := by
    dsimp [D]
    have h := mul_le_mul_of_nonneg_left hShift (Nat.cast_nonneg (k-1) : (0 : ℝ) ≤ ↑(k-1))
    linarith
  calc
    _ = (1/(k : ℝ)^2) * ((((k-1 : ℕ) : ℝ)*((k : ℝ)-1)/2-conditionalMean k 0) -
        (((k-1 : ℕ) : ℝ)*((k : ℝ)^2-1)/12)*(-t)) := by
      unfold t
      ring
    _ ≤ (1/(k : ℝ)^2)*D := mul_le_mul_of_nonneg_left hLower (by positivity)
    _ ≤ (analyticParking k x/((k : ℝ)*x))*D := mul_le_mul_of_nonneg_right hRatio hSgn
    _ = _ := by rw [hDer]; unfold D; ring

end GuptaParkingStop
