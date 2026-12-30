import GuptaTiltProductMonotonicity
import GuptaGeometricVariance
import GuptaParkingUniform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable

namespace GuptaParkingStop

open Set Finset GuptaExponentialMoments GuptaGeometricVariance GuptaTiltProduct
open scoped BigOperators Classical

private noncomputable def indicator {k : ℕ} (f : Fin (k-1) → Fin k) : ℝ :=
  if fullParking f k then 1 else 0

private theorem indicator_antitone (k : ℕ) : Antitone (indicator (k := k)) := by
  intro f g hfg
  unfold indicator
  by_cases hg : fullParking g k
  · have hf : fullParking f k := by
      intro j hj hjk
      have hp := hg j hj hjk
      apply hp.trans
      apply Finset.card_le_card
      intro v hv
      have hV : (f v).val ≤ (g v).val := hfg v
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hV.trans_lt (Finset.mem_filter.mp hv).2⟩
    simp [hg,hf]
  · split_ifs <;> norm_num

theorem tilt_eq_product (k : ℕ) (t : ℝ) :
    tiltProbability k (Real.exp t) = productAverage k (k-1) t indicator := by
  classical
  let p (j : Fin k) := Real.exp (t*(j.val : ℝ))
  have hDen : geometricNorm k (Real.exp t) = ∑ j : Fin k, p j := by
    unfold geometricNorm
    rw [← Fin.sum_univ_eq_sum_range (fun j => (Real.exp t)^j)]
    unfold p
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm,Real.exp_nat_mul]
  unfold tiltProbability productAverage
  rw [Finset.sum_div]
  unfold parkingVectors
  rw [Finset.sum_filter,hDen]
  apply Finset.sum_congr rfl
  intro f _
  unfold indicator marginal
  by_cases h : fullParking f k
  · rw [ite_eq_left h,ite_eq_left h,one_mul,Finset.prod_div_distrib,
      Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    congr 1
    unfold totalRequest
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro v _
    rw [mul_comm,Real.exp_nat_mul]
  · simp [h]

theorem analyticParking_lower {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    1/(k : ℝ) ≤ analyticParking k x := by
  let u := x^((k : ℝ)⁻¹)
  have hu0 : 0 < u := Real.rpow_pos_of_pos hx.1 _
  have hu1 : u < 1 := Real.rpow_lt_one hx.1.le hx.2 (inv_pos.mpr (Nat.cast_pos.mpr hk))
  have h := productAverage_antitone hk (k-1) (indicator_antitone k) (Real.log_nonpos hu0.le hu1.le)
  dsimp only at h
  rw [← tilt_eq_product,← tilt_eq_product,Real.exp_zero,Real.exp_log hu0] at h
  rw [← analyticParking_at_one k hk]
  simpa [analyticParking,u] using h

theorem analyticParking_antitoneOn {k : ℕ} (hk : 0 < k) :
    AntitoneOn (analyticParking k) (Set.Icc 0 1) := by
  have hMono := productAverage_antitone hk (k-1) (indicator_antitone k)
  have hBound {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) (hxy : x ≤ y) :
      analyticParking k y ≤ analyticParking k x := by
    let u (z : ℝ) := z^((k : ℝ)⁻¹)
    have hPos (z : ℝ) (hz : 0 < z) : 0 < u z := Real.rpow_pos_of_pos hz _
    have hu : u x ≤ u y := Real.rpow_le_rpow hx.1.le hxy (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hh := hMono (Real.log_le_log (hPos x hx.1) hu)
    dsimp only at hh
    rw [← tilt_eq_product,← tilt_eq_product,Real.exp_log (hPos y hy.1),Real.exp_log (hPos x hx.1)] at hh
    exact hh
  have hClosed := analyticParking_continuous_on hk
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl|hlt
  · exact le_rfl
  · obtain ⟨z,hz⟩ := exists_between hlt
    have hz' : z ∈ Ioo (0 : ℝ) 1 := ⟨hx.1.trans_lt hz.1,hz.2.trans_le hy.2⟩
    have hx' : x ∈ closure (Ioo (0 : ℝ) z) := by
      rw [closure_Ioo hz'.1.ne]
      exact ⟨hx.1,hz.1.le⟩
    have hy' : y ∈ closure (Ioo z (1 : ℝ)) := by
      rw [closure_Ioo hz'.2.ne]
      exact ⟨hz.2.le,hy.2⟩
    have h1 : analyticParking k z ≤ analyticParking k x := by
      apply ContinuousWithinAt.closure_le hx' continuousWithinAt_const
        ((hClosed x hx).mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hz'.2.le)))
      exact fun u hu => hBound ⟨hu.1,hu.2.trans hz'.2⟩ hz' hu.2.le
    have h2 : analyticParking k y ≤ analyticParking k z := by
      apply ContinuousWithinAt.closure_le hy'
        ((hClosed y hy).mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left hz'.1.le)))
        continuousWithinAt_const
      exact fun u hu => hBound hz' ⟨hz'.1.trans hu.1,hu.2⟩ hu.1.le
    exact h2.trans h1

theorem analyticParking_deriv_nonpos {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    deriv (analyticParking k) x ≤ 0 := by
  have hMono := (analyticParking_antitoneOn hk).mono Ioo_subset_Icc_self
  rw [← derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hx)]
  exact hMono.derivWithin_nonpos

theorem analyticParking_deriv_integrable {k : ℕ} (hk : 0 < k) :
    IntervalIntegrable (deriv (analyticParking k)) MeasureTheory.volume 0 1 := by
  have hMono : MonotoneOn (fun x => -analyticParking k x) (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact fun _ hx _ hy h => neg_le_neg ((analyticParking_antitoneOn hk) hx hy h)
  have he : (fun x => -analyticParking k x) = -(analyticParking k) := rfl
  rw [he] at hMono
  have hd : deriv (-analyticParking k) = -(deriv (analyticParking k)) := funext fun _ => deriv.neg
  simpa only [hd,neg_neg] using hMono.intervalIntegrable_deriv.neg

end GuptaParkingStop
