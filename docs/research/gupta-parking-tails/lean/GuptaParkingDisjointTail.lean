import GuptaParkingElasticity
import GuptaParkingWeightBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

namespace GuptaParkingStop

open Finset GuptaBetaDifference GuptaSizeExpectation
open scoped BigOperators

private theorem elasticityLimit_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    elasticityLimit a ≤ elasticityLimit b := by
  have ha' : 1 ≤ (a : ℝ) := by exact_mod_cast ha
  have hab' : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
  have hLog := Real.log_le_log (by linarith : (0 : ℝ) < a) hab'
  unfold elasticityLimit
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (mul_le_mul hab' hLog (Real.log_nonneg ha') (Nat.cast_nonneg _)) (by norm_num))

private theorem elasticityLimit_ten : elasticityLimit 10 ≤ 5/2 := by
  have hLog := Real.log_le_log (by norm_num : (0 : ℝ) < 10) (by norm_num : (10 : ℝ) ≤ 2^4)
  rw [Real.log_pow] at hLog
  norm_num only [Nat.cast_ofNat] at hLog
  unfold elasticityLimit
  apply (Real.sqrt_le_iff).2
  constructor
  · norm_num
  · push_cast
    linarith [Real.log_two_lt_d9]

private theorem elasticityLimit_over_n {n : ℕ} (hn : 250 ≤ n) :
    elasticityLimit n ≤ (n : ℝ)/15 := by
  have hN : (250 : ℝ) ≤ n := by exact_mod_cast hn
  have hN0 : 0 < (n : ℝ) := by linarith
  have hExp : Real.exp 1 ≤ (250 : ℝ) := Real.exp_one_lt_three.le.trans (by norm_num)
  have hLog := Real.log_div_self_antitoneOn (show (250 : ℝ) ∈ Set.Ici (Real.exp 1) from hExp)
    (show (n : ℝ) ∈ Set.Ici (Real.exp 1) from hExp.trans hN) hN
  have hLog250 := Real.log_le_log (by norm_num : (0 : ℝ) < 250) (by norm_num : (250 : ℝ) ≤ 2^8)
  rw [Real.log_pow] at hLog250
  norm_num only [Nat.cast_ofNat] at hLog250
  have hNumeric : Real.log 250 / 250 ≤ (6 : ℝ)/225 := by linarith [Real.log_two_lt_d9]
  have hLog' := (div_le_iff₀ hN0).mp (hLog.trans hNumeric)
  unfold elasticityLimit
  apply (Real.sqrt_le_iff).2
  refine ⟨by positivity, ?_⟩
  have hh := mul_le_mul_of_nonneg_left hLog' hN0.le
  nlinarith only [hh]

private theorem sizeDrop_weighted_upper {n k : ℕ} (hk : 1 < k) (hn : k < n)
    (hs : elasticityLimit k < n) :
    (n : ℝ)*((1-(k : ℝ)/n)*sizeDrop n k) ≤
      ((k : ℝ)*(sizeFrequency n k : ℝ))*(elasticityLimit k/((n : ℝ)-elasticityLimit k)) := by
  have hk' : 0 < k := by omega
  have hA : 0 < (n : ℝ)-k := sub_pos.mpr (Nat.cast_lt.mpr hn)
  have hK : 0 < (k : ℝ) := Nat.cast_pos.mpr hk'
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs' : elasticityLimit k < (n : ℝ)-k+k := by rwa [sub_add_cancel]
  have h := average_difference_upper hA hK hs' (analyticParking_continuous_on hk')
    (fun _ hx => (analyticParking_hasDerivAt hk' hx.1).deriv ▸ analyticParking_hasDerivAt hk' hx.1)
    (analyticParking_deriv_integrable hk') (fun _ hx => analyticParking_elasticity hk hx)
  rw [sub_add_cancel] at h
  have h' := div_le_div_of_nonneg_right h (sq_nonneg (k : ℝ))
  rw [sizeFrequency_eq_parking_beta hk' hn]
  rw [Nat.cast_sub hn.le]
  rw [sizeDrop_eq_beta hk' hn]
  convert h' using 1 <;> field_simp [hN.ne',hK.ne']

private theorem sizeWeight_nonneg {n k : ℕ} (hk : 0 < k) (hn : k < n) :
    0 ≤ (k : ℝ)*(sizeFrequency n k : ℝ) :=
  mul_nonneg (Nat.cast_nonneg _) ((by positivity : 0 ≤ 1/(k : ℝ)^3).trans (sizeFrequency_lower hk hn))

private theorem sizeWeight_small {n : ℕ} (hn : 250 ≤ n) :
    (27 : ℝ)/50 ≤ ∑ k ∈ Ico (2 : ℕ) 11, (k : ℝ)*(sizeFrequency n k : ℝ) := by
  have hNum : (27 : ℝ)/50 ≤ ∑ k ∈ Ico (2 : ℕ) 11, 1/(k : ℝ)^2 := by
    rw [← Finset.sum_Ico_add' _ 0 9 2, Nat.Ico_zero_eq_range]
    norm_num [Finset.sum_range_succ]
  refine hNum.trans (Finset.sum_le_sum fun k hk => ?_)
  have hR := mem_Ico.mp hk
  have hK : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h := mul_le_mul_of_nonneg_left (sizeFrequency_lower (n := n) (k := k) (by omega) (by omega)) hK.le
  convert h using 1
  field_simp [hK.ne']

theorem rankWeight_disjoint_tail {n : ℕ} (hn : 250 ≤ n) :
    (n : ℝ)*((rankWeight n : ℝ)-(rankWeight (n+1) : ℝ)) ≤
      ((27 : ℝ)/50)/99+((23 : ℝ)/50)/14 := by
  let W (k : ℕ) := (k : ℝ)*(sizeFrequency n k : ℝ)
  let R (k : ℕ) := elasticityLimit k / ((n : ℝ)-elasticityLimit k)
  let short := Ico (2 : ℕ) 11
  let all := Ico (2 : ℕ) n
  have hN : (250 : ℝ) ≤ n := by exact_mod_cast hn
  have hN0 : 0 < (n : ℝ) := by linarith
  have hSub : short ⊆ all := by
    intro k hk
    have hr := mem_Ico.mp hk
    exact mem_Ico.mpr ⟨hr.1,hr.2.trans_le (by omega)⟩
  have hAll {k : ℕ} (hk : k ∈ all) : elasticityLimit k ≤ (n : ℝ)/15 := by
    have hr := mem_Ico.mp hk
    exact (elasticityLimit_le (by omega) hr.2.le).trans (elasticityLimit_over_n hn)
  have hDen {k : ℕ} (hk : k ∈ all) : 0 < (n : ℝ)-elasticityLimit k := by
    have h := hAll hk
    linarith
  have hRAll {k : ℕ} (hk : k ∈ all) : R k ≤ 1/14 := by
    apply (div_le_iff₀ (hDen hk)).mpr
    linarith [hAll hk]
  have hRShort {k : ℕ} (hk : k ∈ short) : R k ≤ 1/99 := by
    have hr := mem_Ico.mp hk
    have hs := (elasticityLimit_le (by omega) (show k ≤ 10 by omega)).trans elasticityLimit_ten
    apply (div_le_iff₀ (hDen (hSub hk))).mpr
    linarith
  have hW {k : ℕ} (hk : k ∈ all) : 0 ≤ W k := by
    have hr := mem_Ico.mp hk
    exact sizeWeight_nonneg (by omega) hr.2
  have hFirst : (∑ k ∈ short, W k*R k) ≤ (∑ k ∈ short, W k)/99 := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun k hk => (mul_le_mul_of_nonneg_left (hRShort hk) (hW (hSub hk))).trans_eq
      (by ring)
  have hRest : (∑ k ∈ all \ short, W k*R k) ≤ (∑ k ∈ all \ short, W k)/14 := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun k hk => ?_
    have ha := (Finset.mem_sdiff.mp hk).1
    exact (mul_le_mul_of_nonneg_left (hRAll ha) (hW ha)).trans_eq (by ring)
  have hTotal : ∑ k ∈ all, W k ≤ 1 := by
    have hh := congrArg (fun q : ℚ => (q : ℝ)) (sum_sizeFrequency_nonfinal (n := n) (by omega))
    push_cast at hh
    change (∑ k ∈ all, W k) = _ at hh
    rw [hh]
    exact (div_le_one hN0).mpr (by linarith)
  have hMass := sum_sdiff hSub (f := W)
  have hBound : (∑ k ∈ all, W k*R k) ≤ ((27 : ℝ)/50)/99+((23 : ℝ)/50)/14 := by
    have h := sum_sdiff hSub (f := fun k => W k * R k)
    rw [← h]
    have hm := sizeWeight_small hn
    change (27 : ℝ)/50 ≤ ∑ k ∈ short, W k at hm
    linarith
  have hTop : (∑ k ∈ all, (n : ℝ)*((1-(k : ℝ)/n)*sizeDrop n k)) ≤ ∑ k ∈ all, W k*R k := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hr := mem_Ico.mp hk
    exact sizeDrop_weighted_upper (by omega) hr.2 (sub_pos.mp (hDen hk))
  rw [← Finset.mul_sum] at hTop
  rw [rankWeight_drop_real n (by omega),mul_sub]
  refine (sub_le_self _ (by positivity)).trans (hTop.trans hBound)

end GuptaParkingStop
