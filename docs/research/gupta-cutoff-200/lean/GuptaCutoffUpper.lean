import GuptaCutoffLower
import GuptaParkingDisjointTail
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

private theorem elasticityLimit_ten : elasticityLimit 10 ≤ 2 := by
  have hLog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10/(2^4))
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hLog
  norm_num at hLog
  unfold elasticityLimit
  apply Real.sqrt_le_iff.mpr
  constructor
  · norm_num
  · push_cast
    linarith [Real.log_two_lt_d9]

private theorem elasticityLimit_over_n {n : ℕ} (hn : 200 ≤ n) :
    elasticityLimit n ≤ (n : ℝ)/15 := by
  have hN : (200 : ℝ) ≤ n := by exact_mod_cast hn
  have hN0 : 0 < (n : ℝ) := by linarith
  have hExp : Real.exp 1 ≤ (200 : ℝ) := Real.exp_one_lt_three.le.trans (by norm_num)
  have hLog := Real.log_div_self_antitoneOn (show (200 : ℝ) ∈ Set.Ici (Real.exp 1) from hExp)
    (show (n : ℝ) ∈ Set.Ici (Real.exp 1) from hExp.trans hN) hN
  have hLog200 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 200/(2^8))
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hLog200
  norm_num at hLog200
  have hNumeric : Real.log 200 / 200 ≤ (6 : ℝ)/225 := by linarith [Real.log_two_lt_d9]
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


private theorem elasticityLimit_small_four : elasticityLimit 4 ≤ 1 := by
  unfold elasticityLimit
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num,?_⟩
  have h : Real.log (4 : ℝ) = (2 : ℝ)*Real.log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
  norm_num
  rw [h]
  linarith [Real.log_two_lt_d9]

private theorem elasticityLimit_small_twenty : elasticityLimit 20 ≤ 4 := by
  unfold elasticityLimit
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num,?_⟩
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 20) (by norm_num : (20 : ℝ) ≤ 2^5)
  rw [Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  norm_num
  linarith [Real.log_two_lt_d9]

private theorem weight_prefix_ge {n bound : ℕ} (hn : bound ≤ n) :
    (∑ k ∈ Ico (2 : ℕ) bound, 1/(k : ℝ)^2) ≤
      ∑ k ∈ Ico (2 : ℕ) bound, (k : ℝ)*(sizeFrequency n k : ℝ) := by
  refine Finset.sum_le_sum fun k hk => ?_
  have hR := mem_Ico.mp hk
  have hK : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h := mul_le_mul_of_nonneg_left
    (sizeFrequency_lower (n := n) (k := k) (by omega) (by omega)) hK.le
  convert h using 1
  field_simp [hK.ne']

private theorem mass_four {n : ℕ} (hn : 200 ≤ n) :
    (42 : ℝ)/100 ≤ ∑ k ∈ Ico (2 : ℕ) 5, (k : ℝ)*(sizeFrequency n k : ℝ) := by
  refine le_trans ?_ (weight_prefix_ge (by omega : 5 ≤ n))
  rw [← Finset.sum_Ico_add' _ 0 3 2, Nat.Ico_zero_eq_range]
  norm_num [Finset.sum_range_succ]

private theorem mass_ten {n : ℕ} (hn : 200 ≤ n) :
    (54 : ℝ)/100 ≤ ∑ k ∈ Ico (2 : ℕ) 11, (k : ℝ)*(sizeFrequency n k : ℝ) := by
  refine le_trans ?_ (weight_prefix_ge (by omega : 11 ≤ n))
  rw [← Finset.sum_Ico_add' _ 0 9 2, Nat.Ico_zero_eq_range]
  norm_num [Finset.sum_range_succ]

private theorem mass_twenty {n : ℕ} (hn : 200 ≤ n) :
    (59 : ℝ)/100 ≤ ∑ k ∈ Ico (2 : ℕ) 21, (k : ℝ)*(sizeFrequency n k : ℝ) := by
  refine le_trans ?_ (weight_prefix_ge (by omega : 21 ≤ n))
  rw [← Finset.sum_Ico_add' _ 0 19 2, Nat.Ico_zero_eq_range]
  norm_num [Finset.sum_range_succ]

private theorem boundedWeightedSum {W R : ℕ → ℝ} {s t : Finset ℕ} {b : ℝ}
    (hW : ∀ k ∈ s \ t, 0 ≤ W k) (hR : ∀ k ∈ s \ t, R k ≤ b) :
    (∑ k ∈ s \ t, W k*R k) ≤ b * ∑ k ∈ s \ t, W k := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k hk =>
    (mul_le_mul_of_nonneg_left (hR k hk) (hW k hk)).trans_eq (mul_comm _ _)

theorem rankWeight_disjoint_tail_twoHundred {n : ℕ} (hn : 200 ≤ n) :
    (n : ℝ)*((rankWeight n : ℝ)-(rankWeight (n+1) : ℝ)) ≤ 17/500 := by
  let W (k : ℕ) := (k : ℝ)*(sizeFrequency n k : ℝ)
  let R (k : ℕ) := elasticityLimit k / ((n : ℝ)-elasticityLimit k)
  let A := Ico (2 : ℕ) 5
  let B := Ico (2 : ℕ) 11
  let C := Ico (2 : ℕ) 21
  let D := Ico (2 : ℕ) n
  have hN : (200 : ℝ) ≤ n := by exact_mod_cast hn
  have hN0 : 0 < (n : ℝ) := by linarith
  have hAB : A ⊆ B := fun k hk => by
    have hr := mem_Ico.mp hk
    exact mem_Ico.mpr ⟨hr.1,by omega⟩
  have hBC : B ⊆ C := fun k hk => by
    have hr := mem_Ico.mp hk
    exact mem_Ico.mpr ⟨hr.1,by omega⟩
  have hCD : C ⊆ D := fun k hk => by
    have hr := mem_Ico.mp hk
    exact mem_Ico.mpr ⟨hr.1,by omega⟩
  have hAll {k : ℕ} (hk : k ∈ D) : elasticityLimit k ≤ (n : ℝ)/15 := by
    have hr := mem_Ico.mp hk
    exact (elasticityLimit_le (by omega) hr.2.le).trans (elasticityLimit_over_n hn)
  have hDen {k : ℕ} (hk : k ∈ D) : 0 < (n : ℝ)-elasticityLimit k := by
    have h := hAll hk
    linarith
  have hRa {k : ℕ} (hk : k ∈ A) : R k ≤ 1/199 := by
    have hr := mem_Ico.mp hk
    have hs := (elasticityLimit_le (by omega) (show k ≤ 4 by omega)).trans elasticityLimit_small_four
    apply (div_le_iff₀ (hDen (hCD (hBC (hAB hk))))).mpr
    linarith
  have hRb {k : ℕ} (hk : k ∈ B) : R k ≤ 1/99 := by
    have hr := mem_Ico.mp hk
    have hs := (elasticityLimit_le (by omega) (show k ≤ 10 by omega)).trans elasticityLimit_ten
    apply (div_le_iff₀ (hDen (hCD (hBC hk)))).mpr
    linarith
  have hRc {k : ℕ} (hk : k ∈ C) : R k ≤ 1/49 := by
    have hr := mem_Ico.mp hk
    have hs := (elasticityLimit_le (by omega) (show k ≤ 20 by omega)).trans elasticityLimit_small_twenty
    apply (div_le_iff₀ (hDen (hCD hk))).mpr
    linarith
  have hRd {k : ℕ} (hk : k ∈ D) : R k ≤ 1/14 := by
    apply (div_le_iff₀ (hDen hk)).mpr
    linarith [hAll hk]
  have hW {k : ℕ} (hk : k ∈ D) : 0 ≤ W k := by
    have hr := mem_Ico.mp hk
    exact sizeWeight_nonneg (by omega) hr.2
  have h1 : (∑ k ∈ A, W k*R k) ≤ (1/199) * ∑ k ∈ A, W k := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk =>
      (mul_le_mul_of_nonneg_left (hRa hk) (hW (hCD (hBC (hAB hk))))).trans_eq (mul_comm _ _)
  have h2 := boundedWeightedSum (W := W) (R := R) (s := B) (t := A) (b := 1/99)
    (fun k hk => hW (hCD (hBC (Finset.mem_sdiff.mp hk).1))) (fun k hk => hRb (Finset.mem_sdiff.mp hk).1)
  have h3 := boundedWeightedSum (W := W) (R := R) (s := C) (t := B) (b := 1/49)
    (fun k hk => hW (hCD (Finset.mem_sdiff.mp hk).1)) (fun k hk => hRc (Finset.mem_sdiff.mp hk).1)
  have h4 := boundedWeightedSum (W := W) (R := R) (s := D) (t := C) (b := 1/14)
    (fun k hk => hW (Finset.mem_sdiff.mp hk).1) (fun k hk => hRd (Finset.mem_sdiff.mp hk).1)
  have hTotal : ∑ k ∈ D, W k ≤ 1 := by
    have hh := congrArg (fun q : ℚ => (q : ℝ)) (sum_sizeFrequency_nonfinal (n := n) (by omega))
    push_cast at hh
    change (∑ k ∈ D, W k) = _ at hh
    rw [hh]
    exact (div_le_one hN0).mpr (by linarith)
  have hMassA : (42 : ℝ)/100 ≤ ∑ k ∈ A, W k := mass_four hn
  have hMassB : (54 : ℝ)/100 ≤ ∑ k ∈ B, W k := mass_ten hn
  have hMassC : (59 : ℝ)/100 ≤ ∑ k ∈ C, W k := mass_twenty hn
  have hWA := sum_sdiff hAB (f := W)
  have hWB := sum_sdiff hBC (f := W)
  have hWC := sum_sdiff hCD (f := W)
  have hRA := sum_sdiff hAB (f := fun k => W k*R k)
  have hRB := sum_sdiff hBC (f := fun k => W k*R k)
  have hRC := sum_sdiff hCD (f := fun k => W k*R k)
  have hBound : (∑ k ∈ D, W k*R k) ≤ (17 : ℝ)/500 := by
    linarith only [h1,h2,h3,h4,
      hTotal,hMassA,hMassB,hMassC,hWA,hWB,hWC,hRA,hRB,hRC]
  have hTop : (∑ k ∈ D, (n : ℝ)*((1-(k : ℝ)/n)*sizeDrop n k)) ≤ ∑ k ∈ D, W k*R k := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hr := mem_Ico.mp hk
    exact sizeDrop_weighted_upper (by omega) hr.2 (sub_pos.mp (hDen hk))
  rw [← Finset.mul_sum] at hTop
  rw [rankWeight_drop_real n (by omega),mul_sub]
  refine (sub_le_self _ (by positivity)).trans (hTop.trans hBound)

end GuptaParkingStop
