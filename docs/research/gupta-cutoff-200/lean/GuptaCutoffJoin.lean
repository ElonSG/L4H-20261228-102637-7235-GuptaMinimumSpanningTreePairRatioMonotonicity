import GuptaCutoffUpper
import GuptaUnconditionalTail

namespace GuptaParkingStop

open GuptaSizeExpectation GuptaEdgeRatios

private theorem adjGap (x w w' : ℚ) (hx : 200 ≤ x)
    (hw : 6/5 ≤ w) (hd : (2 : ℚ)/5 < x^2*(w-w')) :
    x/(x-2)*(2-x*w/(x-1)) <
      (x+1)/(x-1)*(2-(x+1)*w'/x) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x-1 := by linarith
  have hx2 : 0 < x-2 := by linarith
  have hM : 0 < x*(x-2) := mul_pos hx0 hx2
  have hD : 0 < w-w' := by
    exact pos_of_mul_pos_right (by linarith : 0 < x^2*(w-w')) (sq_nonneg _)
  apply sub_pos.mp
  have hE :
      (x+1)/(x-1)*(2-(x+1)*w'/x)-x/(x-2)*(2-x*w/(x-1)) =
      ((x+1)^2*(x-2)*(w-w')+(3*x+2)*w-4*x)/(x*(x-1)*(x-2)) := by
    field_simp [hx0.ne',hx1.ne',hx2.ne']
    ring
  rw [hE]
  apply div_pos _ (mul_pos (mul_pos hx0 hx1) hx2)
  have hy : x^2 < (x+1)^2 := by nlinarith
  have hA := mul_lt_mul_of_pos_left (hd.trans_le (mul_le_mul_of_nonneg_right hy.le hD.le)) hx2
  have hB := mul_le_mul_of_nonneg_left hw (show 0 ≤ 3*x+2 by positivity)
  nlinarith

private theorem strict_adjacent_200 {n : ℕ} (hn : 200 ≤ n) :
    ratio n 0 2 < ratio (n+1) 0 2 := by
  have hw : (6 : ℚ)/5 ≤ rankWeight n := by
    apply (Rat.cast_le (K := ℝ)).mp
    simpa using rankWeight_floor (n := n) (by omega)
  have hd : (2 : ℚ)/5 < (n : ℚ)^2*(rankWeight n-rankWeight (n+1)) := by
    apply (Rat.cast_lt (K := ℝ)).mp
    simpa using rankWeight_lower_twoHundred hn
  rw [adjacent_ratio (by omega : 3 ≤ n),adjacent_ratio (n := n+1) (by omega),Nat.cast_add,Nat.cast_one]
  rw [show (n : ℚ)+1-2 = (n : ℚ)-1 by ring, add_sub_cancel_right]
  exact adjGap (n : ℚ) (rankWeight n) (rankWeight (n+1)) (by exact_mod_cast hn) hw hd

private theorem gap_upper_200 (x w w' : ℚ) (hx : 200 ≤ x)
    (hw : w ≤ 13/10) (hd : x*(w-w') ≤ 17/500) :
    x*((x+1)/(x-1)*(2-(x+1)*w'/x)-x/(x-2)*(2-x*w/(x-1))) < 7/200 := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x-1 := by linarith
  have hx2 : 0 < x-2 := by linarith
  have hRem : (3*x+2)*w-4*x ≤ 0 := by
    have h := mul_le_mul_of_nonneg_left hw (show 0 ≤ 3*x+2 by positivity)
    linarith
  have hCoef : (x+1)^2/(x*(x-1)) ≤ 51/50 := by
    apply (div_le_iff₀ (mul_pos hx0 hx1)).mpr
    nlinarith [mul_nonneg (show 0 ≤ x-200 by linarith) (show 0 ≤ x/50 by positivity)]
  have hMul : (x+1)^2/(x*(x-1))*(x*(w-w')) < 7/200 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hd (by positivity))
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hCoef (by norm_num))
    norm_num
  have he :
      x*((x+1)/(x-1)*(2-(x+1)*w'/x)-x/(x-2)*(2-x*w/(x-1))) =
        (x+1)^2/(x*(x-1))*(x*(w-w'))+((3*x+2)*w-4*x)/((x-1)*(x-2)) := by
    field_simp [hx0.ne',hx1.ne',hx2.ne']
    ring
  rw [he]
  exact (add_le_of_nonpos_right
    (div_nonpos_of_nonpos_of_nonneg hRem (mul_nonneg hx1.le hx2.le))).trans_lt hMul

private theorem adj_upper_200 {n : ℕ} (hn : 200 ≤ n) :
    (n : ℚ)*(ratio (n+1) 0 2-ratio n 0 2) < 7/200 := by
  have hw := (rankWeight_ceiling_sixty (n := n) (by omega)).trans
    (by norm_num : (12161 : ℚ)/10000 ≤ 13/10)
  have hd : (n : ℚ)*(rankWeight n-rankWeight (n+1)) ≤ 17/500 := by
    apply (Rat.cast_le (K := ℝ)).mp
    simpa using rankWeight_disjoint_tail_twoHundred hn
  rw [adjacent_ratio (by omega : 3 ≤ n),adjacent_ratio (n := n+1) (by omega),Nat.cast_add,Nat.cast_one]
  rw [show (n : ℚ)+1-2 = (n : ℚ)-1 by ring, add_sub_cancel_right]
  exact gap_upper_200 (n : ℚ) (rankWeight n) (rankWeight (n+1)) (by exact_mod_cast hn) hw hd

private theorem adj_anchor_200 : (157 : ℚ)/200 < ratio 200 0 2 := by
  have h := rankWeight_ceiling_sixty (n := 200) (by omega)
  rw [adjacent_ratio (by omega)]
  norm_num at h ⊢
  linarith

private theorem disjoint_200 {n : ℕ} (hn : 200 ≤ n)
    (hLower : (157 : ℚ)/200 < ratio n 0 2) (hAdj : ratio n 0 2 ≤ ratio (n+1) 0 2)
    (hUpper : (n : ℚ)*(ratio (n+1) 0 2-ratio n 0 2) < 7/200) :
    ratio n 2 3 < ratio (n+1) 2 3 := by
  let x : ℚ := n
  let a := ratio n 0 2
  let a' := ratio (n+1) 0 2
  let b := ratio n 2 3
  let b' := ratio (n+1) 2 3
  have hx : 200 ≤ x := by dsimp [x]; exact_mod_cast hn
  have h1 : 4*a+(x-3)*b=x := GuptaRationalTail.ratio_identity n (by omega)
  have h2 : 4*a'+(x-2)*b'=x+1 := by
    have h := GuptaRationalTail.ratio_identity (n+1) (by omega)
    push_cast at h
    dsimp [a',b',x]
    linarith
  have hUp : (x-3)*(a'-a)<7/200 := by
    exact (mul_le_mul_of_nonneg_right (by linarith : x-3 ≤ x) (sub_nonneg.mpr hAdj)).trans_lt hUpper
  have hDelta : (x-3)*(x-2)*(b'-b) = 4*a-3-4*(x-3)*(a'-a) := by
    linear_combination (x-3)*h2-(x-2)*h1
  have hPos : 0 < (x-3)*(x-2)*(b'-b) := by
    rw [hDelta]
    change (157 : ℚ)/200 < a at hLower
    linarith
  apply sub_pos.mp
  exact pos_of_mul_pos_right hPos (mul_nonneg (by linarith) (by linarith))

theorem strict_tail_twoHundred (n : ℕ) (hn : 200 ≤ n) :
    ratio n 0 2 < ratio (n+1) 0 2 ∧ ratio n 2 3 < ratio (n+1) 2 3 := by
  have hLower {m : ℕ} (hm : 200 ≤ m) : (157 : ℚ)/200 < ratio m 0 2 := by
    induction m, hm using Nat.le_induction with
    | base => exact adj_anchor_200
    | succ j hj ih => exact ih.trans (strict_adjacent_200 hj)
  exact ⟨strict_adjacent_200 hn, disjoint_200 hn (hLower hn) (strict_adjacent_200 hn).le (adj_upper_200 hn)⟩

theorem frozen_target_of_prefix_200
    (hFiniteAdj : ∀ n : ℕ, 3 ≤ n → n < 200 → ratioIncreases n 0 2)
    (hFiniteDis : ∀ n : ℕ, 4 ≤ n → n < 200 → ratioIncreases n 2 3) :
    wishpool_target_prop := by
  constructor
  · intro n hn
    by_cases h : n < 200
    · exact hFiniteAdj n hn h
    · exact (ratioIncreases_iff n 0 2).mpr (strict_tail_twoHundred n (by omega)).1.le
  · intro n hn
    by_cases h : n < 200
    · exact hFiniteDis n hn h
    · exact (ratioIncreases_iff n 2 3).mpr (strict_tail_twoHundred n (by omega)).2.le

#print axioms strict_tail_twoHundred
#print axioms frozen_target_of_prefix_200

end GuptaParkingStop
