import GuptaShortcutUpper

namespace GuptaParkingStop

open GuptaSizeExpectation GuptaEdgeRatios

private def shortcutAdjacent (x w : ℚ) : ℚ :=
  x/(x-2)*(2-x*w/(x-1))

private theorem shortcutAdjacent_upper (x w w' : ℚ) (hx : 250 ≤ x)
    (hw : w ≤ 13/10) (hd : x*(w-w') ≤ 17/500) :
    x*(shortcutAdjacent (x+1) w'-shortcutAdjacent x w) < 7/200 := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x-1 := by linarith
  have hx2 : 0 < x-2 := by linarith
  have hRem : (3*x+2)*w-4*x ≤ 0 := by
    have h := mul_le_mul_of_nonneg_left hw (show 0 ≤ 3*x+2 by positivity)
    linarith
  have hCoef : (x+1)^2/(x*(x-1)) ≤ 51/50 := by
    apply (div_le_iff₀ (mul_pos hx0 hx1)).mpr
    nlinarith [mul_nonneg (show 0 ≤ x-250 by linarith) (show 0 ≤ x/50 by positivity)]
  have hMul : (x+1)^2/(x*(x-1))*(x*(w-w')) < 7/200 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hd (by positivity))
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hCoef (by norm_num))
    norm_num
  have he :
      x*(shortcutAdjacent (x+1) w'-shortcutAdjacent x w) =
        (x+1)^2/(x*(x-1))*(x*(w-w'))+((3*x+2)*w-4*x)/((x-1)*(x-2)) := by
    unfold shortcutAdjacent
    field_simp [hx0.ne',hx1.ne',hx2.ne',
      show (x+1)-1 ≠ 0 by linarith,show (x+1)-2 ≠ 0 by linarith]
    ring
  rw [he]
  exact (add_le_of_nonpos_right
    (div_nonpos_of_nonpos_of_nonneg hRem (mul_nonneg hx1.le hx2.le))).trans_lt hMul

private theorem shortcutAdjacent_from_tail {n : ℕ} (hn : 250 ≤ n) :
    (n : ℚ)*(ratio (n+1) 0 2-ratio n 0 2) < 7/200 := by
  have hw := (rankWeight_ceiling_sixty (n := n) (by omega)).trans
    (by norm_num : (12161 : ℚ)/10000 ≤ 13/10)
  have hDiff : (n : ℚ)*(rankWeight n-rankWeight (n+1)) ≤ 17/500 := by
    apply (Rat.cast_le (K := ℝ)).mp
    simpa using rankWeight_disjoint_tail_stronger hn
  rw [adjacent_ratio (by omega : 3 ≤ n),adjacent_ratio (n := n+1) (by omega)]
  push_cast
  exact shortcutAdjacent_upper (n : ℚ) (rankWeight n) (rankWeight (n+1))
    (by exact_mod_cast hn) hw hDiff

private theorem shortcutDisjoint {n : ℕ} (hn : 250 ≤ n)
    (hLower : (157 : ℚ)/200 < ratio n 0 2) (hAdj : ratio n 0 2 ≤ ratio (n+1) 0 2)
    (hUpper : (n : ℚ)*(ratio (n+1) 0 2-ratio n 0 2) < 7/200) :
    ratio n 2 3 < ratio (n+1) 2 3 := by
  let x : ℚ := n
  let a := ratio n 0 2
  let a' := ratio (n+1) 0 2
  let b := ratio n 2 3
  let b' := ratio (n+1) 2 3
  have hx : 250 ≤ x := by dsimp [x]; exact_mod_cast hn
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

theorem strict_tail_unconditional (n : ℕ) (hn : 250 ≤ n) :
    ratio n 0 2 < ratio (n+1) 0 2 ∧ ratio n 2 3 < ratio (n+1) 2 3 := by
  have hAdj {m : ℕ} (hm : 250 ≤ m) : ratio m 0 2 < ratio (m+1) 0 2 := by
    apply GuptaRationalTail.adjacent_strict_from_tail m hm
    · apply (Rat.cast_le (K := ℝ)).mp
      simpa using rankWeight_floor (n := m) (by omega)
    · apply (Rat.cast_le (K := ℝ)).mp
      simpa using rankWeight_adjacent_tail_of_moments hm certifiedParkingSlopeBounds.1 certifiedParkingSlopeBounds.2
  have hLower {m : ℕ} (hm : 250 ≤ m) : (157 : ℚ)/200 < ratio m 0 2 := by
    induction m, hm using Nat.le_induction with
    | base => exact ratio_adjacent_anchor_sixty
    | succ j hj ih => exact ih.trans (hAdj hj)
  exact ⟨hAdj hn, shortcutDisjoint hn (hLower hn) (hAdj hn).le (shortcutAdjacent_from_tail hn)⟩

theorem frozen_target_of_finite_prefix
    (hFiniteAdj : ∀ n : ℕ, 3 ≤ n → n < 250 → ratioIncreases n 0 2)
    (hFiniteDis : ∀ n : ℕ, 4 ≤ n → n < 250 → ratioIncreases n 2 3) :
    wishpool_target_prop := by
  constructor
  · intro n hn
    by_cases h : n < 250
    · exact hFiniteAdj n hn h
    · exact (ratioIncreases_iff n 0 2).mpr (strict_tail_unconditional n (by omega)).1.le
  · intro n hn
    by_cases h : n < 250
    · exact hFiniteDis n hn h
    · exact (ratioIncreases_iff n 2 3).mpr (strict_tail_unconditional n (by omega)).2.le

#print axioms strict_tail_unconditional
#print axioms frozen_target_of_finite_prefix

end GuptaParkingStop
