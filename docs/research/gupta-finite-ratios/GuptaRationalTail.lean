import GuptaEdgeRatios
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace GuptaRationalTail

open GuptaSizeExpectation GuptaEdgeRatios

private def adjacentExpr (x w : ℚ) : ℚ :=
  x / (x-2) * (2 - x*w/(x-1))

private theorem gap (x w w' : ℚ) (hx : 2 < x) :
    adjacentExpr (x+1) w' - adjacentExpr x w =
      ((x+1)^2*(x-2)*(w-w') + (3*x+2)*w - 4*x) / (x*(x-1)*(x-2)) := by
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x-1 ≠ 0 := by linarith
  have hx2 : x-2 ≠ 0 := by linarith
  unfold adjacentExpr
  field_simp [hx0, hx1, hx2, show x+1-2 ≠ 0 by linarith, show x+1-1 ≠ 0 by linarith]
  ring

private theorem gap_pos (x w w' : ℚ) (hx : 2 < x)
    (hw : 6/5 ≤ w) (hd : 2/5 < x*(x+1)*(w-w')) :
    adjacentExpr x w < adjacentExpr (x+1) w' := by
  apply sub_pos.mp
  rw [gap x w w' hx]
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x-1 := by linarith
  have hx2 : 0 < x-2 := by linarith
  apply div_pos _ (mul_pos (mul_pos hx0 hx1) hx2)
  have hM := mul_lt_mul_of_pos_left hd (show 0 < (x+1)*(x-2) by positivity)
  have hW := mul_le_mul_of_nonneg_left hw (show 0 ≤ x*(3*x+2) by positivity)
  have h : 0 < x * ((x+1)^2*(x-2)*(w-w') + (3*x+2)*w - 4*x) := by
    nlinarith [hM,hW]
  exact pos_of_mul_pos_right h hx0.le

private theorem gap_upper (x w w' : ℚ) (hx : 250 ≤ x)
    (hw : w ≤ 13/10) (hd : x*(w-w') ≤ (27/50)/99+(23/50)/14) :
    x * (adjacentExpr (x+1) w' - adjacentExpr x w) < 1/25 := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x-1 := by linarith
  have hx2 : 0 < x-2 := by linarith
  have hRem : (3*x+2)*w - 4*x ≤ 0 := by
    have hm := mul_le_mul_of_nonneg_left hw (show 0 ≤ 3*x+2 by positivity)
    linarith
  have hCoef : (x+1)^2 / (x*(x-1)) ≤ 51/50 := by
    apply (div_le_iff₀ (mul_pos hx0 hx1)).mpr
    nlinarith [mul_nonneg (show 0 ≤ x-250 by linarith) (show 0 ≤ x/50 by positivity)]
  have hMul : (x+1)^2 / (x*(x-1)) * (x*(w-w')) < 1/25 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hd (by positivity))
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hCoef (by norm_num))
    norm_num
  have hMain :
      x * (adjacentExpr (x+1) w' - adjacentExpr x w) =
        (x+1)^2 / (x*(x-1)) * (x*(w-w')) + ((3*x+2)*w-4*x)/((x-1)*(x-2)) := by
    rw [gap _ _ _ (by linarith)]
    field_simp [hx0.ne', hx1.ne', hx2.ne']
    ring
  rw [hMain]
  exact lt_of_le_of_lt (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hRem
    (mul_nonneg hx1.le hx2.le))) hMul

private theorem adjacent_as_expr (n : ℕ) (hn : 3 ≤ n) :
    ratio n 0 2 = adjacentExpr (n : ℚ) (rankWeight n) := adjacent_ratio hn

theorem ratio_identity (n : ℕ) (hn : 4 ≤ n) :
    4 * ratio n 0 2 + ((n : ℚ)-3) * ratio n 2 3 = (n : ℚ) := by
  have hx : (4 : ℚ) ≤ n := by exact_mod_cast hn
  rw [adjacent_ratio (by omega), disjoint_ratio hn]
  field_simp [show (n : ℚ)-1 ≠ 0 by linarith, show (n : ℚ)-2 ≠ 0 by linarith,
    show (n : ℚ)-3 ≠ 0 by linarith]
  ring

theorem adjacent_strict_from_tail (n : ℕ) (hn : 250 ≤ n)
    (hWeight : 6/5 ≤ rankWeight n)
    (hDiff : (4712/10000 : ℚ) - (7725/1000+89/12+2)/(n : ℚ) ≤
      (n : ℚ)*((n : ℚ)+1)*(rankWeight n-rankWeight (n+1))) :
    ratio n 0 2 < ratio (n+1) 0 2 := by
  have hx : (250 : ℚ) ≤ n := by exact_mod_cast hn
  have hx0 : (0 : ℚ) < n := by linarith
  rw [adjacent_as_expr n (by omega), adjacent_as_expr (n+1) (by omega), Nat.cast_add, Nat.cast_one]
  apply gap_pos _ _ _ (by linarith) hWeight
  apply lt_of_lt_of_le _ hDiff
  apply (lt_sub_iff_add_lt).mpr
  have hConst : (7725/1000+89/12+2 : ℚ)/(n : ℚ) < 4712/10000-2/5 :=
    (div_lt_iff₀ hx0).mpr (by nlinarith)
  linarith

theorem adjacent_scaled_upper_from_tail (n : ℕ) (hn : 250 ≤ n)
    (hWeight : rankWeight n ≤ 13/10)
    (hDiff : (n : ℚ)*(rankWeight n-rankWeight (n+1)) ≤ (27/50)/99+(23/50)/14) :
    (n : ℚ)*(ratio (n+1) 0 2-ratio n 0 2) < 1/25 := by
  rw [adjacent_as_expr n (by omega), adjacent_as_expr (n+1) (by omega), Nat.cast_add, Nat.cast_one]
  exact gap_upper _ _ _ (by exact_mod_cast hn) hWeight hDiff

theorem disjoint_strict_from_adjacent (n : ℕ) (hn : 250 ≤ n)
    (hLower : 79/100 < ratio n 0 2)
    (hAdj : ratio n 0 2 ≤ ratio (n+1) 0 2)
    (hUpper : (n : ℚ)*(ratio (n+1) 0 2-ratio n 0 2) < 1/25) :
    ratio n 2 3 < ratio (n+1) 2 3 := by
  let x : ℚ := n
  let a := ratio n 0 2
  let a' := ratio (n+1) 0 2
  let b := ratio n 2 3
  let b' := ratio (n+1) 2 3
  have hx : 250 ≤ x := by dsimp [x]; exact_mod_cast hn
  have h1 : 4*a+(x-3)*b=x := ratio_identity n (by omega)
  have h2 : 4*a'+(x-2)*b'=x+1 := by
    have h := ratio_identity (n+1) (by omega)
    push_cast at h
    dsimp [a', b', x]
    linarith
  have hUp : (x-3)*(a'-a)<1/25 := by
    have h : (x-3)*(a'-a) ≤ x*(a'-a) := by
      apply mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hAdj)
    exact lt_of_le_of_lt h hUpper
  have hDelta : (x-3)*(x-2)*(b'-b) = 4*a-3-4*(x-3)*(a'-a) := by
    linear_combination (x-3)*h2 - (x-2)*h1
  have hPos : 0 < (x-3)*(x-2)*(b'-b) := by
    rw [hDelta]
    linarith
  apply sub_pos.mp
  exact pos_of_mul_pos_right hPos (mul_nonneg (by linarith) (by linarith))

theorem adjacent_anchor_from_weight
    (hw : rankWeight 250 ≤ (1357759184592604 : ℚ)/1125899906842624) :
    79/100 < ratio 250 0 2 := by
  rw [adjacent_ratio (by omega)]
  norm_num at hw ⊢
  linarith

/-- Rational tail assembly. The premises are the three estimates used in
the written solution, stated directly for the frozen rank weight. -/
theorem strict_tail
    (hWeight : ∀ n : ℕ, 250 ≤ n → 6/5 ≤ rankWeight n ∧ rankWeight n ≤ 13/10)
    (hDiffLower : ∀ n : ℕ, 250 ≤ n →
      (4712/10000 : ℚ) - (7725/1000+89/12+2)/(n : ℚ) ≤
      (n : ℚ)*((n : ℚ)+1)*(rankWeight n-rankWeight (n+1)))
    (hDiffUpper : ∀ n : ℕ, 250 ≤ n →
      (n : ℚ)*(rankWeight n-rankWeight (n+1)) ≤ (27/50)/99+(23/50)/14)
    (hAnchor : rankWeight 250 ≤ (1357759184592604 : ℚ)/1125899906842624) :
    ∀ n : ℕ, 250 ≤ n → ratio n 0 2 < ratio (n+1) 0 2 ∧ ratio n 2 3 < ratio (n+1) 2 3 := by
  have hAdj (n : ℕ) (hn : 250 ≤ n) :=
    adjacent_strict_from_tail n hn (hWeight n hn).1 (hDiffLower n hn)
  have hLower (n : ℕ) (hn : 250 ≤ n) : 79/100 < ratio n 0 2 := by
    induction n, hn using Nat.le_induction with
    | base => exact adjacent_anchor_from_weight hAnchor
    | succ k hk ih => exact ih.trans (hAdj k hk)
  intro n hn
  exact ⟨hAdj n hn, disjoint_strict_from_adjacent n hn (hLower n hn) (hAdj n hn).le
    (adjacent_scaled_upper_from_tail n hn (hWeight n hn).2 (hDiffUpper n hn))⟩

/-- A bounded verification plus the four explicit tail premises suffices for
the original frozen target. -/
theorem frozen_target_of_finite_and_tail
    (hFiniteAdj : ∀ n : ℕ, 3 ≤ n → n < 250 → ratioIncreases n 0 2)
    (hFiniteDis : ∀ n : ℕ, 4 ≤ n → n < 250 → ratioIncreases n 2 3)
    (hWeight : ∀ n : ℕ, 250 ≤ n → 6/5 ≤ rankWeight n ∧ rankWeight n ≤ 13/10)
    (hDiffLower : ∀ n : ℕ, 250 ≤ n →
      (4712/10000 : ℚ) - (7725/1000+89/12+2)/(n : ℚ) ≤
      (n : ℚ)*((n : ℚ)+1)*(rankWeight n-rankWeight (n+1)))
    (hDiffUpper : ∀ n : ℕ, 250 ≤ n →
      (n : ℚ)*(rankWeight n-rankWeight (n+1)) ≤ (27/50)/99+(23/50)/14)
    (hAnchor : rankWeight 250 ≤ (1357759184592604 : ℚ)/1125899906842624) :
    wishpool_target_prop := by
  have hTail := strict_tail hWeight hDiffLower hDiffUpper hAnchor
  constructor
  · intro n hn
    by_cases h : n < 250
    · exact hFiniteAdj n hn h
    · exact (ratioIncreases_iff n 0 2).mpr (hTail n (Nat.le_of_not_gt h)).1.le
  · intro n hn
    by_cases h : n < 250
    · exact hFiniteDis n hn h
    · exact (ratioIncreases_iff n 2 3).mpr (hTail n (Nat.le_of_not_gt h)).2.le

end GuptaRationalTail
