import GuptaDenseRows
import GuptaEdgeRatios

namespace GuptaComponentIntegral

open GuptaSizeExpectation GuptaEdgeRatios

private def adjBound (n : ℕ) (w : ℚ) :=
  (n : ℚ)/((n : ℚ)-2) * (2 - (n : ℚ)*w/((n : ℚ)-1))

private def disBound (n : ℕ) (w : ℚ) :=
  (n : ℚ)/((n : ℚ)-3) *
    (1 - 4/((n : ℚ)-2) * (2 - (n : ℚ)*w/((n : ℚ)-1)))

private theorem adjBound_antitone {n : ℕ} (hn : 3 ≤ n) :
    Antitone (adjBound n) := by
  have h : (3 : ℚ) ≤ n := by exact_mod_cast hn
  have h0 : (0 : ℚ) ≤ n := by positivity
  have h1 : 0 ≤ (n : ℚ)-1 := by linarith
  have h2 : 0 ≤ (n : ℚ)-2 := by linarith
  intro a b hab
  unfold adjBound
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hab h0) h1) 2)
    (div_nonneg h0 h2)

private theorem disBound_monotone {n : ℕ} (hn : 4 ≤ n) :
    Monotone (disBound n) := by
  have h : (4 : ℚ) ≤ n := by exact_mod_cast hn
  have h0 : (0 : ℚ) ≤ n := by positivity
  have h1 : 0 ≤ (n : ℚ)-1 := by linarith
  have h2 : 0 ≤ (n : ℚ)-2 := by linarith
  have h3 : 0 ≤ (n : ℚ)-3 := by linarith
  intro a b hab
  unfold disBound
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hab h0) h1) 2)
      (div_nonneg (by norm_num) h2)) 1)
    (div_nonneg h0 h3)

def checkAdjacent (scale : ℤ) (n : ℕ) (left right : ℤ × ℤ) : Bool :=
  decide (adjBound n (left.1 / (scale : ℚ)) < adjBound (n+1) (right.2 / (scale : ℚ)))

def checkDisjoint (scale : ℤ) (n : ℕ) (left right : ℤ × ℤ) : Bool :=
  decide (disBound n (left.2 / (scale : ℚ)) < disBound (n+1) (right.1 / (scale : ℚ)))

def rowCheckAdjacent (rows : Array (Array ℤ)) (scale : ℤ) (n : ℕ) : Bool :=
  checkAdjacent scale n (rowEnclosure rows scale n) (rowEnclosure rows scale (n+1))

def rowCheckDisjoint (rows : Array (Array ℤ)) (scale : ℤ) (n : ℕ) : Bool :=
  checkDisjoint scale n (rowEnclosure rows scale n) (rowEnclosure rows scale (n+1))

theorem checked_adjacent {through n : ℕ} (hn : 3 ≤ n) (hThrough : n+1 ≤ through)
    {scale : ℤ} (hs : 0 < scale)
    (h : rowCheckAdjacent (coefficientRows through) scale n = true) :
    ratioIncreases n 0 2 := by
  have hsQ : (0 : ℚ) < scale := by exact_mod_cast hs
  have hL : ((rowEnclosure (coefficientRows through) scale n).1 : ℚ) / (scale : ℚ) ≤ rankWeight n :=
    (div_le_iff₀ hsQ).mpr (by rw [mul_comm]; exact (rowEnclosure_correct (Nat.le_of_succ_le hThrough) scale).1)
  have hR : rankWeight (n+1) ≤ ((rowEnclosure (coefficientRows through) scale (n+1)).2 : ℚ) / (scale : ℚ) :=
    (le_div_iff₀ hsQ).mpr (by rw [mul_comm]; exact (rowEnclosure_correct hThrough scale).2)
  have hTest := of_decide_eq_true h
  have hStrict := ((adjBound_antitone hn) hL).trans_lt
    (hTest.trans_le ((adjBound_antitone (n := n+1) (by omega)) hR))
  rw [ratioIncreases_iff, adjacent_ratio hn, adjacent_ratio (n := n+1) (by omega)]
  exact hStrict.le

theorem checked_disjoint {through n : ℕ} (hn : 4 ≤ n) (hThrough : n+1 ≤ through)
    {scale : ℤ} (hs : 0 < scale)
    (h : rowCheckDisjoint (coefficientRows through) scale n = true) :
    ratioIncreases n 2 3 := by
  have hsQ : (0 : ℚ) < scale := by exact_mod_cast hs
  have hL : rankWeight n ≤ ((rowEnclosure (coefficientRows through) scale n).2 : ℚ) / (scale : ℚ) :=
    (le_div_iff₀ hsQ).mpr (by rw [mul_comm]; exact (rowEnclosure_correct (Nat.le_of_succ_le hThrough) scale).2)
  have hR : ((rowEnclosure (coefficientRows through) scale (n+1)).1 : ℚ) / (scale : ℚ) ≤ rankWeight (n+1) :=
    (div_le_iff₀ hsQ).mpr (by rw [mul_comm]; exact (rowEnclosure_correct hThrough scale).1)
  have hTest := of_decide_eq_true h
  have hStrict := ((disBound_monotone hn) hL).trans_lt
    (hTest.trans_le ((disBound_monotone (n := n+1) (by omega)) hR))
  rw [ratioIncreases_iff, disjoint_ratio hn, disjoint_ratio (n := n+1) (by omega)]
  exact hStrict.le

def allFiniteChecks (through : ℕ) (scale : ℤ) : Bool :=
  let rows := coefficientRows through
  let bounds := Array.ofFn (fun n : Fin (through+1) => rowEnclosure rows scale n.val)
  let finiteSteps := List.finRange through
  (finiteSteps.all fun i =>
    if 3 ≤ i.val then checkAdjacent scale i.val bounds[i.val]! bounds[i.val+1]! else true) &&
  (finiteSteps.all fun i =>
    if 4 ≤ i.val then checkDisjoint scale i.val bounds[i.val]! bounds[i.val+1]! else true)

theorem allFiniteChecks_sound {through : ℕ} {scale : ℤ} (hs : 0 < scale)
    (h : allFiniteChecks through scale = true) :
    (∀ n : ℕ, 3 ≤ n → n < through → ratioIncreases n 0 2) ∧
      (∀ n : ℕ, 4 ≤ n → n < through → ratioIncreases n 2 3) := by
  unfold allFiniteChecks at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  constructor
  · intro n hn ht
    have hv := h.1 (⟨n,ht⟩ : Fin through) (List.mem_finRange _)
    have h' : rowCheckAdjacent (coefficientRows through) scale n = true := by
      have h0 : n < through+1 := by omega
      have h1 : n+1 < through+1 := by omega
      simpa only [ite_eq_left hn, getElem!_pos, Array.size_ofFn, Array.getElem_ofFn, h0,h1,
        rowCheckAdjacent] using hv
    exact checked_adjacent hn (by omega) hs h'
  · intro n hn ht
    have hv := h.2 (⟨n,ht⟩ : Fin through) (List.mem_finRange _)
    have h' : rowCheckDisjoint (coefficientRows through) scale n = true := by
      have h0 : n < through+1 := by omega
      have h1 : n+1 < through+1 := by omega
      simpa only [ite_eq_left hn, getElem!_pos, Array.size_ofFn, Array.getElem_ofFn, h0,h1,
        rowCheckDisjoint] using hv
    exact checked_disjoint hn (by omega) hs h'

end GuptaComponentIntegral
