import GuptaSparseFinite

namespace GuptaComponentIntegral

open GuptaSizeExpectation GuptaEdgeRatios

private def adjacentExpr (n : ℕ) (w : ℚ) : ℚ :=
  (n : ℚ)/((n : ℚ)-2) * (2 - (n : ℚ)*w/((n : ℚ)-1))

private def disjointExpr (n : ℕ) (w : ℚ) : ℚ :=
  (n : ℚ)/((n : ℚ)-3) * (1 - 4/((n : ℚ)-2) * (2 - (n : ℚ)*w/((n : ℚ)-1)))

private theorem adjacentOrder {n : ℕ} (hn : 3 ≤ n) : Antitone (adjacentExpr n) := by
  have h : (3 : ℚ) ≤ n := by exact_mod_cast hn
  intro a b hab
  unfold adjacentExpr
  gcongr
  · exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  · linarith

private theorem disjointOrder {n : ℕ} (hn : 4 ≤ n) : Monotone (disjointExpr n) := by
  have h : (4 : ℚ) ≤ n := by exact_mod_cast hn
  intro a b hab
  unfold disjointExpr
  gcongr
  · exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  · exact div_nonneg (by norm_num) (by linarith)
  · linarith

private theorem enclosure_for {through n : ℕ} (hn : n ≤ through) (hMin : 2 ≤ n)
    {scale : ℤ} (hs : 0 < scale) :
    ((sparseEnclosure (sparseConnected through) scale n).1 : ℚ)/(scale : ℚ) ≤ rankWeight n ∧
    rankWeight n ≤ ((sparseEnclosure (sparseConnected through) scale n).2 : ℚ)/(scale : ℚ) := by
  have h := sparseEnclosure_correct hn hMin scale
  have hs' : (0 : ℚ) < scale := by exact_mod_cast hs
  exact ⟨(div_le_iff₀ hs').2 ((mul_comm _ _).trans_ge h.1),
    (le_div_iff₀ hs').2 ((mul_comm _ _).trans_le h.2)⟩

private theorem sparseAdjacent {through n : ℕ} (hn : 3 ≤ n) (ht : n+1 ≤ through)
    {scale : ℤ} (hs : 0 < scale)
    (h : checkAdjacent scale n (sparseEnclosure (sparseConnected through) scale n)
      (sparseEnclosure (sparseConnected through) scale (n+1)) = true) :
    ratioIncreases n 0 2 := by
  have hl := (enclosure_for (n := n) (by omega : n ≤ through) (by omega) hs).1
  have hu := (enclosure_for ht (by omega) hs).2
  have hTest := of_decide_eq_true h
  rw [ratioIncreases_iff, adjacent_ratio hn, adjacent_ratio (n := n+1) (by omega)]
  exact ((adjacentOrder hn) hl).trans (((show adjacentExpr n _ < adjacentExpr (n+1) _ from hTest).le).trans
    ((adjacentOrder (n := n+1) (by omega)) hu))

private theorem sparseDisjoint {through n : ℕ} (hn : 4 ≤ n) (ht : n+1 ≤ through)
    {scale : ℤ} (hs : 0 < scale)
    (h : checkDisjoint scale n (sparseEnclosure (sparseConnected through) scale n)
      (sparseEnclosure (sparseConnected through) scale (n+1)) = true) :
    ratioIncreases n 2 3 := by
  have hl := (enclosure_for (n := n) (by omega : n ≤ through) (by omega) hs).2
  have hu := (enclosure_for ht (by omega) hs).1
  have hTest := of_decide_eq_true h
  rw [ratioIncreases_iff, disjoint_ratio hn, disjoint_ratio (n := n+1) (by omega)]
  exact ((disjointOrder hn) hl).trans (((show disjointExpr n _ < disjointExpr (n+1) _ from hTest).le).trans
    ((disjointOrder (n := n+1) (by omega)) hu))

def sparseBounds (through : ℕ) (scale : ℤ) : Array (ℤ × ℤ) :=
  let rows := sparseConnected through
  Array.ofFn (fun n : Fin (through+1) => sparseEnclosure rows scale n.val)

def sparseCheckBounds (through : ℕ) (scale : ℤ) (bounds : Array (ℤ × ℤ)) : Bool :=
  let sizes := List.finRange through
  (sizes.all fun n =>
    if 3 ≤ n.val then checkAdjacent scale n.val bounds[n.val]! bounds[n.val+1]! else true) &&
  (sizes.all fun n =>
    if 4 ≤ n.val then checkDisjoint scale n.val bounds[n.val]! bounds[n.val+1]! else true)

def sparseChecks (through : ℕ) (scale : ℤ) : Bool :=
  sparseCheckBounds through scale (sparseBounds through scale)

theorem sparseChecks_sound {through : ℕ} {scale : ℤ} (hs : 0 < scale)
    (h : sparseChecks through scale = true) :
    (∀ n : ℕ, 3 ≤ n → n < through → ratioIncreases n 0 2) ∧
      (∀ n : ℕ, 4 ≤ n → n < through → ratioIncreases n 2 3) := by
  unfold sparseChecks sparseCheckBounds at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  constructor
  · intro n hn ht
    have hv := h.1 (⟨n,ht⟩ : Fin through) (List.mem_finRange _)
    apply sparseAdjacent hn (Nat.succ_le_of_lt ht) hs
    have h0 : n < through+1 := by omega
    have h1 : n+1 < through+1 := by omega
    simpa only [ite_eq_left hn,sparseBounds,getElem!_pos,Array.size_ofFn,Array.getElem_ofFn,h0,h1] using hv
  · intro n hn ht
    have hv := h.2 (⟨n,ht⟩ : Fin through) (List.mem_finRange _)
    apply sparseDisjoint hn (Nat.succ_le_of_lt ht) hs
    have h0 : n < through+1 := by omega
    have h1 : n+1 < through+1 := by omega
    simpa only [ite_eq_left hn,sparseBounds,getElem!_pos,Array.size_ofFn,Array.getElem_ofFn,h0,h1] using hv

theorem sparseAnchor_of_upper
    (h : ((sparseBounds 250 (2^50))[250]!).2 ≤ 1357759184592604) :
    rankWeight 250 ≤ (1357759184592604 : ℚ)/1125899906842624 := by
  have ha := (enclosure_for (n := 250) (Nat.le_refl 250) (by omega)
    (scale := 2^50) (by norm_num)).2
  have h' : (sparseEnclosure (sparseConnected 250) (2^50) 250).2 ≤ 1357759184592604 := by
    simpa only [sparseBounds,getElem!_pos,Array.size_ofFn,Array.getElem_ofFn,
      show (250 : ℕ) < 250+1 by omega] using h
  have hScale : (((2 : ℤ)^50 : ℤ) : ℚ) = 1125899906842624 := by norm_num
  rw [hScale] at ha
  exact ha.trans (div_le_div_of_nonneg_right (by exact_mod_cast h') (by norm_num))

end GuptaComponentIntegral
