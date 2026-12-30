import GuptaMeanDegreeScore

namespace GuptaEdgePairCounting

open MstComponent GuptaOccupancy GuptaDegreeIncrement GuptaSizeExpectation
open Finset
open scoped BigOperators Classical

variable {n : ℕ}

def Adjacent (e f : Edge n) : Prop :=
  ∃ v, Incident v e ∧ Incident v f

noncomputable def adjacentPairs (a : Finset (Edge n)) : Finset (Edge n × Edge n) :=
  a.offDiag.filter fun ef => Adjacent ef.1 ef.2

noncomputable def disjointPairs (a : Finset (Edge n)) : Finset (Edge n × Edge n) :=
  a.offDiag.filter fun ef => ¬ Adjacent ef.1 ef.2

theorem incidence_unique (e f : Edge n) (hne : e ≠ f) {x y : Fin n}
    (hxe : Incident x e) (hxf : Incident x f) (hye : Incident y e) (hyf : Incident y f) : x = y := by
  by_contra hxy
  have he : completeLeft e < completeRight e := e.property
  have hf : completeLeft f < completeRight f := f.property
  have hSame : completeLeft e = completeLeft f ∧ completeRight e = completeRight f → False :=
    fun h => hne (Subtype.ext (Prod.ext h.1 h.2))
  unfold Incident at hxe hxf hye hyf
  grind

theorem score_eq_adjacentPairs (a : Finset (Edge n)) :
    score a = ((adjacentPairs a).card : ℚ) := by
  classical
  let pairsAt : Fin n → Finset (Edge n × Edge n) := fun x => (a.filter (Incident x)).offDiag
  have hDisj : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint pairsAt := by
    intro x _ y _ hxy
    change Disjoint (pairsAt x) (pairsAt y)
    rw [Finset.disjoint_left]
    intro ef hx hy
    obtain ⟨hxe,hxf,hne⟩ := Finset.mem_offDiag.mp hx
    obtain ⟨hye,hyf,_⟩ := Finset.mem_offDiag.mp hy
    exact hxy (incidence_unique ef.1 ef.2 hne (Finset.mem_filter.mp hxe).2
      (Finset.mem_filter.mp hxf).2 (Finset.mem_filter.mp hye).2 (Finset.mem_filter.mp hyf).2)
  have hUnion : (Finset.univ : Finset (Fin n)).biUnion pairsAt = adjacentPairs a := by
    ext ef
    unfold adjacentPairs Adjacent
    simp only [pairsAt, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_offDiag, Finset.mem_filter]
    constructor
    · rintro ⟨x,⟨he,hxe⟩,⟨hf,hxf⟩,hne⟩
      exact ⟨⟨he,hf,hne⟩,x,hxe,hxf⟩
    · rintro ⟨⟨he,hf,hne⟩,x,hxe,hxf⟩
      exact ⟨x,⟨he,hxe⟩,⟨hf,hxf⟩,hne⟩
  rw [← hUnion, Finset.card_biUnion hDisj, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  have hc : degree a x ≤ degree a x * degree a x := by
    cases h : degree a x with
    | zero => simp
    | succ k =>
      exact le_trans (by simp) (Nat.mul_le_mul_left (k+1) (Nat.succ_pos k))
  change (degree a x : ℚ) * ((degree a x : ℚ)-1) = (((a.filter (Incident x)).offDiag).card : ℚ)
  rw [Finset.offDiag_card]
  change _ = ((degree a x * degree a x - degree a x : ℕ) : ℚ)
  rw [Nat.cast_sub hc, Nat.cast_mul, mul_sub, mul_one]

theorem card_adjacent_add_disjoint (a : Finset (Edge n)) :
    (adjacentPairs a).card + (disjointPairs a).card = a.card * a.card - a.card := by
  classical
  rw [← Finset.offDiag_card]
  exact Finset.card_filter_add_card_filter_not _

noncomputable def finalEdges (w : WeightOrder n) : Finset (Edge n) :=
  acceptedPrefix w (Fintype.card (Edge n))

theorem mem_finalEdges_iff (w : WeightOrder n) (e : Edge n) :
    e ∈ finalEdges w ↔ Accepted w e := by
  simp [finalEdges, acceptedPrefix]

theorem mem_finalEdges_iff_selectedEdge (w : WeightOrder n) (e : Edge n) :
    e ∈ finalEdges w ↔ selectedEdge w (completeLeft e).val (completeRight e).val := by
  rw [mem_finalEdges_iff]
  unfold Accepted selectedEdge MstCut.RankMinimalCut
  constructor
  · rintro ⟨side,hs,hmin⟩
    classical
    let s := (Finset.univ : Finset (Fin n)).filter side
    have hm (x : Fin n) : x ∈ s ↔ side x := by simp [s]
    refine ⟨e,rfl,rfl,s,?_,?_⟩
    · simpa only [crossesCut, completeLeft, completeRight, ← hm] using hs
    · intro f hf
      exact hmin f (by simpa only [crossesCut, ← hm, completeLeft, completeRight] using hf)
  · rintro ⟨f,hl,hr,s,he,hmin⟩
    have hEq : f = e := Subtype.ext (Prod.ext (Fin.ext hl) (Fin.ext hr))
    subst f
    exact ⟨(· ∈ s),he,hmin⟩

private theorem size_prefix_succ (w : WeightOrder n) (i : Rank n) :
    (acceptedPrefix w (i.val+1)).card + (partition (earlier w (i.val+1))).card =
      (acceptedPrefix w i.val).card + (partition (earlier w i.val)).card := by
  classical
  have hdrop := partition_card_add (R := earlier w i.val) (earlier_symm w i.val)
    (completeLeft (w.symm i)) (completeRight (w.symm i))
  rw [← earlier_succ w i] at hdrop
  have haccept := GuptaBlockDegree.accepted_iff_distinct w i
  have hfresh : w.symm i ∉ acceptedPrefix w i.val := by simp [acceptedPrefix]
  rw [acceptedPrefix_succ]
  by_cases h : block (earlier w i.val) (completeLeft (w.symm i)) =
      block (earlier w i.val) (completeRight (w.symm i))
  · rw [ite_eq_right (fun h' => haccept.mp h' h)]
    simpa [h] using congrArg (fun c => (acceptedPrefix w i.val).card + c) hdrop
  · rw [ite_eq_left (haccept.mpr h), Finset.card_insert_of_notMem hfresh, Nat.add_assoc, Nat.add_comm 1]
    simpa [h] using congrArg (fun c => (acceptedPrefix w i.val).card + c) hdrop

private theorem size_prefix_invariant (w : WeightOrder n) (t : ℕ) (ht : t ≤ Fintype.card (Edge n)) :
    (acceptedPrefix w t).card + (partition (earlier w t)).card = n := by
  induction t with
  | zero =>
    have hs : acceptedPrefix w 0 = ∅ := by simp [acceptedPrefix]
    rw [hs, Finset.card_empty, zero_add]
    unfold partition
    rw [Finset.card_image_of_injective]
    · simp
    · intro x y hxy
      simpa only [block_zero, Finset.singleton_inj] using hxy
  | succ t ih =>
    exact (size_prefix_succ w ⟨t,Nat.lt_of_succ_le ht⟩).trans (ih (Nat.le_of_succ_le ht))

theorem finalEdges_card (hn : 0 < n) (w : WeightOrder n) :
    (finalEdges w).card = n - 1 := by
  have h : partition (earlier w (Fintype.card (Edge n))) = {Finset.univ} := by
    ext s
    simp only [mem_partition, Finset.mem_singleton, block_final]
    exact ⟨fun h => h.choose_spec.symm, fun h => ⟨⟨0,hn⟩,h.symm⟩⟩
  have hsize := size_prefix_invariant w (Fintype.card (Edge n)) le_rfl
  rw [h, Finset.card_singleton] at hsize
  unfold finalEdges
  omega

theorem sum_total_pairs (hn : 2 ≤ n) :
    ∑ w : WeightOrder n, (((adjacentPairs (finalEdges w)).card : ℚ) +
      ((disjointPairs (finalEdges w)).card : ℚ)) =
      (orderCount n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) := by
  classical
  have h (w : WeightOrder n) :
      ((adjacentPairs (finalEdges w)).card : ℚ) + ((disjointPairs (finalEdges w)).card : ℚ) =
        ((n : ℚ) - 1) * ((n : ℚ) - 2) := by
    rw [← Nat.cast_add, card_adjacent_add_disjoint, finalEdges_card (by omega)]
    have hc : n - 1 ≤ (n - 1) * (n - 1) := by
      simpa using Nat.mul_le_mul_left (n - 1) (show 1 ≤ n - 1 by omega)
    rw [Nat.cast_sub hc, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring
  simp_rw [h, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← mul_assoc, orderCount]

end GuptaEdgePairCounting
