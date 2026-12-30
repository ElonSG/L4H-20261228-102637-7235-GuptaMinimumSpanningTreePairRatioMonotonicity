import Target
import ComponentUniformRestriction
import Mathlib.Data.List.TakeWhile

namespace GuptaComponentCount

open MstComponent
open MstComponent.OrderBijection
open MstComponent.OrderCounting
open MstComponent.OrderSum
open scoped BigOperators Classical

variable {n : ℕ}

noncomputable def edgeList (n : ℕ) : List (MstComponent.CompleteEdge n) :=
  (Finset.univ : Finset (MstComponent.CompleteEdge n)).toList

noncomputable def internalEdges (side : Fin n → Prop) :
    Finset (MstComponent.CompleteEdge n) := by
  classical
  exact Finset.univ.filter fun e => side (completeLeft e) ∧ side (completeRight e)

noncomputable def crossingEdge (side : Fin n → Prop) (e : MstComponent.CompleteEdge n) :
    Bool := by
  classical
  exact decide (Crosses completeLeft completeRight side e)

noncomputable def relevantEdge (side : Fin n → Prop) (e : MstComponent.CompleteEdge n) :
    Bool :=
  decide (e ∈ internalEdges side) || crossingEdge side e

noncomputable def order (w : WeightOrder n) : List (MstComponent.CompleteEdge n) :=
  List.ofFn w.symm

private theorem asList (w : WeightOrder n) : (order w).Perm (edgeList n) := by
  classical
  apply (List.perm_ext_iff_of_nodup
    (inverse_rank_list_nodup w w.symm w.apply_symm_apply) (Finset.nodup_toList _)).mpr
  intro e
  have hw : e ∈ order w := List.mem_ofFn.mpr ⟨w e, w.symm_apply_apply e⟩
  exact ⟨fun _ => Finset.mem_toList.mpr (Finset.mem_univ e), fun _ => hw⟩

def appears (w : WeightOrder n) (root : Fin n) (side : Fin n → Prop) : Prop :=
  ∃ cutoff, IsComponent (SelectedBefore (fun e => (w e).val) cutoff) root side

noncomputable def connected (root : Fin n) (side : Fin n → Prop)
    (chosenEdges : Finset (MstComponent.CompleteEdge n)) : Prop :=
  InternallyConnected (ChosenGraph (fun e => decide (e ∈ chosenEdges))) root side

noncomputable def retainedOrders (root : Fin n) (side : Fin n → Prop) :
    Finset (List (MstComponent.CompleteEdge n)) := by
  classical
  let crossing := crossingEdge side
  exact (orders ((edgeList n).filter (relevantEdge side))).toFinset.filter fun o =>
    (internalPrefix crossing o).toFinset ⊆ internalEdges side ∧
    connected root side (internalPrefix crossing o).toFinset ∧
    ∃ e ∈ o, crossing e = true

private theorem retained_iff {w : WeightOrder n} {root : Fin n} {side : Fin n → Prop}
    (hroot : side root) {outside : Fin n} (hout : ¬ side outside) :
    (order w).filter (relevantEdge side) ∈ retainedOrders root side ↔ appears w root side := by
  classical
  let all := (edgeList n).filter (relevantEdge side)
  let crossing := crossingEdge side
  let retained := (order w).filter (relevantEdge side)
  let chosenEdges := (internalPrefix crossing retained).toFinset
  let chosen (e : MstComponent.CompleteEdge n) := decide (e ∈ chosenEdges)
  have hperm : retained.Perm all := (asList w).filter _
  have hcross : ∃ e ∈ retained, crossing e = true := by
    obtain ⟨e, he⟩ := complete_crossing_exists hroot hout
    have hc : crossing e = true := by simpa [crossing, crossingEdge] using he
    refine ⟨e, List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨w e, w.symm_apply_apply e⟩,
      by simp [relevantEdge, show crossingEdge side e = true from hc]⟩, hc⟩
  have hsub : chosenEdges ⊆ internalEdges side := by
    intro e he
    have hm := List.mem_toFinset.mp he
    have hnc : crossing e = false := by
      simpa [internalPrefix] using (List.mem_takeWhile_imp hm)
    have hr : e ∈ retained := (List.takeWhile_sublist _).subset hm
    have hk := (List.mem_filter.mp hr).2
    simpa [relevantEdge, show crossingEdge side e = false from hnc] using hk
  have hpick : (picked all chosen).toFinset = chosenEdges := by
    ext e
    simp only [picked, List.mem_toFinset, List.mem_filter, chosen, decide_eq_true_eq]
    refine ⟨And.right, fun he => ⟨?_, he⟩⟩
    exact hperm.mem_iff.mp ((List.takeWhile_sublist _).subset (List.mem_toFinset.mp he))
  have hclean : all.Nodup := List.filter_sublist.nodup (Finset.nodup_toList _)
  have hprefix : (internalPrefix crossing retained).Nodup :=
    (List.takeWhile_sublist _).nodup (hperm.symm.nodup hclean)
  have hpicked : (picked all chosen).Nodup := List.filter_sublist.nodup hclean
  have event : FixedPrefixEvent all chosen crossing retained :=
    ⟨hperm, List.perm_of_nodup_nodup_toFinset_eq hprefix hpicked hpick.symm, hcross⟩
  have keeps (e : MstComponent.CompleteEdge n) :
      relevantEdge side e = true ↔ (side (completeLeft e) ∧ side (completeRight e)) ∨
        Crosses completeLeft completeRight side e := by
    simp [relevantEdge, internalEdges, crossingEdge]
  have classifies (e : MstComponent.CompleteEdge n) :
      crossing e = true ↔ Crosses completeLeft completeRight side e := by
    simp [crossing, crossingEdge]
  have hinside (e : MstComponent.CompleteEdge n) (h : chosen e = true) :
      side (completeLeft e) ∧ side (completeRight e) := by
    simpa [internalEdges] using hsub (of_decide_eq_true h)
  have hcomponent : appears w root side ↔ connected root side chosenEdges :=
    enumerated_component_iff w w.symm w.apply_symm_apply w.symm_apply_apply
      hroot hclean keeps classifies hinside event
  change retained ∈ (orders all).toFinset.filter (fun o =>
    (internalPrefix crossing o).toFinset ⊆ internalEdges side ∧
    connected root side (internalPrefix crossing o).toFinset ∧
    ∃ e ∈ o, crossing e = true) ↔ appears w root side
  rw [hcomponent, Finset.mem_filter, List.mem_toFinset, mem_orders_iff]
  exact ⟨fun h => h.2.2.1, fun h => ⟨hperm, hsub, h, hcross⟩⟩

private theorem order_injective : Function.Injective (order : WeightOrder n → _) := by
  intro w v h
  have hsymm : (w.symm : Fin (Fintype.card (_root_.CompleteEdge n)) → _root_.CompleteEdge n) = v.symm :=
    List.ofFn_injective h
  have eq : w.symm = v.symm := Equiv.ext (congrFun hsymm)
  exact congrArg Equiv.symm eq

private theorem order_surjective {o : List (MstComponent.CompleteEdge n)}
    (ho : o.Perm (edgeList n)) : ∃ w : WeightOrder n, order w = o := by
  classical
  have hlength : o.length = Fintype.card (_root_.CompleteEdge n) := by
    simpa [edgeList] using ho.length_eq
  have hinj : Function.Injective o.get :=
    List.nodup_iff_injective_get.mp (ho.symm.nodup (Finset.nodup_toList _))
  have hsurj : Function.Surjective o.get := by
    intro edge
    have he : edge ∈ o := ho.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ edge))
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp he
    exact ⟨i, hi⟩
  let w : WeightOrder n := ((finCongr hlength.symm).trans
      (Equiv.ofBijective o.get ⟨hinj, hsurj⟩)).symm
  refine ⟨w, ?_⟩
  change List.ofFn (fun i => o.get (Fin.cast hlength.symm i)) = o
  rw [List.ofFn_congr hlength.symm]
  simpa only [Fin.cast_cast, Fin.cast_eq_self] using List.ofFn_get o

noncomputable def componentOrderCount (root : Fin n) (side : Fin n → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter fun w : WeightOrder n => appears w root side).card

theorem componentOrderCount_formula {root : Fin n} {side : Fin n → Prop}
    (hroot : side root) {outside : Fin n} (hout : ¬ side outside) :
    let full := edgeList n
    let relevant := full.filter (relevantEdge side)
    let crossing := crossingEdge side
    componentOrderCount root side * factorial relevant.length =
      (∑ edges ∈ (internalEdges side).powerset.filter (connected root side),
        factorial edges.card * (relevant.filter crossing).length *
          factorial (relevant.length - edges.card - 1)) * factorial full.length := by
  classical
  let full := edgeList n
  let keep := relevantEdge side
  let relevant := full.filter keep
  let crossing := crossingEdge side
  let accepted := retainedOrders root side
  let acceptedFull := (orders full).toFinset.filter (fun o => o.filter keep ∈ accepted)
  have hfull := Finset.nodup_toList (Finset.univ : Finset (MstComponent.CompleteEdge n))
  have hcard : componentOrderCount root side = acceptedFull.card := by
    unfold componentOrderCount
    apply Finset.card_bij (fun w _ => order w)
    · intro w hw
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_orders_iff.mpr (asList w)),
        (retained_iff hroot hout).mpr (Finset.mem_filter.mp hw).2⟩
    · intro w _ v _ eq
      exact order_injective eq
    · intro o ho
      obtain ⟨hperm, haccepted⟩ := Finset.mem_filter.mp ho
      obtain ⟨w, hw⟩ := order_surjective (mem_orders_iff.mp (List.mem_toFinset.mp hperm))
      refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (retained_iff hroot hout).mp ?_⟩, hw⟩
      rw [hw]
      exact haccepted
  have hrelative : ∀ o ∈ accepted, o.Perm relevant := by
    intro o ho
    exact mem_orders_iff.mp (List.mem_toFinset.mp (Finset.mem_filter.mp ho).1)
  have hinside : internalEdges side ⊆ relevant.toFinset := by
    intro e he
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨Finset.mem_toList.mpr (Finset.mem_univ _),
      by simp [keep, relevantEdge, he]⟩)
  have disjoint (e : MstComponent.CompleteEdge n) (he : e ∈ internalEdges side) :
      crossing e = false := by
    obtain ⟨hl, hr⟩ := (Finset.mem_filter.mp he).2
    simp [crossing, crossingEdge, Crosses, hl, hr]
  have hcount := count_connected_prefixes (connected root side)
    (List.filter_sublist.nodup hfull : relevant.Nodup) hinside disjoint
  change componentOrderCount root side * factorial relevant.length = _
  rw [hcard]
  calc
    acceptedFull.card * factorial relevant.length = accepted.card * factorial full.length :=
      uniform_restriction hfull hrelative
    _ = _ := by rw [show accepted.card = _ from hcount]

#print axioms componentOrderCount_formula

end GuptaComponentCount
