import ComponentOrderCounting
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset

namespace MstComponent.OrderSum

open OrderBijection OrderCounting
open scoped BigOperators

variable {A : Type*} [DecidableEq A]

/-- Orders with a specified set of edges before the first crossing. -/
def prefixOrders (all : List A) (crossing : A → Bool) (chosenEdges : Finset A) :
    Finset (List A) :=
  (fixedPrefixOrders all (fun edge => decide (edge ∈ chosenEdges)) crossing).toFinset

theorem prefixOrders_spec {all order : List A} {crossing : A → Bool}
    {chosenEdges : Finset A} (clean : all.Nodup) (present : chosenEdges ⊆ all.toFinset)
    (internal : ∀ edge ∈ chosenEdges, crossing edge = false) :
    order ∈ prefixOrders all crossing chosenEdges ↔
      order.Perm all ∧ (internalPrefix crossing order).toFinset = chosenEdges ∧
      ∃ edge ∈ order, crossing edge = true := by
  have hpick : (picked all (fun edge => decide (edge ∈ chosenEdges))).toFinset = chosenEdges := by
    ext edge
    simp only [picked, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨List.mem_toFinset.mp (present h), h⟩⟩
  have hc : ∀ edge ∈ all, decide (edge ∈ chosenEdges) = true → crossing edge = false :=
    fun edge _ h => internal edge (of_decide_eq_true h)
  simp only [prefixOrders, List.mem_toFinset, fixedPrefixOrders_mem_iff clean hc]
  constructor
  · intro h
    exact ⟨h.orderPerm, (List.toFinset_eq_of_perm _ _ h.prefixPerm).trans hpick, h.someCrossing⟩
  · rintro ⟨hperm, hp, hcross⟩
    have hprefix : (internalPrefix crossing order).Nodup :=
      (List.takeWhile_sublist _).nodup (hperm.symm.nodup clean)
    have hchosen : (picked all (fun edge => decide (edge ∈ chosenEdges))).Nodup :=
      List.filter_sublist.nodup clean
    exact ⟨hperm, List.perm_of_nodup_nodup_toFinset_eq hprefix hchosen
      (hp.trans hpick.symm), hcross⟩

theorem card_prefixOrders {all : List A} {crossing : A → Bool}
    {chosenEdges : Finset A} (clean : all.Nodup) (present : chosenEdges ⊆ all.toFinset)
    (internal : ∀ edge ∈ chosenEdges, crossing edge = false) :
    (prefixOrders all crossing chosenEdges).card =
      factorial chosenEdges.card * (all.filter crossing).length *
        factorial (all.length - chosenEdges.card - 1) := by
  have hpick : (picked all (fun edge => decide (edge ∈ chosenEdges))).toFinset = chosenEdges := by
    ext edge
    simp only [picked, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨List.mem_toFinset.mp (present h), h⟩⟩
  have hc : ∀ edge ∈ all, decide (edge ∈ chosenEdges) = true → crossing edge = false :=
    fun edge _ h => internal edge (of_decide_eq_true h)
  have hlen := (List.toFinset_card_of_nodup (List.filter_sublist.nodup clean :
    (picked all (fun edge => decide (edge ∈ chosenEdges))).Nodup)).symm
  unfold picked at hpick
  rw [hpick] at hlen
  rw [prefixOrders, List.toFinset_card_of_nodup (fixedPrefixOrders_nodup clean hc),
    fixedPrefixOrders_count clean hc]
  unfold picked
  rw [hlen]
  rfl

/-- Partition the orders by the unique internal prefix before the first crossing. -/
theorem count_connected_prefixes {all : List A} {crossing : A → Bool}
    {internal : Finset A} (connected : Finset A → Prop)
    [DecidablePred connected] (clean : all.Nodup) (present : internal ⊆ all.toFinset)
    (disjoint : ∀ edge ∈ internal, crossing edge = false) :
    ((orders all).toFinset.filter (fun order =>
      (internalPrefix crossing order).toFinset ⊆ internal ∧
      connected (internalPrefix crossing order).toFinset ∧
      ∃ edge ∈ order, crossing edge = true)).card =
    ∑ chosenEdges ∈ internal.powerset.filter connected,
      factorial chosenEdges.card * (all.filter crossing).length *
        factorial (all.length - chosenEdges.card - 1) := by
  classical
  let valid := internal.powerset.filter connected
  have sub {chosenEdges : Finset A} (h : chosenEdges ∈ valid) : chosenEdges ⊆ internal :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp h).1
  have toAll {chosenEdges : Finset A} (h : chosenEdges ∈ valid) : chosenEdges ⊆ all.toFinset :=
    (sub h).trans present
  have noCross {chosenEdges : Finset A} (h : chosenEdges ∈ valid) (edge : A) (he : edge ∈ chosenEdges) :
      crossing edge = false := disjoint edge (sub h he)
  have pairwise : (valid : Set (Finset A)).PairwiseDisjoint (prefixOrders all crossing) := by
    intro a ha b hb hne
    change Disjoint (prefixOrders all crossing a) (prefixOrders all crossing b)
    rw [Finset.disjoint_left]
    intro order haOrder hbOrder
    have eqA := ((prefixOrders_spec clean (toAll ha) (noCross ha)).mp haOrder).2.1
    have eqB := ((prefixOrders_spec clean (toAll hb) (noCross hb)).mp hbOrder).2.1
    exact hne (eqA.symm.trans eqB)
  have same : (orders all).toFinset.filter (fun order =>
      (internalPrefix crossing order).toFinset ⊆ internal ∧
      connected (internalPrefix crossing order).toFinset ∧
      ∃ edge ∈ order, crossing edge = true) = valid.biUnion (prefixOrders all crossing) := by
    ext order
    simp only [Finset.mem_filter, List.mem_toFinset, mem_orders_iff, Finset.mem_biUnion]
    constructor
    · rintro ⟨hperm, hsub, hconnected, hcross⟩
      let chosenEdges := (internalPrefix crossing order).toFinset
      have hvalid : chosenEdges ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub,
        hconnected⟩
      exact ⟨chosenEdges, hvalid, (prefixOrders_spec clean (toAll hvalid) (noCross hvalid)).mpr
        ⟨hperm, rfl, hcross⟩⟩
    · rintro ⟨chosenEdges, hvalid, hmem⟩
      obtain ⟨hperm, heq, hcross⟩ := (prefixOrders_spec clean (toAll hvalid) (noCross hvalid)).mp hmem
      exact ⟨hperm, heq ▸ sub hvalid, heq ▸ (Finset.mem_filter.mp hvalid).2, hcross⟩
  rw [same, Finset.card_biUnion pairwise]
  exact Finset.sum_congr rfl fun chosenEdges hp =>
    card_prefixOrders clean (toAll hp) (noCross hp)

#print axioms count_connected_prefixes

end MstComponent.OrderSum
