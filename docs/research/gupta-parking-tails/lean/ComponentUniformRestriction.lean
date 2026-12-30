import ComponentOrderSum
import Mathlib.Data.List.Basic

namespace MstComponent.OrderSum

open OrderCounting
open scoped BigOperators

variable {A : Type*} [DecidableEq A]

/-- Each acceptable retained order contributes the same number of full orders. -/
theorem card_full_orders_of_restriction {all : List A} {keep : A → Bool}
    {accepted : Finset (List A)} (clean : all.Nodup)
    (relative : ∀ order ∈ accepted, order.Perm (all.filter keep)) :
    ((orders all).toFinset.filter (fun order => order.filter keep ∈ accepted)).card =
      accepted.card * extensionCount (all.filter keep).length (all.filter (fun e => !keep e)).length := by
  classical
  let full := (orders all).toFinset.filter (fun order => order.filter keep ∈ accepted)
  change full.card = _
  have inside : (full : Set (List A)).MapsTo (List.filter keep) (accepted : Set (List A)) :=
    fun order h => (Finset.mem_filter.mp h).2
  rw [Finset.card_eq_sum_card_fiberwise inside]
  apply Finset.sum_const_nat
  intro retained hretained
  have fiber : full.filter (fun order => order.filter keep = retained) =
      (restrictionFiber keep all retained).toFinset := by
    ext order
    simp only [full, restrictionFiber, Finset.mem_filter, List.mem_toFinset,
      List.mem_filter, beq_iff_eq]
    exact ⟨fun ⟨⟨h, _⟩, hr⟩ => ⟨h, hr⟩, fun ⟨h, hr⟩ => ⟨⟨h, hr ▸ hretained⟩, hr⟩⟩
  rw [fiber, List.toFinset_card_of_nodup]
  · exact restriction_fiber_count clean (relative retained hretained)
  · exact List.filter_sublist.nodup (orders_nodup clean)

/-- Uniform restriction, with both denominators cleared. -/
theorem uniform_restriction {all : List A} {keep : A → Bool}
    {accepted : Finset (List A)} (clean : all.Nodup)
    (relative : ∀ order ∈ accepted, order.Perm (all.filter keep)) :
    ((orders all).toFinset.filter (fun order => order.filter keep ∈ accepted)).card *
        factorial (all.filter keep).length = accepted.card * factorial all.length := by
  rw [card_full_orders_of_restriction clean relative, Nat.mul_assoc,
    extension_count_times_factorial]
  rw [← List.length_eq_length_filter_add keep]

#print axioms card_full_orders_of_restriction
#print axioms uniform_restriction

end MstComponent.OrderSum
