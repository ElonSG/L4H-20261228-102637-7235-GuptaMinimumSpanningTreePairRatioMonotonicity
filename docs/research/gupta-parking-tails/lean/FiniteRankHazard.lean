import GuptaSizeExpectation
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat

namespace FiniteRankHazard

open Finset
open scoped BigOperators Classical

variable {E : Type*} [Fintype E] [DecidableEq E]

abbrev Ranking (E : Type*) [Fintype E] := E ≃ Fin (Fintype.card E)

noncomputable def prefixEdges (w : Ranking E) (i : ℕ) : Finset E :=
  Finset.univ.filter fun e => (w e).val < i

private def swapRanks (i j : Fin (Fintype.card E)) : Equiv.Perm (Ranking E) :=
  Equiv.equivCongr (Equiv.refl _) (Equiv.swap i j)

omit [DecidableEq E] in
private theorem swap_preserves_prefix (i j : Fin (Fintype.card E)) (hle : i ≤ j) (w : Ranking E) :
    prefixEdges (swapRanks i j w) i.val = prefixEdges w i.val := by
  ext e
  simp only [prefixEdges, mem_filter, mem_univ, true_and]
  change ((Equiv.swap i j (w e)).val < i.val) ↔ (w e).val < i.val
  by_cases hi : w e = i
  · rw [hi, Equiv.swap_apply_left]
    exact iff_of_false (not_lt_of_ge hle) (lt_irrefl _)
  · by_cases hj : w e = j
    · rw [hj, Equiv.swap_apply_right]
      exact iff_of_false (lt_irrefl _) (not_lt_of_ge hle)
    · rw [Equiv.swap_apply_of_ne_of_ne hi hj]

omit [DecidableEq E] in
private theorem swap_moves_rank (i j : Fin (Fintype.card E)) (w : Ranking E) (e : E) :
    swapRanks i j w e = j ↔ w e = i := by
  change Equiv.swap i j (w e) = j ↔ w e = i
  calc
    Equiv.swap i j (w e) = j ↔ Equiv.swap i j (w e) = Equiv.swap i j i := by rw [Equiv.swap_apply_left]
    _ ↔ w e = i := Equiv.apply_eq_iff_eq _

noncomputable def rankCount (i j : Fin (Fintype.card E)) (P : Finset E → Prop) (e : E) : ℕ :=
  (Finset.univ.filter fun w : Ranking E => P (prefixEdges w i.val) ∧ w e = j).card

theorem rankCount_eq (i j : Fin (Fintype.card E)) (hle : i ≤ j) (P : Finset E → Prop) (e : E) :
    rankCount i j P e = rankCount i i P e := by
  classical
  unfold rankCount
  symm
  apply Finset.card_bij (fun w _ => swapRanks i j w)
  · intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    rw [swap_preserves_prefix i j hle, swap_moves_rank]
    exact hw
  · intro a _ b _ eq
    exact (swapRanks i j).injective eq
  · intro w hw
    obtain ⟨v,rfl⟩ := (swapRanks i j).surjective w
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    rw [swap_preserves_prefix i j hle, swap_moves_rank] at hw
    exact ⟨v,hw,rfl⟩

noncomputable def countPrefix (i : ℕ) (P : Finset E → Prop) : ℕ :=
  (Finset.univ.filter fun w : Ranking E => P (prefixEdges w i)).card

/-- Given a prefix event under which `e` is still unprocessed, the number
with `e` in the next position, multiplied by the remaining slots, equals
the number of all orders satisfying that prefix event. -/
theorem rankCount_mul_remaining (i : Fin (Fintype.card E)) (P : Finset E → Prop) (e : E)
    (hLate : ∀ w : Ranking E, P (prefixEdges w i.val) → i ≤ w e) :
    rankCount i i P e * (Fintype.card E - i.val) = countPrefix i.val P := by
  classical
  let valid := (Finset.univ : Finset (Ranking E)).filter fun w => P (prefixEdges w i.val)
  have hMaps : (valid : Set (Ranking E)).MapsTo (fun w => w e) (Finset.Ici i) := by
    intro w hw
    exact Finset.mem_Ici.mpr (hLate w (Finset.mem_filter.mp hw).2)
  have hFiber := Finset.card_eq_sum_card_fiberwise hMaps
  have hEach (j : Fin (Fintype.card E)) : (valid.filter fun w => w e = j).card = rankCount i j P e := by
    congr 1
    ext w
    simp [valid]
  simp_rw [hEach] at hFiber
  calc
    _ = ∑ j ∈ Finset.Ici i, rankCount i i P e := by
      simp [Fin.card_Ici, Nat.mul_comm]
    _ = ∑ j ∈ Finset.Ici i, rankCount i j P e := by
      exact Finset.sum_congr rfl fun j hj => (rankCount_eq i j (Finset.mem_Ici.mp hj) P e).symm
    _ = _ := hFiber.symm

/-- Finite next-edge hazard for a whole set of eligible edges. -/
theorem crossing_hazard (i : Fin (Fintype.card E)) (P : Finset E → Prop) (cross : Finset E)
    (hLate : ∀ w : Ranking E, P (prefixEdges w i.val) → ∀ e ∈ cross, i ≤ w e) :
    (Finset.univ.filter fun w : Ranking E => P (prefixEdges w i.val) ∧ w.symm i ∈ cross).card *
        (Fintype.card E - i.val) = cross.card * countPrefix i.val P := by
  classical
  let valid := (Finset.univ : Finset (Ranking E)).filter fun w => P (prefixEdges w i.val)
  have hF := Finset.sum_card_fiberwise_eq_card_filter valid cross (fun w => w.symm i)
  have hUnion : (valid.filter fun w => w.symm i ∈ cross) =
      Finset.univ.filter (fun w : Ranking E => P (prefixEdges w i.val) ∧ w.symm i ∈ cross) := by
    ext w
    simp [valid]
  have hEach (e : E) : (valid.filter fun w => w.symm i = e).card = rankCount i i P e := by
    unfold rankCount
    congr 1
    ext w
    simp only [valid, mem_filter, mem_univ, true_and]
    exact and_congr_right fun _ => (w.symm_apply_eq).trans eq_comm
  rw [hUnion] at hF
  simp_rw [hEach] at hF
  rw [← hF, Finset.sum_mul]
  have hRank (e : E) (he : e ∈ cross) := rankCount_mul_remaining i P e (fun w hw => hLate w hw e he)
  rw [Finset.sum_congr rfl hRank, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]

end FiniteRankHazard
