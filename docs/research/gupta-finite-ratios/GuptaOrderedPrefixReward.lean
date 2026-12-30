import FiniteRankHazard

namespace GuptaOrderedPrefixReward

open FiniteRankHazard
open Finset
open scoped BigOperators Classical

variable {E : Type*} [Fintype E] [DecidableEq E]

abbrev Rank (E : Type*) [Fintype E] := Fin (Fintype.card E)

def SamePrefix (i : Rank E) (u w : Ranking E) : Prop :=
  ∀ j : Rank E, j < i → w.symm j = u.symm j

noncomputable def prefixClass (u : Ranking E) (i : Rank E) : Finset (Ranking E) :=
  Finset.univ.filter (SamePrefix i u)

noncomputable def remaining (u : Ranking E) (i : Rank E) : Finset E :=
  Finset.univ.filter fun e => i ≤ u e

omit [DecidableEq E] in
theorem remaining_card (u : Ranking E) (i : Rank E) :
    (remaining u i).card = Fintype.card E - i.val := by
  classical
  have hMap : remaining u i = (Finset.Ici i).map u.symm.toEmbedding := by
    ext e
    simp only [remaining, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_Ici, Equiv.toEmbedding_apply, u.symm_apply_eq]
    exact ⟨fun h => ⟨u e,h,rfl⟩,fun ⟨_,h,he⟩ => he ▸ h⟩
  rw [hMap, Finset.card_map, Fin.card_Ici]

omit [DecidableEq E] in
theorem rank_eq_of_before {i : Rank E} {u w : Ranking E} (h : SamePrefix i u w)
    {e : E} (he : w e < i) : w e = u e := by
  have heq := h (w e) he
  rw [w.symm_apply_apply] at heq
  exact u.symm_apply_eq.mp heq.symm

omit [DecidableEq E] in
theorem before_eq_of_samePrefix {i : Rank E} {u w : Ranking E} (h : SamePrefix i u w)
    (e : E) : w e < i ↔ u e < i := by
  constructor
  · intro he
    exact rank_eq_of_before h he ▸ he
  · intro he
    exact rank_eq_of_before (fun j hj => (h j hj).symm) he ▸ he

omit [DecidableEq E] in
theorem next_remaining {i : Rank E} {u w : Ranking E} (h : SamePrefix i u w) :
    w.symm i ∈ remaining u i := by
  simp only [remaining, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← not_lt, ← before_eq_of_samePrefix h]
  simp

private def permuteOrders (a b : E) : Equiv.Perm (Ranking E) :=
  Equiv.equivCongr (Equiv.swap a b) (Equiv.refl _)

private theorem permuteOrders_keeps_prefix (u : Ranking E) (i : Rank E)
    {a b : E} (ha : a ∈ remaining u i) (hb : b ∈ remaining u i) (w : Ranking E) :
    SamePrefix i u (permuteOrders a b w) ↔ SamePrefix i u w := by
  have swapPrefix {j : Rank E} (hj : j < i) : Equiv.swap a b (u.symm j) = u.symm j := by
    apply Equiv.swap_apply_of_ne_of_ne
    · intro he
      have heq := u.symm_apply_eq.mp he
      exact (not_lt_of_ge (Finset.mem_filter.mp ha).2) (heq ▸ hj)
    · intro he
      have heq := u.symm_apply_eq.mp he
      exact (not_lt_of_ge (Finset.mem_filter.mp hb).2) (heq ▸ hj)
  constructor
  · intro h j hj
    have hw := h j hj
    change Equiv.swap a b (w.symm j) = u.symm j at hw
    exact (Equiv.swap a b).injective (hw.trans (swapPrefix hj).symm)
  · intro h j hj
    change Equiv.swap a b (w.symm j) = u.symm j
    rw [h j hj, swapPrefix hj]

private theorem next_counts_eq (u : Ranking E) (i : Rank E)
    {a b : E} (ha : a ∈ remaining u i) (hb : b ∈ remaining u i) :
    ((prefixClass u i).filter fun w => w.symm i = a).card =
      ((prefixClass u i).filter fun w => w.symm i = b).card := by
  classical
  have hMembership (w : Ranking E) :
      permuteOrders a b w ∈ ((prefixClass u i).filter fun v => v.symm i = b) ↔
        w ∈ ((prefixClass u i).filter fun v => v.symm i = a) := by
    simp only [prefixClass, Finset.mem_filter, Finset.mem_univ, true_and,
      permuteOrders_keeps_prefix u i ha hb]
    apply and_congr_right
    intro _
    change Equiv.swap a b (w.symm i) = b ↔ w.symm i = a
    calc
      _ ↔ Equiv.swap a b (w.symm i) = Equiv.swap a b a := by rw [Equiv.swap_apply_left]
      _ ↔ _ := Equiv.apply_eq_iff_eq _
  apply Finset.card_bij (fun w _ => permuteOrders a b w)
  · exact fun w => (hMembership w).mpr
  · exact fun _ _ _ _ eq => (permuteOrders a b).injective eq
  · intro w hw
    obtain ⟨v,rfl⟩ := (permuteOrders a b).surjective w
    exact ⟨v,(hMembership v).mp hw,rfl⟩

/-- Given the entire ordered prefix, the next edge has uniform frequency in
the remaining set. This form averages any rational reward of that edge. -/
theorem weighted_next (u : Ranking E) (i : Rank E) (reward : E → ℚ) :
    (((Fintype.card E - i.val : ℕ) : ℚ) *
        ∑ w ∈ prefixClass u i, reward (w.symm i)) =
      ((prefixClass u i).card : ℚ) * ∑ e ∈ remaining u i, reward e := by
  classical
  let head := u.symm i
  let count := ((prefixClass u i).filter fun w => w.symm i = head).card
  have hHead : head ∈ remaining u i := next_remaining (fun _ _ => rfl)
  have hNext (w : Ranking E) (hw : w ∈ prefixClass u i) : w.symm i ∈ remaining u i :=
    next_remaining (Finset.mem_filter.mp hw).2
  have hEach (e : E) (he : e ∈ remaining u i) :
      ((prefixClass u i).filter fun w => w.symm i = e).card = count :=
    next_counts_eq u i he hHead
  have hCard := Finset.card_eq_sum_card_fiberwise
    (show (prefixClass u i : Set (Ranking E)).MapsTo (fun w => w.symm i) (remaining u i)
      from hNext)
  rw [Finset.sum_congr rfl hEach, Finset.sum_const, nsmul_eq_mul, Nat.cast_id,
    remaining_card u i] at hCard
  have hReward : (∑ w ∈ prefixClass u i, reward (w.symm i)) =
      (count : ℚ) * ∑ e ∈ remaining u i, reward e := by
    rw [← Finset.sum_fiberwise_of_maps_to hNext, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    calc
      _ = ∑ _w ∈ (prefixClass u i).filter (fun w => w.symm i = e), reward e :=
        Finset.sum_congr rfl (fun w hw => congrArg reward (Finset.mem_filter.mp hw).2)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hEach e he]
  rw [hReward, ← mul_assoc, hCard, Nat.cast_mul]

end GuptaOrderedPrefixReward
