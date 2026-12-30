import GuptaOrderedPrefixReward
import GuptaHarmonicWeight
import Mathlib.Tactic.Ring

namespace GuptaDegreeIncrement

open MstComponent GuptaSizeExpectation GuptaOccupancy
open GuptaOrderedPrefixReward (SamePrefix before_eq_of_samePrefix rank_eq_of_before)
open Finset
open scoped BigOperators Classical

variable {n : ℕ}

def Incident (x : Fin n) (e : Edge n) : Prop :=
  completeLeft e = x ∨ completeRight e = x

noncomputable def degree (selected : Finset (Edge n)) (x : Fin n) : ℕ :=
  (selected.filter (Incident x)).card

/-- Rational extension of the ordered adjacent-edge pair count. -/
noncomputable def score (selected : Finset (Edge n)) : ℚ :=
  ∑ x : Fin n, (degree selected x : ℚ) * ((degree selected x : ℚ) - 1)

theorem degree_insert (selected : Finset (Edge n)) {e : Edge n}
    (fresh : e ∉ selected) (x : Fin n) :
    degree (insert e selected) x =
      degree selected x + if Incident x e then 1 else 0 := by
  classical
  unfold degree
  rw [Finset.filter_insert]
  by_cases h : Incident x e
  · have hz : e ∉ selected.filter (Incident x) := fun hm => fresh (Finset.mem_filter.mp hm).1
    simp [h, Finset.card_insert_of_notMem hz]
  · simp [h]

private theorem sum_incident {e : Edge n} (f : Fin n → ℚ) :
    ∑ x : Fin n, (if Incident x e then f x else 0) =
      f (completeLeft e) + f (completeRight e) := by
  classical
  have hne : completeLeft e ≠ completeRight e := e.property.ne
  have heq : (Finset.univ.filter fun x : Fin n => Incident x e) =
      {completeLeft e, completeRight e} := by
    ext x
    simp [Incident, eq_comm]
  rw [← Finset.sum_filter, heq, Finset.sum_insert (by simpa using hne), Finset.sum_singleton]

/-- Adding an absent edge adds twice the old degree of each endpoint to the
ordered adjacent-edge pair count. -/
theorem score_insert (selected : Finset (Edge n)) {e : Edge n} (fresh : e ∉ selected) :
    score (insert e selected) - score selected =
      2 * ((degree selected (completeLeft e) : ℚ) +
        (degree selected (completeRight e) : ℚ)) := by
  classical
  unfold score
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ x : Fin n, (if Incident x e then 2 * (degree selected x : ℚ) else 0) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [degree_insert selected fresh]
      by_cases h : Incident x e
      · simp only [h, ite_true, Nat.cast_add, Nat.cast_one]
        ring
      · simp [h]
    _ = _ := by
      rw [sum_incident]
      ring

def Accepted (w : WeightOrder n) (e : Edge n) : Prop :=
  MstCut.RankMinimalCut completeLeft completeRight (fun edge => (w edge).val) e

noncomputable def acceptedPrefix (w : WeightOrder n) (i : ℕ) : Finset (Edge n) :=
  Finset.univ.filter fun e => (w e).val < i ∧ Accepted w e

/-- The cut-selected forest after the next rank is obtained by adding the
next edge exactly when its endpoints were separated. -/
theorem acceptedPrefix_succ (w : WeightOrder n) (i : Rank n) :
    acceptedPrefix w (i.val + 1) =
      if Accepted w (w.symm i) then insert (w.symm i) (acceptedPrefix w i.val)
      else acceptedPrefix w i.val := by
  classical
  have hRank (e : Edge n) : (w e).val < i.val + 1 ↔ (w e).val < i.val ∨ e = w.symm i := by
    rw [Nat.lt_succ_iff, le_iff_lt_or_eq]
    exact or_congr_right (Fin.val_inj.trans w.eq_symm_apply.symm)
  ext e
  by_cases h : Accepted w (w.symm i)
  · simp only [h, ite_true, acceptedPrefix, Finset.mem_filter, Finset.mem_univ, true_and,
      hRank, Finset.mem_insert]
    exact ⟨fun ⟨hl,ha⟩ => hl.elim (fun hp => Or.inr ⟨hp,ha⟩) Or.inl,
      fun hd => hd.elim (fun he => ⟨Or.inr he,he.symm ▸ h⟩) (fun ⟨hp,ha⟩ => ⟨Or.inl hp,ha⟩)⟩
  · simp only [h, ite_false, acceptedPrefix, Finset.mem_filter, Finset.mem_univ, true_and, hRank]
    exact ⟨fun ⟨hl,ha⟩ => hl.elim (fun hp => ⟨hp,ha⟩)
      (fun he => (h (he ▸ ha)).elim),fun ⟨hp,ha⟩ => ⟨Or.inl hp,ha⟩⟩

noncomputable def edgeReward (w : WeightOrder n) (i : Rank n) (e : Edge n) : ℚ :=
  if MstCut.Reach (Before completeLeft completeRight (fun edge => (w edge).val) i.val)
      (completeLeft e) (completeRight e) then 0
  else 2 * ((degree (acceptedPrefix w i.val) (completeLeft e) : ℚ) +
    (degree (acceptedPrefix w i.val) (completeRight e) : ℚ))

/-- The frozen cut rule makes the actual one-rank score change a function
of the already selected prefix and the next edge. -/
theorem score_succ (w : WeightOrder n) (i : Rank n) :
    score (acceptedPrefix w (i.val + 1)) - score (acceptedPrefix w i.val) =
      edgeReward w i (w.symm i) := by
  classical
  have hAccept :
      Accepted w (w.symm i) ↔
        ¬ MstCut.Reach (Before completeLeft completeRight (fun edge => (w edge).val) i.val)
          (completeLeft (w.symm i)) (completeRight (w.symm i)) := by
    simpa [Accepted] using ranked_cut_iff_separate (fun edge => (w edge).val) (w.symm i)
  rw [acceptedPrefix_succ, edgeReward]
  by_cases hr : MstCut.Reach (Before completeLeft completeRight (fun edge => (w edge).val) i.val)
      (completeLeft (w.symm i)) (completeRight (w.symm i))
  · have hna : ¬ Accepted w (w.symm i) := fun ha => hAccept.mp ha hr
    simp [hna, hr]
  · have ha : Accepted w (w.symm i) := hAccept.mpr hr
    rw [ite_eq_left ha, ite_eq_right hr]
    apply score_insert
    simp [acceptedPrefix]

theorem earlier_eq_of_samePrefix {u w : WeightOrder n} {i : Rank n}
    (h : SamePrefix i u w) :
    Before completeLeft completeRight (fun edge => (w edge).val) i.val =
      Before completeLeft completeRight (fun edge => (u edge).val) i.val := by
  funext x y
  apply propext
  simp only [Before, BeforeValue]
  exact exists_congr (fun e => and_congr_left' (before_eq_of_samePrefix h e))

theorem acceptedPrefix_eq_of_samePrefix {u w : WeightOrder n} {i : Rank n}
    (h : SamePrefix i u w) : acceptedPrefix w i.val = acceptedPrefix u i.val := by
  classical
  ext e
  simp only [acceptedPrefix, Finset.mem_filter, Finset.mem_univ, true_and]
  have hr := before_eq_of_samePrefix h e
  change (w e < i ∧ Accepted w e) ↔ (u e < i ∧ Accepted u e)
  rw [← hr]
  apply and_congr_right
  intro he
  have heq := rank_eq_of_before h he
  have hPrefix : SamePrefix (w e) u w := fun j hj => h j (lt_trans hj he)
  unfold Accepted
  rw [ranked_cut_iff_separate, ranked_cut_iff_separate, ← heq,
    earlier_eq_of_samePrefix hPrefix]

theorem edgeReward_eq_of_samePrefix {u w : WeightOrder n} {i : Rank n}
    (h : SamePrefix i u w) (e : Edge n) : edgeReward w i e = edgeReward u i e := by
  unfold edgeReward
  simp only [earlier_eq_of_samePrefix h, acceptedPrefix_eq_of_samePrefix h]

/-- First-step degree-score recurrence in one exact ordered-prefix class.
Multiplying by the remaining edge count clears the conditional normalizer. -/
theorem weighted_score_succ (u : WeightOrder n) (i : Rank n) :
    ((Fintype.card (Edge n) - i.val : ℕ) : ℚ) *
      (∑ w ∈ GuptaOrderedPrefixReward.prefixClass u i,
        (score (acceptedPrefix w (i.val + 1)) - score (acceptedPrefix w i.val))) =
      ((GuptaOrderedPrefixReward.prefixClass u i).card : ℚ) *
        ∑ e ∈ GuptaOrderedPrefixReward.remaining u i, edgeReward u i e := by
  rw [show (∑ w ∈ GuptaOrderedPrefixReward.prefixClass u i,
      (score (acceptedPrefix w (i.val + 1)) - score (acceptedPrefix w i.val))) =
      ∑ w ∈ GuptaOrderedPrefixReward.prefixClass u i, edgeReward u i (w.symm i) from
    Finset.sum_congr rfl (fun w hw => by
      rw [score_succ, edgeReward_eq_of_samePrefix (Finset.mem_filter.mp hw).2])]
  exact GuptaOrderedPrefixReward.weighted_next u i (edgeReward u i)

end GuptaDegreeIncrement
