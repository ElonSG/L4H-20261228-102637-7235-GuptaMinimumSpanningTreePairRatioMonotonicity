import GuptaBlockReward

namespace GuptaBlockDegree

open MstCut (Reach)
open MstComponent GuptaSizeExpectation GuptaOccupancy GuptaDegreeIncrement
open GuptaBlockReward (bridges sum_block_reward)
open Finset
open scoped BigOperators Classical

variable {n : ℕ}

private theorem degree_total_insert (s : Finset (Fin n)) (selected : Finset (Edge n))
    {e : Edge n} (fresh : e ∉ selected) :
    (∑ v ∈ s, degree (insert e selected) v) =
      (∑ v ∈ s, degree selected v) + (s.filter (fun v => Incident v e)).card := by
  classical
  simp_rw [degree_insert selected fresh, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]

private theorem incident_card_eq_two (s : Finset (Fin n)) {e : Edge n}
    (hl : completeLeft e ∈ s) (hr : completeRight e ∈ s) :
    (s.filter fun v => Incident v e).card = 2 := by
  classical
  have he : (s.filter fun v => Incident v e) = {completeLeft e, completeRight e} := by
    ext v
    unfold Incident
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_,h|h⟩
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    · rintro (rfl|rfl)
      · exact ⟨hl,Or.inl rfl⟩
      · exact ⟨hr,Or.inr rfl⟩
  rw [he, Finset.card_insert_of_notMem, Finset.card_singleton]
  simpa only [Finset.mem_singleton, completeLeft, completeRight] using e.property.ne

private theorem incident_card_eq_zero (s : Finset (Fin n)) {e : Edge n}
    (hl : completeLeft e ∉ s) (hr : completeRight e ∉ s) :
    (s.filter fun v => Incident v e).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v hv hInc
  rcases hInc with rfl|rfl
  · exact hl hv
  · exact hr hv

private theorem block_disjoint {R : Fin n → Fin n → Prop}
    (symm : ∀ {x y}, R x y → R y x) {x y : Fin n} (hne : block R x ≠ block R y) :
    Disjoint (block R x) (block R y) := by
  rw [Finset.disjoint_left]
  intro z hx hy
  exact hne ((block_eq_iff symm).mpr (reach_trans (mem_block.mp hx) (reach_symm symm (mem_block.mp hy))))

theorem accepted_iff_distinct (w : WeightOrder n) (i : Rank n) :
    Accepted w (w.symm i) ↔
      block (earlier w i.val) (completeLeft (w.symm i)) ≠
        block (earlier w i.val) (completeRight (w.symm i)) := by
  unfold Accepted
  rw [ranked_cut_iff_separate, w.apply_symm_apply]
  exact not_congr (block_eq_iff (earlier_symm w i.val)).symm

/-- Every current component of the frozen selected forest has total
degree twice one less than its cardinality. The natural-number identity
uses an added two to avoid truncated subtraction. -/
theorem block_degree_total (w : WeightOrder n) (t : ℕ)
    (ht : t ≤ Fintype.card (Edge n)) (x : Fin n) :
    (∑ v ∈ block (earlier w t) x, degree (acceptedPrefix w t) v) + 2 =
      2 * (block (earlier w t) x).card := by
  classical
  induction t generalizing x with
  | zero =>
    have hs : acceptedPrefix w 0 = ∅ := by simp [acceptedPrefix]
    simp [block_zero, hs, degree]
  | succ t ih =>
    let i : Rank n := ⟨t,Nat.lt_of_succ_le ht⟩
    let e := w.symm i
    let left := completeLeft e
    let right := completeRight e
    let old := acceptedPrefix w t
    let a := block (earlier w t) left
    let b := block (earlier w t) right
    let s := block (earlier w t) x
    have hSum (z : Fin n) :
      (∑ v ∈ block (earlier w t) z, degree old v) + 2 = 2 * (block (earlier w t) z).card :=
        ih (Nat.le_of_succ_le ht) z
    have hBlock : block (earlier w (t+1)) x = if s = a ∨ s = b then a ∪ b else s := by
      have hr : earlier w (t+1) = addEdge (earlier w t) left right := earlier_succ w i
      rw [hr, block_before_add (earlier_symm w t)]
    have hStep := acceptedPrefix_succ w i
    change acceptedPrefix w (t+1) = (if Accepted w e then insert e old else old) at hStep
    have hAccept : Accepted w e ↔ a ≠ b := accepted_iff_distinct w i
    have hFresh : e ∉ old := by simp [old, e, i, acceptedPrefix]
    have hLeft : left ∈ a := mem_block.mpr Reach.start
    have hRight : right ∈ b := mem_block.mpr Reach.start
    by_cases hab : a = b
    · rw [hStep, ite_eq_right (fun h => hAccept.mp h hab), hBlock]
      by_cases hJoin : s = a ∨ s = b
      · rw [ite_eq_left hJoin, ← hab, Finset.union_self]
        exact hSum left
      · rw [ite_eq_right hJoin]
        exact hSum x
    · rw [hStep, ite_eq_left (hAccept.mpr hab), hBlock]
      by_cases hJoin : s = a ∨ s = b
      · rw [ite_eq_left hJoin, degree_total_insert _ old hFresh,
          incident_card_eq_two _ (Finset.mem_union_left _ hLeft) (Finset.mem_union_right _ hRight)]
        have hd : Disjoint a b := block_disjoint (earlier_symm w t) hab
        rw [Finset.sum_union hd, Finset.card_union_of_disjoint hd]
        have hl := hSum left
        have hr := hSum right
        change (∑ v ∈ a, degree old v) + 2 = 2 * a.card at hl
        change (∑ v ∈ b, degree old v) + 2 = 2 * b.card at hr
        omega
      · rw [ite_eq_right hJoin, degree_total_insert _ old hFresh]
        have hl : left ∉ s := fun h => hJoin (Or.inl ((block_eq_iff (earlier_symm w t)).mpr (mem_block.mp h)))
        have hr : right ∉ s := fun h => hJoin (Or.inr ((block_eq_iff (earlier_symm w t)).mpr (mem_block.mp h)))
        rw [incident_card_eq_zero _ hl hr, add_zero]
        exact hSum x

/-- For distinct current components of sizes (a,b), summing the next-edge
score increment over every edge between them gives (8ab-4(a+b)). -/
theorem sum_block_reward_closed (w : WeightOrder n) (i : Rank n) (x y : Fin n)
    (distinct : block (earlier w i.val) x ≠ block (earlier w i.val) y) :
    let a := block (earlier w i.val) x
    let b := block (earlier w i.val) y
    ∑ e ∈ bridges a b, edgeReward w i e =
      8 * (a.card : ℚ) * (b.card : ℚ) - 4 * ((a.card : ℚ) + (b.card : ℚ)) := by
  classical
  dsimp
  rw [sum_block_reward w i x y distinct]
  have hdeg (z : Fin n) : ∑ v ∈ block (earlier w i.val) z, (degree (acceptedPrefix w i.val) v : ℚ) =
      2 * ((block (earlier w i.val) z).card : ℚ) - 2 := by
    have h := congrArg (fun k : ℕ => (k : ℚ)) (block_degree_total w i.val (Nat.le_of_lt i.isLt) z)
    push_cast at h
    exact eq_sub_of_add_eq h
  rw [hdeg x, hdeg y]
  ring

end GuptaBlockDegree
