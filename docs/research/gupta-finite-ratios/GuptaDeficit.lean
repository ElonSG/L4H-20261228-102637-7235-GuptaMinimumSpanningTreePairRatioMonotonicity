import GuptaBlockDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace GuptaDeficit

open MstCut (Reach)
open MstComponent GuptaSizeExpectation GuptaOccupancy GuptaDegreeIncrement
open GuptaBlockReward (bridges sum_bridges)
open GuptaBlockDegree (sum_block_reward_closed)
open Finset
open scoped BigOperators Classical

variable {n : ℕ}

private noncomputable abbrev blocks (w : WeightOrder n) (i : Rank n) := partition (earlier w i.val)

def separated (w : WeightOrder n) (i : Rank n) (e : Edge n) : Prop :=
  block (earlier w i.val) (completeLeft e) ≠ block (earlier w i.val) (completeRight e)

/-- The shortfall from eight ordered adjacent pairs when a new edge is
accepted. A rejected edge contributes zero. -/
noncomputable def deficit (w : WeightOrder n) (i : Rank n) (e : Edge n) : ℚ :=
  if separated w i e then 8 - edgeReward w i e else 0

private theorem block_mem_iff {w : WeightOrder n} {i : Rank n} {a : Finset (Fin n)}
    (ha : a ∈ blocks w i) {v : Fin n} :
    v ∈ a ↔ a = block (earlier w i.val) v := by
  obtain ⟨x,rfl⟩ := mem_partition.mp ha
  exact mem_block.trans (block_eq_iff (earlier_symm w i.val)).symm

private theorem pair_mem_iff {w : WeightOrder n} {i : Rank n} {a b : Finset (Fin n)}
    (ha : a ∈ blocks w i) (hb : b ∈ blocks w i) (e : Edge n) :
    e ∈ bridges a b ↔
      (a = block (earlier w i.val) (completeLeft e) ∧ b = block (earlier w i.val) (completeRight e)) ∨
      (a = block (earlier w i.val) (completeRight e) ∧ b = block (earlier w i.val) (completeLeft e)) := by
  simp only [bridges, Finset.mem_filter, Finset.mem_univ, true_and,
    block_mem_iff ha, block_mem_iff hb]

private theorem sep_of_bridge {w : WeightOrder n} {i : Rank n} {a b : Finset (Fin n)}
    (ha : a ∈ blocks w i) (hb : b ∈ blocks w i) (hab : a ≠ b) {e : Edge n}
    (he : e ∈ bridges a b) : separated w i e := by
  rcases (pair_mem_iff ha hb e).mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hab
  · exact hab.symm

private theorem bridge_card_cast (a b : Finset (Fin n)) (hd : Disjoint a b) :
    ((bridges a b).card : ℚ) = (a.card : ℚ) * (b.card : ℚ) := by
  have h := sum_bridges a b hd (fun _ => (1 / 4 : ℚ))
  norm_num [Finset.sum_const, nsmul_eq_mul] at h
  linear_combination h

private theorem sum_deficit_pair {w : WeightOrder n} {i : Rank n}
    {a b : Finset (Fin n)} (ha : a ∈ blocks w i) (hb : b ∈ blocks w i) (h : a ≠ b) :
    ∑ e ∈ bridges a b, deficit w i e = 4 * ((a.card : ℚ) + (b.card : ℚ)) := by
  classical
  have hd : Disjoint a b := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    exact h (((block_mem_iff ha).mp hv).trans ((block_mem_iff hb).mp hv').symm)
  have heval : ∑ e ∈ bridges a b, deficit w i e =
      ∑ e ∈ bridges a b, (8 - edgeReward w i e) := by
    exact Finset.sum_congr rfl (fun e he => ite_eq_left (sep_of_bridge ha hb h he))
  rw [heval, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, bridge_card_cast a b hd]
  obtain ⟨x,rfl⟩ := mem_partition.mp ha
  obtain ⟨y,rfl⟩ := mem_partition.mp hb
  rw [sum_block_reward_closed w i x y h]
  ring

private theorem count_ordered_block_pairs (w : WeightOrder n) (i : Rank n) (e : Edge n) :
    let p := blocks w i
    (∑ ab ∈ p ×ˢ p, if ab.1 ≠ ab.2 ∧ e ∈ bridges ab.1 ab.2 then deficit w i e else 0) =
      2 * deficit w i e := by
  classical
  let p := blocks w i
  let a := block (earlier w i.val) (completeLeft e)
  let b := block (earlier w i.val) (completeRight e)
  change (∑ ab ∈ p ×ˢ p, if ab.1 ≠ ab.2 ∧ e ∈ bridges ab.1 ab.2 then deficit w i e else 0) = _
  by_cases h : a = b
  · have hzero : deficit w i e = 0 := ite_eq_right (not_not.mpr h)
    simp [hzero]
  · rw [← Finset.sum_filter]
    have hp : ((p ×ˢ p).filter fun ab => ab.1 ≠ ab.2 ∧ e ∈ bridges ab.1 ab.2) = {(a,b),(b,a)} := by
      have ha0 : a ∈ p := mem_partition.mpr ⟨completeLeft e,rfl⟩
      have hb0 : b ∈ p := mem_partition.mpr ⟨completeRight e,rfl⟩
      ext ab
      rcases ab with ⟨c,d⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · intro ⟨⟨hc,hd⟩,_,he⟩
        exact (pair_mem_iff hc hd e).mp he
      · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
        · exact ⟨⟨ha0,hb0⟩,h,(pair_mem_iff ha0 hb0 e).mpr (Or.inl ⟨rfl,rfl⟩)⟩
        · exact ⟨⟨hb0,ha0⟩,Ne.symm h,(pair_mem_iff hb0 ha0 e).mpr (Or.inr ⟨rfl,rfl⟩)⟩
    have hne : (a,b) ∉ ({(b,a)} : Finset (Finset (Fin n) × Finset (Fin n))) := by
      simp [h]
    rw [hp, Finset.sum_insert hne, Finset.sum_singleton, two_mul]

private theorem sum_ordered_block_sizes (w : WeightOrder n) (i : Rank n) :
    let p := blocks w i
    ∑ ab ∈ p ×ˢ p, (if ab.1 ≠ ab.2 then ((ab.1.card : ℚ) + (ab.2.card : ℚ)) else 0) =
      2 * (n : ℚ) * ((p.card : ℚ) - 1) := by
  classical
  let p := blocks w i
  have hSum : ∑ a ∈ p, (a.card : ℚ) = (n : ℚ) := by
    rw [← Nat.cast_sum, GuptaHarmonicWeight.partition_card_sum (earlier_symm w i.val)]
  change (∑ ab ∈ p ×ˢ p, (if ab.1 ≠ ab.2 then ((ab.1.card : ℚ) + (ab.2.card : ℚ)) else 0)) = _
  have hSplit (a b : Finset (Fin n)) :
      (if a ≠ b then ((a.card : ℚ) + (b.card : ℚ)) else 0) =
        ((a.card : ℚ) + (b.card : ℚ)) -
          (if a = b then ((a.card : ℚ) + (b.card : ℚ)) else 0) := by
    by_cases h : a = b <;> simp [h]
  rw [Finset.sum_product]
  simp_rw [hSplit, Finset.sum_sub_distrib]
  have hDiag (a : Finset (Fin n)) (ha : a ∈ p) :
      (∑ b ∈ p, (if a = b then ((a.card : ℚ) + (b.card : ℚ)) else 0)) = (a.card : ℚ) + (a.card : ℚ) := by
    rw [Finset.sum_eq_single_of_mem a ha]
    · simp
    · intro b _ hb
      simp [hb.symm]
  rw [Finset.sum_congr rfl hDiag]
  simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hSum]
  ring

/-- At a frozen rank, sum the degree-score shortfall over every possible
next edge. All possible shortfalls lie on edges crossing components. -/
theorem total_deficit (w : WeightOrder n) (i : Rank n) :
    ∑ e ∈ GuptaOrderedPrefixReward.remaining w i, deficit w i e =
      4 * (n : ℚ) * (((blocks w i).card : ℚ) - 1) := by
  classical
  let p := blocks w i
  have hTail :
      (∑ e ∈ GuptaOrderedPrefixReward.remaining w i, deficit w i e) =
        ∑ e : Edge n, deficit w i e := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro e _ he
    apply ite_eq_right
    intro hs
    apply he
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    apply le_of_not_gt
    intro h
    exact hs ((block_eq_iff (earlier_symm w i.val)).mpr
      (Reach.step Reach.start ⟨e,h,Or.inl ⟨rfl,rfl⟩⟩))
  have hPair (ab : Finset (Fin n) × Finset (Fin n)) (hab : ab ∈ p ×ˢ p) :
      (∑ e : Edge n, if ab.1 ≠ ab.2 ∧ e ∈ bridges ab.1 ab.2 then deficit w i e else 0) =
        4 * (if ab.1 ≠ ab.2 then (ab.1.card : ℚ) + (ab.2.card : ℚ) else 0) := by
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    by_cases h : ab.1 ≠ ab.2
    · rw [ite_eq_left h]
      calc
        _ = ∑ e : Edge n, if e ∈ bridges ab.1 ab.2 then deficit w i e else 0 := by
          apply Finset.sum_congr rfl
          intro e _
          by_cases he : e ∈ bridges ab.1 ab.2 <;> simp [h, he]
        _ = _ := by
          rw [← Finset.sum_filter,
            show (Finset.univ.filter fun e => e ∈ bridges ab.1 ab.2) = bridges ab.1 ab.2 by ext e; simp]
          exact sum_deficit_pair ha hb h
    · simp [h]
  have hBoth :
      2 * (∑ e : Edge n, deficit w i e) =
        4 * (2 * (n : ℚ) * ((p.card : ℚ) - 1)) := by
    rw [Finset.mul_sum]
    simp_rw [← count_ordered_block_pairs w i]
    rw [Finset.sum_comm, Finset.sum_congr rfl hPair, ← Finset.mul_sum, sum_ordered_block_sizes]
  rw [hTail]
  linarith

end GuptaDeficit
