import GuptaSizeExpectation
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp

namespace GuptaSizeExpectation

open MstComponent
open MstCut (Reach)
open Finset
open scoped Classical BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def block (R : V → V → Prop) (x : V) : Finset V :=
  Finset.univ.filter (Reach R x)

noncomputable def partition (R : V → V → Prop) : Finset (Finset V) :=
  Finset.univ.image (block R)

omit [DecidableEq V] in
@[simp] theorem mem_block {R : V → V → Prop} {x y : V} : y ∈ block R x ↔ Reach R x y := by
  simp [block]

omit [DecidableEq V] in
theorem block_eq_iff {R : V → V → Prop} (symm : ∀ {x y}, R x y → R y x) {x y : V} :
    block R x = block R y ↔ Reach R x y := by
  constructor
  · intro h
    exact mem_block.mp (h.symm ▸ (mem_block.mpr (Reach.start : Reach R y y)))
  · intro h
    ext z
    simp only [mem_block]
    exact ⟨reach_trans (reach_symm symm h), reach_trans h⟩

def addEdge (R : V → V → Prop) (x y : V) : V → V → Prop :=
  fun a b => R a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x)

omit [Fintype V] [DecidableEq V] in
private theorem reach_addEdge {R : V → V → Prop} (x y : V) {a b : V} (h : Reach R a b) :
    Reach (addEdge R x y) a b := by
  induction h with
  | start => exact Reach.start
  | step _ edge ih => exact Reach.step ih (Or.inl edge)

omit [Fintype V] [DecidableEq V] in
private theorem reach_addEdge_iff {R : V → V → Prop} (x y a b : V) :
    Reach (addEdge R x y) a b ↔
      Reach R a b ∨ ((Reach R a x ∨ Reach R a y) ∧ (Reach R x b ∨ Reach R y b)) := by
  constructor
  · intro h
    induction h with
    | start => exact Or.inl Reach.start
    | step prev edge ih =>
      rcases edge with old | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rcases ih with h | ⟨ha,hb⟩
        · exact Or.inl (Reach.step h old)
        · exact Or.inr ⟨ha,hb.imp (fun h => Reach.step h old) (fun h => Reach.step h old)⟩
      · exact Or.inr ⟨ih.elim Or.inl And.left,Or.inr Reach.start⟩
      · exact Or.inr ⟨ih.elim Or.inr And.left,Or.inl Reach.start⟩
  · rintro (h | ⟨ha,hb⟩)
    · exact reach_addEdge x y h
    · rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact reach_addEdge x y (reach_trans ha hb)
      · exact reach_trans (Reach.step (reach_addEdge x y ha) (Or.inr (Or.inl ⟨rfl,rfl⟩))) (reach_addEdge x y hb)
      · exact reach_trans (Reach.step (reach_addEdge x y ha) (Or.inr (Or.inr ⟨rfl,rfl⟩))) (reach_addEdge x y hb)
      · exact reach_addEdge x y (reach_trans ha hb)

theorem mem_partition {R : V → V → Prop} {s : Finset V} :
    s ∈ partition R ↔ ∃ x, block R x = s := by
  simp [partition]

omit [DecidableEq V] in
theorem block_nonempty (R : V → V → Prop) (x : V) : (block R x).Nonempty :=
  ⟨x,mem_block.mpr Reach.start⟩

theorem block_before_add {R : V → V → Prop}
    (symm : ∀ {a b}, R a b → R b a) (x y a : V) :
    block (addEdge R x y) a =
      if block R a = block R x ∨ block R a = block R y then block R x ∪ block R y else block R a := by
  classical
  ext b
  simp only [mem_block, reach_addEdge_iff]
  by_cases h : Reach R a x ∨ Reach R a y
  · rw [ite_eq_left (h.imp (block_eq_iff symm).mpr (block_eq_iff symm).mpr), mem_union]
    simp only [mem_block, h, true_and]
    refine ⟨fun h' => h'.elim ?_ id,Or.inr⟩
    intro hab
    exact h.imp (fun hx => reach_trans (reach_symm symm hx) hab) (fun hy => reach_trans (reach_symm symm hy) hab)
  · rw [ite_eq_right (fun hh => h (hh.imp (block_eq_iff symm).mp (block_eq_iff symm).mp)), mem_block]
    simp [h]

private theorem block_union_fresh {R : V → V → Prop} (symm : ∀ {a b}, R a b → R b a)
    {x y : V} (hne : block R x ≠ block R y) : block R x ∪ block R y ∉ partition R := by
  intro h
  obtain ⟨z, hz⟩ := mem_partition.mp h
  have hx : x ∈ block R z := hz.symm ▸ mem_union_left _ (mem_block.mpr Reach.start)
  have hy : y ∈ block R z := hz.symm ▸ mem_union_right _ (mem_block.mpr Reach.start)
  exact hne (((block_eq_iff symm).mpr (mem_block.mp hx)).symm.trans ((block_eq_iff symm).mpr (mem_block.mp hy)))

theorem partition_add {R : V → V → Prop} (symm : ∀ {a b}, R a b → R b a) (x y : V) :
    partition (addEdge R x y) = if block R x = block R y then partition R else
      insert (block R x ∪ block R y) (((partition R).erase (block R x)).erase (block R y)) := by
  classical
  by_cases h : block R x = block R y
  · rw [ite_eq_left h]
    have each (a : V) : block (addEdge R x y) a = block R a := by
      rw [block_before_add symm]
      by_cases ha : block R a = block R x <;> simp [ha, ← h]
    exact congrArg (fun f : V → Finset V => Finset.univ.image f) (funext each)
  · rw [ite_eq_right h]
    ext s
    simp only [mem_partition, mem_insert, mem_erase]
    constructor
    · rintro ⟨a,ha⟩
      rw [block_before_add symm] at ha
      by_cases hh : block R a = block R x ∨ block R a = block R y
      · exact Or.inl ((ite_eq_left hh).symm.trans ha).symm
      · rw [ite_eq_right hh] at ha
        exact Or.inr ⟨fun eq => hh (Or.inr (ha.trans eq)),fun eq => hh (Or.inl (ha.trans eq)),a,ha⟩
    · rintro (rfl | ⟨hy,hx,a,rfl⟩)
      · exact ⟨x,(block_before_add symm x y x).trans (ite_eq_left (Or.inl rfl))⟩
      · exact ⟨a,(block_before_add symm x y a).trans (ite_eq_right (not_or.mpr ⟨hx,hy⟩))⟩

theorem partition_card_add {R : V → V → Prop} (symm : ∀ {a b}, R a b → R b a) (x y : V) :
    (partition (addEdge R x y)).card + (if block R x = block R y then 0 else 1) = (partition R).card := by
  classical
  rw [partition_add symm]
  by_cases h : block R x = block R y
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right h, card_insert_of_notMem, card_erase_of_mem, card_erase_of_mem]
    · change (partition R).card - 1 - 1 + 1 + 1 = (partition R).card
      have hx : block R x ∈ partition R := mem_partition.mpr ⟨x,rfl⟩
      have hy : block R y ∈ partition R := mem_partition.mpr ⟨y,rfl⟩
      have hc : 2 ≤ (partition R).card := by
        calc
          _ = ({block R x, block R y} : Finset _).card := by simp [h]
          _ ≤ _ := Finset.card_le_card (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
      omega
    · exact mem_partition.mpr ⟨x,rfl⟩
    · exact mem_erase.mpr ⟨Ne.symm h,mem_partition.mpr ⟨y,rfl⟩⟩
    · exact fun hm => block_union_fresh symm h (mem_erase.mp (mem_erase.mp hm).2).2

section Complete

variable {n : ℕ}

abbrev earlier (w : WeightOrder n) (t : ℕ) :=
  Before completeLeft completeRight (fun e => (w e).val) t

theorem earlier_symm (w : WeightOrder n) (t : ℕ) {x y : Fin n} :
    earlier w t x y → earlier w t y x := by
  rintro ⟨e,h,he⟩
  exact ⟨e,h,he.elim Or.inr Or.inl⟩

private theorem earlier_path_mono (w : WeightOrder n) {s t : ℕ} (hst : s ≤ t)
    {x y : Fin n} (path : Reach (earlier w s) x y) : Reach (earlier w t) x y := by
  induction path with
  | start => exact Reach.start
  | step _ edge ih =>
    obtain ⟨e,he,ends⟩ := edge
    exact Reach.step ih ⟨e,Nat.lt_of_lt_of_le he hst,ends⟩

private noncomputable def seen (w : WeightOrder n) (t : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.range (t+1)).biUnion (fun j => partition (earlier w j))

private theorem mem_seen {w : WeightOrder n} {t : ℕ} {s : Finset (Fin n)} :
    s ∈ seen w t ↔ ∃ j ≤ t, ∃ x, block (earlier w j) x = s := by
  simp only [seen, Finset.mem_biUnion, Finset.mem_range, mem_partition, Nat.lt_succ_iff]

private theorem seen_succ (w : WeightOrder n) (t : ℕ) :
    seen w (t+1) = seen w t ∪ partition (earlier w (t+1)) := by
  ext s
  simp only [mem_seen, Finset.mem_union, mem_partition]
  constructor
  · rintro ⟨j,hj,x,hx⟩
    rcases Nat.eq_or_lt_of_le hj with heq | hlt
    · exact Or.inr ⟨x,heq ▸ hx⟩
    · exact Or.inl ⟨j,Nat.lt_succ_iff.mp hlt,x,hx⟩
  · rintro (⟨j,hj,x,hx⟩ | ⟨x,hx⟩)
    · exact ⟨j,Nat.le_succ_of_le hj,x,hx⟩
    · exact ⟨t+1,le_rfl,x,hx⟩

private theorem ever_iff_block {w : WeightOrder n} {s : Finset (Fin n)} :
    ever w s ↔ ∃ j, ∃ x, block (earlier w j) x = s := by
  constructor
  · rintro ⟨x,j,hx⟩
    refine ⟨j,x,?_⟩
    ext y
    rw [mem_block, ← prefix_reachability_agrees, ← hx y]
  · rintro ⟨j,x,hx⟩
    refine ⟨x,j,fun y => ?_⟩
    rw [prefix_reachability_agrees, ← mem_block, hx]

theorem earlier_succ (w : WeightOrder n) (t : Fin (Fintype.card (_root_.CompleteEdge n))) :
    earlier w (t.val+1) = addEdge (earlier w t.val) (completeLeft (w.symm t)) (completeRight (w.symm t)) := by
  funext x y
  apply propext
  constructor
  · rintro ⟨e,he,hEnds⟩
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp he) with heq | hl
    · have hEdge : e = w.symm t := w.injective (Fin.ext (heq.trans (congrArg Fin.val (w.apply_symm_apply t)).symm))
      subst e
      exact Or.inr (hEnds.imp (fun h => ⟨h.1.symm,h.2.symm⟩) (fun h => ⟨h.2.symm,h.1.symm⟩))
    · exact Or.inl ⟨e,hl,hEnds⟩
  · rintro (⟨e,he,ha⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact ⟨e,Nat.lt_succ_of_lt he,ha⟩
    · exact ⟨w.symm t,by simp,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨w.symm t,by simp,Or.inr ⟨rfl,rfl⟩⟩

private theorem union_not_seen {w : WeightOrder n} {t : ℕ} {x y : Fin n}
    (h : block (earlier w t) x ≠ block (earlier w t) y) :
    block (earlier w t) x ∪ block (earlier w t) y ∉ seen w t := by
  intro hMem
  obtain ⟨j,hj,z,he⟩ := mem_seen.mp hMem
  have hx : x ∈ block (earlier w j) z := he.symm ▸ mem_union_left _ (mem_block.mpr Reach.start)
  have hy : y ∈ block (earlier w j) z := he.symm ▸ mem_union_right _ (mem_block.mpr Reach.start)
  have xz := reach_symm (earlier_symm w j) (mem_block.mp hx)
  exact h ((block_eq_iff (earlier_symm w t)).mpr (earlier_path_mono w hj (reach_trans xz (mem_block.mp hy))))

private theorem counts_succ (w : WeightOrder n) (t : Fin (Fintype.card (_root_.CompleteEdge n))) :
    (seen w (t.val+1)).card + (partition (earlier w (t.val+1))).card =
      (seen w t.val).card + (partition (earlier w t.val)).card := by
  classical
  let x := completeLeft (w.symm t)
  let y := completeRight (w.symm t)
  let a := block (earlier w t.val) x
  let b := block (earlier w t.val) y
  have hStep : earlier w (t.val+1) = addEdge (earlier w t.val) x y := earlier_succ w t
  have hDrop := partition_card_add (R := earlier w t.val) (earlier_symm w t.val) x y
  rw [← hStep] at hDrop
  have hSub : partition (earlier w t.val) ⊆ seen w t.val := by
    intro c hc
    exact mem_seen.mpr ⟨t.val,le_rfl,mem_partition.mp hc⟩
  have hNew := partition_add (R := earlier w t.val) (earlier_symm w t.val) x y
  rw [← hStep] at hNew
  change partition (earlier w (t.val+1)) = (if a=b then _ else _) at hNew
  by_cases he : a=b
  · rw [ite_eq_left he] at hNew
    rw [seen_succ, hNew, Finset.union_eq_left.mpr hSub]
  · rw [ite_eq_right he] at hNew
    have hFresh : a ∪ b ∉ seen w t.val := union_not_seen he
    have hUnion : seen w t.val ∪ partition (earlier w (t.val+1)) = insert (a ∪ b) (seen w t.val) := by
      rw [hNew, Finset.union_insert]
      rw [Finset.union_eq_left.mpr (fun _ hc => hSub (mem_erase.mp (mem_erase.mp hc).2).2)]
    rw [seen_succ, hUnion, card_insert_of_notMem hFresh]
    change (partition (earlier w (t.val+1))).card + (if a=b then 0 else 1) = _ at hDrop
    rw [ite_eq_right he] at hDrop
    omega

theorem block_zero (w : WeightOrder n) (x : Fin n) : block (earlier w 0) x = {x} := by
  apply Finset.eq_singleton_iff_unique_mem.mpr
  refine ⟨mem_block.mpr Reach.start,?_⟩
  intro y hy
  have h := mem_block.mp hy
  cases h with
  | start => rfl
  | step _ hEdge => obtain ⟨_,h, _⟩ := hEdge; omega

private theorem counts_invariant (w : WeightOrder n) (t : ℕ)
    (ht : t ≤ Fintype.card (_root_.CompleteEdge n)) :
    (seen w t).card + (partition (earlier w t)).card = 2*n := by
  induction t with
  | zero =>
    have hseen : seen w 0 = partition (earlier w 0) := by
      ext s
      simp [mem_seen, mem_partition]
    have hcard : (partition (earlier w 0)).card = n := by
      unfold partition
      rw [Finset.card_image_of_injective]
      · simp
      · intro x y hxy
        simpa only [block_zero, singleton_inj] using hxy
    rw [hseen, hcard]
    omega
  | succ t ih =>
    exact (counts_succ w ⟨t,Nat.lt_of_succ_le ht⟩).trans (ih (Nat.le_of_succ_le ht))

theorem block_final (w : WeightOrder n) (x : Fin n) :
    block (earlier w (Fintype.card (_root_.CompleteEdge n))) x = Finset.univ := by
  ext y
  simp only [mem_univ, iff_true, mem_block]
  rcases lt_trichotomy x y with h | rfl | h
  · exact Reach.step Reach.start ⟨⟨(x,y),h⟩, (w ⟨(x,y),h⟩).isLt, Or.inl ⟨rfl,rfl⟩⟩
  · exact Reach.start
  · exact Reach.step Reach.start ⟨⟨(y,x),h⟩, (w ⟨(y,x),h⟩).isLt, Or.inr ⟨rfl,rfl⟩⟩

private theorem mem_seen_final {w : WeightOrder n} {s : Finset (Fin n)} :
    s ∈ seen w (Fintype.card (_root_.CompleteEdge n)) ↔ ever w s := by
  rw [ever_iff_block, mem_seen]
  constructor
  · rintro ⟨j,_,x,hx⟩
    exact ⟨j,x,hx⟩
  · rintro ⟨j,x,hx⟩
    let m := Fintype.card (_root_.CompleteEdge n)
    by_cases h : j ≤ m
    · exact ⟨j,h,x,hx⟩
    · have he : block (earlier w j) x = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro y
        apply mem_block.mpr (earlier_path_mono w (Nat.le_of_not_ge h) (mem_block.mp ?_))
        rw [block_final]
        exact Finset.mem_univ y
      exact ⟨m,le_rfl,x,(block_final w x).trans (he.symm.trans hx)⟩

/-- Every frozen order creates `n-1` distinct nonsingleton components.
    This form includes the singletons and final component in the same count. -/
theorem total_ever_components (hn : 0 < n) (w : WeightOrder n) :
    (Finset.univ.filter (ever w) : Finset (Finset (Fin n))).card = 2*n-1 := by
  classical
  let m := Fintype.card (_root_.CompleteEdge n)
  have hFin : partition (earlier w m) = {Finset.univ} := by
    ext s
    simp only [mem_partition, mem_singleton]
    exact ⟨fun h => h.choose_spec.symm.trans (block_final w _),
      fun h => ⟨⟨0,hn⟩,(block_final w _).trans h.symm⟩⟩
  have hs : seen w m = Finset.univ.filter (ever w) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact mem_seen_final
  have hc := counts_invariant w m le_rfl
  rw [hs, hFin, card_singleton] at hc
  omega

/-- The pathwise rank version of counting the nonfinal accepted mergers. -/
theorem sum_appearedOfSize_nonfinal (hn : 2 ≤ n) (w : WeightOrder n) :
    ∑ k ∈ Finset.Ico 2 n, (appearedOfSize w k).card = n-2 := by
  classical
  let all := Finset.univ.filter (ever w)
  let small : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).image (fun x => {x})
  let proper := all.filter (fun s => s.card ∈ Finset.Ico 2 n)
  have hSmall {s : Finset (Fin n)} : s ∈ small ↔ s.card = 1 := by
    simp only [small, Finset.mem_image, Finset.mem_univ, true_and, Finset.card_eq_one]
    exact exists_congr (fun x => eq_comm)
  have hProper {s : Finset (Fin n)} : s ∈ proper ↔ ever w s ∧ 2 ≤ s.card ∧ s.card < n := by
    simp [proper, all]
  have hAll : all = insert Finset.univ (small ∪ proper) := by
    ext s
    simp only [all, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_union,
      hSmall, hProper]
    constructor
    · intro h
      by_cases hWhole : s.card = n
      · exact Or.inl ((Finset.card_eq_iff_eq_univ s).mp (by simpa using hWhole))
      · by_cases hOne : s.card = 1
        · exact Or.inr (Or.inl hOne)
        · obtain ⟨_,x,hx⟩ := ever_iff_block.mp h
          have hp : s.Nonempty := hx ▸ block_nonempty _ x
          have hn' : s.card ≤ n := by simpa using Finset.card_le_univ s
          exact Or.inr (Or.inr ⟨h,by have := hp.card_pos; omega,by omega⟩)
    · rintro (rfl | hOne | h)
      · let x : Fin n := ⟨0,by omega⟩
        exact ever_iff_block.mpr ⟨_,x,block_final w x⟩
      · obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp hOne
        exact ever_iff_block.mpr ⟨0,x,block_zero w x⟩
      · exact h.1
  have hDisjoint : Disjoint small proper := by
    rw [Finset.disjoint_left]
    intro s hs ht
    have hs' := hSmall.mp hs
    have ht' := (hProper.mp ht).2.1
    omega
  have hFresh : (Finset.univ : Finset (Fin n)) ∉ small ∪ proper := by
    simp only [Finset.mem_union, hSmall, hProper, card_univ, Fintype.card_fin, Nat.lt_irrefl,
      and_false, or_false]
    omega
  have hSmallCard : small.card = n := by
    unfold small
    rw [Finset.card_image_of_injective]
    · simp
    · intro x y hxy
      exact Finset.singleton_inj.mp hxy
  have ht := total_ever_components (by omega) w
  change all.card = 2*n-1 at ht
  rw [hAll, Finset.card_insert_of_notMem hFresh, Finset.card_union_of_disjoint hDisjoint, hSmallCard] at ht
  have hSum : ∑ k ∈ Finset.Ico 2 n, (appearedOfSize w k).card = proper.card := by
    rw [← Finset.sum_card_fiberwise_eq_card_filter all (Finset.Ico 2 n) Finset.card]
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    ext s
    simp [appearedOfSize, setsOfSize, all, and_comm]
  rw [hSum]
  omega

theorem sum_mean_nonfinal (hn : 2 ≤ n) : ∑ k ∈ Finset.Ico 2 n, meanAppearedOfSize n k = (n : ℚ)-2 := by
  classical
  let hasOrder : Nonempty (WeightOrder n) := ⟨Fintype.equivFin _⟩
  have ho : (orderCount n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_ne_zero)
  have hv (w : WeightOrder n) : ∑ k ∈ Finset.Ico 2 n, ((appearedOfSize w k).card : ℚ) =
      ((n-2 : ℕ) : ℚ) := by
    rw [← Nat.cast_sum (Finset.Ico 2 n) (fun k => (appearedOfSize w k).card), sum_appearedOfSize_nonfinal hn]
  simp only [meanAppearedOfSize, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp_rw [hv, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  change ((orderCount n : ℚ) * ((n-2 : ℕ) : ℚ)) / (orderCount n : ℚ) = _
  rw [mul_div_cancel_left₀ _ ho, Nat.cast_sub hn]
  rfl

/-- Normalized nonfinal-merger identity used to eliminate the new top-size
    term in the adjacent-ratio difference. -/
theorem sum_sizeFrequency_nonfinal (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Ico 2 n, (k : ℚ)*sizeFrequency n k = ((n : ℚ)-2)/(n : ℚ) := by
  rw [← sum_mean_nonfinal hn, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Ico.mp hk).1; omega)
  unfold sizeFrequency
  rw [← div_div, mul_div_cancel₀ _ hk']

end Complete

end GuptaSizeExpectation
