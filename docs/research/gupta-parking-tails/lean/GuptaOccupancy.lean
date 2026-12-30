import FiniteRankHazard
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace GuptaOccupancy

open FiniteRankHazard
open MstComponent
open Finset
open scoped BigOperators Classical

variable {n : ℕ}

abbrev Edge n := MstComponent.CompleteEdge n
abbrev Rank n := Fin (Fintype.card (Edge n))

def prefixRelation (edges : Finset (Edge n)) (x y : Fin n) : Prop :=
  ∃ e ∈ edges, (completeLeft e = x ∧ completeRight e = y) ∨
      (completeLeft e = y ∧ completeRight e = x)

theorem prefixRelation_eq (w : WeightOrder n) (i : ℕ) :
    prefixRelation (prefixEdges w i) = Before completeLeft completeRight (fun e => (w e).val) i := by
  funext x y
  apply propext
  simp only [prefixRelation, prefixEdges, Finset.mem_filter, Finset.mem_univ, true_and, BeforeValue]

noncomputable def crossingSet (s : Finset (Fin n)) : Finset (Edge n) :=
  Finset.univ.filter (Crosses completeLeft completeRight (· ∈ s))

noncomputable def presentCount (s : Finset (Fin n)) (x : Fin n) (i : Rank n) : ℕ :=
  countPrefix i.val (fun edges => IsComponent (prefixRelation edges) x (· ∈ s))

noncomputable def deathCount (s : Finset (Fin n)) (x : Fin n) (i : Rank n) : ℕ :=
  (Finset.univ.filter fun w : WeightOrder n =>
    IsComponent (prefixRelation (prefixEdges w i.val)) x (· ∈ s) ∧ w.symm i ∈ crossingSet s).card

theorem deathCount_hazard (s : Finset (Fin n)) {x : Fin n} (hx : x ∈ s) (i : Rank n) :
    deathCount s x i * (Fintype.card (Edge n) - i.val) = (crossingSet s).card * presentCount s x i := by
  apply crossing_hazard i (fun edges => IsComponent (prefixRelation edges) x (· ∈ s))
  intro w h e he
  rw [prefixRelation_eq] at h
  exact ((component_at_rank_iff completeLeft completeRight (fun e => (w e).val) hx i.val).mp h).2
    e (Finset.mem_filter.mp he).2

private theorem component_implies_appears {s : Finset (Fin n)} {x : Fin n}
    {w : WeightOrder n} {i : Rank n}
    (h : IsComponent (prefixRelation (prefixEdges w i.val)) x (· ∈ s)) :
    GuptaComponentCount.appears w x (· ∈ s) := by
  rw [prefixRelation_eq] at h
  exact ⟨i.val,fun v => (h v).trans (prefix_reachability_agrees _ i.val x v).symm⟩

private theorem dies_once {s : Finset (Fin n)} {x y : Fin n} (hx : x ∈ s) (hy : y ∉ s)
    (w : WeightOrder n) : GuptaComponentCount.appears w x (· ∈ s) ↔
      ∃! i : Rank n, IsComponent (prefixRelation (prefixEdges w i.val)) x (· ∈ s) ∧
        w.symm i ∈ crossingSet s := by
  classical
  let ranks := fun e : Edge n => (w e).val
  have hEquiv (i : Rank n) :
      IsComponent (prefixRelation (prefixEdges w i.val)) x (· ∈ s) ∧ w.symm i ∈ crossingSet s ↔
      FirstBoundary completeLeft completeRight ranks (· ∈ s) (w.symm i) ∧
        InternallyConnected (Before completeLeft completeRight ranks i.val) x (· ∈ s) := by
    rw [prefixRelation_eq, component_at_rank_iff completeLeft completeRight ranks hx]
    simp only [crossingSet, Finset.mem_filter, Finset.mem_univ, true_and, FirstBoundary, ranks,
      Equiv.apply_symm_apply]
    tauto
  constructor
  · rintro ⟨t,ht⟩
    have hOld : IsComponent (Before completeLeft completeRight ranks t) x (· ∈ s) :=
      fun v => (ht v).trans (prefix_reachability_agrees ranks t x v)
    obtain ⟨edge,hFirst,hConn⟩ := (complete_component_appearance ranks hx hy).mp ⟨t,hOld⟩
    refine ⟨w edge,(hEquiv _).mpr ⟨by simpa using hFirst,hConn⟩,?_⟩
    intro i hi
    have hf := ((hEquiv i).mp hi).1
    apply Fin.le_antisymm
    · simpa [ranks] using hf.2 edge hFirst.1
    · simpa [ranks] using hFirst.2 (w.symm i) hf.1
  · rintro ⟨i,hi,_⟩
    exact component_implies_appears hi.1

/-- A proper component has one departure in each order in which it appears. -/
theorem sum_deathCount {s : Finset (Fin n)} {x y : Fin n} (hx : x ∈ s) (hy : y ∉ s) :
    ∑ i : Rank n, deathCount s x i = GuptaComponentCount.componentOrderCount x (· ∈ s) := by
  classical
  let dies (w : WeightOrder n) (i : Rank n) :=
    IsComponent (prefixRelation (prefixEdges w i.val)) x (· ∈ s) ∧ w.symm i ∈ crossingSet s
  calc
    _ = ∑ i : Rank n, ∑ w : WeightOrder n, if dies w i then (1 : ℕ) else 0 := by
      unfold deathCount
      simp only [dies, Finset.sum_boole, Nat.cast_id]
    _ = ∑ w : WeightOrder n, if GuptaComponentCount.appears w x (· ∈ s) then (1 : ℕ) else 0 := ?_
    _ = _ := by
      simp only [GuptaComponentCount.componentOrderCount, Finset.sum_boole, Nat.cast_id]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : GuptaComponentCount.appears w x (· ∈ s)
  · obtain ⟨i,hi,hUnique⟩ := (dies_once hx hy w).mp h
    rw [ite_eq_left h, Finset.sum_eq_single i]
    · exact ite_eq_left hi
    · intro j _ hj
      exact ite_eq_right (fun hd => hj (hUnique j hd))
    · simp
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro i _
    exact ite_eq_right (fun hd => h (component_implies_appears hd.1))

/-- Expected cumulative time spent as one fixed component if the spacing
after rank `i` is replaced by the reciprocal of the remaining number of edges.
The equation is stated with its natural number normalizers cleared. -/
theorem harmonicOccupancy {s : Finset (Fin n)} {x y : Fin n} (hx : x ∈ s) (hy : y ∉ s) :
    ((crossingSet s).card : ℚ) *
      (∑ i : Rank n, (presentCount s x i : ℚ) / ((Fintype.card (Edge n) - i.val : ℕ) : ℚ)) =
       (GuptaComponentCount.componentOrderCount x (· ∈ s) : ℚ) := by
  rw [Finset.mul_sum, ← sum_deathCount hx hy, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hp : ((Fintype.card (Edge n) - i.val : ℕ) : ℚ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (by have := i.isLt; omega)
  have hc := congrArg (fun k : ℕ => (k : ℚ)) (deathCount_hazard s hx i)
  push_cast at hc
  apply (eq_div_iff hp).mpr at hc
  rw [← mul_div_assoc, ← hc]

end GuptaOccupancy
