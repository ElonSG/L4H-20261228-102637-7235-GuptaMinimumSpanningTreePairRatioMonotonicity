import GuptaComponentCount
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Rat.Defs

namespace GuptaSizeExpectation

open MstCut (Reach)
open MstComponent GuptaComponentCount
open MstComponent.OrderCounting (factorial)
open Finset
open scoped BigOperators Classical

variable {n : ℕ}

theorem reach_trans {V : Type*} {R : V → V → Prop} {x y z : V}
    (hx : Reach R x y) (hy : Reach R y z) : Reach R x z := by
  induction hy with
  | start => exact hx
  | step _ edge ih => exact Reach.step ih edge

theorem reach_symm {V : Type*} {R : V → V → Prop}
    (symm : ∀ {x y}, R x y → R y x) {x y : V} (path : Reach R x y) : Reach R y x := by
  induction path with
  | start => exact Reach.start
  | step _ edge ih => exact reach_trans (Reach.step Reach.start (symm edge)) ih

theorem selectedBefore_symm (w : WeightOrder n) (t : ℕ) {x y : Fin n}
    (edge : SelectedBefore (fun e => (w e).val) t x y) :
    SelectedBefore (fun e => (w e).val) t y x := by
  obtain ⟨e, hr, hs, hEnds⟩ := edge
  exact ⟨e, hr, hs, hEnds.elim Or.inr Or.inl⟩

def ever (w : WeightOrder n) (s : Finset (Fin n)) : Prop :=
  ∃ x : Fin n, appears w x (· ∈ s)

/-- A component is independent of the root chosen to name its reachability class. -/
theorem appears_iff_ever {w : WeightOrder n} {s : Finset (Fin n)} {x : Fin n}
    (hx : x ∈ s) : appears w x (· ∈ s) ↔ ever w s := by
  constructor
  · exact fun h => ⟨x, h⟩
  · rintro ⟨y, t, hy⟩
    refine ⟨t, fun v => ?_⟩
    have hPath := (hy x).mp hx
    exact ⟨fun hv => reach_trans (reach_symm (selectedBefore_symm w t) hPath) ((hy v).mp hv),
      fun hv => (hy v).mpr (reach_trans hPath hv)⟩

noncomputable def fixedCount (s : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter fun w : WeightOrder n => ever w s).card

theorem fixedCount_eq_rooted {s : Finset (Fin n)} {x : Fin n} (hx : x ∈ s) :
    fixedCount s = componentOrderCount x (· ∈ s) := by
  unfold fixedCount componentOrderCount
  congr 1
  ext w
  simp only [mem_filter, mem_univ, true_and]
  exact (appears_iff_ever hx).symm

noncomputable def setsOfSize (n k : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powersetCard k

noncomputable def appearedOfSize (w : WeightOrder n) (k : ℕ) : Finset (Finset (Fin n)) :=
  (setsOfSize n k).filter (ever w)

/-- The order sum counts each component once per order, irrespective of how
many thresholds it persists through or how many roots it has. -/
theorem sum_appearedOfSize (n k : ℕ) :
    ∑ w : WeightOrder n, (appearedOfSize w k).card = ∑ s ∈ setsOfSize n k, fixedCount s := by
  calc
    _ = ∑ w : WeightOrder n, ∑ s ∈ setsOfSize n k, if ever w s then (1 : ℕ) else 0 := by
      simp only [appearedOfSize, Finset.sum_boole, Nat.cast_id]
    _ = ∑ s ∈ setsOfSize n k, ∑ w : WeightOrder n, if ever w s then (1 : ℕ) else 0 :=
      Finset.sum_comm
    _ = _ := by simp only [fixedCount, Finset.sum_boole, Nat.cast_id]

/-- Uniform expectation under the frozen `WeightOrder` sample space. -/
noncomputable def meanAppearedOfSize (n k : ℕ) : ℚ :=
  (∑ w : WeightOrder n, ((appearedOfSize w k).card : ℚ)) / (orderCount n : ℚ)

theorem meanAppearedOfSize_eq_fixed (n k : ℕ) :
    meanAppearedOfSize n k = ∑ s ∈ setsOfSize n k, (fixedCount s : ℚ) / (orderCount n : ℚ) := by
  unfold meanAppearedOfSize
  rw [← Nat.cast_sum (Finset.univ : Finset (WeightOrder n)) (fun w => (appearedOfSize w k).card),
    sum_appearedOfSize, Nat.cast_sum, Finset.sum_div]

/-- The normalization in the discussion's definition of `f(n,k)`. -/
noncomputable def sizeFrequency (n k : ℕ) : ℚ := meanAppearedOfSize n k / ((n : ℚ) * (k : ℚ))

theorem sizeFrequency_eq_fixed (n k : ℕ) :
    sizeFrequency n k = ∑ s ∈ setsOfSize n k,
      (fixedCount s : ℚ) / ((orderCount n : ℚ) * ((n : ℚ) * (k : ℚ))) := by
  rw [sizeFrequency, meanAppearedOfSize_eq_fixed, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  rw [div_div]

theorem fixedCount_formula {s : Finset (Fin n)} {x y : Fin n} (hx : x ∈ s) (hy : y ∉ s) :
    let full := edgeList n
    let relevant := full.filter (relevantEdge (· ∈ s))
    let crossing := crossingEdge (· ∈ s)
    fixedCount s * factorial relevant.length =
      (∑ es ∈ (internalEdges (· ∈ s)).powerset.filter (connected x (· ∈ s)),
        factorial es.card * (relevant.filter crossing).length *
          factorial (relevant.length - es.card - 1)) * factorial full.length := by
  simpa only [fixedCount_eq_rooted hx] using componentOrderCount_formula hx hy

end GuptaSizeExpectation
