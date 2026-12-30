import GuptaSizeExpectation
import GuptaBetaDifference
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Sum

namespace GuptaComponentIntegral

open MstComponent GuptaComponentCount GuptaSizeExpectation
open GuptaBetaDifference
open Finset
open scoped BigOperators Classical

variable {n : ℕ}

private theorem factorial_eq (k : ℕ) : MstComponent.OrderCounting.factorial k = k.factorial := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [MstComponent.OrderCounting.factorial, Nat.factorial_succ, ih]

private theorem sample_count (n : ℕ) :
    orderCount n = (edgeList n).length.factorial := by
  rw [orderCount, Fintype.card_equiv (Fintype.equivFin (_root_.CompleteEdge n))]
  simp [edgeList]

noncomputable def connectedSets (x : Fin n) (s : Finset (Fin n)) :=
  (internalEdges (· ∈ s)).powerset.filter (connected x (· ∈ s))

noncomputable def relevant (s : Finset (Fin n)) :=
  (edgeList n).filter (relevantEdge (· ∈ s))

noncomputable def crossing (s : Finset (Fin n)) :=
  ((relevant s).filter (crossingEdge (· ∈ s))).length

private theorem crossing_pos {s : Finset (Fin n)} {x y : Fin n}
    (hx : x ∈ s) (hy : y ∉ s) :
    0 < crossing s := by
  obtain ⟨e,he⟩ := complete_crossing_exists hx hy
  have hc : crossingEdge (· ∈ s) e = true := by simpa [crossingEdge] using he
  have hm : e ∈ (relevant s).filter (crossingEdge (· ∈ s)) := by
    simp [relevant, relevantEdge, edgeList, hc]
  exact List.length_pos_of_mem hm

private theorem beta_of_nats (a b : ℕ) :
    ProbabilityTheory.beta ((a : ℝ)+1) ((b : ℝ)+1) =
      (a.factorial : ℝ) * b.factorial / ((a+b+1).factorial : ℝ) := by
  unfold ProbabilityTheory.beta
  rw [Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
    show (a : ℝ)+1+((b : ℝ)+1) = ((a+b+1 : ℕ) : ℝ)+1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial]

theorem integral_monomial (a b : ℕ) :
    (∫ q in (0 : ℝ)..1, q^a * (1-q)^b) =
      (a.factorial : ℝ) * b.factorial / ((a+b+1).factorial : ℝ) := by
  have h := integral_density (a := (a : ℝ)+1) (b := (b : ℝ)+1) (by positivity) (by positivity)
  simpa [density, Real.rpow_natCast, beta_of_nats] using h

/-- Connected-spanning subgraph reliability polynomial with absence
parameter q, on the fixed vertex set in the frozen count. -/
noncomputable def connectivity (x : Fin n) (s : Finset (Fin n)) (q : ℝ) : ℝ :=
  ∑ es ∈ connectedSets x s, q ^ ((internalEdges (· ∈ s)).card-es.card) * (1-q)^es.card

theorem relevant_length (s : Finset (Fin n)) :
    (relevant s).length = (internalEdges (· ∈ s)).card + crossing s := by
  classical
  have hd : (relevant s).Nodup := List.filter_sublist.nodup (Finset.nodup_toList _)
  have he : ((relevant s).filter (fun e => !(crossingEdge (· ∈ s) e))).toFinset =
      internalEdges (· ∈ s) := by
    ext e
    have hNo (hi : e ∈ internalEdges (· ∈ s)) : crossingEdge (· ∈ s) e = false := by
      have hm : (fun x => x ∈ s) (completeLeft e) ∧ (fun x => x ∈ s) (completeRight e) := by
        simpa only [internalEdges, Finset.mem_filter, Finset.mem_univ, true_and] using hi
      obtain ⟨hl,hr⟩ := hm
      simp [crossingEdge, Crosses, hl, hr]
    constructor
    · intro hm
      obtain ⟨hr,hc⟩ := List.mem_filter.mp (List.mem_toFinset.mp hm)
      have hc' : crossingEdge (· ∈ s) e = false := by simpa using hc
      have hrel := (List.mem_filter.mp hr).2
      simpa [relevantEdge, hc'] using hrel
    · intro hi
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨
        List.mem_filter.mpr ⟨Finset.mem_toList.mpr (Finset.mem_univ _),by simp [relevantEdge, hi]⟩,
        by simp [hNo hi]⟩)
  rw [← he, List.toFinset_card_of_nodup (List.filter_sublist.nodup hd)]
  unfold crossing
  exact ((relevant s).length_eq_length_filter_add (crossingEdge (· ∈ s))).trans
    (Nat.add_comm _ _)

/-- The local factorial count equals the connectivity polynomial integrated
against the first-crossing-edge density. -/
theorem fixedCount_integral {s : Finset (Fin n)} {x y : Fin n} (hx : x ∈ s) (hy : y ∉ s) :
    (fixedCount s : ℝ) / (orderCount n : ℝ) =
      (crossing s : ℝ) * ∫ q in (0 : ℝ)..1, q ^ (crossing s-1) * connectivity x s q := by
  classical
  have h := fixedCount_formula hx hy
  change fixedCount s * MstComponent.OrderCounting.factorial (relevant s).length =
    (∑ es ∈ connectedSets x s, MstComponent.OrderCounting.factorial es.card * crossing s *
      MstComponent.OrderCounting.factorial ((relevant s).length-es.card-1)) *
      MstComponent.OrderCounting.factorial (edgeList n).length at h
  simp_rw [factorial_eq] at h
  have hq := congrArg (fun k : ℕ => (k : ℝ)) h
  push_cast at hq
  have hl := relevant_length s
  have hb := crossing_pos hx hy
  have hSummand (es : Finset (MstComponent.CompleteEdge n)) (he : es ∈ connectedSets x s) :
      (∫ q in (0 : ℝ)..1, q^(crossing s-1) *
        (q^((internalEdges (· ∈ s)).card-es.card) * (1-q)^es.card)) =
      ((relevant s).length-es.card-1).factorial * (es.card.factorial : ℝ) /
        (relevant s).length.factorial := by
    have hc : es.card ≤ (internalEdges (· ∈ s)).card :=
      Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp he).1)
    have heq : crossing s-1+((internalEdges (· ∈ s)).card-es.card) =
        (relevant s).length-es.card-1 := by omega
    simp_rw [← mul_assoc, ← pow_add, heq, integral_monomial]
    rw [show (relevant s).length-es.card-1+es.card+1 = (relevant s).length by omega]
  simp_rw [connectivity, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    Continuous.intervalIntegrable (by fun_prop) _ _), Finset.sum_congr rfl hSummand]
  rw [sample_count, Finset.mul_sum]
  have hN : ((edgeList n).length.factorial : ℝ) ≠ 0 := by positivity
  have hR : ((relevant s).length.factorial : ℝ) ≠ 0 := by positivity
  have hAlgebra :
      (∑ es ∈ connectedSets x s, (crossing s : ℝ) *
        (((relevant s).length-es.card-1).factorial * (es.card.factorial : ℝ) /
          (relevant s).length.factorial)) =
      (∑ es ∈ connectedSets x s, (es.card.factorial : ℝ) * crossing s *
        ((relevant s).length-es.card-1).factorial) / (relevant s).length.factorial := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro es _
    ring
  rw [hAlgebra]
  field_simp [hN, hR]
  linear_combination hq

end GuptaComponentIntegral
