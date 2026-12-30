import GuptaPairRelabel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace GuptaEdgeRatios

open MstComponent GuptaOccupancy GuptaDegreeIncrement GuptaSizeExpectation GuptaEdgePairCounting
open GuptaPairRelabel GuptaHarmonicWeight GuptaMeanDegreeScore
open Finset
open scoped BigOperators Classical

variable {n : ℕ}

private theorem complete_edge_card (hn : 1 ≤ n) :
    (Fintype.card (Edge n) : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  classical
  have hct (x : Fin n) : (crossingSet ({x} : Finset (Fin n))).card = n-1 := by
    rw [crossingSet_card, Finset.card_singleton, one_mul]
  have hInc (e : Edge n) : ((Finset.univ : Finset (Fin n)).filter
      (fun x => e ∈ crossingSet ({x} : Finset (Fin n)))).card = 2 := by
    have he : (Finset.univ.filter fun x => e ∈ crossingSet ({x} : Finset (Fin n))) =
        {completeLeft e, completeRight e} := by
      ext x
      have hne : completeLeft e ≠ completeRight e := e.property.ne
      simp only [crossingSet, Finset.mem_filter, Finset.mem_univ, true_and, Crosses,
        Finset.mem_singleton, Finset.mem_insert]
      grind
    rw [he, Finset.card_insert_of_notMem, Finset.card_singleton]
    simpa only [Finset.mem_singleton, completeLeft, completeRight] using e.property.ne
  have hdouble :
      (∑ x : Fin n, (crossingSet ({x} : Finset (Fin n))).card) = 2 * Fintype.card (Edge n) := by
    calc
      _ = ∑ x : Fin n, ∑ e : Edge n, if e ∈ crossingSet ({x} : Finset (Fin n)) then (1 : ℕ) else 0 := by
        simp
      _ = ∑ e : Edge n, ∑ x : Fin n, if e ∈ crossingSet ({x} : Finset (Fin n)) then (1 : ℕ) else 0 :=
        Finset.sum_comm
      _ = _ := by
        simp [Finset.sum_boole, hInc, Nat.mul_comm]
  simp_rw [hct, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Finset.card_univ, Fintype.card_fin] at hdouble
  have hq := congrArg (fun k : ℕ => (k : ℚ)) hdouble
  push_cast [Nat.cast_sub hn] at hq
  linarith

private theorem possible_disjointPairs_card (hn : 4 ≤ n) :
    ((disjointPairs (Finset.univ : Finset (Edge n))).card : ℚ) =
      (n : ℚ) * ((n : ℚ)-1) * ((n : ℚ)-2) * ((n : ℚ)-3) / 4 := by
  have hTotal := congrArg (fun k : ℕ => (k : ℚ))
    (card_adjacent_add_disjoint (Finset.univ : Finset (Edge n)))
  have hBound (m : ℕ) : m ≤ m*m := by
    cases m with
    | zero => rfl
    | succ a => exact Nat.le_mul_self (a+1)
  push_cast [Nat.cast_sub (hBound _)] at hTotal
  rw [possible_adjacentPairs_card] at hTotal
  push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)] at hTotal
  simp only [Finset.card_univ] at hTotal
  rw [complete_edge_card (by omega)] at hTotal
  linear_combination hTotal

private theorem sum_pairs (P : Edge n → Edge n → Prop) :
    ∑ w : WeightOrder n, (((finalEdges w).offDiag.filter fun ef => P ef.1 ef.2).card : ℚ) =
      ∑ ef ∈ (Finset.univ : Finset (Edge n)).offDiag.filter (fun ef => P ef.1 ef.2),
        (bothCount ef.1 ef.2 : ℚ) := by
  classical
  let possibles := (Finset.univ : Finset (Edge n)).offDiag.filter fun ef => P ef.1 ef.2
  have h (w : WeightOrder n) :
    ((finalEdges w).offDiag.filter fun ef => P ef.1 ef.2) =
      possibles.filter fun ef => ef.1 ∈ finalEdges w ∧ ef.2 ∈ finalEdges w := by
    ext ef
    simp only [possibles, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
    tauto
  calc
    _ = ∑ w : WeightOrder n, ∑ ef ∈ possibles,
        if ef.1 ∈ finalEdges w ∧ ef.2 ∈ finalEdges w then (1 : ℚ) else 0 := by
      simp only [Finset.sum_boole, h]
    _ = ∑ ef ∈ possibles, ∑ w : WeightOrder n,
        if ef.1 ∈ finalEdges w ∧ ef.2 ∈ finalEdges w then (1 : ℚ) else 0 := Finset.sum_comm
    _ = _ := by simp only [possibles, bothCount, Finset.sum_boole]

private theorem sum_adjacentPairs (hn : 3 ≤ n) :
    ∑ w : WeightOrder n, ((adjacentPairs (finalEdges w)).card : ℚ) =
      (n : ℚ) * ((n : ℚ)-1) * ((n : ℚ)-2) * (pairCount n 0 2 : ℚ) := by
  classical
  unfold adjacentPairs
  rw [sum_pairs Adjacent]
  have h (ef : Edge n × Edge n) (he : ef ∈ adjacentPairs (Finset.univ : Finset (Edge n))) :
      (bothCount ef.1 ef.2 : ℚ) = (pairCount n 0 2 : ℚ) := by
    obtain ⟨hm,ha⟩ := Finset.mem_filter.mp he
    rw [adjacentPairs_count hn (Finset.mem_offDiag.mp hm).2.2 ha]
  change ∑ ef ∈ adjacentPairs (Finset.univ : Finset (Edge n)), (bothCount ef.1 ef.2 : ℚ) = _
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, possible_adjacentPairs_card]
  push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)]
  rfl

private theorem sum_disjointPairs (hn : 4 ≤ n) :
    ∑ w : WeightOrder n, ((disjointPairs (finalEdges w)).card : ℚ) =
      ((n : ℚ) * ((n : ℚ)-1) * ((n : ℚ)-2) * ((n : ℚ)-3) / 4) * (pairCount n 2 3 : ℚ) := by
  classical
  have hs : ∑ w : WeightOrder n, ((disjointPairs (finalEdges w)).card : ℚ) =
      ∑ ef ∈ disjointPairs (Finset.univ : Finset (Edge n)), (bothCount ef.1 ef.2 : ℚ) := by
    classical
    convert sum_pairs (n := n) (fun e f => ¬ Adjacent e f) using 1
    · apply Finset.sum_congr rfl
      intro w _
      congr 2
      ext ef
      simp [disjointPairs]
    · apply Finset.sum_congr
      · ext ef
        simp [disjointPairs]
      · exact fun _ _ => rfl
  rw [hs]
  have h (ef : Edge n × Edge n) (he : ef ∈ disjointPairs (Finset.univ : Finset (Edge n))) :
      (bothCount ef.1 ef.2 : ℚ) = (pairCount n 2 3 : ℚ) := by
    rw [disjointPairs_count hn (Finset.mem_filter.mp he).2]
  change ∑ ef ∈ disjointPairs (Finset.univ : Finset (Edge n)), (bothCount ef.1 ef.2 : ℚ) = _
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, possible_disjointPairs_card hn]

noncomputable def ratio (n a b : ℕ) : ℚ :=
  (n : ℚ)^2 * (pairCount n a b : ℚ) / (4 * (orderCount n : ℚ))

private theorem orderCount_ne (n : ℕ) : (orderCount n : ℚ) ≠ 0 := by
  let hasOrder : Nonempty (WeightOrder n) := ⟨Fintype.equivFin _⟩
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

private theorem mean_score_bothCount (hn : 3 ≤ n) :
    meanFinalScore n =
      (n : ℚ) * ((n : ℚ)-1) * ((n : ℚ)-2) * (pairCount n 0 2 : ℚ) / (orderCount n : ℚ) := by
  unfold meanFinalScore
  change (∑ w : WeightOrder n, score (finalEdges w)) / _ = _
  simp_rw [score_eq_adjacentPairs]
  rw [sum_adjacentPairs hn]

/-- The exact adjacent-edge ratio of the frozen target in terms of its
finite rank weight. -/
theorem adjacent_ratio (hn : 3 ≤ n) :
    ratio n 0 2 =
      ((n : ℚ) / ((n : ℚ)-2)) *
        (2 - (n : ℚ) * rankWeight n / ((n : ℚ)-1)) := by
  have h := (mean_score_bothCount hn).symm.trans (meanFinalScore_identity (by omega : 2 ≤ n))
  have hn1 : (n : ℚ) - 1 ≠ 0 := by exact sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))
  have hn2 : (n : ℚ) - 2 ≠ 0 := by exact sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 2))
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold ratio
  field_simp [hn1, hn2, orderCount_ne n]
  field_simp [orderCount_ne n] at h
  linear_combination h

private theorem weighted_disjoint_count (hn : 4 ≤ n) :
    ((n : ℚ)*((n : ℚ)-1)*((n : ℚ)-2)*((n : ℚ)-3)/4) *
      (pairCount n 2 3 : ℚ) / (orderCount n : ℚ) =
      ((n : ℚ)-1)*((n : ℚ)-2) -
        (8*((n : ℚ)-1) - 4*(n : ℚ)*rankWeight n) := by
  have hs := sum_total_pairs (n := n) (by omega)
  rw [Finset.sum_add_distrib, sum_adjacentPairs (by omega), sum_disjointPairs hn] at hs
  have ha := (mean_score_bothCount (n := n) (by omega)).symm.trans
    (meanFinalScore_identity (n := n) (by omega))
  field_simp [orderCount_ne n] at ha ⊢
  linear_combination 4 * hs - 4 * ha

/-- The exact disjoint-edge ratio of the frozen target in terms of its
finite rank weight. -/
theorem disjoint_ratio (hn : 4 ≤ n) :
    ratio n 2 3 =
      ((n : ℚ) / ((n : ℚ)-3)) *
        (1 - (4 / ((n : ℚ)-2)) *
          (2 - (n : ℚ) * rankWeight n / ((n : ℚ)-1))) := by
  have h := weighted_disjoint_count hn
  have hn1 : (n : ℚ) - 1 ≠ 0 := by exact sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))
  have hn2 : (n : ℚ) - 2 ≠ 0 := by exact sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 2))
  have hn3 : (n : ℚ) - 3 ≠ 0 := by exact sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 3))
  unfold ratio
  field_simp [hn1, hn2, hn3, orderCount_ne n]
  field_simp [orderCount_ne n] at h
  linear_combination h

theorem ratioIncreases_iff (n a b : ℕ) :
    ratioIncreases n a b ↔ ratio n a b ≤ ratio (n+1) a b := by
  have hPos (k : ℕ) : 0 < (orderCount k : ℚ) :=
    lt_of_le_of_ne (Nat.cast_nonneg _) (orderCount_ne k).symm
  unfold ratioIncreases ratio
  rw [div_le_div_iff₀ (mul_pos (by norm_num) (hPos n))
    (mul_pos (by norm_num) (hPos (n+1)))]
  have hLeft : (n : ℚ)^2 * (pairCount n a b : ℚ) * (4 * (orderCount (n+1) : ℚ)) =
    4 * ((n : ℚ)^2 * (pairCount n a b : ℚ) * (orderCount (n+1) : ℚ)) := by ring
  have hRight : ((n+1 : ℕ) : ℚ)^2 * (pairCount (n+1) a b : ℚ) * (4 * (orderCount n : ℚ)) =
    4 * (((n+1 : ℕ) : ℚ)^2 * (pairCount (n+1) a b : ℚ) * (orderCount n : ℚ)) := by ring
  rw [hLeft, hRight, mul_le_mul_iff_right₀ (by norm_num : 0 < (4 : ℚ))]
  exact_mod_cast Iff.rfl

end GuptaEdgeRatios
