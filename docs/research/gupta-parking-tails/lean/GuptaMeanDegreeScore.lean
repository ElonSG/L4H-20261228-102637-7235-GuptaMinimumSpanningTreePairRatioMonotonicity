import GuptaDeficit
import Mathlib.Algebra.BigOperators.Intervals

namespace GuptaMeanDegreeScore

open MstComponent GuptaSizeExpectation GuptaOccupancy GuptaDegreeIncrement
open GuptaOrderedPrefixReward (SamePrefix prefixClass weighted_next)
open GuptaBlockDegree (accepted_iff_distinct)
open GuptaHarmonicWeight
open GuptaDeficit
open Finset
open scoped BigOperators Classical

variable {n : ℕ}

private noncomputable def components (w : WeightOrder n) (t : ℕ) : ℚ :=
  ((partition (earlier w t)).card : ℚ)

private noncomputable def potential (w : WeightOrder n) (t : ℕ) : ℚ :=
  -8 * components w t - score (acceptedPrefix w t)

private theorem potential_succ (w : WeightOrder n) (i : Rank n) :
    potential w (i.val+1) - potential w i.val = deficit w i (w.symm i) := by
  classical
  unfold potential components deficit separated
  have hd := partition_card_add (R := earlier w i.val)
    (earlier_symm w i.val) (completeLeft (w.symm i)) (completeRight (w.symm i))
  rw [← earlier_succ w i] at hd
  have hq := congrArg (fun k : ℕ => (k : ℚ)) hd
  rw [Nat.cast_add] at hq
  have hscore := score_succ w i
  by_cases h : block (earlier w i.val) (completeLeft (w.symm i)) =
      block (earlier w i.val) (completeRight (w.symm i))
  · have ha : ¬ Accepted w (w.symm i) := fun g => (accepted_iff_distinct w i).mp g h
    have hr : score (acceptedPrefix w (i.val+1)) = score (acceptedPrefix w i.val) := by
      rw [acceptedPrefix_succ, ite_eq_right ha]
    simp only [h, ite_true, Nat.cast_zero, add_zero] at hq
    rw [ite_eq_right (not_not.mpr h), hq, hr, sub_self]
  · simp only [h, ite_false, Nat.cast_one] at hq
    rw [ite_eq_left h]
    linarith

private theorem deficit_eq_of_samePrefix {u w : WeightOrder n} {i : Rank n}
    (h : SamePrefix i u w) (e : Edge n) : deficit w i e = deficit u i e := by
  unfold deficit separated
  simp only [earlier, earlier_eq_of_samePrefix h, edgeReward_eq_of_samePrefix h]
  split_ifs <;> rfl

private noncomputable def scaledComponents (w : WeightOrder n) (i : Rank n) : ℚ :=
  4 * (n : ℚ) * (components w i.val - 1) / ((Fintype.card (Edge n) - i.val : ℕ) : ℚ)

theorem sum_class_deficit (u : WeightOrder n) (i : Rank n) :
    ∑ w ∈ prefixClass u i, deficit w i (w.symm i) =
      ∑ w ∈ prefixClass u i, scaledComponents w i := by
  classical
  have hw :
      ∑ w ∈ prefixClass u i, deficit w i (w.symm i) =
        ∑ w ∈ prefixClass u i, deficit u i (w.symm i) := by
    exact Finset.sum_congr rfl (fun w hw => deficit_eq_of_samePrefix (Finset.mem_filter.mp hw).2 _)
  have hc :
      ∑ w ∈ prefixClass u i, scaledComponents w i =
        ((prefixClass u i).card : ℚ) * scaledComponents u i := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro w hw
    unfold scaledComponents components
    simp only [earlier, earlier_eq_of_samePrefix (Finset.mem_filter.mp hw).2]
  rw [hw, hc, scaledComponents, ← mul_div_assoc, eq_div_iff]
  · rw [mul_comm]
    exact (weighted_next u i (deficit u i)).trans (congrArg
      (fun q : ℚ => ((prefixClass u i).card : ℚ) * q) (total_deficit u i))
  · exact Nat.cast_ne_zero.mpr (by have := i.isLt; omega)

private def prefixKey (i : Rank n) (w : WeightOrder n) : Fin i.val → Edge n :=
  fun j => w.symm ⟨j.val,lt_trans j.isLt i.isLt⟩

private theorem prefixKey_iff (i : Rank n) (u w : WeightOrder n) :
    prefixKey i w = prefixKey i u ↔ SamePrefix i u w := by
  constructor
  · intro h j hj
    exact congrFun h ⟨j.val,hj⟩
  · intro h
    funext j
    exact h ⟨j.val,lt_trans j.isLt i.isLt⟩ j.isLt

private theorem sum_deficit_at_rank (i : Rank n) :
    ∑ w : WeightOrder n, deficit w i (w.symm i) =
      ∑ w : WeightOrder n, scaledComponents w i := by
  classical
  let all : Finset (WeightOrder n) := Finset.univ
  let keys := all.image (prefixKey i)
  have hmaps (w : WeightOrder n) (hw : w ∈ all) : prefixKey i w ∈ keys :=
    Finset.mem_image_of_mem _ hw
  change (∑ w ∈ all, deficit w i (w.symm i)) = ∑ w ∈ all, scaledComponents w i
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← Finset.sum_fiberwise_of_maps_to hmaps (fun w => scaledComponents w i)]
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hk
  have hp : (all.filter fun w => prefixKey i w = prefixKey i u) = prefixClass u i := by
    ext w
    simp only [all, prefixClass, Finset.mem_filter, Finset.mem_univ, true_and]
    exact prefixKey_iff i u w
  rw [hp, sum_class_deficit]

private theorem components_zero (w : WeightOrder n) : components w 0 = (n : ℚ) := by
  unfold components partition
  rw [Finset.card_image_of_injective]
  · simp
  · intro x y h
    simpa only [block_zero, Finset.singleton_inj] using h

private theorem components_final (hn : 0 < n) (w : WeightOrder n) :
    components w (Fintype.card (Edge n)) = 1 := by
  have h : partition (earlier w (Fintype.card (Edge n))) = {Finset.univ} := by
    ext s
    simp only [mem_partition, Finset.mem_singleton, block_final]
    exact ⟨fun h => h.choose_spec.symm, fun h => ⟨⟨0,hn⟩,h.symm⟩⟩
  simp [components, h]

private theorem sum_actual_deficit (hn : 0 < n) (w : WeightOrder n) :
    ∑ i : Rank n, deficit w i (w.symm i) =
      8 * ((n : ℚ) - 1) - score (acceptedPrefix w (Fintype.card (Edge n))) := by
  have h0 : score (acceptedPrefix w 0) = 0 := by simp [score, acceptedPrefix, degree]
  simp_rw [← potential_succ]
  rw [Fin.sum_univ_eq_sum_range (fun t => potential w (t+1) - potential w t), Finset.sum_range_sub]
  rw [potential, potential, components_zero, components_final hn, h0]
  ring

private theorem sum_scaled_components (w : WeightOrder n) :
    ∑ i : Rank n, scaledComponents w i = 4 * (n : ℚ) * harmonicOrderWeight w := by
  unfold scaledComponents harmonicOrderWeight components
  simp_rw [Finset.mul_sum, mul_div_assoc]

noncomputable def meanFinalScore (n : ℕ) : ℚ :=
  (∑ w : WeightOrder n, score (acceptedPrefix w (Fintype.card (Edge n)))) / (orderCount n : ℚ)

/-- Finite, frozen-order version of the degree-score identity behind
Gupta's Proposition D1. -/
theorem meanFinalScore_identity (hn : 2 ≤ n) :
    meanFinalScore n = 8 * ((n : ℚ) - 1) - 4 * (n : ℚ) * rankWeight n := by
  classical
  have hEq :
      (∑ w : WeightOrder n, ∑ i : Rank n, deficit w i (w.symm i)) =
        ∑ w : WeightOrder n, ∑ i : Rank n, scaledComponents w i := by
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun i _ => sum_deficit_at_rank i), Finset.sum_comm]
  simp_rw [sum_actual_deficit (by omega : 0 < n), sum_scaled_components] at hEq
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    ← Finset.mul_sum] at hEq
  change (orderCount n : ℚ) * _ - _ = _ at hEq
  let hasOrder : Nonempty (WeightOrder n) := ⟨Fintype.equivFin _⟩
  have ho : (orderCount n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← meanHarmonicOrderWeight_eq_rankWeight hn, meanFinalScore, meanHarmonicOrderWeight,
    eq_sub_iff_add_eq, ← mul_div_assoc, ← add_div, div_eq_iff ho]
  linarith

end GuptaMeanDegreeScore
