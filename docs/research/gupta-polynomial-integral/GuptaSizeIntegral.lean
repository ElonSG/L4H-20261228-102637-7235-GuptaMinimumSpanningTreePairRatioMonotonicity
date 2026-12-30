import GuptaPolynomialEvaluation
import GuptaRelabel
import GuptaHarmonicWeight

namespace GuptaComponentIntegral

open MstComponent GuptaComponentCount GuptaSizeExpectation GuptaOccupancy GuptaHarmonicWeight
open Finset
open scoped BigOperators Classical

variable {n : ℕ}

theorem crossing_eq (s : Finset (Fin n)) : crossing s = s.card*(n-s.card) := by
  classical
  rw [← crossingSet_card s]
  unfold crossing
  have hs : ((relevant s).filter (crossingEdge (· ∈ s))).toFinset = crossingSet s := by
    ext e
    simp only [List.mem_toFinset, List.mem_filter, relevant, edgeList, Finset.mem_toList,
      Finset.mem_univ, true_and, crossingSet, Finset.mem_filter]
    constructor
    · intro h
      simpa [crossingEdge] using h.2
    · intro h
      have he : crossingEdge (· ∈ s) e = true := by simpa [crossingEdge] using h
      exact ⟨by simp [relevantEdge, he],he⟩
  rw [← hs, List.toFinset_card_of_nodup]
  exact List.filter_sublist.nodup (List.filter_sublist.nodup (Finset.nodup_toList _))

/-- Weight of a component size expressed directly by a fixed-set
connectivity integral in the frozen ambient graph. -/
theorem sizeFrequency_integral {s : Finset (Fin n)} {x y : Fin n}
    (hx : x ∈ s) (hy : y ∉ s) :
    (sizeFrequency n s.card : ℝ) =
      ((n-1).choose s.card : ℝ) *
        ∫ q in (0 : ℝ)..1, q ^ (s.card*(n-s.card)-1) * connectivity x s q := by
  have hCard := Finset.card_pos.mpr ⟨x,hx⟩
  have hn : s.card < n := by
    by_contra h
    have he : s.card = n := by have := Finset.card_le_univ s; simp at this; omega
    apply hy
    have hs := (Finset.card_eq_iff_eq_univ s).mp (by simpa using he)
    simp [hs]
  have hNk : 0 < n := by omega
  have hK : (s.card : ℝ) ≠ 0 := by positivity
  have hN : (n : ℝ) ≠ 0 := by positivity
  rw [sizeFrequency_binomial hx]
  push_cast
  rw [← fixedCount_eq_rooted hx, show
    ((n.choose s.card : ℝ) * (fixedCount s : ℝ)) /
      ((orderCount n : ℝ) * ((n : ℝ)*(s.card : ℝ))) =
    ((n.choose s.card : ℝ)/((n : ℝ)*(s.card : ℝ))) *
      ((fixedCount s : ℝ)/(orderCount n : ℝ)) by ring]
  rw [fixedCount_integral hx hy, crossing_eq]
  push_cast [Nat.cast_sub (Nat.le_of_lt hn)]
  have hc : (n.choose s.card : ℝ) * ((n : ℝ) - s.card) =
      (n : ℝ) * ((n-1).choose s.card : ℝ) := by
    have h := (Nat.choose_mul_succ_eq (n-1) s.card).symm
    rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hNk)] at h
    have h' := congrArg (fun k : ℕ => (k : ℝ)) h
    push_cast [Nat.cast_sub (Nat.le_of_lt hn)] at h'
    linear_combination h'
  field_simp [hK,hN]
  linear_combination (∫ q in (0 : ℝ)..1, q^(s.card*(n-s.card)-1) * connectivity x s q) * hc

end GuptaComponentIntegral
