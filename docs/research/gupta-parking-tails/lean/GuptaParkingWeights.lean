import GuptaParkingSplit
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

namespace GuptaParkingStop

open Finset
open scoped BigOperators Classical

variable {V W : Type*} [Fintype V] [Fintype W]

def fullParking {n : ℕ} (requests : V → Fin n) (k : ℕ) : Prop :=
  parkingOn (fun v => (requests v).val) Finset.univ k

theorem fullParking_bound {n k : ℕ} {requests : V → Fin n}
    (hc : Fintype.card V = k-1) (h : fullParking requests k) (v : V) :
    (requests v).val < k-1 := by
  have hV : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hCount := h (k-1) (by omega) (by omega)
  have hs : Finset.univ.filter (fun v => (requests v).val < k-1) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa [hc] using hCount)
  have hm : v ∈ Finset.univ.filter (fun v => (requests v).val < k-1) := hs.symm ▸ Finset.mem_univ v
  exact (Finset.mem_filter.mp hm).2

omit [Fintype V] in
theorem parking_subtype_iff {n : ℕ} (requests : V → Fin n) (s : Finset V) (k : ℕ) :
    parkingOn (fun v => (requests v).val) s k ↔
      fullParking (fun v : s => requests v.val) k := by
  classical
  have hcard (j : ℕ) : (s.filter fun v => (requests v).val < j).card =
      (Finset.univ.filter fun v : s => (requests v.val).val < j).card := by
    symm
    apply Finset.card_bij (fun v _ => v.val)
    · intro v hv
      exact Finset.mem_filter.mpr ⟨v.property,(Finset.mem_filter.mp hv).2⟩
    · exact fun _ _ _ _ eq => Subtype.ext eq
    · intro v hv
      obtain ⟨hs,hr⟩ := Finset.mem_filter.mp hv
      exact ⟨⟨v,hs⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩,rfl⟩
  unfold fullParking parkingOn
  simp_rw [hcard]

theorem fullParking_relabel {n k : ℕ} (e : V ≃ W) (f : W → Fin n) :
    fullParking (f ∘ e) k ↔ fullParking f k := by
  classical
  have hcard (j : ℕ) : (Finset.univ.filter fun v : V => ((f ∘ e) v).val < j).card =
      (Finset.univ.filter fun w : W => (f w).val < j).card := by
    apply Finset.card_bij (fun v _ => e v)
    · intro v hv
      simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply] using hv
    · exact fun _ _ _ _ h => e.injective h
    · intro w hw
      exact ⟨e.symm w, by simpa [Function.comp_def] using hw,e.apply_symm_apply w⟩
  unfold fullParking parkingOn
  simp_rw [hcard]

/-- Geometric first-success mass for a zero-based request. -/
def regularMass (q : ℝ) (j : ℕ) : ℝ := (1-q)*q^j

/-- A finite representation of all first-success times: the last position
also absorbs any requests that would wait longer. -/
def truncatedMass (n : ℕ) (q : ℝ) (j : ℕ) : ℝ :=
  if j+1 < n then regularMass q j else q^j

private theorem mass_as_difference (n : ℕ) (q : ℝ) (j : ℕ) :
    truncatedMass n q j = q^j - if j+1 < n then q^(j+1) else 0 := by
  unfold truncatedMass regularMass
  by_cases h : j+1 < n
  · simp only [h,ite_true,pow_succ]
    ring
  · simp [h]

theorem tail_sum_Ico (n k : ℕ) (q : ℝ) (hk : k < n) :
    ∑ j ∈ Finset.Ico k n, truncatedMass n q j = q^k := by
  have hN : n-1+1 = n := Nat.sub_add_cancel (by omega)
  let f (j : ℕ) := truncatedMass n q j
  have hs := Finset.sum_Ico_succ_top (a := k) (b := n-1) (by omega : k ≤ n-1) f
  rw [hN] at hs
  change (∑ j ∈ Finset.Ico k n, f j) = _
  rw [hs]
  have he : ∑ j ∈ Finset.Ico k (n-1), f j = q^k-q^(n-1) := by
    calc
      _ = ∑ j ∈ Finset.Ico k (n-1), -(q^(j+1)-q^j) := by
        apply Finset.sum_congr rfl
        intro j hj
        unfold f
        rw [mass_as_difference, ite_eq_left (by have := (Finset.mem_Ico.mp hj).2; omega)]
        ring
      _ = _ := by
        rw [Finset.sum_neg_distrib, Finset.sum_Ico_sub (fun j => q^j) (by omega)]
        ring
  rw [he]
  unfold f truncatedMass
  rw [ite_eq_right (by omega)]
  ring

theorem tail_mass (n k : ℕ) (q : ℝ) (hk : k < n) :
    (∑ j : Fin n, if k ≤ j.val then truncatedMass n q j.val else 0) = q^k := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if k ≤ j then truncatedMass n q j else 0),
    ← Finset.sum_filter]
  rw [show ((Finset.range n).filter fun j => k ≤ j) = Finset.Ico k n by ext j; simp [and_comm]]
  exact tail_sum_Ico n k q hk

noncomputable def parkingPolynomial (k : ℕ) (q : ℝ) : ℝ :=
  ∑ f : Fin (k-1) → Fin k, if fullParking f k then ∏ v, regularMass q (f v).val else 0

theorem parkingPolynomial_index [DecidableEq V] {k : ℕ} (hc : Fintype.card V = k-1) (q : ℝ) :
    (∑ f : V → Fin k, if fullParking f k then ∏ v, regularMass q (f v).val else 0) =
      parkingPolynomial k q := by
  classical
  let e := (Fintype.equivFin V).trans (finCongr hc)
  let ee : (V → Fin k) ≃ (Fin (k-1) → Fin k) := Equiv.arrowCongr e (Equiv.refl _)
  unfold parkingPolynomial
  apply Fintype.sum_equiv ee
  intro f
  change (if fullParking f k then ∏ v, regularMass q (f v).val else 0) =
    (if fullParking (f ∘ e.symm) k then ∏ v, regularMass q ((f ∘ e.symm) v).val else 0)
  rw [fullParking_relabel e.symm f]
  split_ifs with hp
  · exact Fintype.prod_equiv e (fun v => regularMass q (f v).val)
      (fun v => regularMass q ((f ∘ e.symm) v).val) (fun v => by simp)
  · rfl

theorem parkingPolynomial_in_ambient [DecidableEq V] {n k : ℕ} (hkn : k ≤ n)
    (hc : Fintype.card V = k-1) (q : ℝ) :
    (∑ f : V → Fin n, if fullParking f k then ∏ v, truncatedMass n q (f v).val else 0) =
      parkingPolynomial k q := by
  classical
  rw [← parkingPolynomial_index (V := V) hc q]
  simp_rw [← Finset.sum_filter]
  symm
  let move (f : V → Fin k) (v : V) := Fin.castLE hkn (f v)
  apply Finset.sum_bij (fun f _ => move f)
  · intro f hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hf).2⟩
  · intro f _ g _ h
    funext v
    exact Fin.castLE_injective _ (congrFun h v)
  · intro f hf
    have hP := (Finset.mem_filter.mp hf).2
    let r (v : V) : Fin k := ⟨(f v).val, by have := fullParking_bound hc hP v; omega⟩
    have he : move r = f := funext fun v => Fin.ext rfl
    exact ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hP⟩,he⟩
  · intro f hf
    apply Finset.prod_congr rfl
    intro v _
    have hV := fullParking_bound hc (Finset.mem_filter.mp hf).2 v
    change regularMass q (f v).val = truncatedMass n q (f v).val
    exact (ite_eq_left (show (f v).val+1 < n by omega)).symm

end GuptaParkingStop
