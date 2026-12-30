import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find
import Lean.Elab.Tactic.Omega

namespace GuptaParkingStop

open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

noncomputable def reached (requests : V → ℕ) (j : ℕ) : Finset V :=
  Finset.univ.filter fun v => requests v < j

private theorem exists_stop (requests : V → ℕ) :
    ∃ j : ℕ, 0 < j ∧ (reached requests j).card < j := by
  refine ⟨Fintype.card V + 1, by omega, ?_⟩
  have h := Finset.card_le_univ (reached requests (Fintype.card V + 1))
  omega

noncomputable def stop (requests : V → ℕ) : ℕ :=
  Nat.find (exists_stop requests)

theorem stop_pos (requests : V → ℕ) : 0 < stop requests :=
  (Nat.find_spec (exists_stop requests)).1

theorem stop_le (requests : V → ℕ) : stop requests ≤ Fintype.card V+1 := by
  apply Nat.find_min'
  have h := Finset.card_le_univ (reached requests (Fintype.card V+1))
  omega

theorem before_stop (requests : V → ℕ) {j : ℕ} (hj : 0 < j) (hstop : j < stop requests) :
    j ≤ (reached requests j).card := by
  exact Nat.le_of_not_gt (fun h => Nat.find_min (exists_stop requests) hstop ⟨hj,h⟩)

private theorem reached_mono (requests : V → ℕ) {i j : ℕ} (h : i ≤ j) :
    reached requests i ⊆ reached requests j := by
  intro v hv
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hv).2.trans_le h⟩

/-- The first exhausted step has exactly one fewer discovered requests
than its index. A later request has index at least the exhausted step. -/
theorem reached_stop_card (requests : V → ℕ) :
    (reached requests (stop requests)).card = stop requests-1 := by
  have hp := stop_pos requests
  have hlt : (reached requests (stop requests)).card < stop requests :=
    (Nat.find_spec (exists_stop requests)).2
  by_cases he : stop requests = 1
  · omega
  · have hbefore := before_stop requests (show 0 < stop requests-1 by omega)
      (show stop requests-1 < stop requests by omega)
    have hMono := Finset.card_le_card (reached_mono requests (Nat.sub_le (stop requests) 1))
    omega

/-- The order-statistic parking condition on a specified set of requests. -/
def parkingOn (requests : V → ℕ) (s : Finset V) (k : ℕ) : Prop :=
  ∀ j : ℕ, 0 < j → j < k → j ≤ (s.filter fun v => requests v < j).card

/-- A finite stopping-step decomposition of request vectors. The requests
inside the stopped set satisfy the smaller parking condition, and every
request outside the set has threshold at least the stopping step. -/
theorem stop_classification (requests : V → ℕ) {s : Finset V} {k : ℕ} (hk : 0 < k) :
    (stop requests = k ∧ reached requests k = s) ↔
      s.card = k-1 ∧ parkingOn requests s k ∧ ∀ v ∉ s, k ≤ requests v := by
  classical
  constructor
  · rintro ⟨hstop,rfl⟩
    have hc := reached_stop_card requests
    rw [hstop] at hc
    refine ⟨hc, ?_, ?_⟩
    · intro j hj hjk
      have hEq : ((reached requests k).filter fun v => requests v < j) = reached requests j := by
        ext v
        simp only [reached,Finset.mem_filter,Finset.mem_univ,true_and]
        exact ⟨And.right,fun h => ⟨h.trans hjk,h⟩⟩
      rw [hEq]
      exact before_stop requests hj (hstop.symm ▸ hjk)
    · intro v hv
      exact Nat.le_of_not_gt (fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  · rintro ⟨hc,hParking,hOutside⟩
    have hSub : reached requests k ⊆ s := by
      intro v hv
      by_contra h
      exact (not_lt_of_ge (hOutside v h)) (Finset.mem_filter.mp hv).2
    have hLower : k ≤ stop requests := by
      by_contra h
      have hlt := Nat.lt_of_not_ge h
      have h := hParking (stop requests) (stop_pos requests) hlt
      have hg : (s.filter fun v => requests v < stop requests) ⊆ reached requests (stop requests) :=
        fun _ hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hv).2⟩
      exact (not_lt_of_ge (h.trans (Finset.card_le_card hg))) (Nat.find_spec (exists_stop requests)).2
    have hUpper : stop requests ≤ k := by
      apply Nat.find_min'
      exact ⟨hk,(Finset.card_le_card hSub).trans_lt (by omega)⟩
    have hEq : stop requests = k := le_antisymm hUpper hLower
    refine ⟨hEq,Finset.eq_of_subset_of_card_le hSub ?_⟩
    rw [← hEq, reached_stop_card, hEq, hc]

end GuptaParkingStop
