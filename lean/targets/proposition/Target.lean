import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset

open scoped Classical

abbrev CompleteEdge (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}

abbrev WeightOrder (n : ℕ) :=
  CompleteEdge n ≃ Fin (Fintype.card (CompleteEdge n))

def crossesCut {n : ℕ} (S : Finset (Fin n)) (e : CompleteEdge n) : Prop :=
  ¬ (e.val.1 ∈ S ↔ e.val.2 ∈ S)

def selectedEdge {n : ℕ} (w : WeightOrder n) (a b : ℕ) : Prop :=
  ∃ e : CompleteEdge n, e.val.1.val = a ∧ e.val.2.val = b ∧
    ∃ S : Finset (Fin n), crossesCut S e ∧
      ∀ f : CompleteEdge n, crossesCut S f → w e ≤ w f

noncomputable def pairCount (n a b : ℕ) : ℕ :=
  (Finset.univ.filter fun w : WeightOrder n =>
    selectedEdge w 0 1 ∧ selectedEdge w a b).card

def orderCount (n : ℕ) : ℕ := Fintype.card (WeightOrder n)

def ratioIncreases (n a b : ℕ) : Prop :=
  n ^ 2 * pairCount n a b * orderCount (n + 1) ≤
    (n + 1) ^ 2 * pairCount (n + 1) a b * orderCount n

def wishpool_target_prop : Prop :=
  (∀ n : ℕ, 3 ≤ n → ratioIncreases n 0 2) ∧
  (∀ n : ℕ, 4 ≤ n → ratioIncreases n 2 3)
