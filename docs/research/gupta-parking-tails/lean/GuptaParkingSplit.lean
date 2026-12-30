import GuptaParkingStop
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Prod

namespace GuptaParkingStop

open Finset
open scoped BigOperators Classical

variable {V A R : Type*} [Fintype V] [DecidableEq V] [Fintype A] [CommSemiring R]

/-- Factor a weighted sum on a finite function space into the weights on
the specified coordinates and the remaining coordinates. -/
theorem weighted_split (inside : V → Prop) [DecidablePred inside]
    (P : ({v // inside v} → A) → Prop) (Q : ({v // ¬ inside v} → A) → Prop)
    (weight : A → R) :
    (∑ f : V → A, if P (fun v => f v.val) ∧ Q (fun v => f v.val) then ∏ v : V, weight (f v) else 0) =
      (∑ f : {v // inside v} → A, if P f then ∏ v : {v // inside v}, weight (f v) else 0) *
      (∑ f : {v // ¬ inside v} → A, if Q f then ∏ v : {v // ¬ inside v}, weight (f v) else 0) := by
  classical
  let e := Equiv.piEquivPiSubtypeProd inside (fun _ : V => A)
  let F (f : V → A) := if P (fun v => f v.val) ∧ Q (fun v => f v.val)
    then ∏ v : V, weight (f v) else 0
  let g (fg : ({v // inside v} → A) × ({v // ¬ inside v} → A)) :=
    (if P fg.1 then ∏ v : {v // inside v}, weight (fg.1 v) else 0) *
    (if Q fg.2 then ∏ v : {v // ¬ inside v}, weight (fg.2 v) else 0)
  have he (f : V → A) : F f = g (e f) := by
    change (if P (fun v => f v.val) ∧ Q (fun v => f v.val) then ∏ v : V, weight (f v) else 0) =
      (if P (fun v => f v.val) then ∏ v : {v // inside v}, weight (f v) else 0) *
      (if Q (fun v => f v.val) then ∏ v : {v // ¬ inside v}, weight (f v) else 0)
    by_cases hp : P (fun v => f v.val) <;> by_cases hq : Q (fun v => f v.val)
    · simp only [hp,hq,and_self,ite_true]
      exact (Fintype.prod_subtype_mul_prod_subtype inside (weight ∘ f)).symm
    · simp [hp,hq]
    · simp [hp,hq]
    · simp [hp,hq]
  change (∑ f : V → A, F f) = _
  rw [Fintype.sum_equiv e F g he, ← Finset.univ_product_univ, Finset.sum_product]
  simp only [g, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

theorem all_inside_product (Q : A → Prop) (weight : A → R) :
    (∑ f : V → A, if (∀ v, Q (f v)) then ∏ v : V, weight (f v) else 0) =
      (∑ a : A, if Q a then weight a else 0)^(Fintype.card V) := by
  classical
  have h (f : V → A) :
      (if (∀ v, Q (f v)) then ∏ v : V, weight (f v) else 0) =
        ∏ v : V, (if Q (f v) then weight (f v) else 0) := by
    by_cases hQ : ∀ v, Q (f v)
    · rw [ite_eq_left hQ]
      exact Finset.prod_congr rfl (fun v _ => (ite_eq_left (hQ v)).symm)
    · rw [ite_eq_right hQ]
      push Not at hQ
      obtain ⟨v,hv⟩ := hQ
      exact (Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right hv)).symm
  simp_rw [h]
  rw [← Fintype.prod_sum (fun _ : V => fun a : A => if Q a then weight a else 0),
    Finset.prod_const, Finset.card_univ]

end GuptaParkingStop
