import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace GuptaTiltProduct

open Finset
open scoped BigOperators Classical

noncomputable def marginal (k : ℕ) (t : ℝ) (j : Fin k) : ℝ :=
  Real.exp (t*(j.val : ℝ)) / ∑ l : Fin k, Real.exp (t*(l.val : ℝ))

private theorem marginal_den_pos {k : ℕ} (hk : 0 < k) (t : ℝ) :
    0 < ∑ l : Fin k, Real.exp (t*(l.val : ℝ)) := by
  exact Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨⟨0,hk⟩, Finset.mem_univ _⟩

theorem marginal_nonneg (k : ℕ) (t : ℝ) (j : Fin k) : 0 ≤ marginal k t j := by
  unfold marginal
  exact div_nonneg (Real.exp_nonneg _) ((marginal_den_pos (Nat.zero_lt_of_lt j.isLt) t).le)

private theorem weighted_antitone {k : ℕ} (hk : 0 < k) {t t' : ℝ} (ht : t ≤ t')
    {h : Fin k → ℝ} (hh : Antitone h) :
    ∑ j : Fin k, marginal k t' j * h j ≤ ∑ j : Fin k, marginal k t j * h j := by
  let p (j : Fin k) := Real.exp (t*(j.val : ℝ))
  let r (j : Fin k) := Real.exp ((t'-t)*(j.val : ℝ))
  have hre (j : Fin k) : Real.exp (t'*(j.val : ℝ)) = p j * r j := by
    unfold p r
    rw [← Real.exp_add]
    congr 1
    ring
  have hr : Monotone r := by
    intro i j hij
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (by exact_mod_cast hij : (i.val : ℝ) ≤ (j.val : ℝ)) (sub_nonneg.mpr ht))
  have hpair (i j : Fin k) : 0 ≤ (p i*p j)*((r j-r i)*(h i-h j)) := by
    apply mul_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
    rcases le_total i j with hij | hji
    · exact mul_nonneg (sub_nonneg.mpr (hr hij)) (sub_nonneg.mpr (hh hij))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hr hji)) (sub_nonpos.mpr (hh hji))
  have hdouble : (0 : ℝ) ≤ ∑ i : Fin k, ∑ j : Fin k, (p i*p j)*((r j-r i)*(h i-h j)) :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hpair i j))
  have hD₁ : 0 < ∑ j : Fin k, p j := marginal_den_pos hk t
  have hD₂ : 0 < ∑ j : Fin k, p j*r j := by simpa only [← hre] using marginal_den_pos hk t'
  unfold marginal
  simp_rw [hre,div_mul_eq_mul_div]
  rw [← Finset.sum_div, ← Finset.sum_div, div_le_div_iff₀ hD₂ hD₁]
  have hsplit :
      (∑ i : Fin k, ∑ j : Fin k, (p i*p j)*((r j-r i)*(h i-h j))) =
      2*((∑ i : Fin k, p i*h i)*(∑ j : Fin k, p j*r j) -
        (∑ i : Fin k, p i*r i*h i)*(∑ j : Fin k, p j)) := by
    have he (i j : Fin k) : (p i*p j)*((r j-r i)*(h i-h j)) =
        ((p i*h i)*(p j*r j) - (p i*r i*h i)*p j) +
          ((p j*h j)*(p i*r i) - (p j*r j*h j)*p i) := by ring
    simp_rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    have h₁ : (∑ i : Fin k, ∑ j : Fin k, p j*h j*(p i*r i)) =
        (∑ j : Fin k, p j*h j) * (∑ i : Fin k, p i*r i) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]
    have h₂ : (∑ i : Fin k, ∑ j : Fin k, p j*r j*h j*p i) =
        (∑ j : Fin k, p j*r j*h j) * (∑ i : Fin k, p i) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]
    rw [h₁,h₂]
    ring
  rw [hsplit] at hdouble
  linarith

noncomputable def productAverage (k m : ℕ) (t : ℝ) (h : (Fin m → Fin k) → ℝ) : ℝ :=
  ∑ f : Fin m → Fin k, h f * ∏ v : Fin m, marginal k t (f v)

private theorem productAverage_succ (k m : ℕ) (t : ℝ)
    (h : (Fin (m+1) → Fin k) → ℝ) :
    productAverage k (m+1) t h =
      ∑ a : Fin k, marginal k t a *
        productAverage k m t (fun f => h (Fin.cons a f)) := by
  let e : (Fin (m+1) → Fin k) ≃ Fin k × (Fin m → Fin k) :=
    ⟨fun f => (f 0, Fin.tail f), fun af => Fin.cons af.1 af.2,
      Fin.cons_self_tail, fun af => by
        rcases af with ⟨a,f⟩
        simp⟩
  unfold productAverage
  rw [Fintype.sum_equiv e _ (fun (a,f) =>
    marginal k t a * (h (Fin.cons a f) * ∏ v : Fin m, marginal k t (f v))) (by
      intro f
      change _ = marginal k t (f 0) * (h (Fin.cons (f 0) (Fin.tail f)) *
        ∏ v : Fin m, marginal k t (Fin.tail f v))
      rw [Fin.cons_self_tail, Fin.prod_univ_succ]
      simp only [Fin.tail_def]
      ring)]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  simp_rw [Finset.mul_sum]

theorem productAverage_antitone {k : ℕ} (hk : 0 < k) (m : ℕ)
    {h : (Fin m → Fin k) → ℝ} (hh : Antitone h) :
    Antitone (fun t => productAverage k m t h) := by
  induction m with
  | zero =>
    intro t t' ht
    simp [productAverage]
  | succ m ih =>
    intro t t' ht
    change productAverage k (m+1) t' h ≤ productAverage k (m+1) t h
    rw [productAverage_succ,productAverage_succ]
    calc
      _ ≤ ∑ a : Fin k, marginal k t' a *
          productAverage k m t (fun f => h (Fin.cons a f)) := by
        apply Finset.sum_le_sum
        intro a _
        apply mul_le_mul_of_nonneg_left _ (marginal_nonneg _ _ _)
        apply ih _ ht
        intro f g hfg
        apply hh
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · exact hfg j
      _ ≤ _ := by
        apply weighted_antitone hk ht
        intro a b hab
        unfold productAverage
        apply Finset.sum_le_sum
        intro f _
        apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun v _ => marginal_nonneg _ _ _)
        apply hh
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact hab
        · rfl

end GuptaTiltProduct
