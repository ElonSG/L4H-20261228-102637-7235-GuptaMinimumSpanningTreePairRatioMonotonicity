import GuptaCoefficientBounds
import Mathlib.Data.Nat.Choose.Bounds

namespace GuptaComponentIntegral

open Finset Polynomial
open scoped BigOperators

noncomputable def polynomialMass (p : Polynomial ℤ) : ℤ :=
  p.sum fun _ c => |c|

theorem polynomialMass_monomial (d : ℕ) (c : ℤ) :
    polynomialMass (monomial d c) = |c| :=
  Polynomial.sum_monomial_index c _ (abs_zero)

theorem polynomialMass_nonneg (p : Polynomial ℤ) : 0 ≤ polynomialMass p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem polynomialMass_add (p q : Polynomial ℤ) :
    polynomialMass (p+q) ≤ polynomialMass p + polynomialMass q := by
  let s := p.support ∪ q.support
  have hP : p.support ⊆ s := subset_union_left
  have hQ : q.support ⊆ s := subset_union_right
  have hPQ : (p+q).support ⊆ s := fun _ h => support_add h
  unfold polynomialMass
  rw [Polynomial.sum_eq_of_subset _ (fun _ => abs_zero) hPQ,
    Polynomial.sum_eq_of_subset _ (fun _ => abs_zero) hP,
    Polynomial.sum_eq_of_subset _ (fun _ => abs_zero) hQ,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun d _ => by simpa only [coeff_add] using abs_add_le (p.coeff d) (q.coeff d))

private theorem polynomialMass_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) :
    polynomialMass (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polynomialMass (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polynomialMass]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (polynomialMass_add _ _).trans (add_le_add_right ih _)

theorem polynomialMass_shiftScale (p : Polynomial ℤ) (c : ℤ) (d : ℕ) :
    polynomialMass (C c * X^d * p) ≤ |c| * polynomialMass p := by
  have hP : C c * X^d * p =
      ∑ j ∈ p.support, C c * X^d * (C (p.coeff j) * X^j) := by
    conv_lhs => arg 2; rw [← Polynomial.sum_C_mul_X_pow_eq p, Polynomial.sum_def]
    rw [Finset.mul_sum]
  rw [hP]
  refine (polynomialMass_sum _ _).trans ?_
  unfold polynomialMass
  rw [Polynomial.sum_def, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial, monomial_mul_monomial,
    sum_monomial_index _ _ abs_zero, abs_mul]

private theorem polynomialMass_neg (p : Polynomial ℤ) :
    polynomialMass (-p) ≤ polynomialMass p := by
  simpa using polynomialMass_shiftScale p (-1) 0

private theorem polynomialMass_one : polynomialMass (1 : Polynomial ℤ) = 1 := by
  rw [← C_1, polynomialMass, Polynomial.sum_C_index]
  all_goals norm_num

private theorem choose_le_splitPow {n k : ℕ} (hn : n ≤ 250) (hk : 1 ≤ k) (hkn : k < n) :
    ((n-1).choose (k-1) : ℤ) ≤ 512^(n-k) := by
  have h := Nat.choose_le_pow (n-1) (n-k)
  have hEq : n-1-(n-k) = k-1 := by omega
  have hSym := Nat.choose_symm (by omega : n-k ≤ n-1)
  rw [hEq] at hSym
  rw [hSym]
  exact_mod_cast h.trans (Nat.pow_le_pow_left (by omega : n-1 ≤ 512) _)

private theorem choose_le_weightPow {n k : ℕ} (hn : n ≤ 250) (hkn : k < n) :
    ((n-1).choose k : ℤ) ≤ 512^(n-k) := by
  have hSym := Nat.choose_symm (by omega : k ≤ n-1)
  have h := Nat.choose_le_pow (n-1) (n-1-k)
  rw [← hSym]
  exact_mod_cast h.trans ((Nat.pow_le_pow_left (by omega : n-1 ≤ 512) _).trans
    (Nat.pow_le_pow_right (by norm_num : 0 < (512 : ℕ)) (by omega)))

private theorem power_sum_bound (s : Finset ℕ) {n : ℕ} (hs : s ⊆ Finset.range n) :
    (∑ k ∈ s, (2 : ℤ)^k) ≤ 2^n-1 := by
  have h := geom_sum_mul (2 : ℤ) n
  simp only [show (2 : ℤ)-1=1 by decide, mul_one] at h
  rw [← h]
  exact Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity

private theorem scaledPow (n k : ℕ) (hk : k ≤ n) :
    (512 : ℤ)^(n-k)*1024^k = (512 : ℤ)^n*2^k := by
  rw [show (1024 : ℤ)=512*2 by norm_num, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]

theorem connectedMass_bound {n : ℕ} (hn : n ≤ 250) :
    polynomialMass (connectedPolynomial n) ≤ (1024 : ℤ)^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hN : 0 < n
    · rw [connectedPolynomial_recurrence n hN, sub_eq_add_neg]
      refine (polynomialMass_add _ _).trans ?_
      rw [polynomialMass_one]
      refine (add_le_add_right ((polynomialMass_neg _).trans (polynomialMass_sum _ _)) _).trans ?_
      have hEach :
          (∑ k ∈ Ico 1 n, polynomialMass (C ((n-1).choose (k-1) : ℤ) *
            X^(k*(n-k))*connectedPolynomial k)) ≤
          ∑ k ∈ Ico 1 n, (512 : ℤ)^n*2^k := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hI := Finset.mem_Ico.mp hk
        have hP := ih k hI.2 (hI.2.le.trans hn)
        refine (polynomialMass_shiftScale _ _ _).trans ?_
        rw [abs_of_nonneg (Int.natCast_nonneg _), ← scaledPow n k hI.2.le]
        exact mul_le_mul (choose_le_splitPow hn hI.1 hI.2) hP (polynomialMass_nonneg _) (by positivity)
      refine (add_le_add_right hEach _).trans ?_
      rw [← Finset.mul_sum]
      have hI : Ico 1 n ⊆ Finset.range n := fun k hk => Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
      have hp : 0 ≤ (512 : ℤ)^n := by positivity
      have hS := mul_le_mul_of_nonneg_left (power_sum_bound _ hI) hp
      rw [mul_sub,mul_one] at hS
      rw [show (1024 : ℤ)=512*2 by norm_num,mul_pow]
      have hOne : 1 ≤ (512 : ℤ)^n := one_le_pow₀ (by norm_num)
      omega
    · have hZ : n = 0 := by omega
      subst n
      simp [connectedPolynomial, Nat.strongRecOn_eq, polynomialMass]

theorem weightedMass_bound {n : ℕ} (hn : n ≤ 250) :
    polynomialMass (weightedPolynomial n) ≤ (1024 : ℤ)^n := by
  unfold weightedPolynomial
  refine (polynomialMass_sum _ _).trans ?_
  have hEach :
      (∑ k ∈ Ico 2 n, polynomialMass (C ((n-1).choose k : ℤ) *
        X^(k*(n-k))*connectedPolynomial k)) ≤
      ∑ k ∈ Ico 2 n, (512 : ℤ)^n*2^k := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hI := Finset.mem_Ico.mp hk
    refine (polynomialMass_shiftScale _ _ _).trans ?_
    rw [abs_of_nonneg (Int.natCast_nonneg _), ← scaledPow n k hI.2.le]
    exact mul_le_mul (choose_le_weightPow hn hI.2) (connectedMass_bound (hI.2.le.trans hn))
      (polynomialMass_nonneg _) (by positivity)
  refine hEach.trans ?_
  rw [← Finset.mul_sum]
  have hI : Ico 2 n ⊆ Finset.range n := fun k hk => Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
  have hp : 0 ≤ (512 : ℤ)^n := by positivity
  have hS := mul_le_mul_of_nonneg_left (power_sum_bound _ hI) hp
  rw [mul_sub,mul_one] at hS
  rw [show (1024 : ℤ)=512*2 by norm_num,mul_pow]
  omega

end GuptaComponentIntegral
