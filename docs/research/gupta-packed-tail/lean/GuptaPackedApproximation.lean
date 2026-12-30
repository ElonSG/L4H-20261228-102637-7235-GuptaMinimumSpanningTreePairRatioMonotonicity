import GuptaPolynomialMass
import GuptaPackedDigit

namespace GuptaComponentIntegral

open Polynomial Finset GuptaSizeExpectation
open scoped BigOperators

theorem packedProduct_coeff_bound (p q : Polynomial ℤ) (m : ℕ) (cap : ℤ)
    (hq : ∀ i, |q.coeff i| ≤ cap) :
    |(p*q).coeff m| ≤ polynomialMass p * cap := by
  have hCap : 0 ≤ cap := (abs_nonneg _).trans (hq 0)
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  conv_rhs => rw [polynomialMass,Polynomial.sum_def,Finset.sum_mul]
  have hSub : (p.support ∩ Finset.range (m+1)) ⊆ p.support := Finset.inter_subset_left
  have h1 :
      (∑ j ∈ Finset.range (m+1), |p.coeff j * q.coeff (m-j)|) =
        ∑ j ∈ p.support ∩ Finset.range (m+1), |p.coeff j*q.coeff (m-j)| := by
    symm
    apply Finset.sum_subset Finset.inter_subset_right
    intro k hk hk'
    have hp : k ∉ p.support := fun h => hk' (Finset.mem_inter.mpr ⟨h,hk⟩)
    rw [Polynomial.notMem_support_iff.mp hp, zero_mul, abs_zero]
  rw [h1]
  refine (Finset.sum_le_sum fun j _ => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hSub fun j _ _ => mul_nonneg (abs_nonneg _) hCap)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hq _) (abs_nonneg _)

noncomputable def reciprocalPolynomial (d : ℕ) (precision : ℤ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range d, monomial j (precision/((d-j : ℕ) : ℤ))

theorem reciprocalPolynomial_coeff (d j : ℕ) (precision : ℤ) :
    (reciprocalPolynomial d precision).coeff j =
      if j < d then precision/((d-j : ℕ) : ℤ) else 0 := by
  simp only [reciprocalPolynomial,finsetSum_coeff,coeff_monomial,
    Finset.sum_ite_eq',Finset.mem_range]

private theorem reciprocalPolynomial_coeff_bound {d : ℕ} {precision : ℤ} (hp : 0 ≤ precision)
    (j : ℕ) : |(reciprocalPolynomial d precision).coeff j| ≤ precision := by
  rw [reciprocalPolynomial_coeff]
  split
  · rw [abs_of_nonneg (Int.ediv_nonneg hp (Int.natCast_nonneg _))]
    exact Int.ediv_le_self _ (by omega)
  · simpa using hp

theorem weighted_reciprocal_product_coeff_bound {n : ℕ} (hn : n ≤ 250)
    (d j : ℕ) {precision : ℤ} (hp : 0 ≤ precision) :
    |(weightedPolynomial n * reciprocalPolynomial d precision).coeff j| ≤
      (1024 : ℤ)^n * precision :=
  (packedProduct_coeff_bound _ _ _ _ (reciprocalPolynomial_coeff_bound hp)).trans
    (mul_le_mul_of_nonneg_right (weightedMass_bound hn) hp)

theorem reciprocal_product_middle (p : Polynomial ℤ) (d : ℕ) (precision : ℤ) :
    (p*reciprocalPolynomial d precision).coeff d =
      ∑ j ∈ Finset.range d, p.coeff (j+1) * (precision / ((j+1 : ℕ) : ℤ)) := by
  rw [Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ']
  simp only [reciprocalPolynomial_coeff,Nat.sub_zero,lt_irrefl,ite_false,mul_zero,add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  have hj₁ : j+1 ≤ d := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
  have hJ : d-(j+1)<d := by omega
  rw [ite_eq_left hJ, show d-(d-(j+1))=j+1 by omega]

theorem reciprocal_middle_error {n : ℕ} (hn : n ≤ 250) (precision : ℤ) :
    |(precision : ℚ)*(rankWeight n-1) -
      ((weightedPolynomial n * reciprocalPolynomial (n.choose 2) precision).coeff (n.choose 2) : ℚ)|
      ≤ (1024 : ℚ)^n := by
  let p := weightedPolynomial n
  let d := n.choose 2
  rw [reciprocal_product_middle, rankWeight_eq_weighted_coeff, add_sub_cancel_left]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hTerm (j : ℕ) :
      |(precision : ℚ)*(p.coeff (j+1) : ℚ)/((j+1 : ℕ) : ℚ) -
        (p.coeff (j+1) : ℚ)*((precision/((j+1 : ℕ) : ℤ) : ℤ) : ℚ)| ≤
      (|(p.coeff (j+1))| : ℤ) := by
    rw [show (precision : ℚ)*(p.coeff (j+1) : ℚ)/((j+1 : ℕ) : ℚ) -
        (p.coeff (j+1) : ℚ)*((precision/((j+1 : ℕ) : ℤ) : ℤ) : ℚ) =
        (p.coeff (j+1) : ℚ)*((precision : ℚ)/((j+1 : ℕ) : ℚ) -
        ((precision/((j+1 : ℕ) : ℤ) : ℤ) : ℚ)) by ring, abs_mul]
    have hFloor : precision / ((j+1 : ℕ) : ℤ) = ⌊(precision : ℚ)/((j+1 : ℕ) : ℚ)⌋ := by
      rw [Rat.floor_intCast_div_natCast]
    rw [hFloor, Int.cast_abs]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    have h := Int.lt_floor_add_one ((precision : ℚ)/((j+1 : ℕ) : ℚ))
    linarith
  have hSum : ∑ j ∈ Finset.range d, |p.coeff (j+1)| ≤ polynomialMass p := by
    have hSupport : p.support ⊆ Finset.range (d+1) := by
      intro j hj
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((le_natDegree_of_ne_zero (mem_support_iff.mp hj)).trans (weighted_degree_le n)))
    unfold polynomialMass
    rw [Polynomial.sum_eq_of_subset _ (fun _ => abs_zero) hSupport, Finset.sum_range_succ']
    have h0 := abs_nonneg (p.coeff 0)
    linarith
  have hCast : (∑ j ∈ Finset.range d, (|(p.coeff (j+1))| : ℤ) : ℤ) ≤ (1024 : ℤ)^n :=
    hSum.trans (weightedMass_bound hn)
  have hCast' : (∑ j ∈ Finset.range d, ((|p.coeff (j+1)| : ℤ) : ℚ)) ≤ (1024 : ℚ)^n := by
    exact_mod_cast hCast
  refine (Finset.sum_le_sum fun j _ => ?_).trans hCast'
  simpa only [p, mul_div_assoc, Nat.cast_add, Int.cast_add, Nat.cast_one, Int.cast_one] using hTerm j

end GuptaComponentIntegral
