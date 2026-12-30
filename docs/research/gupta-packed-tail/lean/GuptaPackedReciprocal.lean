import GuptaPackedApproximation

namespace GuptaComponentIntegral

open Polynomial Finset
open scoped BigOperators

theorem packedReciprocal_sum (width bits height start count : ℕ) (hc : count ≤ 2^height) :
    packedReciprocal width bits height start count =
      ∑ j ∈ Finset.range count,
        ((2 : ℤ)^bits/((start+j : ℕ) : ℤ)) * ((2 : ℤ)^width)^(count-1-j) := by
  induction height generalizing start count with
  | zero =>
    interval_cases count
    · simp [packedReciprocal]
    · simp [packedReciprocal,Nat.shiftLeft_eq]
  | succ h ih =>
    cases count with
    | zero => simp [packedReciprocal]
    | succ count =>
      let l := min (2^h) (count+1)
      let r := count+1-l
      have hl : l ≤ 2^h := min_le_left _ _
      have hl' : l ≤ count+1 := min_le_right _ _
      have he : l+r=count+1 := Nat.add_sub_of_le hl'
      have hr : r ≤ 2^h := by
        rw [pow_succ] at hc
        by_cases hSmall : 2^h ≤ count+1
        · change count+1-min (2^h) (count+1) ≤ _
          rw [min_eq_left hSmall]
          omega
        · change count+1-min (2^h) (count+1) ≤ _
          rw [min_eq_right (by omega)]
          simp
      rw [packedReciprocal]
      change (packedReciprocal width bits h start l <<< (width*r)) +
          packedReciprocal width bits h (start+l) r = _
      rw [ih _ _ hl, ih _ _ hr, Int.shiftLeft_eq, pow_mul]
      conv_rhs => arg 1; rw [← he]
      rw [Finset.sum_range_add,Finset.sum_mul]
      congr 1
      · apply Finset.sum_congr rfl
        intro j hj
        have hJ := Finset.mem_range.mp hj
        rw [mul_assoc, ← pow_add]
        congr 2
        omega
      · apply Finset.sum_congr rfl
        intro j hj
        have hJ := Finset.mem_range.mp hj
        rw [← Nat.add_assoc]
        congr 2
        omega

theorem packedReciprocal_eval (width bits height d : ℕ) (h : d ≤ 2^height) :
    packedReciprocal width bits height 1 d =
      (reciprocalPolynomial d ((2 : ℤ)^bits)).eval ((2 : ℤ)^width) := by
  rw [packedReciprocal_sum _ _ _ _ _ h, reciprocalPolynomial]
  simp only [eval_finsetSum,eval_monomial]
  rw [← Finset.sum_range_reflect (fun j => ((2 : ℤ)^bits / ((d-j : ℕ) : ℤ)) *
    ((2 : ℤ)^width)^j) d]
  apply Finset.sum_congr rfl
  intro j hj
  have hh := Finset.mem_range.mp hj
  rw [show d-(d-1-j)=1+j by omega]

private theorem belowPower_bound (b : ℤ) (n : ℕ) (a : ℕ → ℤ) (hb : 0 < b)
    (h : ∀ i < n, 0 ≤ a i ∧ a i < b) :
    0 ≤ ∑ i ∈ Finset.range n, a i*b^i ∧ (∑ i ∈ Finset.range n, a i*b^i) < b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hp : 0 ≤ b^n := pow_nonneg hb.le _
    have hA := h n (Nat.lt_succ_self n)
    have hAB := mul_le_mul_of_nonneg_right (show a n ≤ b-1 by omega) hp
    rw [Finset.sum_range_succ,pow_succ]
    constructor
    · exact add_nonneg hh.1 (mul_nonneg hA.1 hp)
    · rw [sub_mul,one_mul] at hAB
      linarith

theorem reciprocal_truncate {d total width : ℕ} {precision : ℤ} (hd : d ≤ total)
    (hp : 0 ≤ precision) (hc : precision < (2 : ℤ)^width) :
    (reciprocalPolynomial total precision).eval ((2 : ℤ)^width) >>> (width*(total-d)) =
      (reciprocalPolynomial d precision).eval ((2 : ℤ)^width) := by
  let gap := total-d
  let B : ℤ := 2^width
  let lo := ∑ j ∈ Finset.range gap, (precision/((total-j : ℕ) : ℤ))*B^j
  have hg : gap+d = total := Nat.sub_add_cancel hd
  have hB : 0 < B := by dsimp [B]; positivity
  have hLow : 0 ≤ lo ∧ lo < B^gap := by
    apply belowPower_bound B gap _ hB
    intro j hj
    have hJ : 0 < total-j := by dsimp [gap] at hj; omega
    have hj' : 0 < ((total-j : ℕ) : ℤ) := by exact_mod_cast hJ
    refine ⟨Int.ediv_nonneg hp hj'.le, ?_⟩
    exact (Int.ediv_le_self (a := precision) (b := ((total-j : ℕ) : ℤ)) (by omega)).trans_lt hc
  have hSum :
      (reciprocalPolynomial total precision).eval B =
        lo + (reciprocalPolynomial d precision).eval B * B^gap := by
    simp only [reciprocalPolynomial, eval_finsetSum, eval_monomial]
    conv_lhs => arg 1; rw [← hg]
    rw [Finset.sum_range_add,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hJ := Finset.mem_range.mp hj
    rw [show total-(gap+j)=d-j by omega, pow_add]
    ring
  change (reciprocalPolynomial total precision).eval B >>> (width*gap) =
    (reciprocalPolynomial d precision).eval B
  rw [hSum,Int.shiftRight_eq_div_pow]
  push_cast only [Int.natCast_pow]
  rw [pow_mul]
  change (lo + (reciprocalPolynomial d precision).eval B*B^gap)/(B^gap) = _
  rw [Int.add_ediv_of_dvd_right (dvd_mul_left _ _),
    Int.ediv_eq_zero_of_lt hLow.1 hLow.2, zero_add, Int.mul_ediv_cancel _ (pow_ne_zero _ hB.ne')]

end GuptaComponentIntegral
