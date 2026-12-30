import GuptaPackedFiniteDraft

namespace GuptaComponentIntegral

open Finset
open scoped BigOperators

private theorem digit_after_division (q d h : ℤ)
    (hd : -h ≤ d ∧ d < h) :
    (q*(2*h)+d+h) % (2*h)-h = d := by
  rw [show q*(2*h)+d+h = (d+h)+q*(2*h) by ring,
    Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by linarith) (by linarith)]
  ring

theorem packedCoefficient_split {width j : ℕ} (hw : 0 < width)
    {a lo hi : ℤ} (hA : -(2^(width-1) : ℤ) ≤ a ∧ a < 2^(width-1))
    (hLo : if j = 0 then lo = 0 else
      -(2^(width*j-1) : ℤ) ≤ lo ∧ lo < 2^(width*j-1)) :
    packedCoefficient width j
      (lo + a*(2 : ℤ)^(width*j) + hi*(2 : ℤ)^(width*(j+1))) = a := by
  let H : ℤ := (2 : ℤ)^(width-1)
  let S : ℤ := (2 : ℤ)^(width*j)
  have hS : 0 < S := by dsimp [S]; positivity
  have hB : (2 : ℤ)^width = 2*H := by
    dsimp [H]
    calc
      _ = (2 : ℤ)^((width-1)+1) := by rw [Nat.sub_add_cancel hw]
      _ = _ := by rw [pow_succ,mul_comm]
  have hSH : (2 : ℤ) ^ (width*(j+1)) = S*(2*H) := by
    dsimp [S]
    rw [Nat.mul_add,mul_one,pow_add,hB]
  have hR : (lo + (if width*j = 0 then 0 else (2 : ℤ)^(width*j-1)))/S = 0 := by
    by_cases hj : j = 0
    · subst j
      simp only [ite_true] at hLo
      simp [hLo,S]
    · have hPos : 0 < width*j := Nat.mul_pos hw (Nat.pos_of_ne_zero hj)
      rw [ite_eq_right hPos.ne']
      rw [ite_eq_right hj] at hLo
      have hS' : S = 2*(2 : ℤ)^(width*j-1) := by
        dsimp [S]
        calc
          _ = (2 : ℤ)^((width*j-1)+1) := by rw [Nat.sub_add_cancel hPos]
          _ = _ := by rw [pow_succ,mul_comm]
      exact Int.ediv_eq_zero_of_lt (by linarith [hLo.1]) (by linarith [hLo.2])
  dsimp only [packedCoefficient]
  simp only [Int.shiftRight_eq_div_pow,Nat.shiftLeft_eq,one_mul,Int.natCast_pow]
  change ((lo+a*S+hi*(2 : ℤ)^(width*(j+1))+
      (if width*j=0 then 0 else (2 : ℤ)^(width*j-1)))/S+H)%(2*H)-H = _
  rw [hSH,show lo+a*S+hi*(S*(2*H))+
      (if width*j=0 then 0 else (2 : ℤ)^(width*j-1)) =
      (lo+(if width*j=0 then 0 else (2 : ℤ)^(width*j-1)))+(hi*(2*H)+a)*S by ring]
  rw [Int.add_ediv_of_dvd_right (show S ∣ (hi*(2*H)+a)*S by exact dvd_mul_left _ _),
    hR,zero_add,Int.mul_ediv_cancel _ hS.ne']
  exact digit_after_division _ _ _ hA

end GuptaComponentIntegral

namespace GuptaComponentIntegral

open Polynomial Finset
open scoped BigOperators

private theorem lowerPart_bound (b : ℤ) (R : ℤ) (n : ℕ) (f : ℕ → ℤ)
    (hb : 4 ≤ b) (hRB : 4*R ≤ b)
    (h : ∀ i, |f i| ≤ R) :
    3*|(∑ i ∈ Finset.range n, f i * b^i)| ≤ b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hpow : 0 ≤ b^n := pow_nonneg (by linarith) _
    have hf := mul_le_mul_of_nonneg_right (h n) hpow
    have hX := mul_le_mul_of_nonneg_right hRB hpow
    have hA := abs_add_le (∑ i ∈ Finset.range n, f i*b^i) (f n*b^n)
    rw [abs_mul, abs_of_nonneg hpow] at hA
    have hPos : 4*b^n ≤ b^n*b := by nlinarith
    -- One quarter of the base per coefficient sums to at most one third of the next power.
    linarith

theorem packedCoefficient_eval {p : Polynomial ℤ} {width : ℕ} (hw : 2 ≤ width)
    (R : ℤ) (hR : 4*R ≤ (2 : ℤ)^width) (hp : ∀ i, |p.coeff i| ≤ R)
    (j : ℕ) :
    packedCoefficient width j (p.eval ((2 : ℤ)^width)) = p.coeff j := by
  let B : ℤ := 2^width
  let L := p.natDegree + 1
  let f (i : ℕ) := p.coeff i
  let lo := ∑ i ∈ Finset.range j, f i*B^i
  let hi := ∑ i ∈ Finset.range L, f (j+1+i)*B^i
  have hB₀ : (4 : ℤ) ≤ B := by
    exact (show (4 : ℤ) = 2^2 by norm_num).le.trans
      (pow_le_pow_right₀ (by norm_num) hw)
  have hE : p.eval B = lo + f j*B^j + hi*B^(j+1) := by
    rw [Polynomial.eval_eq_sum_range' (n := j+1+L) (by dsimp [L]; omega)]
    rw [Finset.sum_range_add, Finset.sum_range_succ]
    have ha : (∑ i ∈ Finset.range L, p.coeff (j+1+i)*B^(j+1+i)) =
        hi*B^(j+1) := by
      unfold hi f
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_add]
      ring
    rw [ha]
  have hLower := lowerPart_bound B R j f hB₀ hR hp
  have hh : (2 : ℤ)^width = 2*2^(width-1) := by
    rw [show width = (width-1)+1 by omega, pow_succ]
    simp only [Nat.add_sub_cancel, mul_comm]
  have hCoeff := hp j
  have hP : 0 < (2 : ℤ)^(width-1) := by positivity
  have hA : -(2^(width-1) : ℤ) ≤ f j ∧ f j < 2^(width-1) := by
    change -(2^(width-1) : ℤ) ≤ p.coeff j ∧ p.coeff j < 2^(width-1)
    change 4*R ≤ (2 : ℤ)^width at hR
    rw [hh] at hR
    exact ⟨by linarith [(abs_le.mp hCoeff).1], by linarith [(abs_le.mp hCoeff).2]⟩
  have hLo : if j = 0 then lo = 0 else
      -(2^(width*j-1) : ℤ) ≤ lo ∧ lo < 2^(width*j-1) := by
    by_cases hj : j = 0
    · subst j
      simp [lo]
    · rw [ite_eq_right hj]
      have hJ : 0 < width*j := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hj)
      have hPow : B^j = 2*(2 : ℤ)^(width*j-1) := by
        dsimp [B]
        rw [← pow_mul]
        conv_lhs => arg 2; rw [← Nat.sub_add_cancel hJ]
        rw [pow_succ,mul_comm]
      change 3*|lo| ≤ B^j at hLower
      rw [hPow] at hLower
      have hNonneg : 0 < (2 : ℤ)^(width*j-1) := by positivity
      have hh' : |lo| < (2 : ℤ)^(width*j-1) := by linarith
      exact ⟨(abs_lt.mp hh').1.le,(abs_lt.mp hh').2⟩
  change packedCoefficient width j (p.eval B) = f j
  rw [hE]
  simp only [B, ← pow_mul]
  exact packedCoefficient_split (by omega) hA hLo

end GuptaComponentIntegral
