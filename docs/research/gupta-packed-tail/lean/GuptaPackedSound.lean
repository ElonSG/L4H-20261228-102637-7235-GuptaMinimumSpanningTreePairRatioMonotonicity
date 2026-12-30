import GuptaPackedPolynomial
import GuptaPackedReciprocal
import GuptaSparseCheck

namespace GuptaComponentIntegral

open Polynomial Finset GuptaSizeExpectation GuptaEdgeRatios
open scoped BigOperators

private theorem power_log2_size (a : ℕ) : a ≤ 2^(a.log2+1) := by
  by_cases ha : a = 0
  · simp [ha]
  · exact ((Nat.log2_lt ha).mp (Nat.lt_succ_self _)).le

private theorem precision_width {through n : ℕ} (hn : n ≤ through) :
    let bits := 10*through+80
    let width := 2*bits+4
    4*((1024 : ℤ)^n * 2^bits) ≤ (2 : ℤ)^width := by
  dsimp only
  rw [show (1024 : ℤ)=2^10 by norm_num,
    show (4 : ℤ)=2^2 by norm_num, ← pow_mul, ← pow_add, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

private theorem approximateWeight {n through : ℕ} (hn : n ≤ through) (ht : through ≤ 250) :
    let bits := 10*through+80
    let width := 2*bits+4
    let m := through.choose 2
    let d := n.choose 2
    let reciprocal := packedReciprocal width bits (m.log2+1) 1 m
    let weighted := (packedCoefficients width through).2
    let e := (1 : ℤ) <<< bits
    let digit := packedCoefficient width d (weighted[n]!*(reciprocal >>> (width*(m-d))))
    |(e : ℚ)*(rankWeight n-1)-(digit : ℚ)| ≤ ((1 : ℤ) <<< (10*n) : ℤ) := by
  dsimp only
  let bits := 10*through+80
  let width := 2*bits+4
  let precision : ℤ := 2^bits
  let d := n.choose 2
  let m := through.choose 2
  let p := weightedPolynomial n
  rw [Int.shiftLeft_eq,one_mul,Int.shiftLeft_eq,one_mul]
  rw [(packedCoefficients_eval width through).2 n hn]
  rw [packedReciprocal_eval _ _ _ _ (power_log2_size m)]
  have hp : 0 ≤ (2 : ℤ)^bits := by positivity
  have hprec : (2 : ℤ)^bits < 2^width := by
    exact pow_lt_pow_right₀ (by norm_num) (by dsimp [width]; omega)
  rw [reciprocal_truncate (Nat.choose_le_choose 2 hn) hp hprec, ← eval_mul]
  rw [packedCoefficient_eval (by omega) ((1024 : ℤ)^n * 2^bits)
    (precision_width hn) (fun j => weighted_reciprocal_product_coeff_bound (hn.trans ht) d j hp)]
  have hErr := reciprocal_middle_error (hn.trans ht) precision
  have hPow : (((2 : ℤ)^(10*n) : ℤ) : ℚ) = (1024 : ℚ)^n := by
    rw [pow_mul]
    norm_num
  rw [hPow]
  exact hErr

private theorem rationalFloor (precision v : ℤ) (hp : 0 ≤ precision) :
    (((v <<< (50 : ℕ))/precision : ℤ) : ℚ) ≤ (2 : ℚ)^50 * (v : ℚ)/(precision : ℚ) ∧
      (2 : ℚ)^50 * (v : ℚ)/(precision : ℚ) ≤ ((((v <<< (50 : ℕ))/precision : ℤ)+1 : ℤ) : ℚ) := by
  lift precision to ℕ using hp
  have h : v <<< (50 : ℕ) = v*2^50 := Int.shiftLeft_eq _ _
  have hFloor : ((v <<< (50 : ℕ))/precision : ℤ) = ⌊(2 : ℚ)^50*(v : ℚ)/(precision : ℚ)⌋ := by
    rw [h,mul_comm]
    have hCast : (((2 : ℤ)^50*v : ℤ) : ℚ) = (2 : ℚ)^50*(v : ℚ) := by
      push_cast
      rfl
    rw [← hCast]
    simpa only [Int.cast_natCast] using
      (Rat.floor_intCast_div_natCast ((2 : ℤ)^50*v) precision).symm
  exact ⟨by rw [hFloor]; exact Int.floor_le _, by rw [hFloor,Int.cast_add,Int.cast_one]; exact (Int.lt_floor_add_one _).le⟩

theorem packedBounds_sound {n through : ℕ} (hn : n ≤ through) (ht : through ≤ 250) :
    (((packedBounds through)[n]!).1 : ℚ) ≤ (2 : ℚ)^50 * rankWeight n ∧
      (2 : ℚ)^50 * rankWeight n ≤ (((packedBounds through)[n]!).2 : ℚ) := by
  have h := approximateWeight hn ht
  let bits := 10*through+80
  let width := 2*bits+4
  let m := Nat.fast_choose through 2
  let d := Nat.fast_choose n 2
  let reciprocal := packedReciprocal width bits (m.log2+1) 1 m
  let weighted := (packedCoefficients width through).2
  let e := (1 : ℤ) <<< bits
  let digit := packedCoefficient width d (weighted[n]!*(reciprocal >>> (width*(m-d))))
  let err := (1 : ℤ) <<< (10*n)
  have he : 0 < (e : ℚ) := by dsimp [e]; rw [Int.shiftLeft_eq,one_mul]; positivity
  have h0 : |(e : ℚ)*(rankWeight n-1)-(digit : ℚ)| ≤ (err : ℚ) := by
    simpa only [e,digit,err,reciprocal,weighted,m,d,width,bits,← Nat.choose_eq_fast_choose] using h
  rcases abs_le.mp h0 with ⟨hLower,hUpper⟩
  have hL : ((e+digit-err : ℤ) : ℚ) ≤ e * rankWeight n := by
    push_cast
    linarith
  have hU : (e : ℚ)*rankWeight n ≤ ((e+digit+err : ℤ) : ℚ) := by
    push_cast
    linarith
  have hL' : ((e+digit-err : ℤ) : ℚ)/(e : ℚ) ≤ rankWeight n :=
    (div_le_iff₀ he).2 (by rw [mul_comm]; exact hL)
  have hU' : rankWeight n ≤ ((e+digit+err : ℤ) : ℚ)/(e : ℚ) :=
    (le_div_iff₀ he).2 (by rw [mul_comm]; exact hU)
  have hAt : (packedBounds through)[n]! =
      (((e+digit-err) <<< (50 : ℕ))/e, ((e+digit+err) <<< (50 : ℕ))/e+1) := by
    simp only [packedBounds,getElem!_pos,Array.size_ofFn,show n < through+1 by omega,Array.getElem_ofFn]
    rfl
  rw [hAt]
  have h₂ : 0 ≤ (2 : ℚ)^50 := by positivity
  have hE : 0 ≤ e := by exact_mod_cast he.le
  constructor
  · refine (rationalFloor e (e+digit-err) hE).1.trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hL' h₂
  · refine le_trans ?_ (rationalFloor e (e+digit+err) hE).2
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hU' h₂

end GuptaComponentIntegral
