import GuptaPackedFiniteDraft
import GuptaPolynomialMass

namespace GuptaComponentIntegral

open Polynomial Finset
open scoped BigOperators

private theorem packedTerms_eval {width n : ℕ} (hn : 2 ≤ n)
    (previous : Array ℤ) (h : ∀ k ∈ Finset.Ico 1 n,
      previous[k]! = (connectedPolynomial k).eval (2^width : ℤ)) :
    packedTerms previous width n =
      ((connectedPolynomial n).eval (2^width : ℤ), (weightedPolynomial n).eval (2^width : ℤ)) := by
  let B : ℤ := 2^width
  let Cterm (k : ℕ) : ℤ := ((n-1).choose (k-1) : ℤ)*B^(k*(n-k))*previous[k]!
  let Wterm (k : ℕ) : ℤ := if 2 ≤ k then ((n-1).choose k : ℤ)*B^(k*(n-k))*previous[k]! else 0
  have hFold (s : List ℕ) (c w : ℤ) :
      s.foldl (fun (x,y) i => (x-Cterm (i+1),y+Wterm (i+1))) (c,w) =
        (c-(s.map fun i => Cterm (i+1)).sum,w+(s.map fun i => Wterm (i+1)).sum) := by
    induction s generalizing c w with
    | nil => simp
    | cons i rest ih =>
      simp only [List.foldl_cons,ih,List.map_cons,List.sum_cons]
      congr 1 <;> abel
  have hMap (f : ℕ → ℤ) :
      ((List.range (n-1)).map fun i => f (i+1)).sum = ∑ k ∈ Finset.Ico 1 n, f k := by
    have hLS (m : ℕ) :
        ((List.range m).map fun i => f (i+1)).sum = ∑ i ∈ Finset.range m, f (i+1) := by
      induction m with
      | zero => simp
      | succ m ih => simp [List.range_succ, Finset.sum_range_succ, ih]
    rw [hLS]
    have hS := Finset.sum_Ico_add' f 0 (n-1) 1
    rw [zero_add, Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.Ico_zero_eq_range] at hS
    exact hS
  have hExact :
      packedTerms previous width n =
        (List.range (n-1)).foldl (fun (x,y) i => (x-Cterm (i+1),y+Wterm (i+1))) (1,0) := by
    unfold packedTerms
    congr 1
    funext args i
    rcases args with ⟨x,y⟩
    dsimp [Cterm,Wterm]
    simp only [← Nat.choose_eq_fast_choose, Int.shiftLeft_eq']
    by_cases hi : 2 ≤ i+1
    · rw [ite_eq_right (by omega : ¬i+1 < 2),ite_eq_left hi]
      dsimp [B]
      congr 1 <;> ring
    · rw [ite_eq_left (by omega : i+1 < 2),ite_eq_right hi]
      dsimp [B]
      congr 1
      ring
  rw [hExact,hFold,hMap,hMap,zero_add]
  rw [connectedPolynomial_recurrence n (by omega),weightedPolynomial]
  simp only [eval_sub,eval_one,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Cterm,h k hk,B]
  · have hSub : Ico 2 n ⊆ Ico 1 n := by
      intro k hk
      have hr := mem_Ico.mp hk
      exact mem_Ico.mpr ⟨by omega,hr.2⟩
    rw [← Finset.sum_subset (f := Wterm) hSub (by
      intro k hk hkNot
      have hr := mem_Ico.mp hk
      have hNeg : ¬2 ≤ k := fun hk2 => hkNot (mem_Ico.mpr ⟨hk2,hr.2⟩)
      simp [Wterm,hNeg])]
    apply Finset.sum_congr rfl
    intro k hk
    have hr := mem_Ico.mp hk
    simp only [Wterm,ite_eq_left hr.1,h k (hSub hk),B]

theorem packedCoefficients_eval (width through : ℕ) :
    (∀ k : ℕ, k ≤ through →
      (packedCoefficients width through).1[k]! = (connectedPolynomial k).eval (2^width : ℤ)) ∧
    (∀ k : ℕ, k ≤ through →
      (packedCoefficients width through).2[k]! = (weightedPolynomial k).eval (2^width : ℤ)) := by
  have hSize (m : ℕ) : (packedCoefficients width m).1.size = m+1 ∧
      (packedCoefficients width m).2.size = m+1 := by
    induction m with
    | zero => simp [packedCoefficients]
    | succ m ih => simpa [packedCoefficients] using ih
  induction through with
  | zero =>
    constructor <;> intro k hk <;> have h : k = 0 := by omega
    · subst k
      simp [packedCoefficients,connectedPolynomial,Nat.strongRecOn_eq]
    · subst k
      simp [packedCoefficients,weightedPolynomial]
  | succ t ih =>
    have hb : packedTerms (packedCoefficients width t).1 width (t+1) =
        ((connectedPolynomial (t+1)).eval (2^width : ℤ),
          (weightedPolynomial (t+1)).eval (2^width : ℤ)) := by
      by_cases ht : t = 0
      · subst t
        rw [connectedPolynomial_recurrence 1 (by omega)]
        simp [packedTerms,weightedPolynomial]
      · apply packedTerms_eval (by omega)
        intro k hk
        exact ih.1 k (by have := (mem_Ico.mp hk).2; omega)
    constructor
    · intro k hk
      by_cases h : k = t+1
      · subst k
        have hlast : t+1 < (packedCoefficients width (t+1)).1.size := by rw [(hSize (t+1)).1]; omega
        rw [getElem!_pos (packedCoefficients width (t+1)).1 (t+1) hlast]
        simp only [packedCoefficients,Array.getElem_push,(hSize t).1,lt_irrefl, ↓reduceDIte,hb]
      · have hlt : k < (packedCoefficients width t).1.size := by rw [(hSize t).1]; omega
        have hlt' : k < (packedCoefficients width (t+1)).1.size := by rw [(hSize (t+1)).1]; omega
        rw [getElem!_pos (packedCoefficients width (t+1)).1 k hlt']
        simp only [packedCoefficients,Array.getElem_push, hlt, ↓reduceDIte]
        rw [← getElem!_pos (packedCoefficients width t).1 k hlt]
        exact ih.1 k (by omega)
    · intro k hk
      by_cases h : k = t+1
      · subst k
        have hlast : t+1 < (packedCoefficients width (t+1)).2.size := by rw [(hSize (t+1)).2]; omega
        rw [getElem!_pos (packedCoefficients width (t+1)).2 (t+1) hlast]
        simp only [packedCoefficients,Array.getElem_push,(hSize t).2,lt_irrefl, ↓reduceDIte,hb]
      · have hlt : k < (packedCoefficients width t).2.size := by rw [(hSize t).2]; omega
        have hlt' : k < (packedCoefficients width (t+1)).2.size := by rw [(hSize (t+1)).2]; omega
        rw [getElem!_pos (packedCoefficients width (t+1)).2 k hlt']
        simp only [packedCoefficients,Array.getElem_push, hlt, ↓reduceDIte]
        rw [← getElem!_pos (packedCoefficients width t).2 k hlt]
        exact ih.2 k (by omega)

end GuptaComponentIntegral
