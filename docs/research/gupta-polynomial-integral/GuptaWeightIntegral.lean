import GuptaStandardConnectivity

namespace GuptaComponentIntegral

open GuptaSizeExpectation
open Finset
open scoped BigOperators Classical

noncomputable def standardPolynomial (k : ℕ) (q : ℝ) : ℝ :=
  if hk : 0 < k then connectivity (⟨0,hk⟩ : Fin k) Finset.univ q else 0

theorem sizeFrequency_standard_integral {n k : ℕ} (hk : 1 ≤ k) (hn : k < n) :
    (sizeFrequency n k : ℝ) = ((n-1).choose k : ℝ) *
      ∫ q in (0 : ℝ)..1, q^(k*(n-k)-1) * standardPolynomial k q := by
  classical
  let f : Fin k ↪ Fin n := ⟨Fin.castLE hn.le,Fin.castLE_injective _⟩
  let s := Finset.univ.map f
  have hc : s.card = k := by simp [s]
  let x : Fin n := f ⟨0,hk⟩
  let y : Fin n := ⟨k,hn⟩
  have hx : x ∈ s := Finset.mem_map.mpr ⟨⟨0,hk⟩,Finset.mem_univ _,rfl⟩
  have hy : y ∉ s := by
    intro h
    obtain ⟨z,_,hz⟩ := Finset.mem_map.mp h
    exact (Nat.ne_of_lt z.isLt) (congrArg (fun u : Fin n => u.val) hz)
  have h := sizeFrequency_integral hx hy
  have hPoly (q : ℝ) : connectivity x s q = standardPolynomial k q := by
    rw [connectivity_standard s hc hx ⟨0,hk⟩]
    unfold standardPolynomial
    rw [dite_eq_left (show 0 < k from hk)]
  simp_rw [hPoly, hc] at h
  exact h

/-- Integral form of the finite rank weight, expressed by one complete-graph
reliability polynomial for each size. -/
theorem rankWeight_integral (n : ℕ) :
    (rankWeight n : ℝ) =
      1 + ∑ k ∈ Finset.Ico 2 n, ((n-1).choose k : ℝ) *
        ∫ q in (0 : ℝ)..1, q^(k*(n-k)-1) * standardPolynomial k q := by
  unfold rankWeight
  simp only [Rat.cast_add, Rat.cast_one, Rat.cast_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  exact sizeFrequency_standard_integral (by have := (Finset.mem_Ico.mp hk).1; omega)
    (Finset.mem_Ico.mp hk).2

end GuptaComponentIntegral
