import GuptaFiniteComparison

namespace GuptaComponentIntegral

open GuptaSizeExpectation GuptaEdgeRatios

private def adjacent (n : ℕ) (w : ℚ) : ℚ :=
  (n : ℚ)/((n : ℚ)-2) * (2 - (n : ℚ)*w/((n : ℚ)-1))

private def disjoint (n : ℕ) (w : ℚ) : ℚ :=
  (n : ℚ)/((n : ℚ)-3) * (1 - 4/((n : ℚ)-2) * (2 - (n : ℚ)*w/((n : ℚ)-1)))

private theorem adjacentOrder {n : ℕ} (hn : 3 ≤ n) : Antitone (adjacent n) := by
  have h : (3 : ℚ) ≤ n := by exact_mod_cast hn
  intro a b hab
  unfold adjacent
  gcongr
  · exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  · linarith

private theorem disjointOrder {n : ℕ} (hn : 4 ≤ n) : Monotone (disjoint n) := by
  have h : (4 : ℚ) ≤ n := by exact_mod_cast hn
  intro a b hab
  unfold disjoint
  gcongr
  · exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  · exact div_nonneg (by norm_num) (by linarith)
  · linarith

theorem checkAdjacent_sound {scale : ℤ} (hs : 0 < scale) {n : ℕ} (hn : 3 ≤ n)
    {first next : ℤ × ℤ}
    (hFirst : (first.1 : ℚ) ≤ (scale : ℚ)*rankWeight n)
    (hNext : (scale : ℚ)*rankWeight (n+1) ≤ (next.2 : ℚ))
    (h : checkAdjacent scale n first next = true) :
    ratioIncreases n 0 2 := by
  have hs' : (0 : ℚ) < scale := by exact_mod_cast hs
  have hF : (first.1 : ℚ)/(scale : ℚ) ≤ rankWeight n :=
    (div_le_iff₀ hs').2 (by rw [mul_comm]; exact hFirst)
  have hN : rankWeight (n+1) ≤ (next.2 : ℚ)/(scale : ℚ) :=
    (le_div_iff₀ hs').2 (by rw [mul_comm]; exact hNext)
  have hTest : adjacent n ((first.1 : ℚ)/scale) < adjacent (n+1) ((next.2 : ℚ)/scale) :=
    of_decide_eq_true h
  rw [ratioIncreases_iff, adjacent_ratio hn, adjacent_ratio (n := n+1) (by omega)]
  exact ((adjacentOrder hn) hF).trans (hTest.le.trans ((adjacentOrder (n := n+1) (by omega)) hN))

theorem checkDisjoint_sound {scale : ℤ} (hs : 0 < scale) {n : ℕ} (hn : 4 ≤ n)
    {first next : ℤ × ℤ}
    (hFirst : (scale : ℚ)*rankWeight n ≤ (first.2 : ℚ))
    (hNext : (next.1 : ℚ) ≤ (scale : ℚ)*rankWeight (n+1))
    (h : checkDisjoint scale n first next = true) :
    ratioIncreases n 2 3 := by
  have hs' : (0 : ℚ) < scale := by exact_mod_cast hs
  have hF : rankWeight n ≤ (first.2 : ℚ)/(scale : ℚ) :=
    (le_div_iff₀ hs').2 (by rw [mul_comm]; exact hFirst)
  have hN : (next.1 : ℚ)/(scale : ℚ) ≤ rankWeight (n+1) :=
    (div_le_iff₀ hs').2 (by rw [mul_comm]; exact hNext)
  have hTest : disjoint n ((first.2 : ℚ)/scale) < disjoint (n+1) ((next.1 : ℚ)/scale) :=
    of_decide_eq_true h
  rw [ratioIncreases_iff, disjoint_ratio hn, disjoint_ratio (n := n+1) (by omega)]
  exact ((disjointOrder hn) hF).trans (hTest.le.trans ((disjointOrder (n := n+1) (by omega)) hN))

end GuptaComponentIntegral
