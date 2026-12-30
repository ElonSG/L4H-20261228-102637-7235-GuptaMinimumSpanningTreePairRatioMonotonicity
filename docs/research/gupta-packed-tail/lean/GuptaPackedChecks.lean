import GuptaPackedSound
import GuptaGeneralFiniteChecks

namespace GuptaComponentIntegral

open GuptaSizeExpectation GuptaEdgeRatios

theorem packedChecks_sound {through : ℕ} (ht : through ≤ 250)
    (h : packedChecks through (packedBounds through) = true) :
    (∀ n : ℕ, 3 ≤ n → n < through → ratioIncreases n 0 2) ∧
      (∀ n : ℕ, 4 ≤ n → n < through → ratioIncreases n 2 3) := by
  unfold packedChecks at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have hs : (0 : ℤ) < 2^50 := by norm_num
  have castScale : (((2 : ℤ)^50 : ℤ) : ℚ) = (2 : ℚ)^50 := by push_cast; rfl
  constructor
  · intro n hn hnt
    have hv := h.1 (⟨n,hnt⟩ : Fin through) (List.mem_finRange _)
    have hA := (packedBounds_sound (Nat.le_of_lt hnt) ht).1
    have hB := (packedBounds_sound (Nat.succ_le_of_lt hnt) ht).2
    rw [← castScale] at hA hB
    exact checkAdjacent_sound hs hn hA hB (by
      simpa only [ite_eq_left hn] using hv)
  · intro n hn hnt
    have hv := h.2 (⟨n,hnt⟩ : Fin through) (List.mem_finRange _)
    have hA := (packedBounds_sound (Nat.le_of_lt hnt) ht).2
    have hB := (packedBounds_sound (Nat.succ_le_of_lt hnt) ht).1
    rw [← castScale] at hA hB
    exact checkDisjoint_sound hs hn hA hB (by
      simpa only [ite_eq_left hn] using hv)

theorem packedAnchor_sound (h : ((packedBounds 250)[250]!).2 ≤ 1357759184592604) :
    rankWeight 250 ≤ (1357759184592604 : ℚ)/1125899906842624 := by
  apply (le_div_iff₀ (by norm_num : (0 : ℚ) < 1125899906842624)).2
  rw [mul_comm]
  have hscale : (2 : ℚ)^50 = 1125899906842624 := by norm_num
  rw [← hscale]
  exact (packedBounds_sound (Nat.le_refl 250) (Nat.le_refl 250)).2.trans (by exact_mod_cast h)

end GuptaComponentIntegral
