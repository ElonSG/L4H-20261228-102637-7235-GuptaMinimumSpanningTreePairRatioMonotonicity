import GuptaParkingWeightBounds
import GuptaPackedChecks
import GuptaPackedKernelNumerical
import GuptaParkingClosedTail

namespace GuptaParkingStop

open Finset GuptaSizeExpectation GuptaEdgeRatios

private theorem corrected_step {n : ℕ} (hn : 2 ≤ n) :
    (rankWeight (n+1) : ℝ) + 2/((n : ℝ)+1)^2 ≤
      (rankWeight n : ℝ) + 2/(n : ℝ)^2 := by
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h := rankWeight_drop_real n hn
  have hSum : 0 ≤ ∑ k ∈ Ico 2 n, (1-(k : ℝ)/n)*sizeDrop n k := by
    refine Finset.sum_nonneg fun k hk => ?_
    have hr := mem_Ico.mp hk
    have hW := sub_nonneg.mpr ((div_le_one hN).mpr (Nat.cast_le.mpr hr.2.le))
    exact mul_nonneg hW (sizeDrop_nonneg (by omega) hr.2)
  have hE : 2/((n : ℝ)^2*((n : ℝ)+1)) + 2/((n : ℝ)+1)^2 ≤ 2/(n : ℝ)^2 := by
    have hp : 0 < (n : ℝ)+1 := by positivity
    field_simp [hN.ne',hp.ne']
    nlinarith
  linarith

theorem rankWeight_sixty_upper :
    rankWeight 60 ≤ (1368487294489296 : ℚ)/1125899906842624 := by
  have h := (GuptaComponentIntegral.packedBounds_sound (n := 60) (through := 60)
    (by omega) (by omega)).2
  rw [GuptaComponentIntegral.packed_kernel_sixty.2] at h
  norm_num at h
  exact (le_div_iff₀ (by norm_num : (0 : ℚ) < 1125899906842624)).mpr
    (by rw [mul_comm]; exact h)

theorem rankWeight_ceiling_sixty {n : ℕ} (hn : 60 ≤ n) :
    rankWeight n ≤ 12161/10000 := by
  let F (j : ℕ) := (rankWeight j : ℝ) + 2/(j : ℝ)^2
  have hMono : AntitoneOn F (Set.Ici (60 : ℕ)) := by
    apply antitoneOn_nat_Ici_of_succ_le
    intro j hj
    have he := corrected_step (n := j) (by omega)
    simpa only [F,Nat.cast_succ] using he
  have h := hMono (show 60 ∈ Set.Ici (60 : ℕ) by simp) (show n ∈ Set.Ici (60 : ℕ) from hn) hn
  dsimp [F] at h
  norm_num at h
  have hAnchor : (rankWeight 60 : ℝ) ≤ (1368487294489296 : ℝ)/1125899906842624 := by
    simpa using (Rat.cast_le (K := ℝ)).2 rankWeight_sixty_upper
  have hPos : 0 ≤ (2 : ℝ)/(n : ℝ)^2 := by positivity
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  linarith

theorem ratio_adjacent_anchor_sixty : (157 : ℚ)/200 < ratio 250 0 2 := by
  have h := rankWeight_ceiling_sixty (n := 250) (by omega)
  rw [adjacent_ratio (by omega)]
  norm_num at h ⊢
  linarith

end GuptaParkingStop
