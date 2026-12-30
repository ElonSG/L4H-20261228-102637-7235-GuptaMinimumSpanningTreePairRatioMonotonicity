import GuptaParkingDerivative

namespace GuptaParkingStop

open scoped BigOperators

theorem conditionalMean_zero_eq (k : ℕ) :
    conditionalMean k 0 =
      ((∑ f ∈ parkingVectors k, totalRequest f : ℕ) : ℝ) /
        ((parkingVectors k).card : ℝ) := by
  unfold conditionalMean GuptaExponentialMoments.tiltedMean GuptaExponentialMoments.moment
  simp [requestStatistic, Nat.cast_sum]

theorem conditionalMean_zero_eq_power (k : ℕ) (hk : 0 < k) :
    conditionalMean k 0 =
      (k : ℝ) * ((∑ f ∈ parkingVectors k, totalRequest f : ℕ) : ℝ) /
        ((k ^ (k - 1) : ℕ) : ℝ) := by
  rw [conditionalMean_zero_eq]
  let _ : NeZero k := ⟨hk.ne'⟩
  have hcard : (parkingVectors k).card * k = k ^ (k - 1) := parking_card k
  have hcardR : ((parkingVectors k).card : ℝ) * k = ((k ^ (k - 1) : ℕ) : ℝ) := by
    exact_mod_cast hcard
  rw [← hcardR, mul_comm ((parkingVectors k).card : ℝ)]
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [mul_div_mul_left _ _ hkR]

end GuptaParkingStop

#print axioms GuptaParkingStop.conditionalMean_zero_eq
#print axioms GuptaParkingStop.conditionalMean_zero_eq_power
