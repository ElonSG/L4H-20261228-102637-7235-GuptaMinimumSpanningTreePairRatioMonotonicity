import GuptaCircularParking
import GuptaParkingTilt

namespace GuptaParkingStop

open Finset
open scoped BigOperators Classical

theorem analyticParking_at_one (k : ℕ) (hk : 0 < k) :
    analyticParking k 1 = 1 / (k : ℝ) := by
  let _ : NeZero k := ⟨hk.ne'⟩
  have h := congrArg (fun n : ℕ => (n : ℝ)) (parking_card k)
  push_cast at h
  change ((parkingVectors k).card : ℝ) * (k : ℝ) = (k : ℝ)^(k-1) at h
  unfold analyticParking tiltProbability geometricNorm
  simp only [Real.one_rpow,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_range]
  have hp : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  field_simp [hp,pow_ne_zero _ hp]
  linear_combination h

end GuptaParkingStop
