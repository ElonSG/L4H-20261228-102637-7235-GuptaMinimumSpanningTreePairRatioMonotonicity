import GuptaParkingFirstStopSound

namespace GuptaParkingStop

open Finset
open scoped BigOperators

theorem requestMoment_eq_firstStop {through k : ℕ} (hk : 0 < k) (hle : k ≤ through) :
    (∑ f ∈ parkingVectors k, totalRequest f) = (firstStopMoments through)[k]! := by
  symm
  apply firstStopMoments_correct requestMoment _ through k hk hle
  intro n hn
  simpa only [firstStopWeightedTerm, ← Nat.choose_eq_fast_choose] using requestMoment_recurrence hn

theorem firstStopMoment_at_ninety :
    ∀ k ∈ Ico (2 : ℕ) 91, (∑ f ∈ parkingVectors k, totalRequest f) = (firstStopMoments 90)[k]! := by
  intro k hk
  have h := Finset.mem_Ico.mp hk
  exact requestMoment_eq_firstStop (by omega) (by omega)

end GuptaParkingStop
