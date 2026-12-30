import Mathlib

namespace GuptaParkingStop

def countFromCircularParking (k : ℕ) : ℕ := k ^ (k - 2)

def outerRequestSum (k j : ℕ) : ℕ := (k - j) * (k + j - 1) / 2

/-- Raw first moments of the uniform parking-vector sets, indexed by size. -/
def firstStopWeightedTerm (moments : ℕ → ℕ) (k j : ℕ) : ℕ :=
  Nat.fast_choose (k-1) (j-1) * (k-j)^(k-j) *
    (moments j + countFromCircularParking j * outerRequestSum k j)

def firstStopMoments : ℕ → Array ℕ
  | 0 => #[0]
  | index + 1 =>
    let moments := firstStopMoments index
    let k := index + 1
    let all := k ^ (k-1) * (k-1)^2 / 2
    let failed := ∑ j ∈ Finset.Ico 1 k, firstStopWeightedTerm (fun i => moments[i]!) k j
    moments.push (all - failed)

/-- The array replay agrees with any sequence satisfying the first-stop recurrence. -/
theorem firstStopMoments_correct (requestMoment : ℕ → ℕ)
    (hrec : ∀ k, 0 < k → requestMoment k = k^(k-1)*(k-1)^2/2 -
      ∑ j ∈ Finset.Ico 1 k, firstStopWeightedTerm requestMoment k j)
    (through k : ℕ) (hk : 0 < k) (hle : k ≤ through) :
    (firstStopMoments through)[k]! = requestMoment k := by
  have hSize (n : ℕ) : (firstStopMoments n).size = n+1 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [firstStopMoments, ih]
  induction through generalizing k with
  | zero => omega
  | succ n ih =>
    by_cases h : k = n + 1
    · subst k
      have hlast : n + 1 < (firstStopMoments (n+1)).size := by rw [hSize]; omega
      rw [getElem!_pos (firstStopMoments (n+1)) (n+1) hlast]
      simp only [firstStopMoments]
      rw [Array.getElem_push]
      simp only [hSize, lt_irrefl, ↓reduceDIte]
      rw [hrec (n+1) (by omega)]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_Ico.mp hj
      simp only [firstStopWeightedTerm, ih j (by omega) (by omega)]
    · have hn : k ≤ n := by omega
      have hlt : k < (firstStopMoments n).size := by rw [hSize]; omega
      have hpush : k < (firstStopMoments (n+1)).size := by rw [hSize]; omega
      rw [getElem!_pos (firstStopMoments (n+1)) k hpush]
      simp only [firstStopMoments, Array.getElem_push_lt hlt]
      rw [← getElem!_pos (firstStopMoments n) k hlt]
      exact ih k hk hn

def momentScale : ℕ := 1000000000

def momentMaximum (k : ℕ) : ℕ := (k-1)^2 * countFromCircularParking k

def momentNumerator (moments : Array ℕ) (k : ℕ) : ℕ :=
  momentMaximum k - 2 * moments[k]!

def momentDenominator (k : ℕ) : ℕ := 2 * countFromCircularParking k * k^3

/-- Integer floor and ceiling for the scaled slope and weighted slope. -/
def roundedLower (moments : Array ℕ) (k : ℕ) : ℕ :=
  momentScale * momentNumerator moments k / momentDenominator k

def roundedWeightedUpper (moments : Array ℕ) (k : ℕ) : ℕ :=
  (momentScale * k * momentNumerator moments k + momentDenominator k - 1) /
    momentDenominator k

def replayMomentBounds (through : ℕ) : ℕ × ℕ × Bool :=
  let moments := firstStopMoments through
  let sizes := Finset.Ico 2 (through+1)
  (∑ k ∈ sizes, roundedLower moments k,
    ∑ k ∈ sizes, roundedWeightedUpper moments k,
    decide (∀ k ∈ sizes, 2 * moments[k]! ≤ momentMaximum k))

theorem firstStopMoments_small :
    firstStopMoments 5 = #[0, 0, 0, 2, 33, 528] := by
  decide +kernel

theorem replayMomentBounds_ninety :
    replayMomentBounds 90 = (471200346, 7724175301, true) := by
  decide +kernel

#print axioms firstStopMoments_small
#print axioms replayMomentBounds_ninety
#print axioms firstStopMoments_correct

end GuptaParkingStop
