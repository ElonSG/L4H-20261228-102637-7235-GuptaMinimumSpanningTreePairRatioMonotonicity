import GuptaCoefficientEnclosure

namespace GuptaComponentIntegral

open Finset Polynomial GuptaSizeExpectation
open scoped BigOperators

private def rowLookup (rows : Array (Array ℤ)) (k d : ℕ) : ℤ :=
  ((rows[k]?).getD #[])[d]?.getD 0

private def nextCoeff (rows : Array (Array ℤ)) (n d : ℕ) : ℤ :=
  (if d = 0 then 1 else 0) -
    ∑ k ∈ Finset.Ico 1 n, ((n-1).choose (k-1) : ℤ) *
      (if k*(n-k) ≤ d then rowLookup rows k (d-k*(n-k)) else 0)

/-- Integer rows indexed by graph size and degree. Entries beyond the
degree bound return zero. -/
def coefficientRows : ℕ → Array (Array ℤ)
  | 0 => #[#[]]
  | n+1 =>
    let rows := coefficientRows n
    rows.push (Array.ofFn (fun d : Fin ((n+1).choose 2+1) => nextCoeff rows (n+1) d.val))

@[simp] theorem coefficientRows_size (n : ℕ) : (coefficientRows n).size = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [coefficientRows, ih]

private theorem previous_row (rows : Array (Array ℤ)) (row : Array ℤ) {k : ℕ}
    (hk : k < rows.size) (d : ℕ) :
    rowLookup (rows.push row) k d = rowLookup rows k d := by
  unfold rowLookup
  have hks : k < (rows.push row).size := by simpa only [Array.size_push] using Nat.lt_succ_of_lt hk
  rw [Array.getElem?_eq_getElem hks, Array.getElem?_eq_getElem hk, Array.getElem_push_lt hk]

private theorem new_row (rows : Array (Array ℤ)) (row : Array ℤ) (d : ℕ) :
    rowLookup (rows.push row) rows.size d = row[d]?.getD 0 := by
  unfold rowLookup
  have h : rows.size < (rows.push row).size := by simp
  rw [Array.getElem?_eq_getElem (xs := rows.push row) h, Array.getElem_push_eq]
  rfl

private theorem exact_rowLookup (through k d : ℕ) (hk : k ≤ through) :
    rowLookup (coefficientRows through) k d = (connectedPolynomial k).coeff d := by
  induction through generalizing k d with
  | zero =>
    have h : k = 0 := by omega
    subst k
    simp [coefficientRows, rowLookup, connectedPolynomial, Nat.strongRecOn_eq]
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le hk with hk | hk
    · subst k
      have hSize := coefficientRows_size t
      unfold coefficientRows
      conv_lhs => arg 2; rw [← hSize]
      rw [new_row]
      by_cases hD : d < (t+1).choose 2+1
      · rw [Array.getElem?_eq_getElem (by simpa using hD)]
        simp only [Array.getElem_ofFn, Option.getD_some]
        rw [connected_coeff_recurrence (t+1) d (by omega), nextCoeff]
        congr 1
        apply Finset.sum_congr rfl
        intro k hk
        have hkt : k ≤ t := by have := (Finset.mem_Ico.mp hk).2; omega
        rw [ih k _ hkt]
      · rw [Array.getElem?_eq_none (by simpa using hD)]
        simp only [Option.getD_none]
        symm
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (connected_degree_le (t+1)) (by omega))
    · unfold coefficientRows
      rw [previous_row _ _ (by simpa using hk)]
      exact ih k d (by omega)

/-- Weighted coefficient computed from the verified connectivity rows. -/
def weightedAt (rows : Array (Array ℤ)) (n d : ℕ) : ℤ :=
  ∑ k ∈ Finset.Ico 2 n, ((n-1).choose k : ℤ) *
    (if k*(n-k) ≤ d then rowLookup rows k (d-k*(n-k)) else 0)

theorem weightedAt_correct (through n d : ℕ) (hn : n ≤ through) :
    weightedAt (coefficientRows through) n d = (weightedPolynomial n).coeff d := by
  rw [weightedAt, weighted_coeff]
  apply Finset.sum_congr rfl
  intro k hk
  rw [exact_rowLookup _ _ _ ((Finset.mem_Ico.mp hk).2.le.trans hn)]

/-- The dense finite calculation, with the same signed floor rule as the
published sparse calculation. -/
def rowEnclosureFrom (coeff : ℕ → ℤ) (scale : ℤ) (n : ℕ) : ℤ × ℤ :=
  (scale + ∑ j ∈ Finset.range (n.choose 2), floorTerm scale (coeff (j+1)) (j+1),
   scale + ∑ j ∈ Finset.range (n.choose 2), upperTerm scale (coeff (j+1)) (j+1))

def rowEnclosure (rows : Array (Array ℤ)) (scale : ℤ) (n : ℕ) : ℤ × ℤ :=
  rowEnclosureFrom (weightedAt rows n) scale n

theorem rowEnclosure_correct {through n : ℕ} (hn : n ≤ through) (scale : ℤ) :
    ((rowEnclosure (coefficientRows through) scale n).1 : ℚ) ≤ (scale : ℚ) * rankWeight n ∧
    (scale : ℚ) * rankWeight n ≤ ((rowEnclosure (coefficientRows through) scale n).2 : ℚ) :=
  coefficient_enclosure n scale _ (fun j _ => weightedAt_correct through n (j+1) hn)

end GuptaComponentIntegral
