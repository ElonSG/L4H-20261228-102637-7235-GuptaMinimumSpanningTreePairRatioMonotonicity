import GuptaFiniteComparison

namespace GuptaComponentIntegral

open Finset Polynomial GuptaSizeExpectation GuptaEdgeRatios
open scoped BigOperators

abbrev SparseRow := List (ℕ × ℤ)

private def mergeHead (head : ℕ × ℤ) (tail : SparseRow → SparseRow) : SparseRow → SparseRow
  | [] => head :: tail []
  | next :: remaining =>
    if head.1 < next.1 then head :: tail (next :: remaining)
    else if next.1 < head.1 then next :: mergeHead head tail remaining
    else
      let c := head.2 + next.2
      if c = 0 then tail remaining else (head.1,c) :: tail remaining

def mergeRows : SparseRow → SparseRow → SparseRow
  | [] => id
  | head :: tail => mergeHead head (mergeRows tail)

def shiftScaleRow (shift : ℕ) (factor : ℤ) (row : SparseRow) : SparseRow :=
  if factor = 0 then [] else row.map fun (j,c) => (shift+j, factor*c)

noncomputable def rowPolynomial : SparseRow → Polynomial ℤ
  | [] => 0
  | head :: tail => monomial head.1 head.2 + rowPolynomial tail

private theorem mergeHead_poly (head : ℕ × ℤ) (tail : SparseRow → SparseRow)
    (p : Polynomial ℤ) (ht : ∀ row, rowPolynomial (tail row) = p + rowPolynomial row)
    (row : SparseRow) :
    rowPolynomial (mergeHead head tail row) =
      monomial head.1 head.2 + p + rowPolynomial row := by
  induction row with
  | nil => simp [mergeHead,rowPolynomial,ht]
  | cons next rest ih =>
    rw [mergeHead]
    by_cases h₁ : head.1 < next.1
    · simp [h₁,rowPolynomial,ht,add_assoc]
    · by_cases h₂ : next.1 < head.1
      · simp only [h₁,h₂,ite_false,ite_true,rowPolynomial,ih]
        abel
      · have hEq : next.1 = head.1 := by omega
        rw [ite_eq_right h₁,ite_eq_right h₂]
        by_cases hz : head.2+next.2=0
        · simp only [hz,ite_true,ht,rowPolynomial,hEq]
          have hZero : monomial head.1 head.2 + monomial head.1 next.2 = 0 := by
            rw [← map_add, hz, map_zero]
          linear_combination -hZero
        · simp only [hz,ite_false,rowPolynomial,hEq,ht,map_add]
          abel

theorem mergeRows_poly (a b : SparseRow) :
    rowPolynomial (mergeRows a b) = rowPolynomial a + rowPolynomial b := by
  induction a generalizing b with
  | nil => simp [mergeRows,rowPolynomial]
  | cons head tail ih =>
    rw [mergeRows,mergeHead_poly head _ _ ih,rowPolynomial]

theorem shiftScaleRow_poly (shift : ℕ) (factor : ℤ) (row : SparseRow) :
    rowPolynomial (shiftScaleRow shift factor row) =
      C factor * X^shift * rowPolynomial row := by
  by_cases hf : factor = 0
  · simp [shiftScaleRow,hf,rowPolynomial]
  · simp only [shiftScaleRow,hf,ite_false]
    induction row with
    | nil => simp [rowPolynomial]
    | cons hc tl ih =>
      obtain ⟨j,c⟩ := hc
      simp only [List.map_cons,rowPolynomial,ih,mul_add,C_mul_X_pow_eq_monomial,monomial_mul_monomial]

private def sparseRowAt (rows : Array SparseRow) (k : ℕ) : SparseRow :=
  rows[k]?.getD []

private def sparseTerm (rows : Array SparseRow) (n : ℕ) (factor : ℕ → ℤ) (k : ℕ) : SparseRow :=
  shiftScaleRow (k*(n-k)) (factor k) (sparseRowAt rows k)

private def lowerTerms (rows : Array SparseRow) (n start : ℕ) (factor : ℕ → ℤ) : SparseRow :=
  (List.range (n-start)).foldl (fun acc j => mergeRows acc (sparseTerm rows n factor (j+start))) []

private theorem sum_range_list {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private theorem fold_merge_poly (acc : SparseRow) (f : ℕ → SparseRow) (indices : List ℕ) :
    rowPolynomial (indices.foldl (fun acc k => mergeRows acc (f k)) acc) =
      rowPolynomial acc + (indices.map (fun k => rowPolynomial (f k))).sum := by
  induction indices generalizing acc with
  | nil => simp
  | cons k ks ih => simp only [List.foldl_cons, ih, mergeRows_poly, List.map_cons, List.sum_cons, add_assoc]

private theorem lowerTerms_poly (rows : Array SparseRow) {n start : ℕ} (h : start ≤ n)
    (factor : ℕ → ℤ) :
    rowPolynomial (lowerTerms rows n start factor) =
      ∑ k ∈ Ico start n, C (factor k) * X^(k*(n-k)) * rowPolynomial (sparseRowAt rows k) := by
  rw [lowerTerms,fold_merge_poly,rowPolynomial,zero_add,sum_range_list]
  have hShift := Finset.sum_Ico_add'
    (fun k => C (factor k) * X^(k*(n-k)) * rowPolynomial (sparseRowAt rows k))
    0 (n-start) start
  rw [zero_add, Nat.sub_add_cancel h, Nat.Ico_zero_eq_range] at hShift
  rw [← hShift]
  exact Finset.sum_congr rfl (fun _ _ => shiftScaleRow_poly _ _ _)

def sparseConnected : ℕ → Array SparseRow
  | 0 => #[[]]
  | n+1 =>
    let rows := sparseConnected n
    rows.push (mergeRows [(0,1)] (lowerTerms rows (n+1) 1
      (fun k => -(Nat.fast_choose n (k-1) : ℤ))))

private theorem sparseConnected_size (n : ℕ) : (sparseConnected n).size = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sparseConnected,ih]

private theorem sparseRowAt_push_old (rows : Array SparseRow) (row : SparseRow) {k : ℕ}
    (hk : k < rows.size) :
    sparseRowAt (rows.push row) k = sparseRowAt rows k := by
  unfold sparseRowAt
  have hks : k < (rows.push row).size := by simp [Nat.lt_succ_of_lt hk]
  rw [Array.getElem?_eq_getElem hks, Array.getElem?_eq_getElem hk, Array.getElem_push_lt hk]

private theorem sparseRowAt_push_new (rows : Array SparseRow) (row : SparseRow) :
    sparseRowAt (rows.push row) rows.size = row := by
  unfold sparseRowAt
  rw [Array.getElem?_eq_getElem (by simp), Array.getElem_push_eq]
  rfl

theorem sparseConnected_poly {through k : ℕ} (hk : k ≤ through) :
    rowPolynomial (sparseRowAt (sparseConnected through) k) = connectedPolynomial k := by
  induction through generalizing k with
  | zero =>
    have hh : k = 0 := by omega
    subst k
    simp [sparseConnected,sparseRowAt,rowPolynomial,connectedPolynomial,Nat.strongRecOn_eq]
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hk with he | hlt
    · subst k
      rw [sparseConnected]
      conv_lhs => arg 1; arg 2; rw [← sparseConnected_size n]
      rw [sparseRowAt_push_new, mergeRows_poly, lowerTerms_poly _ (by omega),
        connectedPolynomial_recurrence (n+1) (by omega)]
      simp only [rowPolynomial, monomial_zero_left, C_1, add_zero, map_neg, neg_mul,
        ← Nat.choose_eq_fast_choose, Nat.add_sub_cancel]
      rw [Finset.sum_neg_distrib, sub_eq_add_neg]
      congr 2
      apply Finset.sum_congr rfl
      intro j hj
      rw [ih (Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2)]
    · rw [sparseConnected,sparseRowAt_push_old _ _ (by simpa only [sparseConnected_size] using hlt)]
      exact ih (by omega)

def sparseWeighted (rows : Array SparseRow) (n : ℕ) : SparseRow :=
  lowerTerms rows n 2 (fun k => (Nat.fast_choose (n-1) k : ℤ))

theorem sparseWeighted_poly {through n : ℕ} (hn : n ≤ through) (hMin : 2 ≤ n) :
    rowPolynomial (sparseWeighted (sparseConnected through) n) = weightedPolynomial n := by
  rw [sparseWeighted, lowerTerms_poly _ hMin, weightedPolynomial]
  simp only [← Nat.choose_eq_fast_choose]
  apply Finset.sum_congr rfl
  intro k hk
  rw [sparseConnected_poly ((Finset.mem_Ico.mp hk).2.le.trans hn)]


private noncomputable def exactRowSum : SparseRow → ℚ
  | [] => 0
  | (d,c) :: tail => (c : ℚ)/(d : ℚ) + exactRowSum tail

private theorem exactRowSum_eq (row : SparseRow) :
    exactRowSum row = (rowPolynomial row).sum (fun d c => (c : ℚ)/(d : ℚ)) := by
  induction row with
  | nil => simp [exactRowSum,rowPolynomial]
  | cons head tail ih =>
    simp only [exactRowSum,rowPolynomial,ih]
    rw [Polynomial.sum_add_index]
    · rw [Polynomial.sum_monomial_index]
      simp
    · intro d
      simp
    · intro d c c'
      simp [add_div]

private theorem exactRowSum_weight {through n : ℕ} (hn : n ≤ through) (hMin : 2 ≤ n) :
    rankWeight n = 1+exactRowSum (sparseWeighted (sparseConnected through) n) := by
  rw [exactRowSum_eq,sparseWeighted_poly hn hMin,rankWeight_eq_weighted_coeff]
  congr 1
  have h := Polynomial.sum_eq_of_subset
    (p := weightedPolynomial n) (fun d c => (c : ℚ)/(d : ℚ))
    (fun d => by simp)
    (s := Finset.range (n.choose 2+1)) (by
      intro d hd
      exact Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((le_natDegree_of_ne_zero (mem_support_iff.mp hd)).trans
          (weighted_degree_le n))))
  rw [h, Finset.sum_range_succ']
  simp

private def sparseLower (scale : ℤ) : SparseRow → ℤ
  | [] => 0
  | (d,c) :: tail => floorTerm scale c d + sparseLower scale tail

private def sparseUpper (scale : ℤ) : SparseRow → ℤ
  | [] => 0
  | (d,c) :: tail => upperTerm scale c d + sparseUpper scale tail

private theorem floorBounds (scale c : ℤ) (d : ℕ) :
    (floorTerm scale c d : ℚ) ≤ (scale : ℚ)*(c : ℚ)/(d : ℚ) ∧
      (scale : ℚ)*(c : ℚ)/(d : ℚ) ≤ (upperTerm scale c d : ℚ) := by
  have h : floorTerm scale c d = ⌊(scale : ℚ)*(c : ℚ)/(d : ℚ)⌋ := by
    rw [← Int.cast_mul, Rat.floor_intCast_div_natCast]
    rfl
  constructor
  · rw [h]
    exact Int.floor_le _
  · by_cases hc : c = 0
    · simp [hc,upperTerm]
    · rw [upperTerm, ite_eq_right hc, Int.cast_add, Int.cast_one, h]
      exact (Int.lt_floor_add_one _).le

private theorem rowBounds (scale : ℤ) (row : SparseRow) :
    (sparseLower scale row : ℚ) ≤ (scale : ℚ)*exactRowSum row ∧
      (scale : ℚ)*exactRowSum row ≤ (sparseUpper scale row : ℚ) := by
  induction row with
  | nil => simp [exactRowSum,sparseLower,sparseUpper]
  | cons head tail ih =>
    obtain ⟨d,c⟩ := head
    simp only [sparseLower,sparseUpper,exactRowSum,Int.cast_add,mul_add]
    have h := floorBounds scale c d
    rw [mul_div_assoc] at h
    exact ⟨add_le_add h.1 ih.1, add_le_add h.2 ih.2⟩

def sparseEnclosure (rows : Array SparseRow) (scale : ℤ) (n : ℕ) : ℤ × ℤ :=
  let row := sparseWeighted rows n
  (scale + sparseLower scale row, scale + sparseUpper scale row)

theorem sparseEnclosure_correct {through n : ℕ} (hn : n ≤ through) (hMin : 2 ≤ n) (scale : ℤ) :
    ((sparseEnclosure (sparseConnected through) scale n).1 : ℚ) ≤
      (scale : ℚ)*rankWeight n ∧
    (scale : ℚ)*rankWeight n ≤ ((sparseEnclosure (sparseConnected through) scale n).2 : ℚ) := by
  rw [exactRowSum_weight hn hMin]
  simp only [sparseEnclosure,Int.cast_add,mul_add,mul_one]
  exact ⟨add_le_add_right (rowBounds _ _).1 _, add_le_add_right (rowBounds _ _).2 _⟩

end GuptaComponentIntegral
