import GuptaDegreeIncrement

namespace GuptaBlockReward

open MstComponent GuptaSizeExpectation GuptaOccupancy GuptaDegreeIncrement
open Finset
open scoped BigOperators Classical

variable {n : ℕ}

private abbrev earlier (w : WeightOrder n) (i : Rank n) :=
  Before completeLeft completeRight (fun e => (w e).val) i.val

noncomputable def bridges (a b : Finset (Fin n)) : Finset (Edge n) :=
  Finset.univ.filter fun e =>
    (completeLeft e ∈ a ∧ completeRight e ∈ b) ∨
      (completeRight e ∈ a ∧ completeLeft e ∈ b)

private theorem sum_endpoint_reward (a b : Finset (Fin n)) (deg : Fin n → ℚ) :
    ∑ p ∈ a ×ˢ b, 2 * (deg p.1 + deg p.2) =
      2 * ((b.card : ℚ) * (∑ v ∈ a, deg v) + (a.card : ℚ) * ∑ v ∈ b, deg v) := by
  rw [Finset.sum_product, Finset.mul_sum]
  simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum]

/-- Before degrees are specialized to trees, the reward summed over bridges
is determined by the degree total of each of the two disjoint sets. -/
theorem sum_bridges (a b : Finset (Fin n)) (disj : Disjoint a b) (deg : Fin n → ℚ) :
    ∑ e ∈ bridges a b, 2 * (deg (completeLeft e) + deg (completeRight e)) =
      2 * ((b.card : ℚ) * (∑ v ∈ a, deg v) + (a.card : ℚ) * ∑ v ∈ b, deg v) := by
  classical
  rw [← sum_endpoint_reward]
  let orient (e : Edge n) : Fin n × Fin n :=
    if completeLeft e ∈ a then (completeLeft e, completeRight e)
    else (completeRight e, completeLeft e)
  apply Finset.sum_bij (fun e _ => orient e)
  · intro e he
    rcases (Finset.mem_filter.mp he).2 with h | h
    · simp [orient, h.1, h.2]
    · have hl : completeLeft e ∉ a := fun hl => Finset.disjoint_left.mp disj hl h.2
      simp [orient, hl, h.1, h.2]
  · intro e _ f _ eq
    have he : completeLeft e < completeRight e := e.property
    have hf : completeLeft f < completeRight f := f.property
    unfold orient at eq
    split_ifs at eq <;> simp only [Prod.mk.injEq] at eq
    · exact Subtype.ext (Prod.ext eq.1 eq.2)
    · rw [eq.1, eq.2] at he
      exact (lt_asymm hf he).elim
    · rw [eq.1, eq.2] at he
      exact (lt_asymm hf he).elim
    · exact Subtype.ext (Prod.ext eq.2 eq.1)
  · rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    have hy' : y ∉ a := fun h => Finset.disjoint_left.mp disj h hy
    by_cases hlt : x < y
    · let e : Edge n := ⟨(x,y),hlt⟩
      exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl ⟨hx,hy⟩⟩,
        by simp [orient, e, completeLeft, completeRight, hx]⟩
    · have hne : y ≠ x := fun h => hy' (h.symm ▸ hx)
      let e : Edge n := ⟨(y,x),lt_of_le_of_ne (le_of_not_gt hlt) hne⟩
      exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr ⟨hx,hy⟩⟩,
        by simp [orient, e, completeLeft, completeRight, hy']⟩
  · intro e _
    unfold orient
    split_ifs <;> simp [add_comm]

theorem sum_block_reward (w : WeightOrder n) (i : Rank n) (x y : Fin n)
    (distinct : block (earlier w i) x ≠ block (earlier w i) y) :
    let a := block (earlier w i) x
    let b := block (earlier w i) y
    let deg := fun v => (degree (acceptedPrefix w i.val) v : ℚ)
    ∑ e ∈ bridges a b, edgeReward w i e =
      2 * ((b.card : ℚ) * (∑ v ∈ a, deg v) + (a.card : ℚ) * ∑ v ∈ b, deg v) := by
  classical
  dsimp
  have symm {a b : Fin n} (h : earlier w i a b) : earlier w i b a := by
    obtain ⟨e,he,he'⟩ := h
    exact ⟨e,he,he'.elim Or.inr Or.inl⟩
  have disj : Disjoint (block (earlier w i) x) (block (earlier w i) y) := by
    rw [Finset.disjoint_left]
    intro z hx hy
    exact distinct ((block_eq_iff symm).mpr
      (reach_trans (mem_block.mp hx) (reach_symm symm (mem_block.mp hy))))
  rw [← sum_bridges _ _ disj]
  apply Finset.sum_congr rfl
  intro e he
  unfold edgeReward
  apply ite_eq_right
  intro h
  rcases (Finset.mem_filter.mp he).2 with ⟨hl,hr⟩ | ⟨hr,hl⟩
  · exact Finset.disjoint_left.mp disj (mem_block.mpr (reach_trans (mem_block.mp hl) h)) hr
  · exact Finset.disjoint_left.mp disj
      (mem_block.mpr (reach_trans (mem_block.mp hr) (reach_symm symm h))) hl

end GuptaBlockReward
