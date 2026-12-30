import GuptaComponentPolynomial

namespace GuptaComponentIntegral

open MstCut (Reach)
open GuptaSizeExpectation
open Finset
open scoped BigOperators Classical

variable {n : ℕ}

private def rootedSets (r : Fin n) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun s => r ∈ s

private theorem rooted_sets_card (r : Fin n) {k : ℕ} (hk : 0 < k) :
    ((rootedSets r).filter fun s => s.card = k).card = (n-1).choose (k-1) := by
  classical
  let rest := (Finset.univ : Finset (Fin n)).erase r
  have hCard : rest.card = n-1 := by simp [rest, Finset.card_erase_of_mem (Finset.mem_univ r)]
  rw [← hCard, ← Finset.card_powersetCard]
  apply Finset.card_bij (fun s _ => s.erase r)
  · intro s hs
    obtain ⟨hm,hcs⟩ := Finset.mem_filter.mp hs
    refine Finset.mem_powersetCard.mpr ⟨?_,?_⟩
    · intro y hy
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1,Finset.mem_univ _⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hm).2,hcs]
  · intro s hs t ht h
    have hsr := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
    have htr := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
    simpa only [Finset.insert_erase hsr,Finset.insert_erase htr] using congrArg (insert r) h
  · intro t ht
    obtain ⟨hsub,hct⟩ := Finset.mem_powersetCard.mp ht
    have hn : r ∉ t := fun h => Finset.notMem_erase r Finset.univ (hsub h)
    have hIns : (insert r t).card = k := by
      rw [Finset.card_insert_of_notMem hn,hct]
      omega
    exact ⟨insert r t,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_insert_self _ _⟩,hIns⟩,
      Finset.erase_insert hn⟩

private theorem sum_rooted_components (r : Fin n) (q : ℝ) :
    ∑ s ∈ rootedSets r, q^(crossing s)*connectivity r s q = 1 := by
  classical
  let all : Finset (Finset (MstComponent.CompleteEdge n)) := (Finset.univ : Finset (MstComponent.CompleteEdge n)).powerset
  have hMaps (es : Finset (MstComponent.CompleteEdge n)) (_ : es ∈ all) :
      block (rel es) r ∈ rootedSets r :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,mem_block.mpr Reach.start⟩
  have h := Finset.sum_fiberwise_of_maps_to hMaps (fun es => subgraphWeight Finset.univ es q)
  change (∑ s ∈ rootedSets r, ∑ es ∈ all.filter (fun es => block (rel es) r = s),
    subgraphWeight Finset.univ es q) = _ at h
  rw [subgraphWeight_sum Finset.univ q] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro s hs
  exact (sum_subgraphs_component s (Finset.mem_filter.mp hs).2 q).symm

private theorem rooted_components_by_size (r : Fin n) (q : ℝ) :
    ∑ k ∈ Finset.Icc 1 n, ((n-1).choose (k-1) : ℝ) *
      q^(k*(n-k))*standardPolynomial k q = 1 := by
  classical
  have hMap (s : Finset (Fin n)) (hs : s ∈ rootedSets r) : s.card ∈ Finset.Icc 1 n := by
    apply Finset.mem_Icc.mpr
    exact ⟨Finset.card_pos.mpr ⟨r,(Finset.mem_filter.mp hs).2⟩,by simpa using Finset.card_le_univ s⟩
  rw [← sum_rooted_components r q, ← Finset.sum_fiberwise_of_maps_to hMap]
  apply Finset.sum_congr rfl
  intro k hk
  have hK : 0 < k := (Finset.mem_Icc.mp hk).1
  have hTerm (s : Finset (Fin n)) (hs : s ∈ (rootedSets r).filter (fun s => s.card = k)) :
      q^(crossing s)*connectivity r s q = q^(k*(n-k))*standardPolynomial k q := by
    obtain ⟨hr,hcs⟩ := Finset.mem_filter.mp hs
    rw [crossing_eq,hcs,connectivity_standard s hcs (Finset.mem_filter.mp hr).2 ⟨0,hK⟩]
    unfold standardPolynomial
    rw [dite_eq_left hK]
  rw [Finset.sum_congr rfl hTerm, Finset.sum_const, nsmul_eq_mul, rooted_sets_card r hK]
  ring

/-- Reliability-polynomial recurrence obtained by partitioning edge sets
according to the component of a fixed root. -/
theorem standardPolynomial_recurrence (n : ℕ) (hn : 0 < n) (q : ℝ) :
    standardPolynomial n q =
      1 - ∑ k ∈ Finset.Ico 1 n,
        ((n-1).choose (k-1) : ℝ) * q^(k*(n-k)) * standardPolynomial k q := by
  classical
  have h := rooted_components_by_size (⟨0,hn⟩ : Fin n) q
  have hRange : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_insert]
    omega
  rw [hRange, Finset.sum_insert (by simp)] at h
  simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, Nat.mul_zero, pow_zero, one_mul] at h
  exact eq_sub_of_add_eq h

end GuptaComponentIntegral
