import GuptaOccupancy
import GuptaMergerCount
import GuptaWeightDifference

namespace GuptaHarmonicWeight

open MstComponent GuptaSizeExpectation GuptaOccupancy
open Finset
open scoped BigOperators Classical

variable {n : ℕ}

theorem crossingSet_card (s : Finset (Fin n)) :
    (crossingSet s).card = s.card * (n - s.card) := by
  classical
  let sides : Finset (Fin n × Fin n) := s ×ˢ sᶜ
  have hs : sides.card = s.card * (n - s.card) := by
    simp [sides, card_compl]
  rw [← hs]
  let orient (e : Edge n) : Fin n × Fin n :=
    if completeLeft e ∈ s then (completeLeft e, completeRight e)
    else (completeRight e, completeLeft e)
  apply Finset.card_bij (fun e _ => orient e)
  · intro e he
    have hc := (Finset.mem_filter.mp he).2
    unfold Crosses at hc
    by_cases hl : completeLeft e ∈ s
    · have hr : completeRight e ∉ s := fun h => hc (iff_of_true hl h)
      simp [sides, orient, hl, hr]
    · have hr : completeRight e ∈ s := by
        by_contra h
        exact hc (iff_of_false hl h)
      simp [sides, orient, hl, hr]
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
    have h : x ∈ s ∧ y ∉ s := by simpa [sides] using hxy
    obtain ⟨hx,hy⟩ := h
    by_cases hlt : x < y
    · let e : Edge n := ⟨(x,y),hlt⟩
      exact ⟨e, by simp [crossingSet, Crosses, e, completeLeft, completeRight, hx, hy],
        by simp [orient, e, completeLeft, completeRight, hx]⟩
    · have hne : y ≠ x := fun eq => hy (eq.symm ▸ hx)
      let e : Edge n := ⟨(y,x),lt_of_le_of_ne (le_of_not_gt hlt) hne⟩
      exact ⟨e, by simp [crossingSet, Crosses, e, completeLeft, completeRight, hx, hy],
        by simp [orient, e, completeLeft, completeRight, hy]⟩

theorem partition_card_sum {R : Fin n → Fin n → Prop}
    (symm : ∀ {a b}, R a b → R b a) :
    ∑ s ∈ partition R, s.card = n := by
  classical
  have hp : (partition R : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro s hs t ht hst
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp ht
    change Disjoint (block R x) (block R y)
    rw [Finset.disjoint_left]
    intro z hzx hzy
    exact hst ((block_eq_iff symm).mpr
      (reach_trans (mem_block.mp hzx) (reach_symm symm (mem_block.mp hzy))))
  have hu : (partition R).biUnion id = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    exact ⟨block R x, Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩,
      mem_block.mpr MstCut.Reach.start⟩
  simpa [hu] using (Finset.card_biUnion hp).symm

private abbrev earlier (w : WeightOrder n) (i : Rank n) :=
  Before completeLeft completeRight (fun e => (w e).val) i.val

private theorem earlier_symm (w : WeightOrder n) (i : Rank n) {x y : Fin n}
    (h : earlier w i x y) : earlier w i y x := by
  obtain ⟨e,he,hEnds⟩ := h
  exact ⟨e,he,hEnds.elim Or.inr Or.inl⟩

/-- The harmonic sum for a fixed edge order. Each threshold is weighted by
the reciprocal of the number of ranks still unprocessed. -/
noncomputable def harmonicOrderWeight (w : WeightOrder n) : ℚ :=
  ∑ i : Rank n, (((partition (earlier w i)).card : ℚ) - 1) /
    ((Fintype.card (Edge n) - i.val : ℕ) : ℚ)

noncomputable def meanHarmonicOrderWeight (n : ℕ) : ℚ :=
  (∑ w : WeightOrder n, harmonicOrderWeight w) / (orderCount n : ℚ)

private def componentWeight (n : ℕ) (s : Finset (Fin n)) : ℚ :=
  1 - (s.card : ℚ) / (n : ℚ)

private theorem componentWeight_sum (hn : 0 < n) (w : WeightOrder n) (i : Rank n) :
    ∑ s ∈ partition (earlier w i), componentWeight n s =
      ((partition (earlier w i)).card : ℚ) - 1 := by
  have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  unfold componentWeight
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Nat.cast_sum,
    partition_card_sum (earlier_symm w i), div_self hnq]
  simp

private def properSets (n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun s => s.card ∈ Finset.Ico 1 n

private def currently (s : Finset (Fin n)) (w : WeightOrder n) (i : Rank n) : Prop :=
  s ∈ partition (earlier w i)

private theorem currently_iff_component {s : Finset (Fin n)} {x : Fin n} (hx : x ∈ s)
    (w : WeightOrder n) (i : Rank n) :
    currently s w i ↔
      IsComponent (prefixRelation (FiniteRankHazard.prefixEdges w i.val)) x (· ∈ s) := by
  rw [prefixRelation_eq]
  have eqBlock : IsComponent (earlier w i) x (· ∈ s) ↔ block (earlier w i) x = s := by
    constructor
    · intro h
      ext z
      exact mem_block.trans (h z).symm
    · intro h z
      exact h ▸ mem_block
  rw [eqBlock]
  unfold currently partition
  constructor
  · intro h
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp h
    exact ((block_eq_iff (earlier_symm w i)).mpr (mem_block.mp hx)).symm
  · intro h
    exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,h⟩

private theorem sum_currently_eq (hn : 0 < n) (w : WeightOrder n) (i : Rank n) :
    (((partition (earlier w i)).card : ℚ) - 1) =
      ∑ s ∈ properSets n, if currently s w i then componentWeight n s else 0 := by
  classical
  rw [← componentWeight_sum hn w i]
  unfold properSets
  rw [Finset.sum_filter]
  symm
  calc
    _ = ∑ s ∈ partition (earlier w i),
        if s.card ∈ Finset.Ico 1 n then (if currently s w i then componentWeight n s else 0) else 0 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro s _ hns
      simp [currently, hns]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s hs
      have hcur : currently s w i := hs
      by_cases hProper : s.card ∈ Finset.Ico 1 n
      · simp [hProper, hcur]
      · obtain ⟨x,_,hBlock⟩ := Finset.mem_image.mp hs
        have hPos : 0 < s.card := hBlock ▸ (block_nonempty _ x).card_pos
        have hLe : s.card ≤ n := by simpa using Finset.card_le_univ s
        have hEq : s.card = n := by
          simp only [Finset.mem_Ico] at hProper
          omega
        have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
        simp [componentWeight, hEq, hnq]

private theorem sum_rank_contribution (hn : 0 < n) {s : Finset (Fin n)}
    (hs : s ∈ properSets n) :
    ∑ i : Rank n, ∑ w : WeightOrder n,
      (if currently s w i then componentWeight n s else 0) /
        ((Fintype.card (Edge n) - i.val : ℕ) : ℚ) =
      (fixedCount s : ℚ) / ((n : ℚ) * (s.card : ℚ)) := by
  classical
  have hcard := Finset.mem_Ico.mp (Finset.mem_filter.mp hs).2
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have hex : ∃ y : Fin n, y ∉ s := by
    by_contra h
    push Not at h
    have hall : s = Finset.univ := Finset.eq_univ_of_forall h
    simpa [hall] using hcard.2
  obtain ⟨y,hy⟩ := hex
  have hPresent (i : Rank n) :
      ∑ w : WeightOrder n, (if currently s w i then componentWeight n s else 0) =
        componentWeight n s * (presentCount s x i : ℚ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    apply congrArg (fun k : ℕ => (k : ℚ))
    unfold presentCount FiniteRankHazard.countPrefix
    apply congrArg Finset.card
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact currently_iff_component hx w i
  have hN : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hK : (s.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hCross : ((n : ℚ) - (s.card : ℚ)) ≠ 0 := by
    exact sub_ne_zero.mpr (fun h => (Nat.ne_of_gt hcard.2) (Nat.cast_injective h))
  have hOccup := harmonicOccupancy hx hy
  rw [← fixedCount_eq_rooted hx, crossingSet_card, Nat.cast_mul,
    Nat.cast_sub (Nat.le_of_lt hcard.2)] at hOccup
  calc
    _ = componentWeight n s * ∑ i : Rank n, (presentCount s x i : ℚ) /
        ((Fintype.card (Edge n) - i.val : ℕ) : ℚ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_div, hPresent, mul_div_assoc]
    _ = _ := by
      rw [← hOccup]
      unfold componentWeight
      field_simp

private theorem meanHarmonicOrderWeight_eq_sum (hn : 0 < n) :
    meanHarmonicOrderWeight n = ∑ k ∈ Finset.Ico 1 n, sizeFrequency n k := by
  classical
  unfold meanHarmonicOrderWeight harmonicOrderWeight
  have hSwap :
      (∑ w : WeightOrder n, ∑ i : Rank n,
        (((partition (earlier w i)).card : ℚ) - 1) /
          ((Fintype.card (Edge n) - i.val : ℕ) : ℚ)) =
      ∑ s ∈ properSets n, (fixedCount s : ℚ) / ((n : ℚ) * (s.card : ℚ)) := by
    let term (w : WeightOrder n) (i : Rank n) (s : Finset (Fin n)) : ℚ :=
      (if currently s w i then componentWeight n s else 0) /
        ((Fintype.card (Edge n) - i.val : ℕ) : ℚ)
    calc
      _ = ∑ w : WeightOrder n, ∑ i : Rank n, ∑ s ∈ properSets n, term w i s := by
        simp_rw [sum_currently_eq hn, Finset.sum_div, term]
      _ = ∑ i : Rank n, ∑ w : WeightOrder n, ∑ s ∈ properSets n, term w i s := Finset.sum_comm
      _ = ∑ i : Rank n, ∑ s ∈ properSets n, ∑ w : WeightOrder n, term w i s :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ s ∈ properSets n, ∑ i : Rank n, ∑ w : WeightOrder n, term w i s := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun s hs => sum_rank_contribution hn hs)
  rw [hSwap, Finset.sum_div]
  have hMaps (s : Finset (Fin n)) (hs : s ∈ properSets n) :
      s.card ∈ Finset.Ico 1 n := (Finset.mem_filter.mp hs).2
  rw [← Finset.sum_fiberwise_of_maps_to hMaps]
  apply Finset.sum_congr rfl
  intro k hk
  have he : ((properSets n).filter fun s => s.card = k) = setsOfSize n k := by
    ext s
    simp only [properSets, setsOfSize, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨And.right,fun h => ⟨h.symm ▸ hk,h⟩⟩
  rw [he, sizeFrequency_eq_fixed]
  apply Finset.sum_congr rfl
  intro s hs
  have hks := (Finset.mem_powersetCard.mp hs).2
  rw [hks, div_div, mul_comm _ (orderCount n : ℚ)]

private theorem sizeFrequency_one (hn : 0 < n) : sizeFrequency n 1 = 1 := by
  classical
  have hf {s : Finset (Fin n)} (hs : s ∈ setsOfSize n 1) :
      fixedCount s = orderCount n := by
    obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hs).2
    unfold fixedCount
    have hAll (w : WeightOrder n) : ever w ({x} : Finset (Fin n)) := by
      refine ⟨x,0,fun v => ?_⟩
      change v ∈ ({x} : Finset (Fin n)) ↔ _
      rw [Finset.mem_singleton]
      constructor
      · rintro rfl
        exact MstCut.Reach.start
      · intro h
        cases h with
        | start => rfl
        | step _ hd => obtain ⟨_,ht,_,_⟩ := hd; omega
    simp [hAll, orderCount]
  have hCard : (setsOfSize n 1).card = n := by simp [setsOfSize, Finset.card_powersetCard]
  let hasOrder : Nonempty (WeightOrder n) := ⟨Fintype.equivFin _⟩
  have ho : (orderCount n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  rw [sizeFrequency_eq_fixed]
  calc
    _ = ∑ _s ∈ setsOfSize n 1, (1 : ℚ) / (n : ℚ) := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [hf hs, Nat.cast_one, mul_one, ← div_div, div_self ho]
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, hCard, ← mul_div_assoc, mul_one, div_self hnq]

/-- The finite average of the Kruskal rank spacing sum is the size-frequency
expression used in the written solution. -/
theorem meanHarmonicOrderWeight_eq_rankWeight (hn : 2 ≤ n) :
    meanHarmonicOrderWeight n = rankWeight n := by
  have hRange : Finset.Ico 1 n = insert 1 (Finset.Ico 2 n) := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  rw [meanHarmonicOrderWeight_eq_sum (by omega), hRange,
    Finset.sum_insert (by simp), sizeFrequency_one (by omega), rankWeight]

end GuptaHarmonicWeight
