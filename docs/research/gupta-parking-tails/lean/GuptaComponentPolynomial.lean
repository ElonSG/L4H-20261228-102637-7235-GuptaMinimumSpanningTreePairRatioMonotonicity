import GuptaWeightIntegral

namespace GuptaComponentIntegral

open MstCut (Reach)
open MstComponent MstComponent.OrderBijection
open GuptaComponentCount GuptaSizeExpectation
open Finset
open scoped BigOperators Classical

variable {n : ℕ}

noncomputable def subgraphWeight (pool chosen : Finset (MstComponent.CompleteEdge n)) (q : ℝ) :=
  q ^ (pool.card - chosen.card) * (1-q) ^ chosen.card

theorem subgraphWeight_sum (pool : Finset (MstComponent.CompleteEdge n)) (q : ℝ) :
    ∑ es ∈ pool.powerset, subgraphWeight pool es q = 1 := by
  classical
  have h := Finset.prod_add (fun _ : MstComponent.CompleteEdge n => (1-q)) (fun _ => q) pool
  simp only [sub_add_cancel, Finset.prod_const_one, Finset.prod_const] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro es hes
  rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hes), mul_comm]
  rfl

abbrev rel (es : Finset (MstComponent.CompleteEdge n)) :=
  ChosenGraph fun e => decide (e ∈ es)

private theorem rel_symm {es : Finset (MstComponent.CompleteEdge n)} {x y : Fin n}
    (h : rel es x y) : rel es y x := by
  obtain ⟨e,he,h⟩ := h
  exact ⟨e,he,h.elim Or.inr Or.inl⟩

private theorem rel_iff (s : Finset (Fin n)) (es : Finset (MstComponent.CompleteEdge n))
    (x y : Fin n) :
    Induced (rel es) (· ∈ s) x y ↔
      Induced (rel (es ∩ internalEdges (· ∈ s))) (· ∈ s) x y := by
  constructor
  · rintro ⟨hx,hy,e,he,hEnds⟩
    refine ⟨hx,hy,e,?_,hEnds⟩
    apply decide_eq_true
    refine Finset.mem_inter.mpr ⟨of_decide_eq_true he,?_⟩
    rcases hEnds with ⟨hl,hr⟩|⟨hl,hr⟩
    · simp [internalEdges,hl,hr,hx,hy]
    · simp [internalEdges,hl,hr,hx,hy]
  · rintro ⟨hx,hy,e,he,hEnds⟩
    exact ⟨hx,hy,e,decide_eq_true (Finset.mem_inter.mp (of_decide_eq_true he)).1,hEnds⟩

private theorem internal_conn_iff (s : Finset (Fin n)) (r : Fin n)
    (es : Finset (MstComponent.CompleteEdge n)) :
    InternallyConnected (rel es) r (· ∈ s) ↔ connected r (· ∈ s) (es ∩ internalEdges (· ∈ s)) := by
  have hR : Induced (rel es) (· ∈ s) = Induced (rel (es ∩ internalEdges (· ∈ s))) (· ∈ s) :=
    funext fun u => funext fun v => propext (rel_iff s es u v)
  unfold connected InternallyConnected
  rw [hR]

private theorem chosen_no_cross_iff (s : Finset (Fin n))
    (es : Finset (MstComponent.CompleteEdge n)) :
    (∀ a b, rel es a b → (a ∈ s ↔ b ∈ s)) ↔
      es ⊆ (internalEdges (· ∈ s)) ∪ (internalEdges (· ∉ s)) := by
  classical
  constructor
  · intro h e he
    have heq := h (completeLeft e) (completeRight e) ⟨e,decide_eq_true he,Or.inl ⟨rfl,rfl⟩⟩
    by_cases hl : completeLeft e ∈ s
    · exact Finset.mem_union_left _ (by simp [internalEdges,hl,heq.mp hl])
    · exact Finset.mem_union_right _ (by simp [internalEdges,hl,mt heq.mpr hl])
  · rintro h a b ⟨e,he,hEnds⟩
    have hmem := h (of_decide_eq_true he)
    simp only [Finset.mem_union, internalEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rcases hEnds with ⟨hl,hr⟩ | ⟨hl,hr⟩ <;> rw [hl,hr] at hmem <;> tauto

private theorem block_iff_split (s : Finset (Fin n)) {r : Fin n} (hr : r ∈ s)
    (es : Finset (MstComponent.CompleteEdge n)) :
    block (rel es) r = s ↔
      connected r (· ∈ s) (es ∩ internalEdges (· ∈ s)) ∧
      es ⊆ internalEdges (· ∈ s) ∪ internalEdges (· ∉ s) := by
  have hc : block (rel es) r = s ↔ IsComponent (rel es) r (· ∈ s) := by
    constructor
    · intro h v
      rw [← h]
      exact mem_block
    · intro h
      ext v
      exact mem_block.trans (h v).symm
  rw [hc, component_iff rel_symm hr, internal_conn_iff, chosen_no_cross_iff]

private theorem split_card (s : Finset (Fin n)) :
    Fintype.card (MstComponent.CompleteEdge n) =
      (internalEdges (· ∈ s)).card + (internalEdges (· ∉ s)).card + crossing s := by
  classical
  have hab : Disjoint (internalEdges (· ∈ s)) (internalEdges (· ∉ s)) := by
    rw [Finset.disjoint_left]
    intro e h he
    simp only [internalEdges, Finset.mem_filter, Finset.mem_univ, true_and] at h he
    exact he.1 h.1
  have hbc : Disjoint (internalEdges (· ∈ s) ∪ internalEdges (· ∉ s))
      (GuptaOccupancy.crossingSet s) := by
    rw [Finset.disjoint_left]
    intro e h he
    simp only [internalEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at h
    apply (Finset.mem_filter.mp he).2
    rcases h with h | h
    · exact iff_of_true h.1 h.2
    · exact iff_of_false h.1 h.2
  have hUnion : (internalEdges (· ∈ s) ∪ internalEdges (· ∉ s)) ∪ GuptaOccupancy.crossingSet s =
      Finset.univ := by
    ext e
    simp only [internalEdges, GuptaOccupancy.crossingSet, Crosses, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_union, iff_true]
    tauto
  rw [crossing_eq, ← GuptaHarmonicWeight.crossingSet_card, ← Finset.card_union_of_disjoint hab,
    ← Finset.card_union_of_disjoint hbc, hUnion, Finset.card_univ]

private theorem split_weight (s : Finset (Fin n)) (q : ℝ)
    {es fs : Finset (MstComponent.CompleteEdge n)}
    (he : es ⊆ internalEdges (· ∈ s)) (hf : fs ⊆ internalEdges (· ∉ s)) :
    subgraphWeight Finset.univ (es ∪ fs) q =
      q^(crossing s) * (subgraphWeight (internalEdges (· ∈ s)) es q *
        subgraphWeight (internalEdges (· ∉ s)) fs q) := by
  have hd : Disjoint es fs := by
    rw [Finset.disjoint_left]
    intro e h he'
    have hn := hf he'
    have hm := he h
    simp only [internalEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hm hn
    exact hn.1 hm.1
  have hcard := split_card s
  have h₁ := Finset.card_le_card he
  have h₂ := Finset.card_le_card hf
  unfold subgraphWeight
  rw [Finset.card_union_of_disjoint hd, Finset.card_univ,
    show Fintype.card (MstComponent.CompleteEdge n) - (es.card+fs.card) =
      crossing s + ((internalEdges (· ∈ s)).card-es.card + ((internalEdges (· ∉ s)).card-fs.card)) by omega,
    pow_add, pow_add, pow_add]
  ring

theorem sum_subgraphs_component (s : Finset (Fin n)) {r : Fin n} (hr : r ∈ s) (q : ℝ) :
    (∑ es ∈ (Finset.univ : Finset (MstComponent.CompleteEdge n)).powerset.filter
      (fun es => block (rel es) r = s), subgraphWeight Finset.univ es q) =
    q^(crossing s) * connectivity r s q := by
  classical
  let inner := internalEdges (· ∈ s)
  let outer := internalEdges (· ∉ s)
  have hdisj : Disjoint inner outer := by
    rw [Finset.disjoint_left]
    intro e h he
    simp only [inner,outer,internalEdges,Finset.mem_filter,Finset.mem_univ,true_and] at h he
    exact he.1 h.1
  have hSplit (es fs : Finset (MstComponent.CompleteEdge n)) (he : es ⊆ inner) (hf : fs ⊆ outer) :
      (es ∪ fs) ∩ inner = es ∧ (es ∪ fs) ∩ outer = fs := by
    constructor
    · ext e
      have h₁ : e ∈ inner → e ∉ outer := fun hI hO => Finset.disjoint_left.mp hdisj hI hO
      simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨h,hIn⟩ => h.elim id (fun hF => (h₁ hIn (hf hF)).elim),
        fun h => ⟨Or.inl h,he h⟩⟩
    · ext e
      have h₁ : e ∈ inner → e ∉ outer := fun hI hO => Finset.disjoint_left.mp hdisj hI hO
      simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨h,hOut⟩ => h.elim (fun hE => (h₁ (he hE) hOut).elim) id,
        fun h => ⟨Or.inr h,hf h⟩⟩
  have hProd : (∑ es ∈ connectedSets r s, ∑ fs ∈ outer.powerset,
      q^(crossing s) * (subgraphWeight inner es q * subgraphWeight outer fs q)) =
      q^(crossing s)*connectivity r s q := by
    simp_rw [← Finset.mul_sum, subgraphWeight_sum outer q, mul_one]
    rfl
  rw [← hProd, ← Finset.sum_product (f := fun ef => q^(crossing s) *
    (subgraphWeight inner ef.1 q * subgraphWeight outer ef.2 q))]
  symm
  apply Finset.sum_bij (fun ef _ => ef.1 ∪ ef.2)
  · intro ef hef
    obtain ⟨hin,hout⟩ := Finset.mem_product.mp hef
    obtain ⟨hp,hc⟩ := Finset.mem_filter.mp hin
    have he : ef.1 ⊆ inner := Finset.mem_powerset.mp hp
    have hf : ef.2 ⊆ outer := Finset.mem_powerset.mp hout
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      (block_iff_split s hr _).mpr ⟨?_,Finset.union_subset_union he hf⟩⟩
    rw [(hSplit _ _ he hf).1]
    exact hc
  · intro ef hef gh hgh heq
    obtain ⟨he,hf⟩ := Finset.mem_product.mp hef
    obtain ⟨hg,hh⟩ := Finset.mem_product.mp hgh
    have hA := hSplit ef.1 ef.2 (Finset.mem_powerset.mp (Finset.mem_filter.mp he).1)
      (Finset.mem_powerset.mp hf)
    have hB := hSplit gh.1 gh.2 (Finset.mem_powerset.mp (Finset.mem_filter.mp hg).1)
      (Finset.mem_powerset.mp hh)
    rw [heq] at hA
    exact Prod.ext (hA.1.symm.trans hB.1) (hA.2.symm.trans hB.2)
  · intro es he
    have hh := (block_iff_split s hr es).mp (Finset.mem_filter.mp he).2
    refine ⟨(es ∩ inner, es ∩ outer),Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,hh.1⟩,
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩,?_⟩
    exact (Finset.inter_union_distrib_left _ _ _).symm.trans (Finset.inter_eq_left.mpr hh.2)
  · intro ef hef
    obtain ⟨he,hf⟩ := Finset.mem_product.mp hef
    exact (split_weight s q (Finset.mem_powerset.mp (Finset.mem_filter.mp he).1)
      (Finset.mem_powerset.mp hf)).symm

end GuptaComponentIntegral
