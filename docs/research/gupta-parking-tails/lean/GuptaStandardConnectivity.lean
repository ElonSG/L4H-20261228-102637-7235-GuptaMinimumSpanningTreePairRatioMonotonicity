import GuptaSizeIntegral
import Mathlib.Data.Finset.Sort

namespace GuptaComponentIntegral

open MstCut (Reach)
open MstComponent MstComponent.OrderBijection
open GuptaComponentCount GuptaSizeExpectation
open Finset
open scoped BigOperators Classical

variable {n k : ℕ}

private def mapEdge (σ : Fin k ↪o Fin n) : MstComponent.CompleteEdge k ↪ MstComponent.CompleteEdge n where
  toFun e := ⟨(σ (completeLeft e),σ (completeRight e)),σ.strictMono e.property⟩
  inj' _ _ eq := Subtype.ext (Prod.ext
    (σ.injective (congrArg completeLeft eq))
    (σ.injective (congrArg completeRight eq)))

private theorem internal_mem {s : Finset (Fin n)} (e : MstComponent.CompleteEdge n) :
    e ∈ internalEdges (· ∈ s) ↔ completeLeft e ∈ s ∧ completeRight e ∈ s := by
  simp [internalEdges]

private theorem map_internal (s : Finset (Fin n)) (hk : s.card = k) :
    (Finset.univ : Finset (MstComponent.CompleteEdge k)).map (mapEdge (s.orderEmbOfFin hk)) =
      internalEdges (· ∈ s) := by
  let σ := s.orderEmbOfFin hk
  ext e
  rw [Finset.mem_map, internal_mem]
  constructor
  · rintro ⟨f,_,rfl⟩
    exact ⟨s.orderEmbOfFin_mem hk _,s.orderEmbOfFin_mem hk _⟩
  · rintro ⟨ha,hb⟩
    have hr (a : Fin n) (ha : a ∈ s) : ∃ i, σ i = a := by
      change a ∈ Set.range σ
      simpa [σ] using ha
    obtain ⟨a,ha⟩ := hr _ ha
    obtain ⟨b,hb⟩ := hr _ hb
    have hab : a < b := σ.lt_iff_lt.mp (ha.symm ▸ hb.symm ▸ e.property)
    exact ⟨⟨(a,b),hab⟩,Finset.mem_univ _,Subtype.ext (Prod.ext ha hb)⟩

private theorem small_internal :
    internalEdges (fun x : Fin k => x ∈ (Finset.univ : Finset (Fin k))) =
      (Finset.univ : Finset (MstComponent.CompleteEdge k)) := by ext e; simp [internalEdges]

private theorem chosen_mapped_iff {σ : Fin k ↪o Fin n} (es : Finset (MstComponent.CompleteEdge k))
    (u v : Fin k) :
    ChosenGraph (fun e => decide (e ∈ es.map (mapEdge σ))) (σ u) (σ v) ↔
      ChosenGraph (fun e => decide (e ∈ es)) u v := by
  classical
  unfold ChosenGraph
  simp only [decide_eq_true_eq, Finset.mem_map]
  constructor
  · rintro ⟨f,⟨e,he,rfl⟩,h⟩
    refine ⟨e,he,h.imp ?_ ?_⟩
    · exact fun heq => ⟨σ.injective heq.1,σ.injective heq.2⟩
    · exact fun heq => ⟨σ.injective heq.1,σ.injective heq.2⟩
  · rintro ⟨e,he,h⟩
    refine ⟨mapEdge σ e,⟨e,he,rfl⟩,h.imp ?_ ?_⟩
    · exact fun heq => ⟨congrArg σ heq.1,congrArg σ heq.2⟩
    · exact fun heq => ⟨congrArg σ heq.1,congrArg σ heq.2⟩

private theorem reach_map {α β : Type*} {R : α → α → Prop} {S : β → β → Prop}
    (f : α → β) (hf : ∀ {a b}, R a b → S (f a) (f b))
    {a b : α} (h : Reach R a b) : Reach S (f a) (f b) := by
  induction h with
  | start => exact Reach.start
  | step _ hAB ih => exact Reach.step ih (hf hAB)

private theorem connected_mapped_iff (s : Finset (Fin n)) (hk : s.card = k)
    (r : Fin k) (es : Finset (MstComponent.CompleteEdge k)) :
    connected (s.orderEmbOfFin hk r) (· ∈ s) (es.map (mapEdge (s.orderEmbOfFin hk))) ↔
      connected r (· ∈ (Finset.univ : Finset (Fin k))) es := by
  classical
  let σ := s.orderEmbOfFin hk
  let back (x : Fin n) : Fin k := if hx : x ∈ s then (s.orderIsoOfFin hk).symm ⟨x,hx⟩ else r
  have hback (x : Fin n) (hx : x ∈ s) : σ (back x) = x := by
    simp only [back, dite_eq_left hx, σ, ← Finset.coe_orderIsoOfFin_apply]
    rw [(s.orderIsoOfFin hk).apply_symm_apply]
  have hσ (v : Fin k) : back (σ v) = v :=
    σ.injective (hback _ (s.orderEmbOfFin_mem hk v))
  let R := Induced (ChosenGraph (fun e => decide (e ∈ es))) (· ∈ (Finset.univ : Finset (Fin k)))
  let S := Induced (ChosenGraph (fun e => decide (e ∈ es.map (mapEdge σ)))) (· ∈ s)
  have hForward {a b : Fin k} (h : R a b) : S (σ a) (σ b) := by
    exact ⟨s.orderEmbOfFin_mem hk a,s.orderEmbOfFin_mem hk b,(chosen_mapped_iff es a b).mpr h.2.2⟩
  have hBackward {a b : Fin n} (h : S a b) : R (back a) (back b) := by
    refine ⟨Finset.mem_univ _,Finset.mem_univ _,(chosen_mapped_iff (σ := σ) es (back a) (back b)).mp ?_⟩
    rw [hback a h.1,hback b h.2.1]
    exact h.2.2
  constructor
  · intro h v _
    have hw := reach_map back hBackward (h (σ v) (s.orderEmbOfFin_mem hk v))
    change Reach R (back (σ r)) (back (σ v)) at hw
    simpa only [hσ] using hw
  · intro h v hv
    have hw := reach_map σ hForward (h (back v) (Finset.mem_univ _))
    simpa only [hback v hv] using hw

theorem connectivity_standard_at_root (s : Finset (Fin n)) (hk : s.card = k)
    (r : Fin k) (q : ℝ) :
    connectivity (s.orderEmbOfFin hk r) s q =
      connectivity r (Finset.univ : Finset (Fin k)) q := by
  classical
  let σ := s.orderEmbOfFin hk
  let emb := mapEdge σ
  have ha : internalEdges (· ∈ s) = Finset.univ.map emb := (map_internal s hk).symm
  unfold connectivity
  symm
  apply Finset.sum_bij (fun es _ => es.map emb)
  · intro es hm
    obtain ⟨hp,hc⟩ := Finset.mem_filter.mp hm
    have hsub : es.map emb ⊆ internalEdges (· ∈ s) := by
      rw [ha,Finset.map_subset_map]
      exact Finset.subset_univ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub,(connected_mapped_iff s hk r es).mpr hc⟩
  · exact fun a _ b _ eq => Finset.map_injective emb eq
  · intro es hm
    obtain ⟨hp,hc⟩ := Finset.mem_filter.mp hm
    have hsub : es ⊆ Finset.univ.map emb := ha ▸ Finset.mem_powerset.mp hp
    let pre := Finset.univ.filter (fun e => emb e ∈ es)
    have he : pre.map emb = es := by
      ext e
      constructor
      · intro h
        obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp h
        exact (Finset.mem_filter.mp hf).2
      · intro h
        obtain ⟨f,_,rfl⟩ := Finset.mem_map.mp (hsub h)
        exact Finset.mem_map.mpr ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
    exact ⟨pre,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by rw [small_internal]; exact Finset.subset_univ _),
      (connected_mapped_iff s hk r pre).mp (he.symm ▸ hc)⟩,he⟩
  · intro es _
    rw [Finset.card_map, ha, Finset.card_map, small_internal]

private theorem small_connected_root {es : Finset (MstComponent.CompleteEdge k)} (r t : Fin k) :
    connected r (· ∈ (Finset.univ : Finset (Fin k))) es ↔
      connected t (· ∈ (Finset.univ : Finset (Fin k))) es := by
  let R := Induced (ChosenGraph (fun e => decide (e ∈ es))) (· ∈ (Finset.univ : Finset (Fin k)))
  have symm {x y : Fin k} (h : R x y) : R y x := by
    obtain ⟨hx,hy,e,he,hEnds⟩ := h
    exact ⟨hy,hx,e,he,hEnds.elim Or.inr Or.inl⟩
  constructor
  · intro h v hv
    exact reach_trans (reach_symm symm (h t (Finset.mem_univ _))) (h v hv)
  · intro h v hv
    exact reach_trans (reach_symm symm (h r (Finset.mem_univ _))) (h v hv)

theorem connectivity_standard (s : Finset (Fin n)) (hk : s.card = k) {x : Fin n}
    (hx : x ∈ s) (r : Fin k) (q : ℝ) :
    connectivity x s q = connectivity r (Finset.univ : Finset (Fin k)) q := by
  classical
  let t := (s.orderIsoOfFin hk).symm ⟨x,hx⟩
  have ht : s.orderEmbOfFin hk t = x := by
    rw [← Finset.coe_orderIsoOfFin_apply, (s.orderIsoOfFin hk).apply_symm_apply]
  rw [← ht, connectivity_standard_at_root s hk t q]
  unfold connectivity
  congr 1
  ext es
  simp only [connectedSets, Finset.mem_filter]
  exact and_congr_right (fun _ => small_connected_root t r)

end GuptaComponentIntegral
