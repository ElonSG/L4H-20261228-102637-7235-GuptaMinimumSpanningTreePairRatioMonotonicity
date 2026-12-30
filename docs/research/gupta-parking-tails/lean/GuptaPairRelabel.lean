import GuptaEdgePairCounting
import GuptaRelabel
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.FinCases

namespace GuptaPairRelabel

open MstComponent GuptaOccupancy GuptaDegreeIncrement GuptaSizeExpectation GuptaEdgePairCounting
open Finset
open scoped BigOperators Classical

variable {n : ℕ}

noncomputable def bothCount (e f : Edge n) : ℕ :=
  (Finset.univ.filter fun w : WeightOrder n => e ∈ finalEdges w ∧ f ∈ finalEdges w).card

private theorem accepted_relabel (σ : Equiv.Perm (Fin n)) (w : WeightOrder n) (e : Edge n) :
    Accepted (relabelOrder σ w) (edgePerm σ e) ↔ Accepted w e := by
  have he := relabel_has_ends σ e
  change HasEnds (edgePerm σ e) (σ (completeLeft e)) (σ (completeRight e)) at he
  unfold Accepted
  rw [ranked_cut_iff_separate, ranked_cut_iff_separate]
  have hr : relabelOrder σ w (edgePerm σ e) = w e := by
    change w ((edgePerm σ).symm (edgePerm σ e)) = _
    rw [Equiv.symm_apply_apply]
  rw [hr]
  unfold HasEnds at he
  rcases he with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · rw [hl,hr]
    exact not_congr (reach_relabel σ (before_relabel σ w _) _ _)
  · rw [hl,hr]
    have h := reach_relabel σ (before_relabel σ w (w e).val) (completeRight e) (completeLeft e)
    have hRev :
      MstCut.Reach (earlier w (w e).val) (completeRight e) (completeLeft e) ↔
        MstCut.Reach (earlier w (w e).val) (completeLeft e) (completeRight e) :=
      ⟨reach_symm (earlier_symm w _),reach_symm (earlier_symm w _)⟩
    exact not_congr (h.trans hRev)

theorem bothCount_relabel (σ : Equiv.Perm (Fin n)) (e f : Edge n) :
    bothCount (edgePerm σ e) (edgePerm σ f) = bothCount e f := by
  classical
  unfold bothCount
  symm
  apply Finset.card_bij (fun w _ => relabelOrder σ w)
  · intro w hw
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, mem_finalEdges_iff,
      accepted_relabel] using hw
  · exact fun _ _ _ _ h => (relabelOrder σ).injective h
  · intro w hw
    obtain ⟨v,rfl⟩ := (relabelOrder σ).surjective w
    refine ⟨v,?_,rfl⟩
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, mem_finalEdges_iff,
      accepted_relabel] using hw

private theorem relabel_orderedEdge (σ : Equiv.Perm (Fin n)) (x y : Fin n) (h : x ≠ y) :
    edgePerm σ (orderedEdge x y h) = orderedEdge (σ x) (σ y) (σ.injective.ne h) := by
  refine ends_unique ?_ (ordered_has_ends _ _ _)
  have he := ordered_has_ends x y h
  have hh := relabel_has_ends σ (orderedEdge x y h)
  change HasEnds (edgePerm σ (orderedEdge x y h)) _ _ at hh
  unfold HasEnds at *
  rcases he with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · simpa [hx,hy] using hh
  · rw [hx,hy] at hh
    exact hh.elim Or.inr Or.inl

private def initialVerts (k : ℕ) (h : k ≤ n) : Fin k ↪ Fin n where
  toFun j := ⟨j.val,lt_of_lt_of_le j.isLt h⟩
  inj' _ _ he := Fin.ext (congrArg (fun v : Fin n => v.val) he)

private def pairFromTriple (v : Fin 3 ↪ Fin n) : Edge n × Edge n :=
  (orderedEdge (v 0) (v 1) (v.injective.ne (by decide)),
   orderedEdge (v 0) (v 2) (v.injective.ne (by decide)))

private def pairFromQuadruple (v : Fin 4 ↪ Fin n) : Edge n × Edge n :=
  (orderedEdge (v 0) (v 1) (v.injective.ne (by decide)),
   orderedEdge (v 2) (v 3) (v.injective.ne (by decide)))

private theorem bothCount_chosen_initial {a b : ℕ} {e f : Edge n}
    (hl : (completeLeft e).val = 0) (hr : (completeRight e).val = 1)
    (hl' : (completeLeft f).val = a) (hr' : (completeRight f).val = b) :
    bothCount e f = pairCount n a b := by
  classical
  unfold bothCount pairCount
  simp only [mem_finalEdges_iff_selectedEdge, hl, hr, hl', hr']

private theorem pairFromTriple_count (hn : 3 ≤ n) (v : Fin 3 ↪ Fin n) :
    bothCount (pairFromTriple v).1 (pairFromTriple v).2 = pairCount n 0 2 := by
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (initialVerts 3 hn) v
    (initialVerts 3 hn).injective v.injective
  have h := bothCount_relabel σ (pairFromTriple (initialVerts 3 hn)).1 (pairFromTriple (initialVerts 3 hn)).2
  simp only [pairFromTriple, relabel_orderedEdge, hσ] at h
  exact h.trans (bothCount_chosen_initial rfl rfl rfl rfl)

private theorem pairFromQuadruple_count (hn : 4 ≤ n) (v : Fin 4 ↪ Fin n) :
    bothCount (pairFromQuadruple v).1 (pairFromQuadruple v).2 = pairCount n 2 3 := by
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (initialVerts 4 hn) v
    (initialVerts 4 hn).injective v.injective
  have h := bothCount_relabel σ (pairFromQuadruple (initialVerts 4 hn)).1 (pairFromQuadruple (initialVerts 4 hn)).2
  simp only [pairFromQuadruple, relabel_orderedEdge, hσ] at h
  exact h.trans (bothCount_chosen_initial rfl rfl rfl rfl)

private def other (x : Fin n) (e : Edge n) : Fin n :=
  if x = completeLeft e then completeRight e else completeLeft e

private theorem other_hasEnds (x : Fin n) (e : Edge n) (hx : Incident x e) :
    HasEnds e x (other x e) := by
  have hne : completeLeft e ≠ completeRight e := e.property.ne
  rcases hx with hx|hx
  · simp [other, HasEnds, ← hx]
  · simp [other, HasEnds, ← hx, hne.symm]

private theorem incident_of_hasEnds {e : Edge n} {x y : Fin n} (h : HasEnds e x y) :
    Incident x e := by
  exact h.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)

private theorem other_of_hasEnds {e : Edge n} {x y : Fin n} (h : HasEnds e x y) :
    other x e = y := by
  have hne : completeLeft e ≠ completeRight e := e.property.ne
  rcases h with ⟨hx,hy⟩ | ⟨hy,hx⟩
  · simpa [other, ← hx] using hy
  · simpa [other, ← hx, hne.symm] using hy

private theorem hasEnds_ne {e : Edge n} {x y : Fin n} (h : HasEnds e x y) : x ≠ y := by
  have hne : completeLeft e ≠ completeRight e := e.property.ne
  rcases h with ⟨hx,hy⟩ | ⟨hy,hx⟩
  · exact fun hxy => hne (hx.trans (hxy.trans hy.symm))
  · exact fun hxy => hne (hy.trans (hxy.symm.trans hx.symm))

private theorem triple_distinct (v : Fin 3 ↪ Fin n) :
    (pairFromTriple v).1 ≠ (pairFromTriple v).2 := by
  have h1 := ordered_has_ends (v 0) (v 1) (v.injective.ne (by decide : (0 : Fin 3) ≠ 1))
  have h2 := ordered_has_ends (v 0) (v 2) (v.injective.ne (by decide : (0 : Fin 3) ≠ 2))
  change HasEnds (pairFromTriple v).1 _ _ at h1
  change HasEnds (pairFromTriple v).2 _ _ at h2
  intro hr
  rw [hr] at h1
  exact (by decide : (1 : Fin 3) ≠ 2) (v.injective ((other_of_hasEnds h1).symm.trans (other_of_hasEnds h2)))

private theorem pairFromTriple_injective :
    Function.Injective (pairFromTriple (n := n)) := by
  intro u v eq
  have h1 := ordered_has_ends (u 0) (u 1) (u.injective.ne (by decide : (0 : Fin 3) ≠ 1))
  have h2 := ordered_has_ends (u 0) (u 2) (u.injective.ne (by decide : (0 : Fin 3) ≠ 2))
  have h3 := ordered_has_ends (v 0) (v 1) (v.injective.ne (by decide : (0 : Fin 3) ≠ 1))
  have h4 := ordered_has_ends (v 0) (v 2) (v.injective.ne (by decide : (0 : Fin 3) ≠ 2))
  change HasEnds (pairFromTriple u).1 _ _ at h1
  change HasEnds (pairFromTriple u).2 _ _ at h2
  change HasEnds (pairFromTriple v).1 _ _ at h3
  change HasEnds (pairFromTriple v).2 _ _ at h4
  rw [← eq] at h3 h4
  have hz := incidence_unique _ _ (triple_distinct u) (incident_of_hasEnds h1) (incident_of_hasEnds h2)
    (incident_of_hasEnds h3) (incident_of_hasEnds h4)
  rw [← hz] at h3 h4
  have ho := (other_of_hasEnds h1).symm.trans (other_of_hasEnds h3)
  have ht := (other_of_hasEnds h2).symm.trans (other_of_hasEnds h4)
  apply Function.Embedding.ext
  intro j
  fin_cases j
  · exact hz
  · exact ho
  · exact ht

private theorem pairFromTriple_surj {e f : Edge n} (hne : e ≠ f) (hAdj : Adjacent e f) :
    ∃ v : Fin 3 ↪ Fin n, pairFromTriple v = (e,f) := by
  obtain ⟨x,hxe,hxf⟩ := hAdj
  let y := other x e
  let z := other x f
  have he : HasEnds e x y := other_hasEnds x e hxe
  have hf : HasEnds f x z := other_hasEnds x f hxf
  have hxy := hasEnds_ne he
  have hxz := hasEnds_ne hf
  have hyz : y ≠ z := fun h => hne (ends_unique he (h.symm ▸ hf))
  let v : Fin 3 ↪ Fin n := ⟨![x,y,z], by
    intro j k h
    fin_cases j <;> fin_cases k <;> simp_all⟩
  refine ⟨v,Prod.ext ?_ ?_⟩
  · exact ends_unique (ordered_has_ends _ _ (v.injective.ne (by decide : (0 : Fin 3) ≠ 1))) he
  · exact ends_unique (ordered_has_ends _ _ (v.injective.ne (by decide : (0 : Fin 3) ≠ 2))) hf

theorem adjacentPairs_count (hn : 3 ≤ n) {e f : Edge n} (hne : e ≠ f) (h : Adjacent e f) :
    bothCount e f = pairCount n 0 2 := by
  obtain ⟨v,hv⟩ := pairFromTriple_surj hne h
  simpa only [hv] using pairFromTriple_count hn v

theorem possible_adjacentPairs_card :
    (adjacentPairs (Finset.univ : Finset (Edge n))).card = n * (n - 1) * (n - 2) := by
  classical
  have hValid (v : Fin 3 ↪ Fin n) : pairFromTriple v ∈ adjacentPairs (Finset.univ : Finset (Edge n)) := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_univ _,Finset.mem_univ _,triple_distinct v⟩,
      v 0, ?_, ?_⟩
    · exact incident_of_hasEnds (ordered_has_ends _ _ (v.injective.ne (by decide : (0 : Fin 3) ≠ 1)))
    · exact incident_of_hasEnds (ordered_has_ends _ _ (v.injective.ne (by decide : (0 : Fin 3) ≠ 2)))
  have hCard : Fintype.card (Fin 3 ↪ Fin n) =
      (adjacentPairs (Finset.univ : Finset (Edge n))).card := by
    rw [← Finset.card_univ]
    apply Finset.card_bij (fun v _ => pairFromTriple v)
    · exact fun v _ => hValid v
    · exact fun u _ v _ h => pairFromTriple_injective h
    · intro ef hef
      obtain ⟨hi,hAdj⟩ := Finset.mem_filter.mp hef
      obtain ⟨v,hv⟩ := pairFromTriple_surj (Finset.mem_offDiag.mp hi).2.2 hAdj
      exact ⟨v,Finset.mem_univ _,hv⟩
  rw [← hCard, Fintype.card_embedding_eq]
  simp [Nat.descFactorial_succ, Nat.mul_comm]

private theorem pairFromQuadruple_surj {e f : Edge n} (h : ¬ Adjacent e f) :
    ∃ v : Fin 4 ↪ Fin n, pairFromQuadruple v = (e,f) := by
  let a := completeLeft e
  let b := completeRight e
  let c := completeLeft f
  let d := completeRight f
  have hab : a ≠ b := e.property.ne
  have hcd : c ≠ d := f.property.ne
  have hac : a ≠ c := fun he => h ⟨a,Or.inl rfl,Or.inl he.symm⟩
  have had : a ≠ d := fun he => h ⟨a,Or.inl rfl,Or.inr he.symm⟩
  have hbc : b ≠ c := fun he => h ⟨b,Or.inr rfl,Or.inl he.symm⟩
  have hbd : b ≠ d := fun he => h ⟨b,Or.inr rfl,Or.inr he.symm⟩
  let v : Fin 4 ↪ Fin n := ⟨![a,b,c,d], by
    intro j k h
    fin_cases j <;> fin_cases k <;> simp_all⟩
  refine ⟨v,Prod.ext ?_ ?_⟩
  · exact ends_unique (ordered_has_ends _ _ (v.injective.ne (by decide : (0 : Fin 4) ≠ 1))) (Or.inl ⟨rfl,rfl⟩)
  · exact ends_unique (ordered_has_ends _ _ (v.injective.ne (by decide : (2 : Fin 4) ≠ 3))) (Or.inl ⟨rfl,rfl⟩)

theorem disjointPairs_count (hn : 4 ≤ n) {e f : Edge n} (h : ¬ Adjacent e f) :
    bothCount e f = pairCount n 2 3 := by
  obtain ⟨v,hv⟩ := pairFromQuadruple_surj h
  simpa only [hv] using pairFromQuadruple_count hn v

end GuptaPairRelabel
