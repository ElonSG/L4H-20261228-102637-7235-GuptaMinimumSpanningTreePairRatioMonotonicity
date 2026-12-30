import GuptaSizeExpectation
import Mathlib.Logic.Equiv.Fintype

namespace GuptaSizeExpectation

open MstComponent MstCut
open GuptaComponentCount (appears)
open scoped Classical

variable {n : ℕ}

def orderedEdge (x y : Fin n) (hne : x ≠ y) : MstComponent.CompleteEdge n :=
  if h : x < y then ⟨(x,y),h⟩ else ⟨(y,x),lt_of_le_of_ne (le_of_not_gt h) hne.symm⟩

def HasEnds (e : MstComponent.CompleteEdge n) (x y : Fin n) : Prop :=
  (completeLeft e = x ∧ completeRight e = y) ∨ (completeLeft e = y ∧ completeRight e = x)

theorem ordered_has_ends (x y : Fin n) (hne : x ≠ y) :
    HasEnds (orderedEdge x y hne) x y := by
  unfold orderedEdge
  split_ifs
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩

theorem ends_unique {e f : MstComponent.CompleteEdge n} {x y : Fin n}
    (he : HasEnds e x y) (hf : HasEnds f x y) : e = f := by
  have hel : completeLeft e < completeRight e := e.property
  have hfl : completeLeft f < completeRight f := f.property
  rcases he with ⟨hEx,hEy⟩ | ⟨hEx,hEy⟩ <;> rcases hf with ⟨hFx,hFy⟩ | ⟨hFx,hFy⟩
  · exact Subtype.ext (Prod.ext (hEx.trans hFx.symm) (hEy.trans hFy.symm))
  · rw [hEx,hEy] at hel
    rw [hFx,hFy] at hfl
    exact (lt_asymm hel hfl).elim
  · rw [hEx,hEy] at hel
    rw [hFx,hFy] at hfl
    exact (lt_asymm hel hfl).elim
  · exact Subtype.ext (Prod.ext (hEx.trans hFx.symm) (hEy.trans hFy.symm))

private def relabelEdge (σ : Equiv.Perm (Fin n)) (e : MstComponent.CompleteEdge n) :
    MstComponent.CompleteEdge n :=
  orderedEdge (σ (completeLeft e)) (σ (completeRight e)) (σ.injective.ne e.property.ne)

theorem relabel_has_ends (σ : Equiv.Perm (Fin n)) (e : MstComponent.CompleteEdge n) :
    HasEnds (relabelEdge σ e) (σ (completeLeft e)) (σ (completeRight e)) :=
  ordered_has_ends _ _ _

private theorem relabel_ends (σ : Equiv.Perm (Fin n)) (e : MstComponent.CompleteEdge n)
    (x y : Fin n) : HasEnds (relabelEdge σ e) (σ x) (σ y) ↔ HasEnds e x y := by
  have h := relabel_has_ends σ e
  unfold HasEnds at *
  rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · rw [hx,hy]
    simp
  · rw [hx,hy]
    simp only [Equiv.apply_eq_iff_eq]
    tauto

private theorem relabelEdge_inv (σ : Equiv.Perm (Fin n)) (e : MstComponent.CompleteEdge n) :
    relabelEdge σ.symm (relabelEdge σ e) = e := by
  have h := (relabel_ends σ.symm (relabelEdge σ e) (σ (completeLeft e)) (σ (completeRight e))).mpr
    (relabel_has_ends σ e)
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
  exact ends_unique h (Or.inl ⟨rfl,rfl⟩)

def edgePerm (σ : Equiv.Perm (Fin n)) : Equiv.Perm (MstComponent.CompleteEdge n) where
  toFun := relabelEdge σ
  invFun := relabelEdge σ.symm
  left_inv := relabelEdge_inv σ
  right_inv := relabelEdge_inv σ.symm

def relabelOrder (σ : Equiv.Perm (Fin n)) : Equiv.Perm (WeightOrder n) :=
  Equiv.equivCongr (edgePerm σ) (Equiv.refl _)

theorem before_relabel (σ : Equiv.Perm (Fin n)) (w : WeightOrder n) (t : ℕ)
    (x y : Fin n) : Before completeLeft completeRight (fun e => (relabelOrder σ w e).val) t
        (σ x) (σ y) ↔ Before completeLeft completeRight (fun e => (w e).val) t x y := by
  constructor
  · rintro ⟨e, ht, hend⟩
    obtain ⟨f,rfl⟩ := (edgePerm σ).surjective e
    exact ⟨f, by simpa [relabelOrder] using ht, (relabel_ends σ f x y).mp hend⟩
  · rintro ⟨e, ht, hend⟩
    exact ⟨edgePerm σ e, by simpa [relabelOrder] using ht, (relabel_ends σ e x y).mpr hend⟩

theorem reach_relabel {V : Type*} {R Q : V → V → Prop} (σ : Equiv.Perm V)
    (h : ∀ x y, Q (σ x) (σ y) ↔ R x y) (x y : V) : Reach Q (σ x) (σ y) ↔ Reach R x y := by
  have move {R Q : V → V → Prop} (τ : Equiv.Perm V) (hh : ∀ a b, R a b → Q (τ a) (τ b))
      {a b : V} (p : Reach R a b) : Reach Q (τ a) (τ b) := by
    induction p with
    | start => exact Reach.start
    | step _ edge ih => exact Reach.step ih (hh _ _ edge)
  constructor
  · intro path
    have back (u v : V) (hu : Q u v) : R (σ.symm u) (σ.symm v) :=
      (h _ _).mp (by simpa only [Equiv.apply_symm_apply] using hu)
    simpa only [Equiv.symm_apply_apply] using move σ.symm back path
  · exact move σ (fun a b => (h a b).mpr)

private theorem appears_map (σ : Equiv.Perm (Fin n)) (w : WeightOrder n)
    (s : Finset (Fin n)) (x : Fin n) :
    appears (relabelOrder σ w) (σ x) (· ∈ s.map σ.toEmbedding) ↔ appears w x (· ∈ s) := by
  unfold appears
  apply exists_congr
  intro t
  unfold IsComponent
  have hReach (y : Fin n) : Reach (SelectedBefore (fun e => (relabelOrder σ w e).val) t) (σ x) (σ y) ↔
      Reach (SelectedBefore (fun e => (w e).val) t) x y :=
    (prefix_reachability_agrees _ _ _ _).trans
      ((reach_relabel σ (before_relabel σ w t) x y).trans (prefix_reachability_agrees _ _ _ _).symm)
  constructor
  · intro h y
    simpa using (h (σ y)).trans (hReach y)
  · intro h y
    obtain ⟨z,rfl⟩ := σ.surjective y
    simpa using (h z).trans (hReach z).symm

private theorem ever_map (σ : Equiv.Perm (Fin n)) (w : WeightOrder n) (s : Finset (Fin n)) :
    ever (relabelOrder σ w) (s.map σ.toEmbedding) ↔ ever w s := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨z,rfl⟩ := σ.surjective x
    exact ⟨z,(appears_map σ w s z).mp hx⟩
  · rintro ⟨x,hx⟩
    exact ⟨σ x,(appears_map σ w s x).mpr hx⟩

theorem fixedCount_relabel (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) :
    fixedCount (s.map σ.toEmbedding) = fixedCount s := by
  classical
  unfold fixedCount
  symm
  apply Finset.card_bij (fun w _ => relabelOrder σ w)
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact (ever_map σ w s).mpr hw
  · intro a _ b _ h
    exact (relabelOrder σ).injective h
  · intro w hw
    obtain ⟨v,rfl⟩ := (relabelOrder σ).surjective w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ever_map σ v s).mp hw⟩,rfl⟩

theorem fixedCount_eq_of_card_eq {s t : Finset (Fin n)} (h : s.card = t.card) :
    fixedCount s = fixedCount t := by
  classical
  let e : s ≃ t := Finset.equivOfCardEq h
  let σ : Equiv.Perm (Fin n) := e.extendSubtype
  have heq : s.map σ.toEmbedding = t := by
    ext x
    constructor
    · intro hx
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hx
      exact e.extendSubtype_mem v hv
    · intro hx
      obtain ⟨v,hv⟩ := e.surjective ⟨x,hx⟩
      exact Finset.mem_map.mpr ⟨v,v.property,(e.extendSubtype_apply_of_mem v v.property).trans
        (congrArg Subtype.val hv)⟩
  rw [← heq, fixedCount_relabel]

/-- Expected number of components of this size from any one fixed set. -/
theorem meanAppearedOfSize_binomial (s : Finset (Fin n)) :
    meanAppearedOfSize n s.card = (Nat.choose n s.card : ℚ) * (fixedCount s : ℚ) / (orderCount n : ℚ) := by
  rw [meanAppearedOfSize_eq_fixed]
  calc
    _ = ∑ t ∈ setsOfSize n s.card, (fixedCount s : ℚ) / (orderCount n : ℚ) := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [fixedCount_eq_of_card_eq (Finset.mem_powersetCard.mp ht).2]
    _ = _ := by
      simp [setsOfSize, Finset.card_powersetCard, mul_div_assoc]

theorem sizeFrequency_binomial {s : Finset (Fin n)} {x : Fin n} (hx : x ∈ s) :
    sizeFrequency n s.card = (Nat.choose n s.card : ℚ) *
      (GuptaComponentCount.componentOrderCount x (· ∈ s) : ℚ) /
        ((orderCount n : ℚ) * ((n : ℚ) * (s.card : ℚ))) := by
  rw [sizeFrequency, meanAppearedOfSize_binomial, fixedCount_eq_rooted hx, div_div]

end GuptaSizeExpectation
