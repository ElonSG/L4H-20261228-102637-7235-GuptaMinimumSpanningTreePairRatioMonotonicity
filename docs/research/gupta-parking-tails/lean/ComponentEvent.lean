import CutReachability

namespace MstComponent

open MstCut (Reach reachPreservesSide)

universe u v w

variable {V : Type u}

def IsComponent (R : V → V → Prop) (root : V) (side : V → Prop) : Prop :=
  ∀ v, side v ↔ Reach R root v

def Induced (R : V → V → Prop) (side : V → Prop) (u v : V) : Prop :=
  side u ∧ side v ∧ R u v

def InternallyConnected (R : V → V → Prop) (root : V) (side : V → Prop) : Prop :=
  ∀ v, side v → Reach (Induced R side) root v

private theorem reach_mono {R T : V → V → Prop}
    (incl : ∀ {u v}, R u v → T u v) {u v : V} (walk : Reach R u v) :
    Reach T u v := by
  induction walk with
  | start => exact Reach.start
  | step _ edge ih => exact Reach.step ih (incl edge)

private theorem reach_append {R : V → V → Prop} {s u v : V}
    (first : Reach R s u) (second : Reach R u v) : Reach R s v := by
  induction second with
  | start => exact first
  | step _ edge ih => exact Reach.step ih edge

private theorem reach_reverse {R : V → V → Prop}
    (symm : ∀ {u v}, R u v → R v u) {u v : V} (walk : Reach R u v) : Reach R v u := by
  induction walk with
  | start => exact Reach.start
  | step _ edge ih => exact reach_append (Reach.step Reach.start (symm edge)) ih

private theorem reach_replace {R T : V → V → Prop}
    (replace : ∀ {u v}, R u v → Reach T u v) {u v : V} (walk : Reach R u v) :
    Reach T u v := by
  induction walk with
  | start => exact Reach.start
  | step _ edge ih => exact reach_append ih (replace edge)

private theorem internals_congr {R T : V → V → Prop} {root : V} {side : V → Prop}
    (agree : ∀ u v, Induced R side u v ↔ Induced T side u v) :
    InternallyConnected R root side ↔ InternallyConnected T root side :=
  ⟨fun connected v hv => reach_mono (fun edge => (agree _ _).mp edge) (connected v hv),
    fun connected v hv => reach_mono (fun edge => (agree _ _).mpr edge) (connected v hv)⟩

/-- Deterministic component event at a fixed threshold. -/
theorem component_iff {R : V → V → Prop}
    (symm : ∀ {u v}, R u v → R v u)
    {root : V} {side : V → Prop} (containsRoot : side root) :
    IsComponent R root side ↔ InternallyConnected R root side ∧
      ∀ u v, R u v → (side u ↔ side v) := by
  constructor
  · intro component
    constructor
    · intro v inside
      have path := (component v).mp inside
      induction path with
      | start => exact Reach.start
      | @step u v walk edge ih =>
        exact Reach.step (ih ((component u).mpr walk))
          ⟨(component u).mpr walk, (component v).mpr (Reach.step walk edge), edge⟩
    · intro u v edge
      constructor
      · intro inside
        exact (component v).mpr (Reach.step ((component u).mp inside) edge)
      · intro inside
        exact (component u).mpr (Reach.step ((component v).mp inside) (symm edge))
  · intro ⟨connected, noCrossing⟩ v
    exact ⟨fun inside => reach_mono (fun edge => edge.2.2) (connected v inside),
      fun reachable => (reachPreservesSide noCrossing reachable).mp containsRoot⟩

section Ranked

variable {E : Type v} (left right : E → V)

def BeforeValue {W : Type w} [LT W] (value : E → W) (cutoff : W) (u v : V) : Prop :=
  ∃ edge : E, value edge<cutoff ∧
    ((left edge=u ∧ right edge=v) ∨ (left edge=v ∧ right edge=u))

abbrev Before := BeforeValue left right (W := Nat)

def Crosses (side : V → Prop) (edge : E) : Prop :=
  ¬ (side (left edge) ↔ side (right edge))

variable (rank : E → Nat)

def FirstBoundary (side : V → Prop) (boundary : E) : Prop :=
  Crosses left right side boundary ∧
    ∀ edge, Crosses left right side edge → rank boundary≤rank edge

private theorem before_symm {cutoff : Nat} {u v : V}
    (earlier : Before left right rank cutoff u v) : Before left right rank cutoff v u := by
  obtain ⟨edge, lower, ends⟩ := earlier
  exact ⟨edge, lower, ends.elim Or.inr Or.inl⟩

theorem component_at_rank_iff {root : V} {side : V → Prop} (containsRoot : side root)
    (cutoff : Nat) :
    IsComponent (Before left right rank cutoff) root side ↔
      InternallyConnected (Before left right rank cutoff) root side ∧
        ∀ edge, Crosses left right side edge → cutoff≤rank edge := by
  classical
  rw [component_iff (before_symm left right rank) containsRoot]
  constructor
  · intro ⟨connected, stays⟩
    refine ⟨connected, fun edge crossing => Nat.le_of_not_gt fun lower => ?_⟩
    exact crossing (stays (left edge) (right edge) ⟨edge, lower, Or.inl ⟨rfl,rfl⟩⟩)
  · intro ⟨connected, boundaryLate⟩
    refine ⟨connected, ?_⟩
    have edgeStays (edge : E) (lower : rank edge<cutoff) :
        side (left edge) ↔ side (right edge) := by
      by_cases same : side (left edge) ↔ side (right edge)
      · exact same
      · exact False.elim ((Nat.not_le_of_gt lower) (boundaryLate edge same))
    intro u v ⟨edge, lower, endpoints⟩
    rcases endpoints with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact edgeStays edge lower
    · exact (edgeStays edge lower).symm

private theorem internals_mono {root : V} {side : V → Prop} {a b : Nat} (ab : a≤b)
    (connected : InternallyConnected (Before left right rank a) root side) :
    InternallyConnected (Before left right rank b) root side := by
  intro v hv
  apply reach_mono (walk := connected v hv)
  intro x y ⟨hx,hy,edge,lower,ends⟩
  exact ⟨hx,hy,edge,Nat.lt_of_lt_of_le lower ab,ends⟩

/-- A subset appears in the component process exactly when its internally
ranked edges connect it before its first boundary edge is considered. -/
theorem appears_iff_before_first_boundary {root : V} {side : V → Prop}
    (containsRoot : side root) {boundary : E} (first : FirstBoundary left right rank side boundary) :
    (∃ cutoff, IsComponent (Before left right rank cutoff) root side) ↔
      InternallyConnected (Before left right rank (rank boundary)) root side := by
  constructor
  · intro ⟨cutoff, component⟩
    obtain ⟨connected, boundaryLate⟩ :=
      (component_at_rank_iff left right rank containsRoot cutoff).mp component
    exact internals_mono left right rank (boundaryLate boundary first.1) connected
  · intro connected
    exact ⟨rank boundary, (component_at_rank_iff left right rank containsRoot _).mpr
      ⟨connected, first.2⟩⟩

theorem cannot_appear_after_first_boundary {root : V} {side : V → Prop}
    (containsRoot : side root) {boundary : E} (crosses : Crosses left right side boundary)
    {cutoff : Nat} (already : rank boundary<cutoff) :
    ¬IsComponent (Before left right rank cutoff) root side := by
  intro component
  have late := (component_at_rank_iff left right rank containsRoot cutoff).mp component
  exact Nat.not_le_of_gt already (late.2 boundary crosses)

theorem first_boundary_exists {side : V → Prop}
    (someCrosses : ∃ edge, Crosses left right side edge) :
    ∃ boundary, FirstBoundary left right rank side boundary := by
  classical
  have fromBound (bound : Nat) (bounded : ∃ edge, Crosses left right side edge ∧ rank edge≤bound) :
      ∃ boundary, FirstBoundary left right rank side boundary := by
    induction bound with
    | zero =>
      obtain ⟨edge,crosses,small⟩ := bounded
      exact ⟨edge,crosses,fun f _ => Nat.le_trans small (Nat.zero_le (rank f))⟩
    | succ bound ih =>
      by_cases smaller : ∃ edge, Crosses left right side edge ∧ rank edge≤bound
      · exact ih smaller
      · obtain ⟨edge,crosses,leBound⟩ := bounded
        refine ⟨edge,crosses,fun f hf => Nat.le_of_not_gt fun earlier => ?_⟩
        exact smaller ⟨f,hf,by omega⟩
  obtain ⟨edge,crosses⟩ := someCrosses
  exact fromBound (rank edge) ⟨edge,crosses,Nat.le_refl _⟩

/-- At a fixed cutoff the internal part of the component event only uses
ranks of edges with both ends in the chosen subset. -/
theorem internals_depend_only_on_internal_ranks {root : V} {side : V → Prop}
    {otherRank : E → Nat}
    (same : ∀ e, side (left e) → side (right e) → rank e=otherRank e)
    (cutoff : Nat) :
    InternallyConnected (Before left right rank cutoff) root side ↔
      InternallyConnected (Before left right otherRank cutoff) root side := by
  have agree (x y : V) :
      Induced (Before left right rank cutoff) side x y ↔
        Induced (Before left right otherRank cutoff) side x y := by
    have transfer {r s : E → Nat}
        (ranks : ∀ e, side (left e) → side (right e) → r e=s e)
        (edge : Induced (Before left right r cutoff) side x y) :
        Induced (Before left right s cutoff) side x y := by
      obtain ⟨hx,hy,e,lower,ends⟩ := edge
      have rankEq : r e=s e := by
        rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact ranks e hx hy
        · exact ranks e hy hx
      exact ⟨hx,hy,e,rankEq ▸ lower,ends⟩
    exact ⟨transfer same, transfer (fun e hx hy => (same e hx hy).symm)⟩
  exact internals_congr agree

/-- The boundary minimum only uses ranks of edges crossing the subset cut. -/
theorem first_boundary_depends_only_on_crossing_ranks {side : V → Prop}
    {otherRank : E → Nat}
    (same : ∀ e, Crosses left right side e → rank e=otherRank e) (boundary : E) :
    FirstBoundary left right rank side boundary ↔ FirstBoundary left right otherRank side boundary := by
  constructor
  · intro ⟨crossing,smallest⟩
    exact ⟨crossing, fun e h => by
      rw [← same boundary crossing, ← same e h]
      exact smallest e h⟩
  · intro ⟨crossing,smallest⟩
    exact ⟨crossing, fun e h => by
      rw [same boundary crossing, same e h]
      exact smallest e h⟩

/-- Order-preserving ranks and ordered weights give the same internal
component event before the chosen boundary edge. -/
theorem internals_transport_from_rank_to_weight {W : Type w} [LT W] (weight : E → W)
    (respects : ∀ e f, rank e<rank f ↔ weight e<weight f)
    (boundary : E) {root : V} {side : V → Prop} :
    InternallyConnected (Before left right rank (rank boundary)) root side ↔
      InternallyConnected (BeforeValue left right weight (weight boundary)) root side := by
  apply internals_congr
  intro u v
  constructor
  · intro ⟨hu,hv,e,lower,ends⟩
    exact ⟨hu,hv,e,(respects e boundary).mp lower,ends⟩
  · intro ⟨hu,hv,e,lower,ends⟩
    exact ⟨hu,hv,e,(respects e boundary).mpr lower,ends⟩

end Ranked

section Complete

abbrev CompleteEdge (n : Nat) := {e : Fin n × Fin n // e.1 < e.2}

variable {n : Nat}

def completeLeft (e : CompleteEdge n) : Fin n := e.val.1
def completeRight (e : CompleteEdge n) : Fin n := e.val.2

theorem complete_crossing_exists {side : Fin n → Prop} {root outside : Fin n}
    (containsRoot : side root) (excludesOutside : ¬ side outside) :
    ∃ edge : CompleteEdge n, Crosses completeLeft completeRight side edge := by
  have different : root≠outside := fun equal => excludesOutside (equal ▸ containsRoot)
  rcases Nat.lt_trichotomy root.val outside.val with inc | equal | dec
  · exact ⟨⟨(root,outside),inc⟩, fun same => excludesOutside (same.mp containsRoot)⟩
  · exact False.elim (different (Fin.ext equal))
  · exact ⟨⟨(outside,root),dec⟩, fun same => excludesOutside (same.mpr containsRoot)⟩

/-- The ranked complete graph of the frozen target has a first boundary
edge for every proper subset containing the chosen root. -/
theorem complete_component_appearance
    (rank : CompleteEdge n → Nat) {side : Fin n → Prop} {root outside : Fin n}
    (containsRoot : side root) (excludesOutside : ¬ side outside) :
    (∃ cutoff, IsComponent (Before completeLeft completeRight rank cutoff) root side) ↔
      ∃ boundary, FirstBoundary completeLeft completeRight rank side boundary ∧
        InternallyConnected (Before completeLeft completeRight rank (rank boundary)) root side := by
  constructor
  · intro appears
    obtain ⟨boundary,first⟩ := first_boundary_exists completeLeft completeRight rank
      (complete_crossing_exists containsRoot excludesOutside)
    exact ⟨boundary,first,
      (appears_iff_before_first_boundary completeLeft completeRight rank containsRoot first).mp appears⟩
  · intro ⟨boundary,first,connected⟩
    exact (appears_iff_before_first_boundary completeLeft completeRight rank
      containsRoot first).mpr connected

/-- Transport the exact complete-graph rank event to a distinct ordered
weight sample, keeping the internal and boundary comparisons explicit. -/
theorem complete_component_appearance_weighted {W : Type w} [LT W]
    (rank : CompleteEdge n → Nat) (weight : CompleteEdge n → W)
    (respects : ∀ e f, rank e<rank f ↔ weight e<weight f)
    {side : Fin n → Prop} {root outside : Fin n}
    (containsRoot : side root) (excludesOutside : ¬ side outside) :
    (∃ cutoff, IsComponent (Before completeLeft completeRight rank cutoff) root side) ↔
      ∃ boundary, Crosses completeLeft completeRight side boundary ∧
        (∀ e, Crosses completeLeft completeRight side e → ¬weight e<weight boundary) ∧
        InternallyConnected (BeforeValue completeLeft completeRight weight (weight boundary)) root side := by
  rw [complete_component_appearance rank containsRoot excludesOutside]
  constructor
  · intro ⟨boundary,⟨crossing,smallest⟩,connects⟩
    exact ⟨boundary,crossing,fun e h earlier =>
      (Nat.not_lt_of_ge (smallest e h)) ((respects e boundary).mpr earlier),
      (internals_transport_from_rank_to_weight completeLeft completeRight rank weight
        respects boundary).mp connects⟩
  · intro ⟨boundary,crossing,smallest,connects⟩
    exact ⟨boundary,⟨crossing,fun e h =>
      Nat.le_of_not_gt (fun earlier => smallest e h ((respects e boundary).mp earlier))⟩,
      (internals_transport_from_rank_to_weight completeLeft completeRight rank weight
        respects boundary).mpr connects⟩

/-- The cutoff graph at the rank of an edge is the previously certified
strictly-earlier graph in the cut-minimum equivalence. -/
theorem ranked_cut_iff_separate (rank : CompleteEdge n → Nat) (edge : CompleteEdge n) :
    MstCut.RankMinimalCut completeLeft completeRight rank edge ↔
      ¬ Reach (Before completeLeft completeRight rank (rank edge))
        (completeLeft edge) (completeRight edge) :=
  MstCut.rankMinimalCutIffNoEarlierPath completeLeft completeRight rank edge

/-- Edges selected by the frozen ranked cut rule within the given prefix. -/
def SelectedBefore (rank : CompleteEdge n → Nat) (cutoff : Nat) (u v : Fin n) : Prop :=
  ∃ edge : CompleteEdge n, rank edge<cutoff ∧
    MstCut.RankMinimalCut completeLeft completeRight rank edge ∧
    ((completeLeft edge=u ∧ completeRight edge=v) ∨ (completeLeft edge=v ∧ completeRight edge=u))

/-- Discarding the rejected edges preserves each prefix's components. -/
theorem prefix_reachability_agrees (rank : CompleteEdge n → Nat) (cutoff : Nat) (u v : Fin n) :
    Reach (SelectedBefore rank cutoff) u v ↔
      Reach (Before completeLeft completeRight rank cutoff) u v := by
  classical
  constructor
  · exact reach_mono (fun ⟨edge,lower,_,ends⟩ => ⟨edge,lower,ends⟩)
  · revert u v
    induction cutoff with
    | zero =>
      intro u v walk
      exact reach_mono (fun ⟨_,lower,_⟩ => False.elim (Nat.not_lt_zero _ lower)) walk
    | succ cutoff ih =>
      intro u v walk
      apply reach_replace (walk := walk)
      intro x y ⟨edge,lower,ends⟩
      by_cases selected : MstCut.RankMinimalCut completeLeft completeRight rank edge
      · exact Reach.step Reach.start ⟨edge,lower,selected,ends⟩
      · have earlier : Reach (Before completeLeft completeRight rank (rank edge))
            (completeLeft edge) (completeRight edge) := by
          apply Classical.byContradiction
          intro unreachable
          exact selected ((ranked_cut_iff_separate rank edge).mpr unreachable)
        have earlierOriented : Reach (Before completeLeft completeRight rank (rank edge)) x y := by
          rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact earlier
          · exact reach_reverse (before_symm completeLeft completeRight rank) earlier
        have older : Reach (Before completeLeft completeRight rank cutoff) x y :=
          reach_mono (fun ⟨e,before,ends⟩ =>
            ⟨e,Nat.lt_of_lt_of_le before (Nat.le_of_lt_succ lower),ends⟩) earlierOriented
        exact reach_mono (fun ⟨e,before,kept,ends⟩ =>
          ⟨e,Nat.lt_succ_of_lt before,kept,ends⟩) (ih x y older)

/-- The component-appearance event for the edges actually selected by the
frozen cut rule agrees with the first-boundary event in an ordered sample. -/
theorem selected_component_appearance_weighted {W : Type w} [LT W]
    (rank : CompleteEdge n → Nat) (weight : CompleteEdge n → W)
    (respects : ∀ e f, rank e<rank f ↔ weight e<weight f)
    {side : Fin n → Prop} {root outside : Fin n}
    (containsRoot : side root) (excludesOutside : ¬ side outside) :
    (∃ cutoff, IsComponent (SelectedBefore rank cutoff) root side) ↔
      ∃ boundary, Crosses completeLeft completeRight side boundary ∧
        (∀ e, Crosses completeLeft completeRight side e → ¬weight e<weight boundary) ∧
        InternallyConnected (BeforeValue completeLeft completeRight weight (weight boundary)) root side := by
  rw [← complete_component_appearance_weighted rank weight respects containsRoot excludesOutside]
  constructor
  · intro ⟨cutoff,component⟩
    exact ⟨cutoff,fun v => (component v).trans (prefix_reachability_agrees rank cutoff root v)⟩
  · intro ⟨cutoff,component⟩
    exact ⟨cutoff,fun v => (component v).trans (prefix_reachability_agrees rank cutoff root v).symm⟩

end Complete

#print axioms component_iff
#print axioms component_at_rank_iff
#print axioms complete_component_appearance
#print axioms complete_component_appearance_weighted
#print axioms internals_depend_only_on_internal_ranks
#print axioms first_boundary_depends_only_on_crossing_ranks
#print axioms ranked_cut_iff_separate
#print axioms prefix_reachability_agrees
#print axioms selected_component_appearance_weighted

end MstComponent
