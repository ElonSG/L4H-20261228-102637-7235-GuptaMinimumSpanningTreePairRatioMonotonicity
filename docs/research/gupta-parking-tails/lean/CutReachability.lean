/-!
For the frozen MST predicate, take Earlier to consist of the undirected
edges whose rank is strictly less than the queried edge's rank.
-/

namespace MstCut

universe u

variable {V : Type u}

/-- Finite walks, with a fixed starting vertex. -/
inductive Reach (Earlier : V → V → Prop) (s : V) : V → Prop where
  | start : Reach Earlier s s
  | step {u v : V} : Reach Earlier s u → Earlier u v → Reach Earlier s v

def SeparatingCut (Earlier : V → V → Prop) (s t : V) : Prop :=
  ∃ side : V → Prop, ¬ (side s ↔ side t) ∧
    ∀ u v : V, Earlier u v → (side u ↔ side v)

theorem reachPreservesSide {Earlier : V → V → Prop} {side : V → Prop} {s t : V}
    (stays : ∀ u v : V, Earlier u v → (side u ↔ side v)) :
    Reach Earlier s t → (side s ↔ side t) := by
  intro walk
  induction walk with
  | start => exact Iff.rfl
  | step _ edge preceding =>
    exact preceding.trans (stays _ _ edge)

/-- A cut witnesses that the queried edge joins two different components
just before it is considered. The reverse direction takes the component
of the first endpoint as the cut side. -/
theorem separatingCutIffNoEarlierPath {Earlier : V → V → Prop}
    (symm : ∀ {u v : V}, Earlier u v → Earlier v u) (s t : V) :
    SeparatingCut Earlier s t ↔ ¬ Reach Earlier s t := by
  constructor
  · intro ⟨side, separates, stays⟩ walk
    exact separates (reachPreservesSide stays walk)
  · intro unreachable
    refine ⟨Reach Earlier s, ?_, ?_⟩
    · exact fun sameSide => unreachable (sameSide.mp Reach.start)
    · intro u v edge
      exact ⟨fun fromStart => Reach.step fromStart edge,
        fun fromStart => Reach.step fromStart (symm edge)⟩

section RankedEdges

variable {E : Type u} (left right : E → V) (rank : E → Nat)

/-- The lower-rank subgraph allows either orientation of each edge. -/
def EarlierEdge (edge : E) (u v : V) : Prop :=
  ∃ f : E, rank f < rank edge ∧
    ((left f = u ∧ right f = v) ∨ (left f = v ∧ right f = u))

def RankMinimalCut (edge : E) : Prop :=
  ∃ side : V → Prop,
    ¬ (side (left edge) ↔ side (right edge)) ∧
    ∀ f : E, ¬ (side (left f) ↔ side (right f)) → rank edge ≤ rank f

/-- The frozen minimum-crossing-edge predicate and the join rule in
Kruskal's algorithm agree at every queried edge. -/
theorem rankMinimalCutIffNoEarlierPath (edge : E) :
    RankMinimalCut left right rank edge ↔
      ¬ Reach (EarlierEdge left right rank edge) (left edge) (right edge) := by
  classical
  have symm {u v : V} :
      EarlierEdge left right rank edge u v → EarlierEdge left right rank edge v u := by
    intro ⟨f, lower, endpoints⟩
    exact ⟨f, lower, endpoints.elim Or.inr Or.inl⟩
  rw [← separatingCutIffNoEarlierPath symm (left edge) (right edge)]
  constructor
  · intro ⟨side, separates, minimal⟩
    refine ⟨side, separates, ?_⟩
    have sameSide (f : E) (lower : rank f < rank edge) :
        side (left f) ↔ side (right f) := by
      apply Classical.byContradiction
      intro different
      exact (Nat.not_le_of_gt lower) (minimal f different)
    intro u v ⟨f, lower, endpoints⟩
    rcases endpoints with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact sameSide f lower
    · exact (sameSide f lower).symm
  · intro ⟨side, separates, stays⟩
    refine ⟨side, separates, ?_⟩
    intro f crosses
    exact Nat.le_of_not_gt fun lower =>
      crosses (stays (left f) (right f) ⟨f, lower, Or.inl ⟨rfl, rfl⟩⟩)

end RankedEdges

#print axioms rankMinimalCutIffNoEarlierPath

#print axioms separatingCutIffNoEarlierPath

end MstCut
