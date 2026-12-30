import ComponentEvent

namespace MstComponent.OrderBijection

universe u

variable {E : Type u}

def picked (all : List E) (chosen : E → Bool) : List E :=
  all.filter chosen

def remaining [DecidableEq E] (all : List E) (chosen : E → Bool) (first : E) : List E :=
  all.filter fun e => !chosen e && decide (e ≠ first)

def internalPrefix (crossing : E → Bool) (order : List E) : List E :=
  order.takeWhile fun e => !crossing e

structure Layout [DecidableEq E] (all : List E) (chosen crossing : E → Bool) where
  earlyEdges : List E
  first : E
  suffix : List E
  prefixPerm : earlyEdges.Perm (picked all chosen)
  firstMem : first ∈ all
  firstCrosses : crossing first = true
  suffixPerm : suffix.Perm (remaining all chosen first)

def Layout.order [DecidableEq E] {all : List E} {chosen crossing : E → Bool}
    (parts : Layout all chosen crossing) : List E :=
  parts.earlyEdges ++ parts.first :: parts.suffix

structure FixedPrefixEvent (all : List E) (chosen crossing : E → Bool) (order : List E) :
    Prop where
  orderPerm : order.Perm all
  prefixPerm : (internalPrefix crossing order).Perm (picked all chosen)
  someCrossing : ∃ e, e ∈ order ∧ crossing e = true

private theorem picked_mem {all : List E} {chosen : E → Bool} {e : E} :
    e ∈ picked all chosen ↔ e ∈ all ∧ chosen e = true :=
  List.mem_filter

private theorem remaining_mem [DecidableEq E] {all : List E} {chosen : E → Bool}
    {first e : E} : e ∈ remaining all chosen first ↔
      e ∈ all ∧ chosen e = false ∧ e ≠ first := by
  simp [remaining, List.mem_filter]

private theorem splitFirst (crossing : E → Bool) {order : List E}
    (someCrossing : ∃ e, e ∈ order ∧ crossing e = true) :
    ∃ first suffix, crossing first = true ∧
      order = internalPrefix crossing order ++ first :: suffix := by
  induction order with
  | nil =>
    obtain ⟨e,mem,_⟩ := someCrossing
    cases mem
  | cons e rest ih =>
    by_cases c : crossing e = true
    · exact ⟨e,rest,c,by simp [internalPrefix, c]⟩
    · have inRest : ∃ f, f ∈ rest ∧ crossing f = true := by
        obtain ⟨f,mem,crosses⟩ := someCrossing
        rcases List.mem_cons.mp mem with same | later
        · subst f
          exact False.elim (c crosses)
        · exact ⟨f,later,crosses⟩
      obtain ⟨first,suffix,crosses,eq⟩ := ih inRest
      have nc : crossing e = false := Bool.eq_false_iff.mpr c
      refine ⟨first,suffix,crosses,?_⟩
      change e :: rest = List.takeWhile (fun x => !crossing x) (e :: rest) ++ first :: suffix
      rw [List.takeWhile_cons_of_pos (by simp [nc]), List.cons_append]
      exact congrArg (e :: ·) eq

section Layout

variable [DecidableEq E] {all : List E} {chosen crossing : E → Bool}

private theorem Layout.prefix_mem (parts : Layout all chosen crossing) {e : E} :
    e ∈ parts.earlyEdges ↔ e ∈ all ∧ chosen e = true :=
  parts.prefixPerm.mem_iff.trans picked_mem

private theorem Layout.suffix_mem (parts : Layout all chosen crossing) {e : E} :
    e ∈ parts.suffix ↔ e ∈ all ∧ chosen e = false ∧ e ≠ parts.first :=
  parts.suffixPerm.mem_iff.trans remaining_mem

private theorem Layout.first_not_chosen
    (chosenInternal : ∀ e ∈ all, chosen e = true → crossing e = false)
    (parts : Layout all chosen crossing) : chosen parts.first = false := by
  apply Bool.eq_false_iff.mpr
  intro pickedFirst
  have := chosenInternal parts.first parts.firstMem pickedFirst
  simp [parts.firstCrosses] at this

theorem Layout.order_perm (clean : all.Nodup)
    (chosenInternal : ∀ e ∈ all, chosen e = true → crossing e = false)
    (parts : Layout all chosen crossing) : parts.order.Perm all := by
  have prefixNodup : parts.earlyEdges.Nodup :=
    parts.prefixPerm.symm.nodup (List.Nodup.sublist List.filter_sublist clean)
  have suffixNodup : parts.suffix.Nodup :=
    parts.suffixPerm.symm.nodup (List.Nodup.sublist List.filter_sublist clean)
  have firstNotChosen := parts.first_not_chosen chosenInternal
  have cleanOrder : parts.order.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨prefixNodup,List.nodup_cons.mpr ⟨fun h => (parts.suffix_mem.mp h).2.2 rfl,suffixNodup⟩,?_⟩
    intro a ha b hb same
    subst b
    have pickedA := (parts.prefix_mem.mp ha).2
    rcases List.mem_cons.mp hb with atFirst | inSuffix
    · rw [atFirst, firstNotChosen] at pickedA
      exact Bool.noConfusion pickedA
    · rw [(parts.suffix_mem.mp inSuffix).2.1] at pickedA
      exact Bool.noConfusion pickedA
  refine (List.perm_ext_iff_of_nodup cleanOrder clean).mpr fun e => ⟨?_,?_⟩
  · intro mem
    rcases List.mem_append.mp mem with earlyEdges | rest
    · exact (parts.prefix_mem.mp earlyEdges).1
    · rcases List.mem_cons.mp rest with atFirst | suffix
      · exact atFirst ▸ parts.firstMem
      · exact (parts.suffix_mem.mp suffix).1
  · intro mem
    by_cases selected : chosen e = true
    · exact List.mem_append.mpr (Or.inl (parts.prefix_mem.mpr ⟨mem,selected⟩))
    · by_cases isFirst : e = parts.first
      · exact List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inl isFirst)))
      · have suffix := parts.suffix_mem.mpr ⟨mem,Bool.eq_false_iff.mpr selected,isFirst⟩
        exact List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inr suffix)))

theorem Layout.internalPrefix_eq
    (chosenInternal : ∀ e ∈ all, chosen e = true → crossing e = false)
    (parts : Layout all chosen crossing) :
    internalPrefix crossing parts.order = parts.earlyEdges := by
  have early (e : E) (he : e ∈ parts.earlyEdges) : (!crossing e) = true := by
    obtain ⟨mem,chosen⟩ := parts.prefix_mem.mp he
    simp [chosenInternal e mem chosen]
  change List.takeWhile (fun e => !crossing e) (parts.earlyEdges ++ parts.first :: parts.suffix) = _
  rw [List.takeWhile_append_of_pos early, List.takeWhile_cons_of_neg (by simp [parts.firstCrosses]),
    List.append_nil]

theorem Layout.to_event (clean : all.Nodup)
    (chosenInternal : ∀ e ∈ all, chosen e = true → crossing e = false)
    (parts : Layout all chosen crossing) : FixedPrefixEvent all chosen crossing parts.order := by
  refine ⟨parts.order_perm clean chosenInternal, ?_, ?_⟩
  · rw [parts.internalPrefix_eq chosenInternal]
    exact parts.prefixPerm
  · exact ⟨parts.first,List.mem_append.mpr (Or.inr (List.Mem.head _)),parts.firstCrosses⟩

theorem layout_exists (clean : all.Nodup) {order : List E}
    (event : FixedPrefixEvent all chosen crossing order) :
    ∃ parts : Layout all chosen crossing, parts.order = order := by
  obtain ⟨first,suffix,crosses,eq⟩ := splitFirst crossing event.someCrossing
  let earlyEdges := internalPrefix crossing order
  have perm : (earlyEdges ++ first :: suffix).Perm all := eq ▸ event.orderPerm
  have cleanOrder := perm.symm.nodup clean
  obtain ⟨_,cleanRest,disjoint⟩ := List.nodup_append.mp cleanOrder
  obtain ⟨firstNotInSuffix,cleanSuffix⟩ := List.nodup_cons.mp cleanRest
  have pref_iff (e : E) : e ∈ earlyEdges ↔ e ∈ all ∧ chosen e = true :=
    event.prefixPerm.mem_iff.trans picked_mem
  have suffixPerm : suffix.Perm (remaining all chosen first) := by
    apply (List.perm_ext_iff_of_nodup cleanSuffix (List.Nodup.sublist List.filter_sublist clean)).mpr
    intro e
    change e ∈ suffix ↔ e ∈ remaining all chosen first
    rw [remaining_mem]
    constructor
    · intro mem
      have inAll : e ∈ all := perm.mem_iff.mp (List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inr mem))))
      have inSuffix : e ∈ first :: suffix := List.mem_cons.mpr (Or.inr mem)
      refine ⟨inAll,Bool.eq_false_iff.mpr ?_,?_⟩
      · intro selected
        exact (disjoint e ((pref_iff e).mpr ⟨inAll,selected⟩) e inSuffix) rfl
      · intro same
        exact firstNotInSuffix (same ▸ mem)
    · intro ⟨inAll,notChosen,notFirst⟩
      rcases List.mem_append.mp (perm.mem_iff.mpr inAll) with inPrefix | rest
      · have selected := ((pref_iff e).mp inPrefix).2
        rw [notChosen] at selected
        exact False.elim (Bool.noConfusion selected)
      · exact (List.mem_cons.mp rest).resolve_left notFirst
  have firstMem := perm.mem_iff.mp (List.mem_append.mpr (Or.inr (List.Mem.head suffix)))
  exact ⟨⟨earlyEdges,first,suffix,event.prefixPerm,firstMem,crosses,suffixPerm⟩,eq.symm⟩

theorem layout_injective
    (chosenInternal : ∀ e ∈ all, chosen e = true → crossing e = false) :
    Function.Injective (Layout.order : Layout all chosen crossing → List E) := by
  intro a b equal
  have earlyEdges := congrArg (internalPrefix crossing) equal
  rw [a.internalPrefix_eq chosenInternal, b.internalPrefix_eq chosenInternal] at earlyEdges
  have rest : a.first :: a.suffix = b.first :: b.suffix := by
    unfold Layout.order at equal
    rw [earlyEdges] at equal
    exact List.append_cancel_left equal
  rcases a with ⟨pa,fa,sa,hpa,hfa,hca,hsa⟩
  rcases b with ⟨pb,fb,sb,hpb,hfb,hcb,hsb⟩
  dsimp at earlyEdges rest
  obtain ⟨rfl,rfl⟩ := List.cons.inj rest
  cases earlyEdges
  rfl

/-- An order has the fixed prefix exactly when it is the image of a unique layout. -/
theorem fixed_prefix_bijection (clean : all.Nodup)
    (chosenInternal : ∀ e ∈ all, chosen e = true → crossing e = false) :
    Function.Injective (Layout.order : Layout all chosen crossing → List E) ∧
      ∀ order, FixedPrefixEvent all chosen crossing order ↔
        ∃ parts : Layout all chosen crossing, parts.order = order := by
  refine ⟨layout_injective chosenInternal, fun order => ⟨layout_exists clean,?_⟩⟩
  intro ⟨parts,equal⟩
  exact equal ▸ parts.to_event clean chosenInternal

theorem Layout.lengths (clean : all.Nodup)
    (chosenInternal : ∀ e ∈ all, chosen e = true → crossing e = false)
    (parts : Layout all chosen crossing) :
    parts.earlyEdges.length = (picked all chosen).length ∧
      parts.suffix.length = all.length - (picked all chosen).length - 1 := by
  have prefixLen := parts.prefixPerm.length_eq
  have orderLen := (parts.order_perm clean chosenInternal).length_eq
  simp only [Layout.order, List.length_append, List.length_cons] at orderLen
  exact ⟨prefixLen,by omega⟩

theorem Layout.rank_before_first_iff [BEq E] [LawfulBEq E]
    (chosenInternal : ∀ e ∈ all, chosen e = true → crossing e = false)
    (parts : Layout all chosen crossing) {e : E} (mem : e ∈ all) :
    parts.order.idxOf e < parts.order.idxOf parts.first ↔ chosen e = true := by
  have firstNotEarly : parts.first ∉ parts.earlyEdges := by
    intro early
    have pickedFirst := (parts.prefix_mem.mp early).2
    rw [parts.first_not_chosen chosenInternal] at pickedFirst
    exact Bool.noConfusion pickedFirst
  have boundaryIndex : parts.order.idxOf parts.first = parts.earlyEdges.length := by
    rw [Layout.order, List.idxOf_append, ite_eq_right firstNotEarly, List.idxOf_cons]
    simp
  rw [boundaryIndex, Layout.order, List.idxOf_append]
  by_cases early : e ∈ parts.earlyEdges
  · rw [ite_eq_left early]
    exact iff_of_true (List.idxOf_lt_length_iff.mpr early) (parts.prefix_mem.mp early).2
  · rw [ite_eq_right early]
    exact iff_of_false (by omega) (fun pickedE => early (parts.prefix_mem.mpr ⟨mem,pickedE⟩))

end Layout

/-- Filtering an order preserves the relative order of any two retained entries. -/
theorem filter_preserves_relative_rank [DecidableEq E] [BEq E] [LawfulBEq E] (keep : E → Bool)
    {a b : E} (keepA : keep a = true) (keepB : keep b = true) (order : List E) :
    (order.filter keep).idxOf a < (order.filter keep).idxOf b ↔
      order.idxOf a < order.idxOf b := by
  induction order with
  | nil => simp
  | cons head rest ih =>
    by_cases ha : head = a
    · subst head
      simp [keepA, List.idxOf_cons]
      split <;> simp
    · by_cases hb : head = b
      · subst head
        simp [keepB, List.idxOf_cons, ha]
      · by_cases kept : keep head = true
        · simp [kept, List.idxOf_cons, ha, hb, ih]
        · have dropped := Bool.eq_false_iff.mpr kept
          simp [dropped, List.idxOf_cons, ha, hb, ih]

/-- The list of successive inverse ranks has exactly the declared indices. -/
theorem inverse_rank_list_idx [BEq E] [LawfulBEq E] {m : Nat}
    (rank : E → Fin m) (unrank : Fin m → E)
    (leftInverse : ∀ i, rank (unrank i) = i)
    (rightInverse : ∀ e, unrank (rank e) = e) (e : E) :
    (List.ofFn unrank).idxOf e = (rank e).val := by
  have present := List.mem_ofFn.mpr ⟨rank e, rightInverse e⟩
  have inside := List.idxOf_lt_length_iff.mpr present
  have atIndex := List.getElem_idxOf inside
  rw [List.getElem_ofFn] at atIndex
  have recovered := congrArg rank atIndex
  rw [leftInverse] at recovered
  exact congrArg Fin.val recovered

/-- Reading an inverse finite ranking in increasing rank order has no duplicate entries. -/
theorem inverse_rank_list_nodup {m : Nat}
    (rank : E → Fin m) (unrank : Fin m → E) (leftInverse : ∀ i, rank (unrank i) = i) :
    (List.ofFn unrank).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj less equal
  rw [List.getElem_ofFn hi, List.getElem_ofFn hj] at equal
  have recovered := congrArg rank equal
  rw [leftInverse, leftInverse] at recovered
  exact Nat.ne_of_lt less (congrArg Fin.val recovered)

section CompleteGraph

open MstComponent

variable {n : Nat}

def ChosenGraph (chosen : CompleteEdge n → Bool) (u v : Fin n) : Prop :=
  ∃ e, chosen e = true ∧
    ((completeLeft e=u ∧ completeRight e=v) ∨ (completeLeft e=v ∧ completeRight e=u))

/-- For a ranked complete graph, a layout makes appearance of the chosen
vertex set equivalent to connectivity using the prescribed internal edges. -/
theorem layout_component_iff {rank : CompleteEdge n → Nat} {side : Fin n → Prop} {root : Fin n}
    {all : List (CompleteEdge n)} {chosen crossing : CompleteEdge n → Bool}
    (parts : Layout all chosen crossing) (containsRoot : side root)
    (relevant : ∀ e, (side (completeLeft e) ∧ side (completeRight e)) ∨
      Crosses completeLeft completeRight side e → e ∈ all)
    (classifies : ∀ e ∈ all, crossing e = true ↔ Crosses completeLeft completeRight side e)
    (chosenInternal : ∀ e ∈ all, chosen e = true → crossing e = false)
    (respects : ∀ e f, e ∈ all → f ∈ all →
      (parts.order.idxOf e < parts.order.idxOf f ↔ rank e < rank f)) :
    (∃ cutoff, IsComponent (SelectedBefore rank cutoff) root side) ↔
      InternallyConnected (ChosenGraph chosen) root side := by
  have cutoff_iff (e : CompleteEdge n) (mem : e ∈ all) :
      rank e < rank parts.first ↔ chosen e = true :=
    (respects e parts.first mem parts.firstMem).symm.trans (parts.rank_before_first_iff chosenInternal mem)
  have first : FirstBoundary completeLeft completeRight rank side parts.first := by
    refine ⟨(classifies parts.first parts.firstMem).mp parts.firstCrosses, ?_⟩
    intro e crosses
    have mem := relevant e (Or.inr crosses)
    apply Nat.le_of_not_gt
    intro earlier
    have ce := chosenInternal e mem ((cutoff_iff e mem).mp earlier)
    rw [(classifies e mem).mpr crosses] at ce
    exact Bool.noConfusion ce
  have appearance :
      (∃ cutoff, IsComponent (SelectedBefore rank cutoff) root side) ↔
        ∃ cutoff, IsComponent (Before completeLeft completeRight rank cutoff) root side := by
    constructor
    · intro ⟨cutoff,component⟩
      exact ⟨cutoff, fun v => (component v).trans (prefix_reachability_agrees rank cutoff root v)⟩
    · intro ⟨cutoff,component⟩
      exact ⟨cutoff, fun v => (component v).trans (prefix_reachability_agrees rank cutoff root v).symm⟩
  have edges : Induced (Before completeLeft completeRight rank (rank parts.first)) side =
      Induced (ChosenGraph chosen) side := by
    funext u v
    apply propext
    have internal (e : CompleteEdge n) (hu : side u) (hv : side v)
        (ends : (completeLeft e=u ∧ completeRight e=v) ∨ (completeLeft e=v ∧ completeRight e=u)) :
        e ∈ all := by
      apply relevant e
      rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inl ⟨hu,hv⟩
      · exact Or.inl ⟨hv,hu⟩
    constructor
    · intro ⟨hu,hv,e,time,ends⟩
      exact ⟨hu,hv,e,(cutoff_iff e (internal e hu hv ends)).mp time,ends⟩
    · intro ⟨hu,hv,e,selected,ends⟩
      exact ⟨hu,hv,e,(cutoff_iff e (internal e hu hv ends)).mpr selected,ends⟩
  rw [appearance, appears_iff_before_first_boundary completeLeft completeRight rank containsRoot first]
  unfold InternallyConnected
  rw [edges]

/-- Bind the fixed-prefix event to a complete-graph rank bijection given by
its forward and inverse maps. Filtering out external edges preserves the
internal/boundary order used by the component criterion. -/
theorem enumerated_component_iff {m : Nat}
    (rank : CompleteEdge n → Fin m) (unrank : Fin m → CompleteEdge n)
    (leftInverse : ∀ i, rank (unrank i) = i)
    (rightInverse : ∀ e, unrank (rank e) = e)
    {side : Fin n → Prop} {root : Fin n} (containsRoot : side root)
    {all : List (CompleteEdge n)} (clean : all.Nodup)
    {keep chosen crossing : CompleteEdge n → Bool}
    (keeps : ∀ e, keep e = true ↔ (side (completeLeft e) ∧ side (completeRight e)) ∨
      Crosses completeLeft completeRight side e)
    (classifies : ∀ e, crossing e = true ↔ Crosses completeLeft completeRight side e)
    (chosenInside : ∀ e, chosen e = true → side (completeLeft e) ∧ side (completeRight e))
    (event : FixedPrefixEvent all chosen crossing ((List.ofFn unrank).filter keep)) :
    (∃ cutoff, IsComponent (SelectedBefore (fun e => (rank e).val) cutoff) root side) ↔
      InternallyConnected (ChosenGraph chosen) root side := by
  obtain ⟨parts,orderEq⟩ := layout_exists clean event
  have keep_of_member (e : CompleteEdge n) (mem : e ∈ all) : keep e = true :=
    (List.mem_filter.mp (event.orderPerm.mem_iff.mpr mem)).2
  have chosenInternal (e : CompleteEdge n) (_mem : e ∈ all) (selected : chosen e = true) :
      crossing e = false := by
    apply Bool.eq_false_iff.mpr
    intro marked
    obtain ⟨hl,hr⟩ := chosenInside e selected
    exact (classifies e).mp marked ⟨fun _ => hr,fun _ => hl⟩
  apply layout_component_iff parts containsRoot
  · intro e relevant
    exact event.orderPerm.mem_iff.mp (List.mem_filter.mpr
      ⟨List.mem_ofFn.mpr ⟨rank e,rightInverse e⟩, (keeps e).mpr relevant⟩)
  · exact fun e _ => classifies e
  · exact chosenInternal
  · intro e f he hf
    rw [orderEq, filter_preserves_relative_rank keep (keep_of_member e he) (keep_of_member f hf),
      inverse_rank_list_idx rank unrank leftInverse rightInverse e,
      inverse_rank_list_idx rank unrank leftInverse rightInverse f]

end CompleteGraph

#print axioms Layout.rank_before_first_iff
#print axioms filter_preserves_relative_rank
#print axioms inverse_rank_list_idx
#print axioms inverse_rank_list_nodup
#print axioms layout_component_iff
#print axioms enumerated_component_iff

#print axioms fixed_prefix_bijection
#print axioms Layout.lengths

end MstComponent.OrderBijection
