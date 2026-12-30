import ComponentOrderBijection

namespace MstComponent.OrderCounting

universe u v

variable {A : Type u} {B : Type v}

/-- Insert one entry in every position, preserving the other entries' order. -/
def insertions (x : A) : List A → List (List A)
  | [] => [[x]]
  | y :: rest => (x :: y :: rest) :: (insertions x rest).map (y :: ·)

/-- List every order of the reference entries by inserting its head. -/
def orders : List A → List (List A)
  | [] => [[]]
  | x :: rest => (orders rest).flatMap (insertions x)

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * factorial n

@[simp] theorem insertions_length (x : A) (xs : List A) :
    (insertions x xs).length = xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons a tail ih => simp [insertions, ih, Nat.add_assoc]

private theorem flatMap_length_constant (xs : List A) (f : A → List B) (c : Nat)
    (const : ∀ x ∈ xs, (f x).length=c) :
    (xs.flatMap f).length = xs.length*c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [const x (List.Mem.head _), ih (fun a h => const a (List.mem_cons.mpr (Or.inr h))), Nat.add_mul]
    simp [Nat.add_comm]

theorem insertion_is_perm {x : A} {xs order : List A} (mem : order ∈ insertions x xs) :
    order.Perm (x :: xs) := by
  induction xs generalizing order with
  | nil =>
    have equal : order=[x] := by simpa [insertions] using mem
    exact List.Perm.of_eq equal
  | cons y ys ih =>
    simp only [insertions, List.mem_cons, List.mem_map] at mem
    rcases mem with rfl | ⟨candidate,present,rfl⟩
    · exact List.Perm.refl _
    · exact (List.Perm.cons y (ih present)).trans (List.Perm.swap x y ys)

theorem every_order_is_perm {xs order : List A} (mem : order ∈ orders xs) :
    order.Perm xs := by
  induction xs generalizing order with
  | nil =>
    have equal : order=[] := by simpa [orders] using mem
    exact List.Perm.of_eq equal
  | cons x xs ih =>
    obtain ⟨tail,listed,inserted⟩ := List.mem_flatMap.mp mem
    exact (insertion_is_perm inserted).trans (List.Perm.cons x (ih listed))

theorem orders_length (xs : List A) : (orders xs).length = factorial xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    change ((orders rest).flatMap (insertions x)).length = _
    rw [flatMap_length_constant _ _ (rest.length+1), ih]
    · simp [factorial,Nat.mul_comm]
    · intro order mem
      rw [insertions_length,(every_order_is_perm mem).length_eq]

section Unique

variable [BEq A] [LawfulBEq A]

private theorem insertion_erase {x : A} {xs order : List A} (fresh : x ∉ xs)
    (mem : order ∈ insertions x xs) : order.erase x = xs := by
  induction xs generalizing order with
  | nil =>
    have equal : order=[x] := by simpa [insertions] using mem
    simp [equal]
  | cons y ys ih =>
    have different : y≠x := fun same => fresh (List.mem_cons.mpr (Or.inl same.symm))
    have tailFresh : x∉ys := fun h => fresh (List.mem_cons.mpr (Or.inr h))
    simp only [insertions,List.mem_cons,List.mem_map] at mem
    rcases mem with rfl | ⟨tail,listed,rfl⟩
    · exact List.erase_cons_head ..
    · simp [different,ih tailFresh listed]

private theorem insertion_of_erase {x : A} {xs order : List A} (present : x ∈ order)
    (erases : order.erase x = xs) : order ∈ insertions x xs := by
  subst xs
  induction order with
  | nil => cases present
  | cons y ys ih =>
    by_cases same : y=x
    · subst y
      cases ys <;> simp [insertions]
    · have tailHas := (List.mem_cons.mp present).resolve_left (Ne.symm same)
      by_cases empty : ys.erase x = []
      · have listed := ih tailHas
        rw [empty] at listed
        have only : ys = [x] := by simpa [insertions] using listed
        subst ys
        simp [insertions,same]
      · cases remainder : ys.erase x with
        | nil => exact False.elim (empty remainder)
        | cons first rest =>
          have listed := ih tailHas
          rw [remainder] at listed
          simp only [List.erase_cons, beq_false_of_ne same, Bool.false_eq_true, ite_false,
            remainder, insertions, List.mem_cons, List.mem_map]
          exact Or.inr ⟨ys, by simpa only [insertions,List.mem_cons,List.mem_map] using listed, rfl⟩

theorem perm_is_listed {xs order : List A} (perm : order.Perm xs) :
    order ∈ orders xs := by
  induction xs generalizing order with
  | nil =>
    have empty := List.eq_nil_of_length_eq_zero perm.length_eq
    simp [empty,orders]
  | cons x xs ih =>
    have present : x ∈ order := perm.mem_iff.mpr (List.Mem.head _)
    have rest : (order.erase x).Perm xs := by
      simpa only [List.erase_cons_head] using perm.erase x
    exact List.mem_flatMap.mpr ⟨order.erase x,ih rest,insertion_of_erase present rfl⟩

omit [BEq A] [LawfulBEq A] in
private theorem nodup_map_of_injective {f : A → B} (injective : Function.Injective f)
    {xs : List A} (clean : xs.Nodup) : (xs.map f).Nodup := by
  apply List.pairwise_map.mpr
  exact clean.imp (fun distinct same => distinct (injective same))

omit [BEq A] [LawfulBEq A] in
private theorem nodup_flatMap {xs : List A} (clean : xs.Nodup) (f : A → List B)
    (inner : ∀ x ∈ xs, (f x).Nodup)
    (separate : ∀ x ∈ xs, ∀ y ∈ xs, x≠y → ∀ z, z ∈ f x → z ∉ f y) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hmem {y : A} (mem : y ∈ xs) : y ∈ x :: xs := List.mem_cons.mpr (Or.inr mem)
    obtain ⟨fresh,restClean⟩ := List.nodup_cons.mp clean
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨inner x (List.Mem.head _), ih restClean
      (fun y mem => inner y (hmem mem))
      (fun a ha b hb => separate a (hmem ha) b (hmem hb)), ?_⟩
    intro a ha b hb same
    subst b
    obtain ⟨y,hy,inY⟩ := List.mem_flatMap.mp hb
    exact separate x (List.Mem.head _) y (hmem hy) (fun equal => fresh (equal ▸ hy)) a ha inY

omit [BEq A] [LawfulBEq A] in
private theorem insertions_nodup (x : A) (xs : List A) (fresh : x ∉ xs) :
    (insertions x xs).Nodup := by
  induction xs with
  | nil => simp [insertions]
  | cons y ys ih =>
    have notHead : x≠y := fun same => fresh (List.mem_cons.mpr (Or.inl same))
    have notTail : x∉ys := fun h => fresh (List.mem_cons.mpr (Or.inr h))
    apply List.nodup_cons.mpr
    refine ⟨?_,nodup_map_of_injective (fun _ _ eq => (List.cons.inj eq).2) (ih notTail)⟩
    intro mem
    obtain ⟨_,_,same⟩ := List.mem_map.mp mem
    exact notHead (List.cons.inj same).1.symm

theorem orders_nodup {xs : List A} (clean : xs.Nodup) : (orders xs).Nodup := by
  induction xs with
  | nil => simp [orders]
  | cons x xs ih =>
    obtain ⟨fresh,tailClean⟩ := List.nodup_cons.mp clean
    have freshIn (order : List A) (mem : order ∈ orders xs) : x∉order :=
      fun h => fresh ((every_order_is_perm mem).mem_iff.mp h)
    apply nodup_flatMap (ih tailClean) (insertions x)
    · exact fun order mem => insertions_nodup x order (freshIn order mem)
    · intro a ha b hb diff order inA inB
      exact diff ((insertion_erase (freshIn a ha) inA).symm.trans (insertion_erase (freshIn b hb) inB))

theorem mem_orders_iff {xs order : List A} :
    order ∈ orders xs ↔ order.Perm xs :=
  ⟨every_order_is_perm,perm_is_listed⟩

theorem orders_congr {a b : List A} (clean : a.Nodup) (same : a.Perm b) :
    (orders a).Perm (orders b) := by
  apply (List.perm_ext_iff_of_nodup (orders_nodup clean) (orders_nodup (same.nodup clean))).mpr
  intro order
  rw [mem_orders_iff,mem_orders_iff]
  exact ⟨fun h => h.trans same,fun h => h.trans same.symm⟩

end Unique

section Restriction

variable [BEq A] [LawfulBEq A]

/-- List all extensions of a fixed ordered retained list by inserting the discarded entries. -/
def extend (discarded kept : List A) : List (List A) :=
  match discarded with
  | [] => [kept]
  | x :: remaining => (extend remaining kept).flatMap (insertions x)

omit [BEq A] [LawfulBEq A] in
private theorem filter_after_insertion (keep : A → Bool) {x : A} (drop : keep x = false)
    {before after : List A} (mem : after ∈ insertions x before) :
    after.filter keep = before.filter keep := by
  induction before generalizing after with
  | nil =>
    have equal : after=[x] := by simpa [insertions] using mem
    simp [equal,drop]
  | cons y ys ih =>
    simp only [insertions,List.mem_cons,List.mem_map] at mem
    rcases mem with rfl | ⟨l,inserted,rfl⟩
    · simp [drop]
    · simp [List.filter_cons, ih inserted]

private theorem filter_after_erase (keep : A → Bool) {x : A} {l : List A} (drop : keep x = false) :
    (l.erase x).filter keep = l.filter keep := by
  rw [← List.erase_filter]
  have absent : x ∉ l.filter keep := by simp [drop]
  simp [List.erase_of_not_mem absent]

omit [BEq A] [LawfulBEq A] in
private theorem extension_sound {discarded kept order : List A} (keep : A → Bool)
    (drops : ∀ a ∈ discarded, keep a = false)
    (keeps : ∀ a ∈ kept, keep a = true) (listed : order ∈ extend discarded kept) :
    order.Perm (discarded ++ kept) ∧ order.filter keep = kept := by
  induction discarded generalizing order with
  | nil =>
    have only : order=kept := by simpa [extend] using listed
    subst order
    exact ⟨List.Perm.refl _,List.filter_eq_self.mpr keeps⟩
  | cons x discarded ih =>
    obtain ⟨prior,valid,inserted⟩ := List.mem_flatMap.mp listed
    obtain ⟨perm,filterEq⟩ := ih (fun a hm => drops a (List.mem_cons.mpr (Or.inr hm))) valid
    exact ⟨(insertion_is_perm inserted).trans (List.Perm.cons x perm),
      (filter_after_insertion keep (drops x (List.Mem.head _)) inserted).trans filterEq⟩

private theorem extension_complete {discarded kept order : List A} (keep : A → Bool)
    (drops : ∀ a ∈ discarded, keep a = false)
    (perm : order.Perm (discarded ++ kept)) (restricts : order.filter keep=kept) :
    order ∈ extend discarded kept := by
  induction discarded generalizing order with
  | nil =>
    have allKept : ∀ a ∈ order, keep a=true := by
      intro a mem
      have inKept := perm.mem_iff.mp mem
      rw [List.nil_append, ← restricts] at inKept
      exact (List.mem_filter.mp inKept).2
    have equal : order=kept := (List.filter_eq_self.mpr allKept).symm.trans restricts
    simp [extend,equal]
  | cons x discarded ih =>
    have present : x ∈ order := perm.mem_iff.mpr (List.Mem.head _)
    have rest : (order.erase x).Perm (discarded ++ kept) := by
      simpa only [List.cons_append,List.erase_cons_head] using perm.erase x
    have restFilter : (order.erase x).filter keep=kept :=
      (filter_after_erase keep (drops x (List.Mem.head _))).trans restricts
    exact List.mem_flatMap.mpr ⟨order.erase x,
      ih (fun a ha => drops a (List.mem_cons.mpr (Or.inr ha))) rest restFilter,
      insertion_of_erase present rfl⟩

private theorem extend_nodup {discarded kept : List A} (clean : (discarded ++ kept).Nodup)
    (keep : A → Bool) (drops : ∀ a ∈ discarded, keep a=false)
    (keeps : ∀ a ∈ kept, keep a=true) : (extend discarded kept).Nodup := by
  induction discarded with
  | nil => simp [extend]
  | cons x discarded ih =>
    obtain ⟨fresh,restClean⟩ := List.nodup_cons.mp clean
    have dropRest (a : A) (ha : a ∈ discarded) : keep a = false :=
      drops a (List.mem_cons.mpr (Or.inr ha))
    have freshIn (order : List A) (mem : order ∈ extend discarded kept) : x ∉ order :=
      fun hx => fresh ((extension_sound keep dropRest keeps mem).1.mem_iff.mp hx)
    apply nodup_flatMap (ih restClean dropRest) (insertions x)
    · exact fun order mem => insertions_nodup x order (freshIn order mem)
    · intro a ha b hb distinct order inA inB
      exact distinct ((insertion_erase (freshIn a ha) inA).symm.trans (insertion_erase (freshIn b hb) inB))

/-- The falling-factor product of available insertion positions. -/
def extensionCount (retained : Nat) : Nat → Nat
  | 0 => 1
  | discarded+1 => (retained+discarded+1) * extensionCount retained discarded

omit [BEq A] [LawfulBEq A] in
private theorem extension_length {discarded kept : List A} (keep : A → Bool)
    (drops : ∀ a ∈ discarded, keep a=false) (keeps : ∀ a ∈ kept, keep a=true) :
    (extend discarded kept).length = extensionCount kept.length discarded.length := by
  induction discarded with
  | nil => rfl
  | cons x discarded ih =>
    have dropRest (a : A) (ha : a ∈ discarded) : keep a = false :=
      drops a (List.mem_cons.mpr (Or.inr ha))
    change ((extend discarded kept).flatMap (insertions x)).length = _
    rw [flatMap_length_constant _ _ (discarded.length+kept.length+1), ih dropRest]
    · simp [extensionCount,Nat.add_comm,Nat.mul_comm]
    · intro order mem
      rw [insertions_length,(extension_sound keep dropRest keeps mem).1.length_eq,List.length_append]

omit [BEq A] [LawfulBEq A] in
private theorem partition_perm (keep : A → Bool) (all : List A) :
    (all.filter (fun a => !keep a) ++ all.filter keep).Perm all := by
  induction all with
  | nil => simp
  | cons x xs ih =>
    cases eq : keep x with
    | false => simpa [List.filter_cons,eq] using List.Perm.cons x ih
    | true =>
      simpa [List.filter_cons,eq] using (List.perm_cons_append_cons x ih.symm).symm

def restrictionFiber (keep : A → Bool) (all retained : List A) : List (List A) :=
  (orders all).filter (fun o => o.filter keep == retained)

theorem restriction_fiber_count {keep : A → Bool} {all retained : List A}
    (clean : all.Nodup) (relativeOrder : retained.Perm (all.filter keep)) :
    (restrictionFiber keep all retained).length =
      extensionCount (all.filter keep).length (all.filter (fun a => !keep a)).length := by
  let discarded := all.filter (fun a => !keep a)
  have valid : (discarded ++ retained).Perm all :=
    ((List.Perm.refl discarded).append relativeOrder).trans (partition_perm keep all)
  have cleanCombined := valid.symm.nodup clean
  have drops (a : A) (mem : a ∈ discarded) : keep a = false := by
    simpa using (List.mem_filter.mp mem).2
  have keeps (a : A) (mem : a ∈ retained) : keep a = true :=
    (List.mem_filter.mp (relativeOrder.mem_iff.mp mem)).2
  have matched : (restrictionFiber keep all retained).Perm (extend discarded retained) := by
    apply (List.perm_ext_iff_of_nodup
      (List.Nodup.sublist List.filter_sublist (orders_nodup clean))
      (extend_nodup cleanCombined keep drops keeps)).mpr
    intro order
    have equivalence : order ∈ restrictionFiber keep all retained ↔
        order.Perm all ∧ order.filter keep=retained := by
      simp [restrictionFiber,mem_orders_iff]
    change order ∈ restrictionFiber keep all retained ↔ order ∈ extend discarded retained
    rw [equivalence]
    exact ⟨fun ⟨perm,agrees⟩ => extension_complete keep drops (perm.trans valid.symm) agrees,
      fun mem => let ⟨perm,agrees⟩ := extension_sound keep drops keeps mem
                 ⟨perm.trans valid,agrees⟩⟩
  rw [matched.length_eq,extension_length keep drops keeps,relativeOrder.length_eq]

omit [BEq A] [LawfulBEq A] in
theorem extension_count_times_factorial (k d : Nat) :
    extensionCount k d * factorial k = factorial (k+d) := by
  induction d with
  | zero => simp [extensionCount]
  | succ d ih =>
    rw [extensionCount,Nat.mul_assoc,ih]
    rfl

theorem restriction_fiber_times_factorial {keep : A → Bool} {all retained : List A}
    (clean : all.Nodup) (relativeOrder : retained.Perm (all.filter keep)) :
    (restrictionFiber keep all retained).length * factorial (all.filter keep).length =
      factorial all.length := by
  rw [restriction_fiber_count clean relativeOrder,extension_count_times_factorial]
  have cardinal := (partition_perm keep all).length_eq
  simp only [List.length_append] at cardinal
  rw [Nat.add_comm,cardinal]

end Restriction

section RankEncoding

open MstComponent.OrderBijection (inverse_rank_list_idx inverse_rank_list_nodup)

/-- Core representation of the frozen equivalence between edges and ranks. -/
structure FiniteRanking (A : Type u) (m : Nat) where
  rank : A → Fin m
  unrank : Fin m → A
  rank_unrank : ∀ i, rank (unrank i) = i
  unrank_rank : ∀ a, unrank (rank a) = a

def FiniteRanking.order {m : Nat} (ranking : FiniteRanking A m) : List A :=
  List.ofFn ranking.unrank

variable [BEq A] [LawfulBEq A]

theorem FiniteRanking.order_injective {m : Nat} :
    Function.Injective (FiniteRanking.order : FiniteRanking A m → List A) := by
  intro a b same
  have rankEq : a.rank=b.rank := by
    funext e
    apply Fin.ext
    exact (inverse_rank_list_idx a.rank a.unrank a.rank_unrank a.unrank_rank e).symm.trans
      ((congrArg (List.idxOf e) same).trans
        (inverse_rank_list_idx b.rank b.unrank b.rank_unrank b.unrank_rank e))
  have unrankEq : a.unrank=b.unrank := by
    funext i
    have equal := a.rank_unrank i
    rw [rankEq] at equal
    calc
      a.unrank i = b.unrank (b.rank (a.unrank i)) := (b.unrank_rank _).symm
      _ = b.unrank i := congrArg b.unrank equal
  cases a
  cases b
  cases rankEq
  cases unrankEq
  rfl

theorem FiniteRanking.order_listed {m : Nat} (ranking : FiniteRanking A m)
    {universeList : List A} (clean : universeList.Nodup) (complete : ∀ e, e ∈ universeList) :
    ranking.order ∈ orders universeList := by
  have orderClean := inverse_rank_list_nodup ranking.rank ranking.unrank ranking.rank_unrank
  apply perm_is_listed
  apply (List.perm_ext_iff_of_nodup orderClean clean).mpr
  exact fun e => ⟨fun _ => complete e, fun _ => List.mem_ofFn.mpr ⟨ranking.rank e,ranking.unrank_rank e⟩⟩

/-- Every listed order of the full universe arises from a rank bijection. -/
theorem exists_ranking_for_order {universeList order : List A}
    (clean : universeList.Nodup) (complete : ∀ e, e ∈ universeList)
    (listed : order ∈ orders universeList) :
    ∃ ranking : FiniteRanking A universeList.length, ranking.order=order := by
  have perm := every_order_is_perm listed
  have unique := perm.symm.nodup clean
  have size := perm.length_eq
  have present (e : A) : e ∈ order := perm.mem_iff.mpr (complete e)
  let rank (e : A) : Fin universeList.length :=
    ⟨order.idxOf e, size ▸ List.idxOf_lt_length_iff.mpr (present e)⟩
  let unrank (i : Fin universeList.length) : A :=
    order[i.val]'(size.symm ▸ i.isLt)
  have right (e : A) : unrank (rank e)=e := List.getElem_idxOf _
  have left (i : Fin universeList.length) : rank (unrank i)=i := by
    apply Fin.ext
    have firstBound : order.idxOf (unrank i)<order.length :=
      List.idxOf_lt_length_iff.mpr (present (unrank i))
    have secondBound : i.val<order.length := size.symm ▸ i.isLt
    have compare : order[order.idxOf (unrank i)]'firstBound = order[i.val]'secondBound :=
      right (unrank i)
    have orderAtIdx := List.pairwise_iff_getElem.mp unique
    change order.idxOf (unrank i)=i.val
    rcases Nat.lt_trichotomy (order.idxOf (unrank i)) i.val with before | eq | after
    · exact False.elim (orderAtIdx _ _ firstBound secondBound before compare)
    · exact eq
    · exact False.elim (orderAtIdx _ _ secondBound firstBound after compare.symm)
  let result : FiniteRanking A universeList.length := ⟨rank,unrank,left,right⟩
  refine ⟨result,?_⟩
  apply List.ext_getElem
  · exact List.length_ofFn.trans size.symm
  · intro i hi hj
    change i < (List.ofFn unrank).length at hi
    change (List.ofFn unrank)[i]'hi = order[i]'hj
    rw [List.getElem_ofFn hi]

/-- The fiber counted above is precisely the set of full rank permutations
with the specified restricted order. The representing rank maps are unique. -/
theorem restriction_fiber_exact_rankings {keep : A → Bool} {all retained order : List A}
    (clean : all.Nodup) (complete : ∀ e, e ∈ all) :
    order ∈ restrictionFiber keep all retained ↔
      ∃ ranking : FiniteRanking A all.length,
        ranking.order=order ∧ ranking.order.filter keep=retained := by
  have membership : order ∈ restrictionFiber keep all retained ↔
      order ∈ orders all ∧ order.filter keep=retained := by simp [restrictionFiber]
  rw [membership]
  constructor
  · intro ⟨listed,restricted⟩
    obtain ⟨ranking,eq⟩ := exists_ranking_for_order clean complete listed
    exact ⟨ranking,eq,eq.symm ▸ restricted⟩
  · intro ⟨ranking,eq,restricted⟩
    exact ⟨eq ▸ ranking.order_listed clean complete,eq ▸ restricted⟩

end RankEncoding

section FixedPrefix

open MstComponent.OrderBijection

variable [DecidableEq A] [BEq A] [LawfulBEq A]

private def crossChoices (all : List A) (crossing : A → Bool) := all.filter crossing

def fixedPrefixOrders (all : List A) (chosen crossing : A → Bool) : List (List A) :=
  (orders (picked all chosen)).flatMap fun early =>
    (crossChoices all crossing).flatMap fun first =>
      (orders (remaining all chosen first)).map fun late => early ++ first :: late

private def layout_of_listed {all : List A} {chosen crossing : A → Bool}
    {early late : List A} {first : A}
    (pre : early ∈ orders (picked all chosen)) (cross : first ∈ crossChoices all crossing)
    (post : late ∈ orders (remaining all chosen first)) : Layout all chosen crossing :=
  ⟨early,first,late,every_order_is_perm pre,(List.mem_filter.mp cross).1,
    (List.mem_filter.mp cross).2,every_order_is_perm post⟩

theorem fixedPrefixOrders_mem_iff {all order : List A} {chosen crossing : A → Bool}
    (clean : all.Nodup) (internal : ∀ a ∈ all, chosen a = true → crossing a = false) :
    order ∈ fixedPrefixOrders all chosen crossing ↔ FixedPrefixEvent all chosen crossing order := by
  constructor
  · intro listed
    obtain ⟨early,pre,rest⟩ := List.mem_flatMap.mp listed
    obtain ⟨first,cross,rest⟩ := List.mem_flatMap.mp rest
    obtain ⟨late,post,eq⟩ := List.mem_map.mp rest
    have event := (layout_of_listed pre cross post).to_event clean internal
    exact eq ▸ event
  · intro event
    obtain ⟨parts,eq⟩ := layout_exists clean event
    exact List.mem_flatMap.mpr ⟨parts.earlyEdges,perm_is_listed parts.prefixPerm,
      List.mem_flatMap.mpr ⟨parts.first,List.mem_filter.mpr ⟨parts.firstMem,parts.firstCrosses⟩,
        List.mem_map.mpr ⟨parts.suffix,perm_is_listed parts.suffixPerm,eq⟩⟩⟩

theorem fixedPrefixOrders_nodup {all : List A} {chosen crossing : A → Bool}
    (clean : all.Nodup) (internal : ∀ a ∈ all, chosen a = true → crossing a = false) :
    (fixedPrefixOrders all chosen crossing).Nodup := by
  unfold fixedPrefixOrders
  have onlyOne := layout_injective (all := all) (crossing := crossing) internal
  apply nodup_flatMap (orders_nodup (List.Nodup.sublist List.filter_sublist clean))
  · intro early pre
    apply nodup_flatMap (List.Nodup.sublist List.filter_sublist clean)
    · intro first _
      exact nodup_map_of_injective (fun _ _ eq => (List.cons.inj (List.append_cancel_left eq)).2)
        (orders_nodup (List.Nodup.sublist List.filter_sublist clean))
    · intro a ha b hb different order orderA orderB
      obtain ⟨lateA,postA,eqA⟩ := List.mem_map.mp orderA
      obtain ⟨lateB,postB,eqB⟩ := List.mem_map.mp orderB
      have equal := onlyOne (a₁ := layout_of_listed pre ha postA)
        (a₂ := layout_of_listed pre hb postB) (eqA.trans eqB.symm)
      exact different (congrArg Layout.first equal)
  · intro earlyA preA earlyB preB different order orderA orderB
    obtain ⟨firstA,crossA,restA⟩ := List.mem_flatMap.mp orderA
    obtain ⟨firstB,crossB,restB⟩ := List.mem_flatMap.mp orderB
    obtain ⟨lateA,postA,eqA⟩ := List.mem_map.mp restA
    obtain ⟨lateB,postB,eqB⟩ := List.mem_map.mp restB
    have equal := onlyOne (a₁ := layout_of_listed preA crossA postA)
      (a₂ := layout_of_listed preB crossB postB) (eqA.trans eqB.symm)
    exact different (congrArg Layout.earlyEdges equal)

omit [BEq A] [LawfulBEq A] in
/-- Exact factorial count of favorable orders for any permitted universe. -/
theorem fixedPrefixOrders_count {all : List A} {chosen crossing : A → Bool}
    (clean : all.Nodup) (internal : ∀ a ∈ all, chosen a = true → crossing a = false) :
    (fixedPrefixOrders all chosen crossing).length =
      factorial (picked all chosen).length * (crossChoices all crossing).length *
        factorial (all.length - (picked all chosen).length - 1) := by
  unfold fixedPrefixOrders
  rw [flatMap_length_constant _ _
    ((crossChoices all crossing).length * factorial (all.length - (picked all chosen).length - 1))]
  · rw [orders_length,Nat.mul_assoc]
  · intro early _
    rw [flatMap_length_constant _ _ (factorial (all.length - (picked all chosen).length - 1))]
    intro first mem
    obtain ⟨inAll,crosses⟩ := List.mem_filter.mp mem
    let parts : Layout all chosen crossing :=
      ⟨picked all chosen,first,remaining all chosen first,List.Perm.refl _,inAll,crosses,List.Perm.refl _⟩
    have size := (parts.lengths clean internal).2
    simp only [List.length_map,orders_length]
    exact congrArg factorial size

end FixedPrefix

#print axioms fixedPrefixOrders_mem_iff
#print axioms fixedPrefixOrders_nodup
#print axioms fixedPrefixOrders_count
#print axioms FiniteRanking.order_injective
#print axioms restriction_fiber_exact_rankings
#print axioms restriction_fiber_count
#print axioms restriction_fiber_times_factorial
#print axioms orders_length
#print axioms orders_nodup
#print axioms orders_congr

end MstComponent.OrderCounting
