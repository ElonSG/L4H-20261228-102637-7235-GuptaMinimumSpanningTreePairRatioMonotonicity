import GuptaParkingWeights
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Abel

namespace GuptaParkingStop

open Finset
open scoped BigOperators Classical

variable {k : ℕ} [NeZero k]

private def countAt (f : Fin (k-1) → ZMod k) (x : ZMod k) : ℕ :=
  (Finset.univ.filter fun v => f v = x).card

private def balance (f : Fin (k-1) → ZMod k) (x : ZMod k) : ℤ :=
  (countAt f x : ℤ) - 1

private def prefixBalance (f : Fin (k-1) → ZMod k) (start : ZMod k) (j : ℕ) : ℤ :=
  ∑ i ∈ Finset.range j, balance f (start + (i : ZMod k))

private theorem balance_total (f : Fin (k-1) → ZMod k) :
    ∑ x : ZMod k, balance f x = -1 := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise
    (show ((Finset.univ : Finset (Fin (k-1))) : Set (Fin (k-1))).MapsTo f (Finset.univ : Finset (ZMod k))
      from fun _ _ => Finset.mem_univ _)
  unfold balance countAt
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum]
  have hcard : (∑ x : ZMod k, (Finset.univ.filter fun v => f v = x).card) = k-1 := by
    simpa using h.symm
  rw [hcard]
  simp only [Finset.card_univ, Finset.sum_const, nsmul_eq_mul, mul_one, ZMod.card]
  have hp := Nat.pos_of_ne_zero (NeZero.ne k)
  omega

omit [NeZero k] in
private theorem prefix_add (f : Fin (k-1) → ZMod k) (start : ZMod k) (a b : ℕ) :
    prefixBalance f start (a+b) = prefixBalance f start a + prefixBalance f (start+a) b := by
  unfold prefixBalance
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  rw [add_assoc]

private theorem zero_prefix_full (f : Fin (k-1) → ZMod k) :
    prefixBalance f 0 k = -1 := by
  unfold prefixBalance
  simp only [zero_add]
  rw [← Fin.sum_univ_eq_sum_range (fun i => balance f i)]
  let e : Fin k ≃ ZMod k :=
    ⟨fun i => (i.val : ZMod k), fun z => ⟨z.val,ZMod.val_lt z⟩,
      fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt),ZMod.natCast_zmod_val⟩
  exact (Fintype.sum_equiv e (fun i : Fin k => balance f i.val)
    (balance f) (fun _ => rfl)).trans (balance_total f)

private def goodStart (f : Fin (k-1) → ZMod k) (start : ZMod k) : Prop :=
  ∀ j : ℕ, j < k → 0 ≤ prefixBalance f start j

private theorem exists_goodStart (f : Fin (k-1) → ZMod k) :
    ∃ start : ZMod k, goodStart f start := by
  classical
  let P := prefixBalance f 0
  obtain ⟨m,hm,hMin⟩ := Finset.exists_min_image (Finset.range k) P
    ⟨0,Finset.mem_range.mpr (Nat.pos_of_ne_zero (NeZero.ne k))⟩
  let minima := (Finset.range k).filter fun j => P j = P m
  have hMinima : minima.Nonempty := ⟨m,Finset.mem_filter.mpr ⟨hm,rfl⟩⟩
  let a := minima.min' hMinima
  have ha := Finset.mem_filter.mp (minima.min'_mem hMinima)
  have haK := Finset.mem_range.mp ha.1
  have hP (j : ℕ) (hj : j < k) : P a ≤ P j := ha.2.trans_le (hMin j (Finset.mem_range.mpr hj))
  have hStrict (j : ℕ) (hja : j < a) (hj : j < k) : P a < P j := by
    refine lt_of_le_of_ne (hP j hj) (fun h => ?_)
    have hMem : j ∈ minima := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,h.symm.trans ha.2⟩
    exact (not_le_of_gt hja) (Finset.min'_le minima j hMem)
  have hFull : P k = -1 := zero_prefix_full f
  have hCast : (k : ZMod k) = 0 := ZMod.natCast_self k
  refine ⟨(a : ZMod k),?_⟩
  intro j hj
  by_cases hja : a+j < k
  · have h := prefix_add f 0 a j
    simp only [zero_add] at h
    change P (a+j) = P a + _ at h
    have hp := hP (a+j) hja
    omega
  · let b := a+j-k
    have hb : b < a := by dsimp [b]; omega
    have hEnd : a+j = k+b := by dsimp [b]; omega
    have hA := prefix_add f 0 a j
    have hB := prefix_add f 0 k b
    simp only [zero_add, hCast] at hA hB
    change P (a+j) = P a + _ at hA
    change P (k+b) = P k + P b at hB
    rw [hEnd,hB,hFull] at hA
    have hLower := hStrict b hb (hb.trans haK)
    omega

omit [NeZero k] in
private theorem rotate (f : Fin (k-1) → ZMod k) (start : ZMod k) (j : ℕ) :
    prefixBalance f start j =
      prefixBalance (fun v => f v - start) 0 j := by
  classical
  unfold prefixBalance
  rw [Finset.sum_congr rfl]
  intro i _
  unfold balance countAt
  apply congrArg (fun c : ℕ => (c : ℤ)-1)
  apply congrArg Finset.card
  ext v
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,zero_add]
  constructor
  · intro h
    rw [h]
    abel
  · intro h
    have h' := congrArg (fun z : ZMod k => z+start) h
    simpa [sub_add_cancel,add_comm] using h'

private theorem prefix_full (f : Fin (k-1) → ZMod k) (a : ZMod k) :
    prefixBalance f a k = -1 := by
  rw [rotate]
  exact zero_prefix_full _

private theorem goodStart_unique (f : Fin (k-1) → ZMod k) {a b : ZMod k}
    (ha : goodStart f a) (hb : goodStart f b) : a = b := by
  by_contra hne
  let d := (b-a).val
  have hd0 : 0 < d := by
    by_contra h
    have hv : (b-a).val = 0 := by dsimp [d] at h; omega
    have hz : b-a = 0 := by rw [← ZMod.natCast_zmod_val (b-a),hv,Nat.cast_zero]
    exact hne (sub_eq_zero.mp hz).symm
  have hdK : d < k := ZMod.val_lt (b-a)
  have hAdd : a+(d : ZMod k) = b := by
    dsimp [d]
    rw [ZMod.natCast_zmod_val]
    abel
  have h := prefix_add f a d (k-d)
  rw [Nat.add_sub_of_le hdK.le, hAdd, prefix_full f a] at h
  have h₁ := ha d hdK
  have h₂ := hb (k-d) (by omega)
  omega

private theorem goodStart_zero_iff (f : Fin (k-1) → ZMod k) :
    goodStart f 0 ↔ fullParking (fun v => (⟨(f v).val, ZMod.val_lt (f v)⟩ : Fin k)) k := by
  classical
  have hprefix (j : ℕ) (hj : j < k) :
      prefixBalance f 0 j =
        ((Finset.univ.filter fun v => (f v).val < j).card : ℤ) - j := by
    unfold prefixBalance balance countAt
    simp only [zero_add,Finset.sum_sub_distrib, ← Nat.cast_sum,Finset.sum_const,nsmul_eq_mul,
      Finset.card_range,mul_one]
    let eligible := (Finset.univ : Finset (Fin (k-1))).filter (fun v => (f v).val < j)
    have hF := Finset.card_eq_sum_card_fiberwise
      (show (eligible : Set (Fin (k-1))).MapsTo (fun v => (f v).val) (Finset.range j)
        from fun v hv => Finset.mem_range.mpr (Finset.mem_filter.mp hv).2)
    have hFiber (i : ℕ) (hi : i ∈ Finset.range j) :
        (eligible.filter fun v => (f v).val = i).card =
          (Finset.univ.filter fun v => f v = (i : ZMod k)).card := by
      congr 1
      ext v
      simp only [eligible,Finset.mem_filter,Finset.mem_univ,true_and]
      have hiK := (Finset.mem_range.mp hi).trans hj
      constructor
      · exact fun h => (ZMod.natCast_zmod_val (f v)).symm.trans (congrArg (fun i : ℕ => (i : ZMod k)) h.2)
      · intro h
        have he : (f v).val = i := (congrArg ZMod.val h).trans (ZMod.val_natCast_of_lt hiK)
        exact ⟨he.symm ▸ Finset.mem_range.mp hi,he⟩
    rw [Finset.sum_congr rfl hFiber] at hF
    rw [← hF]
  constructor
  · intro h j hj hjk
    have hp := h j hjk
    rw [hprefix j hjk] at hp
    exact_mod_cast (sub_nonneg.mp hp)
  · intro h j hjk
    rw [hprefix j hjk]
    by_cases hj : j = 0
    · simp [hj]
    · have he := h j (Nat.pos_of_ne_zero hj) hjk
      exact sub_nonneg.mpr (by exact_mod_cast he)

/-- The uniform parking count, using integer prefix balances and translations
of the request vector. -/
theorem parking_card (k : ℕ) [NeZero k] :
    (Finset.univ.filter (fun f : Fin (k-1) → Fin k => fullParking f k)).card * k = k^(k-1) := by
  classical
  let all : Finset (Fin (k-1) → ZMod k) := Finset.univ
  let good := all.filter (fun f => goodStart f 0)
  have hEach (a : ZMod k) : (all.filter (fun f => goodStart f a)).card = good.card := by
    apply Finset.card_bij (fun f _ => fun v => f v - a)
    · intro f hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun j hj => by
        rw [← rotate]
        exact (Finset.mem_filter.mp hf).2 j hj⟩
    · intro f _ g _ eq
      funext v
      have h := congrFun eq v
      exact sub_left_injective h
    · intro f hf
      let g : Fin (k-1) → ZMod k := fun v => f v+a
      have hEq : (fun v => g v-a) = f := funext fun v => add_sub_cancel_right (f v) a
      refine ⟨g,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun j hj => ?_⟩,hEq⟩
      rw [rotate,hEq]
      exact (Finset.mem_filter.mp hf).2 j hj
  have hAll : ∑ a : ZMod k, (all.filter fun f => goodStart f a).card = all.card := by
    calc
      _ = ∑ a : ZMod k, ∑ f ∈ all, if goodStart f a then (1 : ℕ) else 0 := by
        simp only [Finset.sum_boole,Nat.cast_id]
      _ = ∑ f ∈ all, ∑ a : ZMod k, if goodStart f a then (1 : ℕ) else 0 := Finset.sum_comm
      _ = _ := by
        have he (f : Fin (k-1) → ZMod k) : (∑ a : ZMod k, if goodStart f a then (1 : ℕ) else 0) = 1 := by
          obtain ⟨a,ha⟩ := exists_goodStart f
          rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _), ite_eq_left ha]
          intro b _ hb
          exact ite_eq_right (fun h => hb (goodStart_unique f h ha))
        simp only [he,Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
  rw [Finset.sum_congr rfl (fun a _ => hEach a),Finset.sum_const,nsmul_eq_mul,Nat.cast_id,
    Finset.card_univ,ZMod.card] at hAll
  have hgood : good.card = (Finset.univ.filter (fun f : Fin (k-1) → Fin k => fullParking f k)).card := by
    let e : ZMod k ≃ Fin k :=
      ⟨fun z => ⟨z.val,ZMod.val_lt z⟩,fun i => (i.val : ZMod k),
        ZMod.natCast_zmod_val,fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)⟩
    apply Finset.card_bij (fun f _ => fun v => e (f v))
    · intro f hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(goodStart_zero_iff f).mp (Finset.mem_filter.mp hf).2⟩
    · intro f _ g _ heq
      exact funext (fun v => e.injective (congrFun heq v))
    · intro f hf
      let g : Fin (k-1) → ZMod k := fun v => e.symm (f v)
      have he : (fun v => e (g v)) = f := funext fun v => e.apply_symm_apply (f v)
      refine ⟨g,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(goodStart_zero_iff g).mpr ?_⟩,he⟩
      change fullParking (fun v => e (g v)) k
      rw [he]
      exact (Finset.mem_filter.mp hf).2
  rw [hgood] at hAll
  simpa only [all,Finset.card_univ,Fintype.card_fun,ZMod.card,Fintype.card_fin,Nat.mul_comm] using hAll

end GuptaParkingStop
