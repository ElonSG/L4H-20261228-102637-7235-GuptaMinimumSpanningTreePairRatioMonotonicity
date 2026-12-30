import GuptaParkingRequestPolynomial

namespace GuptaParkingStop

open Finset Polynomial
open scoped BigOperators Classical

noncomputable def outerRequests (n k : ℕ) : Polynomial ℤ :=
  ∑ a ∈ Finset.Ico k n, X ^ a

private theorem requestPolynomial_in_ambient {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}
    (hkn : k ≤ n) (hc : Fintype.card V = k-1) :
    (∑ f : V → Fin n, if fullParking f k then ∏ v, (X : Polynomial ℤ)^(f v).val else 0) =
      requestPolynomial k := by
  classical
  let e := (Fintype.equivFin V).trans (finCongr hc)
  let ee : (V → Fin n) ≃ (Fin (k-1) → Fin n) := Equiv.arrowCongr e (Equiv.refl _)
  have hRelabel : (∑ f : V → Fin n, if fullParking f k then ∏ v, (X : Polynomial ℤ)^(f v).val else 0) =
      ∑ f : Fin (k-1) → Fin n, if fullParking f k then ∏ v, (X : Polynomial ℤ)^(f v).val else 0 := by
    apply Fintype.sum_equiv ee
    intro f
    change _ =
      (if fullParking (f ∘ e.symm) k then ∏ v, (X : Polynomial ℤ)^((f ∘ e.symm) v).val else 0)
    rw [fullParking_relabel e.symm f]
    split_ifs
    · exact Fintype.prod_equiv e _ _ (by simp)
    · rfl
  rw [hRelabel]
  simp_rw [← Finset.sum_filter]
  symm
  unfold requestPolynomial parkingVectors
  let move (f : Fin (k-1) → Fin k) (v : Fin (k-1)) := Fin.castLE hkn (f v)
  apply Finset.sum_bij (fun f _ => move f)
  · intro f hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2⟩
  · exact fun f _ g _ h => funext (fun v => Fin.castLE_injective _ (congrFun h v))
  · intro f hf
    have hFull := (Finset.mem_filter.mp hf).2
    let f' (v : Fin (k-1)) : Fin k :=
      ⟨(f v).val, by have := fullParking_bound (Fintype.card_fin (k-1)) hFull v; omega⟩
    exact ⟨f', Finset.mem_filter.mpr ⟨Finset.mem_univ _,hFull⟩, funext fun v => Fin.ext rfl⟩
  · intro f _
    unfold totalRequest
    rw [Finset.prod_pow_eq_pow_sum]
    rfl

private theorem sum_ambient_requests (n k : ℕ) :
    (∑ a : Fin n, if k ≤ a.val then (X : Polynomial ℤ)^a.val else 0) = outerRequests n k := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if k ≤ j then (X : Polynomial ℤ)^j else 0),
    ← Finset.sum_filter]
  rw [show (Finset.range n).filter (fun j => k ≤ j) = Finset.Ico k n by ext j; simp [and_comm]]
  rfl

set_option maxHeartbeats 1000000 in
theorem requestPolynomial_recurrence (n : ℕ) (hn : 0 < n) :
    requestPolynomial n = (outerRequests n 0)^(n-1) -
      ∑ k ∈ Finset.Ico 1 n, C ((n-1).choose (k-1) : ℤ) *
        (outerRequests n k)^(n-k) * requestPolynomial k := by
  classical
  let V := Fin (n-1)
  let A := Fin n
  let all : Finset (V → A) := Finset.univ
  let w (f : V → A) := ∏ v : V, (X : Polynomial ℤ)^(f v).val
  let t (f : V → A) := stop fun v => (f v).val
  let reach (f : V → A) := reached (fun v => (f v).val) (t f)
  have hnorm : ∑ f ∈ all, w f = (outerRequests n 0)^(n-1) := by
    change (∑ f : V → A, ∏ v : V, (X : Polynomial ℤ)^(f v).val) = _
    rw [← Fintype.prod_sum (fun _ : V => fun a : A => (X : Polynomial ℤ)^a.val),
      Finset.prod_const,Finset.card_univ]
    congr 1
    have h := sum_ambient_requests n 0
    · simpa only [Nat.zero_le,ite_true] using h
    · exact Fintype.card_fin _
  have hmap (f : V → A) (_ : f ∈ all) : t f ∈ Finset.Icc 1 n := by
    exact Finset.mem_Icc.mpr ⟨stop_pos _,by
      have hs := stop_le (fun v => (f v).val)
      simp only [V,Fintype.card_fin] at hs
      exact hs.trans (by omega)⟩
  have hWeight (k : ℕ) (hk : k ∈ Finset.Icc 1 n) :
      ∑ f ∈ all.filter (fun f => t f = k), w f =
        C ((n-1).choose (k-1) : ℤ) * (outerRequests n k)^(n-k) * requestPolynomial k := by
    have hk0 : 0 < k := (Finset.mem_Icc.mp hk).1
    have hkn := (Finset.mem_Icc.mp hk).2
    by_cases heq : k = n
    · subst k
      simp only [Nat.choose_self,Nat.cast_one, C_1, Nat.sub_self,pow_zero,one_mul]
      have hp (f : V → A) : t f = n ↔ fullParking f n := by
        have ht : reached (fun v => (f v).val) n = univ := by
          ext v
          simp [reached]
        have hc : (univ : Finset V).card = n-1 := by simp [V]
        have hstop := stop_classification (fun v => (f v).val) (s := (univ : Finset V)) hn
        exact ⟨fun hs => (hstop.mp ⟨hs,ht⟩).2.1, fun hf => (hstop.mpr ⟨hc,hf,by simp⟩).1⟩
      simp_rw [hp,Finset.sum_filter,all,w]
      exact requestPolynomial_in_ambient le_rfl (Fintype.card_fin (n-1))
    · let fiber := all.filter (fun f => t f = k)
      have hreach (f : V → A) (hf : f ∈ fiber) :
          reach f ∈ (Finset.univ : Finset V).powersetCard (k-1) := by
        have ht : t f = k := (Finset.mem_filter.mp hf).2
        have hr := reached_stop_card (fun v => (f v).val)
        change (reach f).card = t f-1 at hr
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,ht ▸ hr⟩
      change (∑ f ∈ fiber, w f) = _
      rw [← Finset.sum_fiberwise_of_maps_to hreach]
      have hEach (s : Finset V) (hs : s ∈ (Finset.univ : Finset V).powersetCard (k-1)) :
          ∑ f ∈ fiber.filter (fun f => reach f = s), w f =
            (outerRequests n k)^(n-k) * requestPolynomial k := by
        have hCard := (Finset.mem_powersetCard.mp hs).2
        have hEq : fiber.filter (fun f => reach f = s) =
            all.filter (fun f => fullParking (fun v : s => f v.val) k ∧
              ∀ v : {v // v ∉ s}, k ≤ (f v.val).val) := by
          ext f
          simp only [fiber,Finset.mem_filter,and_assoc]
          apply and_congr_right
          intro _
          rw [← parking_subtype_iff]
          have hiff := stop_classification (fun v => (f v).val) (s := s) hk0
          constructor
          · intro hf
            have hS : reached (fun v => (f v).val) k = s := by
              simpa only [← hf.1] using hf.2
            obtain ⟨_,hP,hOutside⟩ := hiff.mp ⟨hf.1,hS⟩
            exact ⟨hP,fun v => hOutside v.val v.property⟩
          · rintro ⟨hP,hOutside⟩
            obtain ⟨hStop,hHit⟩ := hiff.mpr ⟨hCard,hP,fun v hv => hOutside ⟨v,hv⟩⟩
            refine ⟨hStop,?_⟩
            change reached (fun v => (f v).val) (stop fun v => (f v).val) = s
            rw [hStop]
            exact hHit
        rw [hEq, Finset.sum_filter]
        have hsplit := weighted_split (V := V) (A := A) (R := Polynomial ℤ)
          (· ∈ s) (fun f => fullParking f k) (fun f => ∀ v, k ≤ (f v).val)
          (fun a => X^a.val)
        have hsplit' :
            (∑ f : V → A, if fullParking (fun v : s => f v.val) k ∧
              (∀ v : {v // v ∉ s}, k ≤ (f v.val).val) then w f else 0) =
            (∑ f : s → A, if fullParking f k then ∏ v : s, X^(f v).val else 0) *
            (∑ f : {v : V // v ∉ s} → A,
              if (∀ v, k ≤ (f v).val) then ∏ v, X^(f v).val else 0) := by
          convert hsplit using 1
          · apply Finset.sum_congr (by ext f; simp)
            intro f _
            split_ifs <;> rfl
          · congr 1
            · apply Finset.sum_congr (by ext f; simp)
              intro f _
              split_ifs
              · apply Finset.prod_congr (by ext v; simp)
                intro v _
                rfl
              · rfl
            · apply Finset.sum_congr (by ext f; simp)
              intro f _
              split_ifs <;> rfl
        change (∑ f : V → A, if fullParking (fun v : s => f v.val) k ∧
          (∀ v : {v // v ∉ s}, k ≤ (f v.val).val) then w f else 0) = _
        rw [hsplit']
        have hInner : (∑ f : s → A, if fullParking f k then ∏ v : s, (X : Polynomial ℤ)^(f v).val else 0) =
            requestPolynomial k := by
          exact requestPolynomial_in_ambient (V := s) hkn ((Fintype.card_coe s).trans hCard)
        rw [hInner]
        have hOuter := all_inside_product (V := {v : V // v ∉ s}) (fun a : A => k ≤ a.val)
          (fun a => (X : Polynomial ℤ)^a.val)
        have hOut : Fintype.card {v : V // v ∉ s} = n-k := by
          have he : Fintype.card {v : V // v ∉ s} = (sᶜ : Finset V).card :=
            (Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => Finset.mem_compl.symm))).trans
              (Fintype.card_coe _)
          rw [he, Finset.card_compl, hCard]
          simp only [V,Fintype.card_fin]
          omega
        rw [hOut] at hOuter
        have hOuter' :
            (∑ f : {v : V // v ∉ s} → A,
              if (∀ v, k ≤ (f v).val) then ∏ v, (X : Polynomial ℤ)^(f v).val else 0) =
              (outerRequests n k)^(n-k) := by
          calc
            _ = _ := by
              apply Finset.sum_congr (by ext f; simp)
              intro f _
              split_ifs <;> rfl
            _ = _ := hOuter
            _ = _ := by
              congr 1
              rw [← sum_ambient_requests n k]
              apply Finset.sum_congr rfl
              intro a _
              split_ifs <;> rfl
        rw [hOuter', mul_comm]
      rw [Finset.sum_congr rfl hEach, Finset.sum_const, Finset.card_powersetCard]
      simp [V, nsmul_eq_mul, mul_assoc]
  have h := (Finset.sum_fiberwise_of_maps_to hmap w).trans hnorm
  rw [Finset.sum_congr rfl hWeight] at h
  have hi : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by
    ext k
    simp only [Finset.mem_Icc,Finset.mem_Ico,Finset.mem_insert]
    omega
  rw [hi,Finset.sum_insert (by simp)] at h
  simp only [Nat.choose_self,Nat.cast_one,C_1,Nat.sub_self,pow_zero,one_mul] at h
  exact eq_sub_of_add_eq h

end GuptaParkingStop
