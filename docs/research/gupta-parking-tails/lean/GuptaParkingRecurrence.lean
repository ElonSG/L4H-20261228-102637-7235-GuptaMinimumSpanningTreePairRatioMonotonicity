import GuptaParkingWeights
import GuptaConnectivityRecurrence

namespace GuptaParkingStop

open Finset
open scoped BigOperators Classical

private theorem full_parking_iff_stop {n : ℕ} (hn : 0 < n) (f : Fin (n-1) → Fin n) :
    fullParking f n ↔ stop (fun v => (f v).val) = n := by
  constructor
  · intro h
    obtain ⟨hs,_⟩ := (stop_classification (fun v => (f v).val)
      (s := (Finset.univ : Finset (Fin (n-1)))) hn).mpr
      ⟨by simp,h,by simp⟩
    exact hs
  · intro h
    have hUniv : reached (fun v => (f v).val) n = Finset.univ := by
      ext v
      simp [reached]
    exact ((stop_classification (fun v => (f v).val) hn).mp ⟨h,hUniv⟩).2.1

theorem parkingPolynomial_recurrence (n : ℕ) (hn : 0 < n) (q : ℝ) :
    parkingPolynomial n q =
      1 - ∑ k ∈ Finset.Ico 1 n, ((n-1).choose (k-1) : ℝ) *
        q^(k*(n-k))*parkingPolynomial k q := by
  classical
  let V := Fin (n-1)
  let A := Fin n
  let all : Finset (V → A) := Finset.univ
  let w (f : V → A) := ∏ v : V, truncatedMass n q (f v).val
  let t (f : V → A) := stop fun v => (f v).val
  let reach (f : V → A) := reached (fun v => (f v).val) (t f)
  have hnorm : ∑ f ∈ all, w f = 1 := by
    have he := all_inside_product (V := V) (A := A) (fun _ => True)
      (fun a => truncatedMass n q a.val)
    have ht := tail_mass n 0 q hn
    simp only [Nat.zero_le,ite_true,pow_zero] at ht
    change (∑ f : V → A, ∏ v : V, truncatedMass n q (f v).val) = 1
    change ∑ a : A, truncatedMass n q a.val = 1 at ht
    simpa [ht] using he
  have hmap (f : V → A) (_ : f ∈ all) : t f ∈ Finset.Icc 1 n := by
    exact Finset.mem_Icc.mpr ⟨stop_pos _,by
      have hs := stop_le (fun v => (f v).val)
      simp only [V,Fintype.card_fin] at hs
      exact hs.trans (by omega)⟩
  have hWeight (k : ℕ) (hk : k ∈ Finset.Icc 1 n) :
      ∑ f ∈ all.filter (fun f => t f = k), w f =
        ((n-1).choose (k-1) : ℝ) * q^(k*(n-k))*parkingPolynomial k q := by
    have hk0 : 0 < k := (Finset.mem_Icc.mp hk).1
    have hkn := (Finset.mem_Icc.mp hk).2
    by_cases heq : k = n
    · subst k
      simp only [Nat.choose_self,Nat.cast_one,Nat.sub_self,Nat.mul_zero,pow_zero,one_mul]
      have hp (f : V → A) : t f = n ↔ fullParking f n := (full_parking_iff_stop hn f).symm
      simp_rw [hp,Finset.sum_filter,all,w]
      exact parkingPolynomial_in_ambient le_rfl (Fintype.card_fin (n-1)) q
    · have hkt : k < n := lt_of_le_of_ne hkn heq
      let fiber := all.filter (fun f => t f = k)
      have hreach (f : V → A) (hf : f ∈ fiber) : reach f ∈ (Finset.univ : Finset V).powersetCard (k-1) := by
        have ht : t f = k := (Finset.mem_filter.mp hf).2
        have hr := reached_stop_card (fun v => (f v).val)
        change (reach f).card = t f - 1 at hr
        rw [ht] at hr
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hr⟩
      change (∑ f ∈ fiber, w f) = _
      rw [← Finset.sum_fiberwise_of_maps_to hreach]
      have hEach (s : Finset V) (hs : s ∈ (Finset.univ : Finset V).powersetCard (k-1)) :
          ∑ f ∈ fiber.filter (fun f => reach f = s), w f =
            q^(k*(n-k))*parkingPolynomial k q := by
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
        change (∑ f : V → A, if fullParking (fun v : s => f v.val) k ∧
          (∀ v : {v // v ∉ s}, k ≤ (f v.val).val) then ∏ v : V, truncatedMass n q (f v).val else 0) = _
        have hsplit := weighted_split (V := V) (A := A) (R := ℝ) (· ∈ s) (fun f => fullParking f k)
          (fun f => ∀ v, k ≤ (f v).val) (fun a : A => truncatedMass n q a.val)
        have hsplit' :
            (∑ f : V → A, if fullParking (fun v : s => f v.val) k ∧
              (∀ v : {v // v ∉ s}, k ≤ (f v.val).val) then ∏ v : V, truncatedMass n q (f v).val else 0) =
            (∑ f : s → A, if fullParking f k then ∏ v : s, truncatedMass n q (f v).val else 0) *
            (∑ f : {v : V // v ∉ s} → A,
              if (∀ v, k ≤ (f v).val) then ∏ v, truncatedMass n q (f v).val else 0) := by
          convert hsplit using 1
          · apply Finset.sum_congr rfl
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
        rw [hsplit']
        rw [parkingPolynomial_in_ambient hkn (by simpa using hCard)]
        have hOuter :=
          all_inside_product (V := {v : V // v ∉ s}) (fun a : A => k ≤ a.val)
            (fun a => truncatedMass n q a.val)
        have hOuter' :
            (∑ f : {v : V // v ∉ s} → A,
              if (∀ v, k ≤ (f v).val) then ∏ v, truncatedMass n q (f v).val else 0) =
              (q^k)^(Fintype.card {v : V // v ∉ s}) := by
          calc
            _ = _ := by
              apply Finset.sum_congr (by ext f; simp)
              intro f _
              split_ifs <;> rfl
            _ = _ := hOuter
            _ = _ := by
              congr 1
              rw [← tail_mass n k q hkt]
              apply Finset.sum_congr rfl
              intro a _
              split_ifs <;> rfl
        rw [hOuter']
        have hOut : Fintype.card {v : V // v ∉ s} = n-k := by
          have he : Fintype.card {v : V // v ∉ s} = (sᶜ : Finset V).card := by
            calc
              _ = Fintype.card (↥(sᶜ : Finset V)) :=
                Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => Finset.mem_compl.symm))
              _ = _ := Fintype.card_coe _
          rw [he]
          rw [Finset.card_compl,hCard]
          simp only [V,Fintype.card_fin]
          omega
        rw [hOut, ← pow_mul, mul_comm]
      rw [Finset.sum_congr rfl hEach, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
      simp only [Finset.card_univ,V,Fintype.card_fin]
      ring
  have h := (Finset.sum_fiberwise_of_maps_to hmap w).trans hnorm
  rw [Finset.sum_congr rfl hWeight] at h
  have hi : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by
    ext k
    simp only [Finset.mem_Icc,Finset.mem_Ico,Finset.mem_insert]
    omega
  rw [hi,Finset.sum_insert (by simp)] at h
  simp only [Nat.choose_self,Nat.cast_one,Nat.sub_self,Nat.mul_zero,pow_zero,one_mul] at h
  exact eq_sub_of_add_eq h

/-- Exactly the exploration identity used by the analytic argument,
proved by comparing finite fixed-root recurrences. -/
theorem parkingPolynomial_eq_connectivity (n : ℕ) (hn : 0 < n) (q : ℝ) :
    parkingPolynomial n q = GuptaComponentIntegral.standardPolynomial n q := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [parkingPolynomial_recurrence n hn q, GuptaComponentIntegral.standardPolynomial_recurrence n hn q]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hk
    rw [ih k h2 h1]

end GuptaParkingStop
