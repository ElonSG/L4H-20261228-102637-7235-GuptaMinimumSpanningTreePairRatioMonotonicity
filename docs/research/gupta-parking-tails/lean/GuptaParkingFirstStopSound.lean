import GuptaParkingFirstStopPolynomial
import GuptaParkingFirstStopReplay

namespace GuptaParkingStop

open Finset Polynomial
open scoped BigOperators Classical

noncomputable def requestMoment (k : ℕ) : ℕ :=
  ∑ f ∈ parkingVectors k, totalRequest f

theorem request_card_eq {k : ℕ} (hk : 0 < k) :
    (parkingVectors k).card = countFromCircularParking k := by
  let _ : NeZero k := ⟨hk.ne'⟩
  have hCard : (parkingVectors k).card * k = k^(k-1) := parking_card k
  by_cases h : k = 1
  · subst k
    simpa [countFromCircularParking] using hCard
  · have hExp : k-1 = (k-2)+1 := by omega
    have hPow : k^(k-1) = k^(k-2)*k := by
      conv_lhs => rw [hExp, pow_succ]
    exact Nat.eq_of_mul_eq_mul_right hk (hCard.trans hPow)

private theorem request_eval_one {k : ℕ} (hk : 0 < k) :
    (requestPolynomial k).eval 1 = (countFromCircularParking k : ℤ) := by
  simp [requestPolynomial, eval_finsetSum, request_card_eq hk]

private theorem request_derivative_eval (k : ℕ) :
    (requestPolynomial k).derivative.eval 1 = (requestMoment k : ℤ) := by
  rw [← taylor_coeff_one]
  exact request_polynomial_moment k

private theorem outer_eval_one (n k : ℕ) :
    (outerRequests n k).eval 1 = ((n-k : ℕ) : ℤ) := by
  simp [outerRequests, eval_finsetSum]

private theorem outer_sum_eq {n k : ℕ} (hkn : k ≤ n) :
    ∑ j ∈ Ico k n, j = outerRequestSum n k := by
  have hShift := Finset.sum_Ico_add' (fun j : ℕ => j) 0 (n-k) k
  rw [zero_add, Nat.sub_add_cancel hkn, Nat.Ico_zero_eq_range] at hShift
  rw [← hShift, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_range]
  unfold outerRequestSum
  have h := Finset.sum_range_id_mul_two (n-k)
  rcases Nat.eq_or_lt_of_le hkn with rfl | hlt
  · simp
  · have hEq : (n-k)*(n+k-1) =
        ((∑ j ∈ range (n-k), j) + (n-k)*k)*2 := by
      zify [hkn,show 1 ≤ n-k by omega,show 1 ≤ n+k by omega] at h ⊢
      nlinarith
    rw [hEq, Nat.mul_div_cancel _ (by decide : 0 < (2 : ℕ))]
    rfl

private theorem outer_derivative_eval {n k : ℕ} (hkn : k ≤ n) :
    (outerRequests n k).derivative.eval 1 = (outerRequestSum n k : ℤ) := by
  rw [← outer_sum_eq hkn]
  simp [outerRequests, derivative_X_pow, Nat.cast_sum, eval_finsetSum]

private theorem outer_pow_derivative_eval {n k : ℕ} (hkn : k < n) :
    ((outerRequests n k)^(n-k)).derivative.eval 1 =
      ((n-k : ℕ) : ℤ)^(n-k) * (outerRequestSum n k : ℤ) := by
  rw [derivative_pow]
  simp only [eval_mul, eval_C, eval_pow, outer_eval_one, outer_derivative_eval hkn.le]
  rw [show n-k = (n-k-1)+1 by omega, pow_succ]
  simp only [show (n-k-1+1)-1 = n-k-1 by omega]
  ring

private theorem total_pow_derivative_eval {n : ℕ} (hn : 0 < n) :
    ((outerRequests n 0)^(n-1)).derivative.eval 1 =
      ((n^(n-1)*(n-1)^2/2 : ℕ) : ℤ) := by
  by_cases hn1 : n = 1
  · subst n
    simp
  · have hnm : 1 ≤ n-1 := by omega
    have hEven : 2 ∣ n^(n-1)*(n-1)^2 := by
      have hbase := Nat.two_dvd_mul_add_one (n-1)
      have hid : n^(n-1)*(n-1)^2 = (n-1)*((n-1)+1)*(n^(n-2)*(n-1)) := by
        rw [show n-1 = (n-2)+1 by omega, pow_succ]
        simp only [show (n-2)+1 = n-1 by omega, show n-1+1=n by omega]
        ring
      rw [hid]
      exact dvd_mul_of_dvd_left hbase _
    have h := Nat.div_mul_cancel hEven
    have h2 := congrArg (fun m : ℕ => (m : ℤ)) h
    push_cast only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h2
    have hOuter : (outerRequestSum n 0 : ℤ)*2 = (n : ℤ)*((n-1 : ℕ) : ℤ) := by
      rw [← outer_sum_eq (Nat.zero_le n), Nat.Ico_zero_eq_range]
      exact_mod_cast Finset.sum_range_id_mul_two n
    rw [derivative_pow]
    simp only [eval_mul, eval_C, eval_pow, outer_eval_one, Nat.sub_zero,
      outer_derivative_eval (Nat.zero_le n)]
    have hExp : n-1 = (n-1-1)+1 := by omega
    have hPower : (n : ℤ)^(n-1) = (n : ℤ)^(n-1-1) * n := by
      conv_lhs => arg 2; rw [hExp]
      rw [pow_succ]
    rw [show (n-1 : ℕ) - 1 = n-1-1 by omega]
    nlinarith [congrArg (fun x : ℤ => x * ((n-1 : ℕ) : ℤ) * (n : ℤ)^(n-1-1)) hOuter,
      congrArg (fun x : ℤ => x * (((n-1 : ℕ) : ℤ))^2) hPower]

theorem requestMoment_recurrence {n : ℕ} (hn : 0 < n) :
    requestMoment n = n^(n-1)*(n-1)^2/2 -
      ∑ k ∈ Ico 1 n, (n-1).choose (k-1)*(n-k)^(n-k) *
        (requestMoment k + countFromCircularParking k * outerRequestSum n k) := by
  have h := congrArg (fun p : Polynomial ℤ => p.derivative.eval 1) (requestPolynomial_recurrence n hn)
  have hSum :
      (∑ k ∈ Ico 1 n, C ((n-1).choose (k-1) : ℤ) *
        (outerRequests n k)^(n-k) * requestPolynomial k).derivative.eval 1 =
      ((∑ k ∈ Ico 1 n, (n-1).choose (k-1)*(n-k)^(n-k) *
        (requestMoment k + countFromCircularParking k * outerRequestSum n k)) : ℕ) := by
    simp only [map_sum, eval_finsetSum, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    simp only [derivative_mul, derivative_C, zero_mul, zero_add, eval_add, eval_mul,
      eval_C, eval_pow, outer_eval_one, request_derivative_eval, request_eval_one (by omega : 0 < k),
      outer_pow_derivative_eval hk'.2]
    push_cast
    ring
  change (requestPolynomial n).derivative.eval 1 = ( _ - _ : Polynomial ℤ).derivative.eval 1 at h
  simp only [map_sub, eval_sub, request_derivative_eval, total_pow_derivative_eval hn, hSum] at h
  omega

end GuptaParkingStop
