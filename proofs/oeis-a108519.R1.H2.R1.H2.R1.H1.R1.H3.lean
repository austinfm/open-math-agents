import OMAReductions.R_oeis_a108519_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
For N = 10^n with n even, N >= 100 and N is divisible by 2 and 5.  Suppose p is prime,
p <= N, k >= 2, p^k <= N! and d = N! - p^k <= N^2.  With v = v_p(N!) and N! = p^v * u one
gets k > v (else p^k | N! and N! <= 2 N^2 < N!), hence d = p^v * c with c = u - p^(k-v) >= 1,
so p^v <= N^2, p > N/3, and v is 2 or 1; (p-1) | c+1 and (p+1) | c+1 or c-1 then contradict c's bounds.
-/

namespace Aux

lemma two_mul_sq_lt_factorial : ∀ m : ℕ, 5 ≤ m → 2 * m ^ 2 < m.factorial := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [Nat.factorial_succ]
    have h1 : 2 * (m + 1) ^ 2 ≤ 2 * m ^ 2 * (m + 1) := by nlinarith
    have h2 : 2 * m ^ 2 * (m + 1) < m.factorial * (m + 1) :=
      Nat.mul_lt_mul_of_pos_right ih (Nat.succ_pos m)
    rw [mul_comm m.factorial (m + 1)] at h2
    exact lt_of_le_of_lt h1 h2

lemma sub_one_dvd_pow_sub_one_nat (p e : ℕ) (hp : 1 ≤ p) : p - 1 ∣ p ^ e - 1 := by
  have h1 : ((p : ℤ) - 1) = ((p - 1 : ℕ) : ℤ) := by
    have h := Nat.cast_sub (R := ℤ) (show 1 ≤ p from hp)
    simpa using h.symm
  have h2 : (p : ℤ) ^ e - 1 = ((p ^ e - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub (Nat.one_le_pow e p hp)]
    push_cast
    ring
  have h := sub_one_dvd_pow_sub_one (R := ℤ) (p : ℤ) e
  rw [h1, h2] at h
  exact Int.natCast_dvd_natCast.mp h

lemma add_one_dvd_pow_sub_one_even (p t : ℕ) (hp : 1 ≤ p) :
    p + 1 ∣ p ^ (2 * t) - 1 := by
  have hsq : (p - 1) * (p + 1) = p ^ 2 - 1 := by
    have h1 : (p - 1) * (p + 1) = p * (p + 1) - 1 * (p + 1) := by
      rw [Nat.sub_mul]
    have h2 : p * (p + 1) = p ^ 2 + p := by ring
    rw [h1, h2]
    omega
  have hdvd : p ^ 2 - 1 ∣ (p ^ 2) ^ t - 1 :=
    sub_one_dvd_pow_sub_one_nat (p ^ 2) t (Nat.one_le_pow 2 p (by omega))
  rw [← pow_mul] at hdvd
  have hpp : p + 1 ∣ p ^ 2 - 1 := by
    rw [← hsq]
    exact dvd_mul_left (p + 1) (p - 1)
  exact dvd_trans hpp hdvd

lemma add_one_dvd_pow_add_one_odd (p t : ℕ) (hp : 1 ≤ p) :
    p + 1 ∣ p ^ (2 * t + 1) + 1 := by
  have h := add_one_dvd_pow_sub_one_even p t hp
  obtain ⟨j, hj⟩ := h
  refine ⟨p * j + 1, ?_⟩
  have hpe : 1 ≤ p ^ (2 * t) := Nat.one_le_pow _ p hp
  have hle : p ≤ p * p ^ (2 * t) := by
    have h1 := Nat.mul_le_mul_left p hpe
    simpa using h1
  have hid : p * (p ^ (2 * t) - 1) + p = p * p ^ (2 * t) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    exact Nat.sub_add_cancel hle
  have hpow : p * p ^ (2 * t) = p ^ (2 * t + 1) := by rw [pow_succ']
  have hgoal : p ^ (2 * t + 1) + 1 = p * (p ^ (2 * t) - 1) + (p + 1) := by omega
  rw [hgoal, hj]
  ring

lemma padicValNat_le_of_dvd {p a b : ℕ} [Fact p.Prime] (h : a ∣ b) (hb : b ≠ 0) :
    padicValNat p a ≤ padicValNat p b := by
  obtain ⟨c, rfl⟩ := h
  have hc : c ≠ 0 := by rintro rfl; simp at hb
  have ha : a ≠ 0 := by rintro rfl; simp at hb
  rw [padicValNat.mul ha hc]
  omega

lemma le_padicValNat_factorial_mul (p : ℕ) [Fact p.Prime] (n : ℕ) :
    n ≤ padicValNat p (p * n).factorial := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    rw [padicValNat_factorial_mul (n + 1)]
    omega

lemma padicValNat_factorial_eq_div {p N : ℕ} [hp : Fact p.Prime] (h : N < p ^ 2) :
    padicValNat p N.factorial = N / p := by
  have hpos : 0 < p := hp.out.pos
  have hdm : p * (N / p) + N % p = N := Nat.div_add_mod N p
  have hmod : N % p < p := Nat.mod_lt N hpos
  have hstep : padicValNat p (p * (N / p) + N % p).factorial
      = padicValNat p (p * (N / p)).factorial :=
    padicValNat_factorial_mul_add (N / p) hmod
  rw [hdm] at hstep
  rw [hstep, padicValNat_factorial_mul]
  have hlt : N / p < p := by
    have h1 : N / p * p ≤ N := Nat.div_mul_le_self N p
    have h2 : N < p * p := by
      have h3 : p * p = p ^ 2 := by ring
      omega
    have h4 : N / p * p < p * p := by omega
    exact Nat.lt_of_mul_lt_mul_right h4
  have h0 : padicValNat p (N / p).factorial = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    intro hd
    rw [hp.out.dvd_factorial] at hd
    omega
  omega

lemma pow_two_gt {t : ℕ} (ht : 9 ≤ t) : (t + 1) ^ 2 < 2 ^ (t - 2) := by
  have hlin : ∀ s : ℕ, 9 ≤ s → 2 * s + 3 ≤ 2 ^ (s - 2) := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => norm_num
    | succ s hs ih =>
      have hpow : 2 ^ (s + 1 - 2) = 2 * 2 ^ (s - 2) := by
        have h1 : s + 1 - 2 = (s - 2) + 1 := by omega
        rw [h1, pow_succ]
        ring
      rw [hpow]
      omega
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    have hlin1 := hlin t ht
    have hlin2 := hlin (t + 1) (by omega)
    have hpow : 2 ^ (t + 1 - 2) = 2 * 2 ^ (t - 2) := by
      have h1 : t + 1 - 2 = (t - 2) + 1 := by omega
      rw [h1, pow_succ]
      ring
    rw [hpow]
    nlinarith

lemma pow_div_gt {p N : ℕ} (hp2 : 2 ≤ p) (hN : 100 ≤ N) (h3p : 3 * p ≤ N) :
    N ^ 2 < p ^ (N / p) := by
  have hpos : 0 < p := by omega
  set t := N / p with ht
  have ht3 : 3 ≤ t := by
    rw [ht, Nat.le_div_iff_mul_le hpos]
    omega
  have hdm : p * t + N % p = N := by
    rw [ht]
    exact Nat.div_add_mod N p
  have hmod : N % p < p := Nat.mod_lt N hpos
  have htN : N < p * (t + 1) := by nlinarith
  have hcore : (t + 1) ^ 2 < p ^ (t - 2) := by
    by_cases ht8 : t ≤ 8
    · interval_cases t
      · have hL : 17 ≤ p := by omega
        have h := Nat.pow_le_pow_left hL 1
        norm_num at h ⊢
        omega
      · have hL : 6 ≤ p := by omega
        have h := Nat.pow_le_pow_left hL 2
        norm_num at h ⊢
        omega
      · have hL : 4 ≤ p := by omega
        have h := Nat.pow_le_pow_left hL 3
        norm_num at h ⊢
        omega
      · have hL : 3 ≤ p := by omega
        have h := Nat.pow_le_pow_left hL 4
        norm_num at h ⊢
        omega
      · have hL : 3 ≤ p := by omega
        have h := Nat.pow_le_pow_left hL 5
        norm_num at h ⊢
        omega
      · have hL : 3 ≤ p := by omega
        have h := Nat.pow_le_pow_left hL 6
        norm_num at h ⊢
        omega
    · have h9 : 9 ≤ t := by omega
      have h := pow_two_gt h9
      have hp2t : 2 ^ (t - 2) ≤ p ^ (t - 2) := Nat.pow_le_pow_left hp2 (t - 2)
      omega
  have hpt : p ^ t = p ^ (t - 2) * p ^ 2 := by
    rw [← pow_add]
    congr 1
    omega
  nlinarith

lemma ne_pow_of_factorial {N p k : ℕ} (hp : p.Prime) (hN : 3 ≤ N) :
    N.factorial ≠ p ^ k := by
  intro h
  have h2 : 2 ∣ N.factorial := Nat.dvd_factorial (by decide) (by omega)
  have h3 : 3 ∣ N.factorial := Nat.dvd_factorial (by decide) (by omega)
  rw [h] at h2 h3
  have h2p : 2 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
  have h3p : 3 ∣ p := Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) h3
  have h1 : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p
  have h2' : 3 = p := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h3p
  omega

lemma v2_gap {p N c : ℕ} (hN : 100 ≤ N) (h3p : N < 3 * p) (hpc : p ^ 2 * c ≤ N ^ 2) :
    c < 9 := by
  have h1 : N ^ 2 < 9 * p ^ 2 := by nlinarith
  have h2 : p ^ 2 * c < p ^ 2 * 9 := by nlinarith
  exact Nat.lt_of_mul_lt_mul_left h2

lemma sq_lt_mul_two {p N : ℕ} (hN : 0 < N) (h : N < 2 * p) : N ^ 2 < p * (2 * N) := by
  have h1 : N * N < 2 * p * N := Nat.mul_lt_mul_of_pos_right h hN
  nlinarith

lemma v1_even_gap {p N c : ℕ} (hp : 1 ≤ p) (hN : 100 ≤ N) (h2p : N < 2 * p)
    (hc : c < 2 * N) (h2c : (p + 1) * (p - 1) ≤ 2 * (c + 1)) : False := by
  have hsq : (p + 1) * (p - 1) = p ^ 2 - 1 := by
    have h1 : (p - 1) * (p + 1) = p * (p + 1) - 1 * (p + 1) := by rw [Nat.sub_mul]
    have h2 : p * (p + 1) = p ^ 2 + p := by ring
    rw [← mul_comm, h1, h2]
    omega
  have h1 : (p + 1) * (p - 1) ≤ 4 * N + 2 := by omega
  have h4 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p (by omega)
  have hp2le : p ^ 2 ≤ 4 * N + 3 := by omega
  have h4p : N ^ 2 < 4 * p ^ 2 := by nlinarith
  have hN2 : 100 * N ≤ N ^ 2 := by nlinarith
  nlinarith

lemma v1_odd_gap {p N c : ℕ} (hN : 100 ≤ N) (h2p : N < 2 * p) (hpN : p ≤ N)
    (hc : c < 2 * N) (hprod : (p + 1) * (p - 3) ≤ 2 * c) : False := by
  have h4N : 4 * N < (p + 1) * (p - 3) := by
    obtain ⟨q, hq⟩ : ∃ q, p = q + 3 := ⟨p - 3, by omega⟩
    have hqsub : p - 3 = q := by omega
    have h4p : N ^ 2 < 4 * p ^ 2 := by nlinarith
    have hN2 : 100 * N ≤ N ^ 2 := by nlinarith
    nlinarith
  omega

end Aux

open Aux

theorem OMA.solution :
    OMA.R_oeis_a108519_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro n hn1 hn301 hn2 N p k hp hpN hk hle
  have hN100 : 100 ≤ N := by
    change 10 ^ 2 ≤ 10 ^ n
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hN5 : 5 ≤ N := by omega
  have hN3 : 3 ≤ N := by omega
  haveI : Fact p.Prime := ⟨hp⟩
  have hp_pos : 0 < p := hp.pos
  -- N is composite (2 | N and 5 | N)
  have h2N : 2 ∣ N := by
    have hpow : 10 ∣ 10 ^ n := dvd_pow_self 10 (by omega)
    exact dvd_trans ⟨5, rfl⟩ hpow
  have h5N : 5 ∣ N := by
    have hpow : 10 ∣ 10 ^ n := dvd_pow_self 10 (by omega)
    exact dvd_trans ⟨2, rfl⟩ hpow
  have hNnotprime : ¬ N.Prime := by
    intro hpr
    have h2 : N = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp h2N).symm
    have h5 : N = 5 :=
      ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hpr).mp h5N).symm
    omega
  have hp_lt_N : p < N := by
    rcases lt_or_eq_of_le hpN with h | h
    · exact h
    · exact absurd (h ▸ hp) hNnotprime
  have hFne : N.factorial ≠ 0 := Nat.factorial_ne_zero N
  -- contradiction assumption
  by_contra hcon
  have hcon' : N.factorial ≤ p ^ k + N ^ 2 := by omega
  let v := padicValNat p N.factorial
  have hvdef : v = padicValNat p N.factorial := rfl
  let u := N.factorial / p ^ v
  have hudef : u = N.factorial / p ^ v := rfl
  have hvpos : 1 ≤ v := by
    have hpF : p ∣ N.factorial := (hp.dvd_factorial).mpr hpN
    exact one_le_padicValNat_of_dvd hFne hpF
  have hpowdvd : p ^ v ∣ N.factorial := pow_padicValNat_dvd
  have hfu : N.factorial = p ^ v * u := (Nat.mul_div_cancel' hpowdvd).symm
  let d := N.factorial - p ^ k
  have hddef : d = N.factorial - p ^ k := rfl
  have hd_le : d ≤ N ^ 2 := by omega
  have hd_sum : p ^ k + d = N.factorial := by omega
  -- d >= 1
  have hd1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · exfalso
      have hFpk : N.factorial = p ^ k := by omega
      exact ne_pow_of_factorial hp hN3 hFpk
    · exact h
  -- k > v
  have hkv : v < k := by
    by_contra hle'
    have hpk_dvd : p ^ k ∣ N.factorial :=
      (pow_dvd_pow p (by omega : k ≤ v)).trans hpowdvd
    obtain ⟨M, hM⟩ := hpk_dvd
    have hMne0 : M ≠ 0 := by
      intro h0
      rw [h0, Nat.mul_zero] at hM
      exact hFne hM
    have hMne1 : M ≠ 1 := by
      intro h1
      have : N.factorial = p ^ k := by rw [hM, h1, Nat.mul_one]
      exact ne_pow_of_factorial hp hN3 this
    have hM2 : 2 ≤ M := by omega
    have hd_eq : d = p ^ k * (M - 1) := by
      unfold d
      rw [hM]
      have h := Nat.mul_sub_left_distrib (p ^ k) M 1
      rw [Nat.mul_one] at h
      omega
    have hpk_le : p ^ k ≤ d := by
      rw [hd_eq]
      have h1 : 1 ≤ M - 1 := by omega
      calc p ^ k = p ^ k * 1 := (Nat.mul_one _).symm
        _ ≤ p ^ k * (M - 1) := Nat.mul_le_mul_left _ h1
    have hbig : 2 * N ^ 2 < N.factorial := two_mul_sq_lt_factorial N hN5
    have hle2 : p ^ k ≤ N ^ 2 := le_trans hpk_le hd_le
    omega
  let m := k - v
  have hmdef : m = k - v := rfl
  have hm1 : 1 ≤ m := by omega
  have hk_eq : k = v + m := by omega
  have hpmpos : 1 ≤ p ^ m := Nat.one_le_pow m p hp_pos
  have hpm_le_u : p ^ m ≤ u := by
    have h1 : p ^ k ≤ N.factorial := hle
    rw [hk_eq, pow_add, hfu] at h1
    exact Nat.le_of_mul_le_mul_left h1 (pow_pos hp_pos v)
  let c := u - p ^ m
  have hcdef : c = u - p ^ m := rfl
  have hc1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · exfalso
      have hu' : u = p ^ m := by omega
      have hFpk : N.factorial = p ^ k := by
        rw [hfu, hu', ← pow_add, ← hk_eq]
      exact ne_pow_of_factorial hp hN3 hFpk
    · exact h
  have hd_eq2 : d = p ^ v * c := by
    have hpk : p ^ k = p ^ v * p ^ m := by rw [hk_eq, pow_add]
    unfold d
    rw [hfu, hpk]
    exact (Nat.mul_sub_left_distrib (p ^ v) u (p ^ m)).symm
  have hpv_le : p ^ v ≤ N ^ 2 := by
    have h1 : p ^ v * 1 ≤ p ^ v * c := Nat.mul_le_mul_left _ hc1
    rw [Nat.mul_one] at h1
    omega

  -- p > N/3
  have hp_gt3 : N < 3 * p := by
    by_contra h3p
    have h3p' : 3 * p ≤ N := by omega
    set t := N / p with ht
    have hpow : N ^ 2 < p ^ t := pow_div_gt hp.two_le hN100 h3p'
    have hptN : p * t ≤ N := by
      rw [ht, mul_comm]
      exact Nat.div_mul_le_self N p
    have hdvd_fact : (p * t).factorial ∣ N.factorial := Nat.factorial_dvd_factorial hptN
    have hmono := padicValNat_le_of_dvd (p := p) hdvd_fact hFne
    have htv : t ≤ v := le_trans (le_padicValNat_factorial_mul p t) hmono
    have hpt_le_pv : p ^ t ≤ p ^ v := Nat.pow_le_pow_right hp_pos htv
    omega
  have hp_sq : N < p ^ 2 := by
    have hp3 : 3 ≤ p := by omega
    have h1 : 3 * p ≤ p * p := Nat.mul_le_mul_right p hp3
    have h2 : p * p = p ^ 2 := by ring
    omega
  have hv_eq : v = N / p := padicValNat_factorial_eq_div hp_sq
  -- p - 1 and p + 1 divide u
  have hdvd_pm1_F : p - 1 ∣ N.factorial := Nat.dvd_factorial (by omega) (by omega)
  have hdvd_pp1_F : p + 1 ∣ N.factorial := Nat.dvd_factorial (by omega) (by omega)
  have hcop_pm1 : Nat.Coprime (p - 1) p := by
    have h : p = (p - 1) + 1 := by omega
    rw [h]
    exact Nat.coprime_self_add_right.mpr (by simp)
  have hcop_pp1 : Nat.Coprime (p + 1) p := by
    rw [Nat.coprime_comm]
    have h : p + 1 = 1 + p := by omega
    rw [h]
    exact Nat.coprime_add_self_right.mpr (by simp)
  have hdvd_pm1_u : p - 1 ∣ u := by
    refine (hcop_pm1.pow_right v).dvd_of_dvd_mul_left ?_
    rw [← hfu]
    exact hdvd_pm1_F
  have hdvd_pp1_u : p + 1 ∣ u := by
    refine (hcop_pp1.pow_right v).dvd_of_dvd_mul_left ?_
    rw [← hfu]
    exact hdvd_pp1_F
  have hpm1_c : p - 1 ∣ c + 1 := by
    have h1 : p - 1 ∣ p ^ m - 1 := sub_one_dvd_pow_sub_one_nat p m (by omega)
    have hsub : c + 1 = u - (p ^ m - 1) := by omega
    rw [hsub]
    exact Nat.dvd_sub hdvd_pm1_u h1
  -- p is odd
  have hp_ne2 : p ≠ 2 := by omega
  have hpodd : Odd p := hp.eq_two_or_odd'.resolve_left hp_ne2
  obtain ⟨ps, hps⟩ := hpodd
  have hpeven : p - 1 = 2 * ((p - 1) / 2) := by omega
  by_cases hv2 : v = 2
  · -- v = 2
    have hpc : p ^ 2 * c ≤ N ^ 2 := by
      have h : d = p ^ v * c := hd_eq2
      rw [hv2] at h
      omega
    have hc9 : c < 9 := v2_gap hN100 hp_gt3 hpc
    have hge : p - 1 ≤ c + 1 := Nat.le_of_dvd (by omega) hpm1_c
    have hp34 : 33 ≤ p - 1 := by omega
    omega
  · -- v = 1
    have hv_one : v = 1 := by
      have hv_le : v ≤ 2 := by
        rw [hv_eq]
        have h1 : N / p * p ≤ N := Nat.div_mul_le_self N p
        have h2 : N < 3 * p := hp_gt3
        have h3 : N / p * p < 3 * p := by omega
        have h4 : N / p < 3 := Nat.lt_of_mul_lt_mul_right h3
        omega
      omega
    have hpc : p * c ≤ N ^ 2 := by
      have h : d = p ^ v * c := hd_eq2
      rw [hv_one] at h
      simp at h
      omega
    have hN_lt : N < 2 * p := by
      by_contra h
      have h2p : 2 * p ≤ N := by omega
      have hdiv : N / p = 2 := Nat.div_eq_of_lt_le h2p (by omega)
      omega
    have hc_lt : c < 2 * N := by
      have h1 : p * c < p * (2 * N) := by
        have h2 : N ^ 2 < p * (2 * N) := sq_lt_mul_two (by omega) hN_lt
        omega
      exact Nat.lt_of_mul_lt_mul_left h1
    by_cases hmeven : m % 2 = 0
    · -- m = 2t
      obtain ⟨t, ht⟩ : ∃ t, m = 2 * t := ⟨m / 2, by omega⟩
      have hpp1_c : p + 1 ∣ c + 1 := by
        have he : p + 1 ∣ p ^ m - 1 := by
          rw [ht]
          exact add_one_dvd_pow_sub_one_even p t (by omega)
        have hsub : c + 1 = u - (p ^ m - 1) := by omega
        rw [hsub]
        exact Nat.dvd_sub hdvd_pp1_u he
      obtain ⟨A, hA⟩ := hpp1_c
      have hdiv2A : p - 1 ∣ 2 * A := by
        have h := hpm1_c
        rw [hA] at h
        have hAle : A ≤ p * A := by
          have h1 := Nat.mul_le_mul_right A (by omega : 1 ≤ p)
          simpa using h1
        have hexp : (p + 1) * A = (p - 1) * A + 2 * A := by
          have h1 : (p - 1) * A = p * A - A := by rw [Nat.sub_mul, one_mul]
          have h2 : (p + 1) * A = p * A + A := by ring
          omega
        rw [hexp] at h
        have hd1 : p - 1 ∣ (p - 1) * A := dvd_mul_right _ _
        have hsub := Nat.dvd_sub h hd1
        rwa [Nat.add_sub_cancel_left] at hsub
      have hApos : 0 < A := by
        rcases Nat.eq_zero_or_pos A with h0 | h0
        · rw [h0, Nat.mul_zero] at hA
          omega
        · exact h0
      have hAge : (p - 1) / 2 ≤ A := by
        have h2A : p - 1 ≤ 2 * A := Nat.le_of_dvd (by omega) hdiv2A
        omega
      have h2c : (p + 1) * (p - 1) ≤ 2 * (c + 1) := by
        have h1 : (p + 1) * ((p - 1) / 2) ≤ c + 1 := by
          rw [hA]
          exact Nat.mul_le_mul_left _ hAge
        have h2 := Nat.mul_le_mul_left 2 h1
        have h3 : 2 * ((p + 1) * ((p - 1) / 2)) = (p + 1) * (p - 1) := by
          calc 2 * ((p + 1) * ((p - 1) / 2))
              = (p + 1) * (2 * ((p - 1) / 2)) := by ring
            _ = (p + 1) * (p - 1) := by rw [← hpeven]
        omega
      exact v1_even_gap (by omega) hN100 hN_lt hc_lt h2c
    · -- m = 2t + 1
      have hm1mod : m % 2 = 1 := by omega
      obtain ⟨t, ht⟩ : ∃ t, m = 2 * t + 1 := ⟨m / 2, by omega⟩
      have hpp1_csub : p + 1 ∣ c - 1 := by
        have ho : p + 1 ∣ p ^ m + 1 := by
          rw [ht]
          exact add_one_dvd_pow_add_one_odd p t (by omega)
        have hsub : c - 1 = u - (p ^ m + 1) := by omega
        rw [hsub]
        exact Nat.dvd_sub hdvd_pp1_u ho
      obtain ⟨a, ha⟩ := hpp1_csub
      have hc_eq : c = 1 + (p + 1) * a := by omega
      have hdiv2a : p - 1 ∣ 2 * (a + 1) := by
        have h := hpm1_c
        rw [hc_eq] at h
        have hale : a ≤ p * a := by
          have h1 := Nat.mul_le_mul_right a (by omega : 1 ≤ p)
          simpa using h1
        have hexp : 1 + (p + 1) * a + 1 = (p - 1) * a + 2 * (a + 1) := by
          have h1 : (p - 1) * a = p * a - a := by rw [Nat.sub_mul, one_mul]
          have h2 : (p + 1) * a = p * a + a := by ring
          omega
        rw [hexp] at h
        have hd1 : p - 1 ∣ (p - 1) * a := dvd_mul_right _ _
        have hsub := Nat.dvd_sub h hd1
        rwa [Nat.add_sub_cancel_left] at hsub
      have h2a : p - 3 ≤ 2 * a := by
        have h3 := Nat.le_of_dvd (by omega : 0 < 2 * (a + 1)) hdiv2a
        omega
      have hprod : (p + 1) * (p - 3) ≤ 2 * c := by
        have h1 : (p + 1) * (p - 3) ≤ (p + 1) * (2 * a) := Nat.mul_le_mul_left _ h2a
        have h2 : (p + 1) * (2 * a) = 2 * ((p + 1) * a) := by ring
        omega
      exact v1_odd_gap hN100 hN_lt hpN hc_lt hprod
