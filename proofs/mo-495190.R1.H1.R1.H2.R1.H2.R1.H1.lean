import OMAReductions.R_mo_495190_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! For every prime p with 300 < p <= 600, wit p is a prime q < p^2 whose order modulo p^2
is phi(p^2) = p*(p-1).  testp p checks in the kernel that q^(p*(p-1)) = 1 modulo p^2 and
q^((p*(p-1))/r) != 1 modulo p^2 for every prime r dividing p*(p-1): such an r is p or
divides p-1, hence is one of the primes below 600 in PL.  The modular powers are computed
by square-and-multiply (powmod), whose congruence to a^e modulo m is proved by induction
on the fuel; orderOf_of_criterion turns the checked conditions into orderOf q = p*(p-1),
and Nat.totient_prime_pow identifies that with (p^2).totient. -/

namespace Aux

def PL : List ℕ := [
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
    73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
    179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
    283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
    419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541,
    547, 557, 563, 569, 571, 577, 587, 593, 599]

def wit : ℕ → ℕ
  | 307 => 5
  | 311 => 17
  | 313 => 17
  | 317 => 2
  | 331 => 3
  | 337 => 19
  | 347 => 2
  | 349 => 2
  | 353 => 3
  | 359 => 7
  | 367 => 11
  | 373 => 2
  | 379 => 2
  | 383 => 5
  | 389 => 2
  | 397 => 5
  | 401 => 3
  | 409 => 29
  | 419 => 2
  | 421 => 2
  | 431 => 7
  | 433 => 5
  | 439 => 17
  | 443 => 2
  | 449 => 3
  | 457 => 13
  | 461 => 2
  | 463 => 3
  | 467 => 2
  | 479 => 13
  | 487 => 3
  | 491 => 2
  | 499 => 7
  | 503 => 5
  | 509 => 2
  | 521 => 3
  | 523 => 2
  | 541 => 2
  | 547 => 2
  | 557 => 2
  | 563 => 2
  | 569 => 3
  | 571 => 3
  | 577 => 5
  | 587 => 2
  | 593 => 3
  | 599 => 7
  | _ => 0

def PL47 : List ℕ := PL.filter (fun r => 300 < r)

def powmod (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | f + 1, a, e =>
      match e with
      | 0 => 1 % m
      | k + 1 =>
          if (k + 1) % 2 = 0 then powmod m f ((a * a) % m) ((k + 1) / 2)
          else (a * powmod m f ((a * a) % m) ((k + 1) / 2)) % m

def testp (p : ℕ) : Bool :=
  decide (wit p).Prime && decide (wit p < p ^ 2) && (powmod (p ^ 2) 20 (wit p) (p * (p - 1)) == 1) &&
    PL.all (fun r => !(decide (r ∣ p * (p - 1)) &&
      (powmod (p ^ 2) 20 (wit p) ((p * (p - 1)) / r) == 1)))

lemma powmod_mod (m : ℕ) :
    ∀ (fuel a e : ℕ), e < 2 ^ fuel → powmod m fuel a e % m = a ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
      intro a e he
      have he0 : e = 0 := by omega
      subst he0
      simp [powmod]
  | succ f ih =>
      intro a e he
      match e with
      | 0 => simp [powmod]
      | k + 1 =>
          rw [powmod]
          have hlt : (k + 1) / 2 < 2 ^ f := by
            rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2), ← Nat.pow_succ]
            exact he
          by_cases hpar : (k + 1) % 2 = 0
          · rw [if_pos hpar]
            have hP := ih ((a * a) % m) ((k + 1) / 2) hlt
            have h2 : (k + 1) = 2 * ((k + 1) / 2) := by omega
            have e2 : (a * a) ^ ((k + 1) / 2) = a ^ (k + 1) := by
              conv_rhs => rw [h2]
              rw [pow_mul, pow_two]
            rw [hP, ← Nat.pow_mod (a * a) ((k + 1) / 2) m, e2]
          · rw [if_neg hpar, Nat.mod_mod]
            have hP := ih ((a * a) % m) ((k + 1) / 2) hlt
            have h2 : (k + 1) = 2 * ((k + 1) / 2) + 1 := by omega
            have e2 : a * (a * a) ^ ((k + 1) / 2) = a ^ (k + 1) := by
              conv_rhs => rw [h2]
              rw [pow_succ, pow_mul, pow_two]
              ring
            have hX : ((a * a) % m) ^ ((k + 1) / 2) % m = (a * a) ^ ((k + 1) / 2) % m :=
              (Nat.pow_mod (a * a) ((k + 1) / 2) m).symm
            rw [← Nat.mul_mod_mod a (powmod m f ((a * a) % m) ((k + 1) / 2)) m, hP, hX,
              Nat.mul_mod_mod a ((a * a) ^ ((k + 1) / 2)) m, e2]

lemma powmod_lt (m : ℕ) (hm : 1 ≤ m) : ∀ (fuel a e : ℕ), powmod m fuel a e < m := by
  intro fuel
  induction fuel with
  | zero =>
      intro a e
      simp only [powmod]
      exact Nat.mod_lt _ hm
  | succ f ih =>
      intro a e
      match e with
      | 0 =>
          simp only [powmod]
          exact Nat.mod_lt _ hm
      | k + 1 =>
          rw [powmod]
          by_cases hpar : (k + 1) % 2 = 0
          · rw [if_pos hpar]
            exact ih _ _
          · rw [if_neg hpar]
            exact Nat.mod_lt _ hm

lemma powmod_eq_one {m : ℕ} (hm : 2 ≤ m) (fuel a e : ℕ)
    (h : powmod m fuel a e % m = 1) : powmod m fuel a e = 1 := by
  have hlt := powmod_lt m (by omega) fuel a e
  rw [Nat.mod_eq_of_lt hlt] at h
  exact h

lemma zmod_pow_eq_one {m a e : ℕ} (hm : 2 ≤ m) (h : a ^ e % m = 1) :
    (a : ZMod m) ^ e = 1 := by
  have h1 : ((a ^ e : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by
    rw [ZMod.natCast_eq_natCast_iff']
    rw [h]
    exact (Nat.mod_eq_of_lt (by omega : 1 < m)).symm
  rwa [Nat.cast_pow, Nat.cast_one] at h1

lemma zmod_pow_ne_one {m a e : ℕ} (hm : 2 ≤ m) (h : a ^ e % m ≠ 1) :
    (a : ZMod m) ^ e ≠ 1 := by
  intro he
  apply h
  have h1 : ((a ^ e : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by
    rw [Nat.cast_pow, Nat.cast_one]
    exact he
  rw [ZMod.natCast_eq_natCast_iff'] at h1
  rw [h1]
  exact Nat.mod_eq_of_lt (by omega)

lemma orderOf_of_criterion {G : Type*} [Monoid G] {x : G} {N : ℕ} (hN : 0 < N)
    (hpow : x ^ N = 1) (hne : ∀ r, r.Prime → r ∣ N → x ^ (N / r) ≠ 1) : orderOf x = N := by
  have hdvd : orderOf x ∣ N := orderOf_dvd_of_pow_eq_one hpow
  have hNeq : orderOf x * (N / orderOf x) = N := Nat.mul_div_cancel' hdvd
  by_contra hneN
  have hlt : orderOf x < N := lt_of_le_of_ne (Nat.le_of_dvd hN hdvd) hneN
  have hq : 1 < N / orderOf x := by
    rw [Nat.lt_div_iff_mul_lt' hdvd 1]
    simpa using hlt
  obtain ⟨r, hrp, hrd⟩ := Nat.exists_prime_and_dvd (by omega : N / orderOf x ≠ 1)
  have hrN : r ∣ N := dvd_trans hrd (Nat.div_dvd_of_dvd hdvd)
  have hx : x ^ (N / r) = 1 := by
    obtain ⟨s, hs⟩ := hrd
    have hNs : N = orderOf x * (r * s) := by
      rw [← hNeq, hs]
    have hNs' : N = (orderOf x * s) * r := by
      rw [hNs]; ring
    have hNr : N / r = orderOf x * s := by
      rw [hNs', Nat.mul_div_cancel _ hrp.pos]
    rw [hNr, pow_mul, pow_orderOf_eq_one, one_pow]
  exact hne r hrp hrN hx

end Aux

open Aux

theorem test_all : PL47.all testp = true := by
  decide +kernel

lemma mem_PL_small {r : ℕ} (hr : r.Prime) (h : r ≤ 300) : PL.contains r = true := by
  interval_cases r <;> first | decide | (exfalso; norm_num at hr)

lemma mem_PL_big {r : ℕ} (hr : r.Prime) (h1 : 300 < r) (h2 : r ≤ 600) :
    PL47.contains r = true := by
  interval_cases r <;> first | decide | (exfalso; norm_num at hr)

open Aux

theorem OMA.solution :
    OMA.R_mo_495190_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro p hlo hhi hp hpodd
  have hidx : p - 301 < 300 := by omega
  have hpeq : 301 + (p - 301) = p := by omega
  have hp' : (301 + (p - 301)).Prime := by rw [hpeq]; exact hp
  have hcov : PL47.contains p = true := mem_PL_big hp hlo hhi
  have hmem : p ∈ PL47 := List.contains_iff_mem.mp hcov
  have hcheck : testp p = true := List.all_eq_true.mp test_all p hmem
  have hp2 : 2 ≤ p := hp.two_le
  have hp2sq : 2 ≤ p ^ 2 := le_trans (by norm_num : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_left hp2 2)
  have hNpos : 0 < p * (p - 1) := by
    have : 1 ≤ p - 1 := by omega
    exact Nat.mul_pos (by omega) this
  have hNlt : p * (p - 1) < 2 ^ 20 := by
    have h1 : p - 1 ≤ 600 := by omega
    have h2 : p * (p - 1) ≤ 600 * 600 := Nat.mul_le_mul hhi h1
    have h3 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
    omega
  have hq1 : (wit p).Prime := by
    have h := hcheck
    simp only [testp, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1
  have hq2 : wit p < p ^ 2 := by
    have h := hcheck
    simp only [testp, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.2
  have hpowcheck : powmod (p ^ 2) 20 (wit p) (p * (p - 1)) = 1 := by
    have h := hcheck
    simp only [testp, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.2
  have hall : PL.all (fun r => !(decide (r ∣ p * (p - 1)) &&
      (powmod (p ^ 2) 20 (wit p) ((p * (p - 1)) / r) == 1))) = true := by
    have h := hcheck
    simp only [testp, Bool.and_eq_true, beq_iff_eq] at h
    exact h.2
  refine ⟨wit p, hq1, hq2, ?_⟩
  rw [Nat.totient_prime_pow hp (n := 2) (by norm_num)]
  have hphi : p ^ (2 - 1) * (p - 1) = p * (p - 1) := by norm_num
  rw [hphi]
  apply orderOf_of_criterion hNpos
  · apply zmod_pow_eq_one hp2sq
    have hmod : powmod (p ^ 2) 20 (wit p) (p * (p - 1)) % (p ^ 2) = 1 := by
      rw [hpowcheck]
      exact Nat.mod_eq_of_lt (by omega : 1 < p ^ 2)
    rwa [powmod_mod (p ^ 2) 20 (wit p) (p * (p - 1)) hNlt] at hmod
  · intro r hrp hrd
    have hrle : r ≤ 600 := by
      rcases hrp.dvd_mul.mp hrd with h1 | h1
      · have : r = p := (Nat.prime_dvd_prime_iff_eq hrp hp).mp h1
        omega
      · have := Nat.le_of_dvd (by omega : 0 < p - 1) h1
        omega
    have hrmem : r ∈ PL := by
      by_cases hsmall : r ≤ 300
      · exact List.contains_iff_mem.mp (mem_PL_small hrp hsmall)
      · have hbig := mem_PL_big hrp (by omega) hrle
        have hm2 : r ∈ PL47 := List.contains_iff_mem.mp hbig
        rw [PL47] at hm2
        exact (List.mem_filter.mp hm2).1
    have hcond : (!(decide (r ∣ p * (p - 1)) &&
        (powmod (p ^ 2) 20 (wit p) ((p * (p - 1)) / r) == 1))) = true := by
      have h := List.all_eq_true.mp hall r hrmem
      simpa using h
    rw [decide_eq_true hrd] at hcond
    simp only [Bool.true_and] at hcond
    have hne : powmod (p ^ 2) 20 (wit p) ((p * (p - 1)) / r) ≠ 1 := by
      intro h1
      rw [h1] at hcond
      simp at hcond
    have hmodne : (wit p) ^ ((p * (p - 1)) / r) % (p ^ 2) ≠ 1 := by
      intro h1
      apply hne
      have hlt : (p * (p - 1)) / r < 2 ^ 20 := by
        have hle : (p * (p - 1)) / r ≤ p * (p - 1) := Nat.div_le_self _ _
        omega
      apply powmod_eq_one hp2sq
      rw [powmod_mod (p ^ 2) 20 (wit p) ((p * (p - 1)) / r) hlt]
      exact h1
    exact zmod_pow_ne_one hp2sq hmodne
