import OMAReductions.R_oeis_a066919_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-!
For 300 < r <= 600 with r odd, r not squarefree and r not a prime power, there are
exactly 25 possible r.  For each of them sigma(r^2) lies strictly between two
consecutive squares, so IsSquare(sigma(r^2)) fails at k=1 of the square-iterate
hypothesis.  Adapted from the adjacent-step proof for 1 < r <= 300.
-/

namespace Aux

open OMA.S_oeis_a066919 (sigma)

private lemma sigma_eq_arith (n : ℕ) : sigma n = ArithmeticFunction.sigma 1 n := by
  simp [sigma, ArithmeticFunction.sigma_apply]

private lemma sigma_mul_coprime {m n : ℕ} (h : Nat.Coprime m n) :
    sigma (m * n) = sigma m * sigma n := by
  simp only [sigma_eq_arith]
  exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h

private lemma sigma_prime_pow {p k : ℕ} (hp : p.Prime) :
    sigma (p ^ k) = ∑ i ∈ Finset.range (k + 1), p ^ i := by
  rw [sigma, Nat.divisors_prime_pow hp, Finset.sum_map]
  rfl

private lemma not_isSquare_sigma_sq {p a q b r t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hr : r ^ 2 = p ^ a * q ^ b)
    (h1 : t * t < (∑ i ∈ Finset.range (a + 1), p ^ i) * (∑ i ∈ Finset.range (b + 1), q ^ i))
    (h2 : (∑ i ∈ Finset.range (a + 1), p ^ i) * (∑ i ∈ Finset.range (b + 1), q ^ i) <
      (t + 1) * (t + 1)) :
    ¬ IsSquare (sigma (r ^ 2)) := by
  rw [hr, sigma_mul_coprime (((Nat.coprime_primes hp hq).mpr hpq).pow a b),
    sigma_prime_pow hp, sigma_prime_pow hq]
  rintro ⟨u, hu⟩
  rcases le_or_gt u t with h | h <;> nlinarith


private lemma not_isSquare_sigma_sq3 {p a q b s c r t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hs : s.Prime)
    (hpq : p ≠ q) (hps : p ≠ s) (hqs : q ≠ s)
    (hr : r ^ 2 = p ^ a * q ^ b * s ^ c)
    (h1 : t * t < (∑ i ∈ Finset.range (a + 1), p ^ i) *
        (∑ i ∈ Finset.range (b + 1), q ^ i) *
        (∑ i ∈ Finset.range (c + 1), s ^ i))
    (h2 : (∑ i ∈ Finset.range (a + 1), p ^ i) *
        (∑ i ∈ Finset.range (b + 1), q ^ i) *
        (∑ i ∈ Finset.range (c + 1), s ^ i) <
      (t + 1) * (t + 1)) :
    ¬ IsSquare (sigma (r ^ 2)) := by
  have hcop_pq : Nat.Coprime (p ^ a) (q ^ b) :=
    ((Nat.coprime_primes hp hq).mpr hpq).pow a b
  have hcop_ps : Nat.Coprime (p ^ a) (s ^ c) :=
    ((Nat.coprime_primes hp hs).mpr hps).pow a c
  have hcop_qs : Nat.Coprime (q ^ b) (s ^ c) :=
    ((Nat.coprime_primes hq hs).mpr hqs).pow b c
  have hcop_pqs : Nat.Coprime (p ^ a) (q ^ b * s ^ c) :=
    hcop_pq.mul_right hcop_ps
  rw [hr, show p ^ a * q ^ b * s ^ c = p ^ a * (q ^ b * s ^ c) by ring,
    sigma_mul_coprime hcop_pqs, sigma_mul_coprime hcop_qs,
    sigma_prime_pow hp, sigma_prime_pow hq, sigma_prime_pow hs]
  rintro ⟨u, hu⟩
  rcases le_or_gt u t with h | h <;> nlinarith

private lemma odd_not_sqfree_not_pp_cases {r : ℕ} (hr300 : 300 < r) (hr600 : r ≤ 600) (hodd : Odd r)
    (hnsq : ¬ Squarefree r) (hnpp : ¬ IsPrimePow r) :
    r = 315 ∨ r = 325 ∨ r = 333 ∨ r = 351 ∨ r = 363 ∨ r = 369 ∨ r = 375 ∨ r = 387 ∨ r = 405 ∨ r = 423 ∨ r = 425 ∨ r = 441 ∨ r = 459 ∨ r = 475 ∨ r = 477 ∨ r = 495 ∨ r = 507 ∨ r = 513 ∨ r = 525 ∨ r = 531 ∨ r = 539 ∨ r = 549 ∨ r = 567 ∨ r = 575 ∨ r = 585 := by
  rw [Nat.squarefree_iff_prime_squarefree] at hnsq
  push Not at hnsq
  obtain ⟨p, hp, hdvd⟩ := hnsq
  have hp_odd : p ≠ 2 := by
    rintro rfl
    obtain ⟨m, rfl⟩ := hdvd
    rcases hodd with ⟨k, hk⟩
    omega
  have hp_ge3 : 3 ≤ p := by
    have := hp.two_le
    omega
  obtain ⟨m, hm⟩ := hdvd
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (by
    rintro rfl
    rcases hodd with ⟨k, hk⟩
    omega)
  have hp_le23 : p ≤ 23 := by
    by_contra h
    push Not at h
    have hp24 : 24 ≤ p := by omega
    have hp29 : 29 ≤ p := by
      by_contra h29
      have hp28 : p ≤ 28 := by omega
      interval_cases p <;> norm_num at hp
    have hsq : 29 * 29 ≤ p * p := Nat.mul_le_mul hp29 hp29
    have h1 : 29 * 29 * 1 ≤ p * p * m := Nat.mul_le_mul hsq hm1
    rw [← hm] at h1
    omega
  have hp_cases : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 := by
    interval_cases p <;> first | (norm_num at hp; done) | simp
  have hm_odd : Odd m := by
    have : Odd (p * p * m) := hm ▸ hodd
    exact (Nat.odd_mul.mp this).2
  have hpp_pow : ∀ (q k : ℕ), q.Prime → 0 < k → r ≠ q ^ k := by
    intro q k hq hk heq
    exact hnpp (heq ▸ hq.isPrimePow.pow hk.ne')
  rcases hm_odd with ⟨t, rfl⟩
  rcases hp_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have ht_le : t ≤ 32 := by omega
    interval_cases t
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  · have ht_le : t ≤ 11 := by omega
    interval_cases t
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  · have ht_le : t ≤ 5 := by omega
    interval_cases t
    · omega
    · omega
    · omega
    · exfalso; exact hpp_pow 7 3 (by norm_num) (by norm_num) (by omega)
    · omega
    · omega
  · have ht_le : t ≤ 1 := by omega
    interval_cases t
    · omega
    · omega
  · have ht_le : t ≤ 1 := by omega
    interval_cases t
    · omega
    · omega
  · have ht_le : t ≤ 0 := by omega
    interval_cases t
    · omega
  · have ht_le : t ≤ 0 := by omega
    interval_cases t
    · exfalso; exact hpp_pow 19 2 (by norm_num) (by norm_num) (by omega)
  · have ht_le : t ≤ 0 := by omega
    interval_cases t
    · exfalso; exact hpp_pow 23 2 (by norm_num) (by norm_num) (by omega)

end Aux

theorem OMA.solution :
    OMA.R_oeis_a066919_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro r hr300 hr600 hodd hr1 hnsq hnpp hsq _
  have h1 : IsSquare (OMA.S_oeis_a066919.sigma (r ^ 2)) := by
    simpa using hsq 1
  have hcases := Aux.odd_not_sqfree_not_pp_cases hr300 hr600 hodd hnsq hnpp
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Aux.not_isSquare_sigma_sq3 (p := 3) (a := 4) (q := 5) (b := 2) (s := 7) (c := 2) (t := 462) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) h1
  · exact Aux.not_isSquare_sigma_sq (p := 5) (a := 4) (q := 13) (b := 2) (t := 378) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) h1
  · exact Aux.not_isSquare_sigma_sq (p := 3) (a := 4) (q := 37) (b := 2) (t := 412) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) h1
  · exact Aux.not_isSquare_sigma_sq (p := 3) (a := 6) (q := 13) (b := 2) (t := 447) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) h1
  · exact Aux.not_isSquare_sigma_sq (p := 3) (a := 2) (q := 11) (b := 4) (t := 457) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) h1
  · exact Aux.not_isSquare_sigma_sq (p := 3) (a := 4) (q := 41) (b := 2) (t := 456) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) h1
  · exact Aux.not_isSquare_sigma_sq (p := 3) (a := 2) (q := 5) (b := 6) (t := 503) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) h1
  · exact Aux.not_isSquare_sigma_sq (p := 3) (a := 4) (q := 43) (b := 2) (t := 478) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) h1
  · exact Aux.not_isSquare_sigma_sq (p := 3) (a := 8) (q := 5) (b := 2) (t := 552) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) h1
  · exact Aux.not_isSquare_sigma_sq (p := 3) (a := 4) (q := 47) (b := 2) (t := 522) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) h1
  · exact Aux.not_isSquare_sigma_sq (p := 5) (a := 4) (q := 17) (b := 2) (t := 489) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) h1
  · exact Aux.not_isSquare_sigma_sq (p := 3) (a := 4) (q := 7) (b := 4) (t := 582) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) h1
  · exact Aux.not_isSquare_sigma_sq (p := 3) (a := 6) (q := 17) (b := 2) (t := 579) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) h1
  · exact Aux.not_isSquare_sigma_sq (p := 5) (a := 4) (q := 19) (b := 2) (t := 545) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) h1
  · exact Aux.not_isSquare_sigma_sq (p := 3) (a := 4) (q := 53) (b := 2) (t := 588) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) h1
  · exact Aux.not_isSquare_sigma_sq3 (p := 3) (a := 4) (q := 5) (b := 2) (s := 11) (c := 2) (t := 706) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) h1
  · exact Aux.not_isSquare_sigma_sq (p := 3) (a := 2) (q := 13) (b := 4) (t := 634) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) h1
  · exact Aux.not_isSquare_sigma_sq (p := 3) (a := 6) (q := 19) (b := 2) (t := 645) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) h1
  · exact Aux.not_isSquare_sigma_sq3 (p := 3) (a := 2) (q := 5) (b := 4) (s := 7) (c := 2) (t := 760) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) h1
  · exact Aux.not_isSquare_sigma_sq (p := 3) (a := 4) (q := 59) (b := 2) (t := 654) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) h1
  · exact Aux.not_isSquare_sigma_sq (p := 7) (a := 4) (q := 11) (b := 2) (t := 610) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) h1
  · exact Aux.not_isSquare_sigma_sq (p := 3) (a := 4) (q := 61) (b := 2) (t := 676) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) h1
  · exact Aux.not_isSquare_sigma_sq (p := 3) (a := 8) (q := 7) (b := 2) (t := 748) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) h1
  · exact Aux.not_isSquare_sigma_sq (p := 5) (a := 4) (q := 23) (b := 2) (t := 657) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) h1
  · exact Aux.not_isSquare_sigma_sq3 (p := 3) (a := 4) (q := 5) (b := 2) (s := 13) (c := 2) (t := 828) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) h1
