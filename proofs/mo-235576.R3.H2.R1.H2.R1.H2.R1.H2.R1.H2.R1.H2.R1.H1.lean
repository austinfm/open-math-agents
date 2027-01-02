import OMAReductions.R_mo_235576_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Parts of this file are adapted from proofs/mo-235576.R3.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean
-- by @AmbiguousBazooka: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-235576.R3.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean

/-!
Adapted from the merged proof file proofs/mo-235576.R3.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean
of this repository (Apache 2.0), with the window widened to 1200 < b <= 2400.

The equation q * (sigma 1 (b^2) - b^2) = b^2 - 1 says that sigma 1 (b^2) - b^2 divides
b^2 - 1. Since q >= 5 and every prime factor of b exceeds q, every prime factor of b is at
least 7. Writing b = p1 * p2 * k with distinct primes p1 < p2 dividing b gives
k <= 2400 / 77 <= 31.
* k = 1: b = p1 p2 and a kernel table checks all pairs with p1 < 49 and p2 < 2400/p1 + 1:
  (p1 p2)^2 - 1 is not divisible by (p1^2+p1+1)(p2^2+p2+1) - (p1 p2)^2.
* k > 1: k is then a single prime r <= 31. If r repeats p1 or p2, then b = p^2 q and a
  second table uses sigma 1 (p^4 q^2) = (p^4+p^3+p^2+p+1)(q^2+q+1).
* Otherwise b is a product of three distinct primes; a third table with the three orderings
  (i < j < k, i < 19, j < 19) checks sigma 1 ((i j k)^2) = (i^2+i+1)(j^2+j+1)(k^2+k+1).
So no b in the window satisfies the equality.
-/

namespace Aux

open ArithmeticFunction

theorem sigma_mul_primes {p1 p2 : ℕ} (hp1 : p1.Prime) (hp2 : p2.Prime) (hne : p1 ≠ p2) :
    sigma 1 ((p1 * p2) ^ 2) = (p1 ^ 2 + p1 + 1) * (p2 ^ 2 + p2 + 1) := by
  rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime
    (((Nat.coprime_primes hp1 hp2).mpr hne).pow 2 2),
    sigma_one_apply_prime_pow hp1, sigma_one_apply_prime_pow hp2]
  simp [Finset.sum_range_succ]
  ring

theorem sig4 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) :
    sigma 1 (p ^ 4 * q ^ 2) = (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * (q ^ 2 + q + 1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime
    (((Nat.coprime_primes hp hq).mpr h).pow 4 2),
    sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hq]
  simp [Finset.sum_range_succ]
  ring

theorem sig3 {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h1 : p ≠ q) (h2 : p ≠ r) (h3 : q ≠ r) :
    sigma 1 (p ^ 2 * q ^ 2 * r ^ 2) = (p ^ 2 + p + 1) * (q ^ 2 + q + 1) * (r ^ 2 + r + 1) := by
  have hc12 : Nat.Coprime (p ^ 2) (q ^ 2) := ((Nat.coprime_primes hp hq).mpr h1).pow 2 2
  have hc13 : Nat.Coprime (p ^ 2) (r ^ 2) := ((Nat.coprime_primes hp hr).mpr h2).pow 2 2
  have hc23 : Nat.Coprime (q ^ 2) (r ^ 2) := ((Nat.coprime_primes hq hr).mpr h3).pow 2 2
  rw [isMultiplicative_sigma.map_mul_of_coprime (hc13.mul_left hc23),
    isMultiplicative_sigma.map_mul_of_coprime hc12,
    sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hq, sigma_one_apply_prime_pow hr]
  simp [Finset.sum_range_succ]
  ring

private def goodA (i j : ℕ) : Bool :=
  if 7 ≤ i ∧ i < j ∧ 1200 < i * j ∧ i * j ≤ 2400 then
    ((i * j) ^ 2 - 1) % ((i ^ 2 + i + 1) * (j ^ 2 + j + 1) - (i * j) ^ 2) != 0
  else true

private def rowA (i : ℕ) : Bool :=
  if 7 ≤ i then (List.range (2400 / i + 1)).all (fun j => goodA i j) else true

set_option maxRecDepth 4096 in
private theorem pairsA : ((List.range 49).all rowA) = true := by
  decide +kernel

theorem excludeA {i j : ℕ} (hi : i < 49) (a : 7 ≤ i) (b : i < j)
    (c : 1200 < i * j) (d : i * j ≤ 2400) :
    ¬ ((i ^ 2 + i + 1) * (j ^ 2 + j + 1) - (i * j) ^ 2) ∣ (i * j) ^ 2 - 1 := by
  have hrow := List.all_eq_true.mp pairsA i (List.mem_range.mpr hi)
  rw [rowA, if_pos a] at hrow
  have hj : j < 2400 / i + 1 := by
    refine Nat.lt_succ_of_le ?_
    exact (Nat.le_div_iff_mul_le (by omega : 0 < i)).mpr (by rw [mul_comm]; exact d)
  have h := List.all_eq_true.mp hrow j (List.mem_range.mpr hj)
  rw [goodA, if_pos ⟨a, b, c, d⟩] at h
  exact fun hd => (bne_iff_ne.mp h) (Nat.mod_eq_zero_of_dvd hd)

private def goodC (i j : ℕ) : Bool :=
  if 7 ≤ i ∧ i ≠ j ∧ 1200 < i ^ 2 * j ∧ i ^ 2 * j ≤ 2400 then
    ((i ^ 2 * j) ^ 2 - 1) %
      ((i ^ 4 + i ^ 3 + i ^ 2 + i + 1) * (j ^ 2 + j + 1) - (i ^ 2 * j) ^ 2) != 0
  else true

set_option maxRecDepth 4096 in
private theorem pairsC :
    ((List.range 19).all (fun i => (List.range 49).all (fun j => goodC i j))) = true := by
  decide +kernel

theorem excludeC {i j : ℕ} (hi : i < 19) (hj : j < 49) (a : 7 ≤ i) (hne : i ≠ j)
    (c : 1200 < i ^ 2 * j) (d : i ^ 2 * j ≤ 2400) :
    ¬ ((i ^ 4 + i ^ 3 + i ^ 2 + i + 1) * (j ^ 2 + j + 1) - (i ^ 2 * j) ^ 2) ∣
        (i ^ 2 * j) ^ 2 - 1 := by
  have row := List.all_eq_true.mp pairsC i (List.mem_range.mpr hi)
  have h := List.all_eq_true.mp row j (List.mem_range.mpr hj)
  rw [goodC, if_pos ⟨a, hne, c, d⟩] at h
  exact fun hd => (bne_iff_ne.mp h) (Nat.mod_eq_zero_of_dvd hd)

private def goodT (i j k : ℕ) : Bool :=
  if 7 ≤ i ∧ i < j ∧ j < k ∧ 1200 < i * j * k ∧ i * j * k ≤ 2400 then
    ((i * j * k) ^ 2 - 1) %
      ((i ^ 2 + i + 1) * (j ^ 2 + j + 1) * (k ^ 2 + k + 1) - (i * j * k) ^ 2) != 0
  else true

private def rowT (i j : ℕ) : Bool :=
  if 7 ≤ i ∧ i < j then (List.range (2400 / (i * j) + 1)).all (fun k => goodT i j k) else true

set_option maxRecDepth 4096 in
private theorem allT :
    ((List.range 19).all (fun i => (List.range 19).all (fun j => rowT i j))) = true := by
  decide +kernel

theorem excludeT {i j k : ℕ} (hi : i < 19) (hj : j < 19) (a : 7 ≤ i) (b : i < j) (c : j < k)
    (d : 1200 < i * j * k) (e : i * j * k ≤ 2400) :
    ¬ ((i ^ 2 + i + 1) * (j ^ 2 + j + 1) * (k ^ 2 + k + 1) - (i * j * k) ^ 2) ∣
        (i * j * k) ^ 2 - 1 := by
  have hrow := List.all_eq_true.mp allT i (List.mem_range.mpr hi)
  have hrow2 := List.all_eq_true.mp hrow j (List.mem_range.mpr hj)
  rw [rowT, if_pos ⟨a, b⟩] at hrow2
  have hk : k < 2400 / (i * j) + 1 := by
    refine Nat.lt_succ_of_le ?_
    exact (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega : 0 < i) (by omega : 0 < j))).mpr
      (by rw [mul_comm k (i * j)]; exact e)
  have h := List.all_eq_true.mp hrow2 k (List.mem_range.mpr hk)
  rw [goodT, if_pos ⟨a, b, c, d, e⟩] at h
  exact fun hd => (bne_iff_ne.mp h) (Nat.mod_eq_zero_of_dvd hd)

theorem boundA {i j : ℕ} (hi : 7 ≤ i) (hij : i < j) (h : i * j ≤ 2400) : i < 49 := by
  by_contra! h49
  have h1 : i * i < i * j := Nat.mul_lt_mul_of_pos_left hij (by omega)
  have h2 : 49 * 49 ≤ i * i := Nat.mul_le_mul h49 h49
  omega

theorem boundC_i {i j : ℕ} (hi : 7 ≤ i) (hj : 7 ≤ j) (h : i ^ 2 * j ≤ 2400) : i < 19 := by
  by_contra! h19
  have h1 : 19 ^ 2 ≤ i ^ 2 := Nat.pow_le_pow_left h19 2
  have h2 : 19 ^ 2 * 7 ≤ i ^ 2 * j := Nat.mul_le_mul h1 hj
  norm_num at h2
  omega

theorem boundC_j {i j : ℕ} (hi : 7 ≤ i) (h : i ^ 2 * j ≤ 2400) : j < 49 := by
  by_contra! h49
  have h1 : 7 ^ 2 ≤ i ^ 2 := Nat.pow_le_pow_left hi 2
  have h2 : 7 ^ 2 * 49 ≤ i ^ 2 * j := Nat.mul_le_mul h1 h49
  norm_num at h2
  omega

theorem bound_third {i j k : ℕ} (hi : 7 ≤ i) (hij : i < j) (hjk : j < k)
    (h : i * j * k ≤ 2400) : i < 19 := by
  by_contra! h19
  have h1 : i * i < j * k := by
    have ha : i * i < j * i := Nat.mul_lt_mul_of_pos_right hij (by omega)
    have hik : i < k := by omega
    have hb : j * i < j * k := Nat.mul_lt_mul_of_pos_left hik (by omega)
    calc i * i < j * i := ha
      _ < j * k := hb
  have h2 : i ^ 3 = i * (i * i) := by ring
  have h3 : i ^ 3 < i * (j * k) := by
    rw [h2]
    exact Nat.mul_lt_mul_of_pos_left h1 (by omega)
  have h4 : i * (j * k) = i * j * k := by ring
  have h5 : 19 ^ 3 ≤ i ^ 3 := Nat.pow_le_pow_left h19 3
  norm_num at h5
  omega

theorem bound_mid {i j k : ℕ} (hi : 7 ≤ i) (hij : i < j) (hjk : j < k)
    (h : i * j * k ≤ 2400) : j < 19 := by
  by_contra! h19
  have h1 : j * j < j * k := Nat.mul_lt_mul_of_pos_left hjk (by omega)
  have h2 : 7 * (j * j) ≤ i * (j * k) := by
    calc 7 * (j * j) ≤ i * (j * j) := Nat.mul_le_mul_right _ hi
      _ ≤ i * (j * k) := Nat.mul_le_mul_left i (Nat.le_of_lt h1)
  have h3 : i * (j * k) = i * j * k := by ring
  have h4 : 7 * 19 ^ 2 ≤ 7 * j ^ 2 := Nat.mul_le_mul_left 7 (Nat.pow_le_pow_left h19 2)
  have hj2 : j ^ 2 = j * j := by ring
  norm_num at h4
  omega

end Aux

open ArithmeticFunction

theorem OMA.solution :
    OMA.R_mo_235576_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro b q lo hb_le hodd hb_nt hq_pr hq5 hgt _hq5_7 _h8 heq
  have hb0 : b ≠ 0 := by rintro rfl; simp at hodd
  have hdvd : (sigma 1 (b ^ 2) - b ^ 2) ∣ b ^ 2 - 1 := ⟨q, by rw [← heq, mul_comm]⟩
  obtain ⟨u, hu, v, hv, huv⟩ := hb_nt
  rw [Finset.mem_coe, Nat.mem_primeFactors] at hu hv
  obtain ⟨p1, p2, hp1, hp2, h1d, h2d, h12⟩ :
      ∃ p1 p2 : ℕ, p1.Prime ∧ p2.Prime ∧ p1 ∣ b ∧ p2 ∣ b ∧ p1 < p2 := by
    rcases lt_or_gt_of_ne huv with h | h
    · exact ⟨u, v, hu.1, hv.1, hu.2.1, hv.2.1, h⟩
    · exact ⟨v, u, hv.1, hu.1, hv.2.1, hu.2.1, h⟩
  have prime_ge7 : ∀ r : ℕ, r.Prime → r ∣ b → 7 ≤ r := by
    intro r hr hrb
    have hr5 : 5 < r := lt_of_le_of_lt hq5 (hgt r hr hrb)
    by_contra hlt; push Not at hlt
    have : r = 6 := by omega
    subst this; exact absurd hr (by decide)
  have hp1_ge7 : 7 ≤ p1 := prime_ge7 p1 hp1 h1d
  have hmul_dvd : p1 * p2 ∣ b :=
    ((Nat.coprime_primes hp1 hp2).mpr (ne_of_lt h12)).mul_dvd_of_dvd_of_dvd h1d h2d
  obtain ⟨k, rfl⟩ := hmul_dvd
  have hk_pos : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hb0)
  have h11 : 11 ≤ p2 := by
    have h8 : 8 ≤ p2 := by omega
    by_contra hlt; push Not at hlt
    interval_cases p2 <;> exact absurd hp2 (by decide)
  have h77 : 77 ≤ p1 * p2 := Nat.mul_le_mul hp1_ge7 h11
  have hk_le31 : k ≤ 31 := by
    have := Nat.mul_le_mul_right k h77
    omega
  by_cases hk1 : k = 1
  · subst k
    simp only [mul_one] at hb_le lo hdvd
    have hp1_lt49 : p1 < 49 := Aux.boundA hp1_ge7 h12 hb_le
    rw [Aux.sigma_mul_primes hp1 hp2 h12.ne] at hdvd
    exact Aux.excludeA hp1_lt49 hp1_ge7 h12 lo hb_le hdvd
  · obtain ⟨r, hrp, hrk⟩ := Nat.exists_prime_and_dvd hk1
    have hr7 : 7 ≤ r := prime_ge7 r hrp (dvd_mul_of_dvd_right hrk (p1 * p2))
    have hr_le_k : r ≤ k := Nat.le_of_dvd hk_pos hrk
    obtain ⟨m, rfl⟩ := hrk
    have hm1 : m = 1 := by
      by_contra hm
      have hm0 : m ≠ 0 := by intro h; subst h; simp at hk_pos
      obtain ⟨r2, hr2p, hr2m⟩ := Nat.exists_prime_and_dvd hm
      have hr2_7 : 7 ≤ r2 := prime_ge7 r2 hr2p
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hr2m r) (p1 * p2))
      have hr2_le : r2 ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hr2m
      have : 49 ≤ r * m := Nat.mul_le_mul hr7 (hr2_7.trans hr2_le)
      omega
    subst m
    rw [mul_one] at lo hb_le hdvd hk_le31
    have hr_le31 : r ≤ 31 := hk_le31
    have hp2_ge7 : 7 ≤ p2 := by omega
    by_cases hr1 : r = p1
    · -- b = p1^2 * p2
      subst r
      have hb_ring : p1 * p2 * p1 = p1 ^ 2 * p2 := by ring
      rw [hb_ring] at lo hb_le hdvd
      have hsig : sigma 1 ((p1 ^ 2 * p2) ^ 2) =
          (p1 ^ 4 + p1 ^ 3 + p1 ^ 2 + p1 + 1) * (p2 ^ 2 + p2 + 1) := by
        rw [show (p1 ^ 2 * p2) ^ 2 = p1 ^ 4 * p2 ^ 2 by ring, Aux.sig4 hp1 hp2 h12.ne]
      rw [hsig] at hdvd
      exact Aux.excludeC (Aux.boundC_i hp1_ge7 hp2_ge7 hb_le)
        (Aux.boundC_j hp1_ge7 hb_le) hp1_ge7 h12.ne lo hb_le hdvd
    · by_cases hr2 : r = p2
      · -- b = p2^2 * p1
        subst r
        have hb_ring : p1 * p2 * p2 = p2 ^ 2 * p1 := by ring
        rw [hb_ring] at lo hb_le hdvd
        have hsig : sigma 1 ((p2 ^ 2 * p1) ^ 2) =
            (p2 ^ 4 + p2 ^ 3 + p2 ^ 2 + p2 + 1) * (p1 ^ 2 + p1 + 1) := by
          rw [show (p2 ^ 2 * p1) ^ 2 = p2 ^ 4 * p1 ^ 2 by ring, Aux.sig4 hp2 hp1 h12.ne']
        rw [hsig] at hdvd
        exact Aux.excludeC (Aux.boundC_i hp2_ge7 hp1_ge7 hb_le)
          (Aux.boundC_j hp2_ge7 hb_le) hp2_ge7 h12.ne' lo hb_le hdvd
      · -- three distinct primes p1 < p2, r
        rcases lt_or_gt_of_ne hr1 with hrlt | hrgt
        · -- r < p1 < p2
          have hbr : p1 * p2 * r = r * p1 * p2 := by ring
          rw [hbr] at lo hb_le hdvd
          have hi19 : r < 19 := Aux.bound_third hr7 hrlt h12 hb_le
          have hj19 : p1 < 19 := Aux.bound_mid hr7 hrlt h12 hb_le
          have hsig : sigma 1 ((r * p1 * p2) ^ 2) =
              (r ^ 2 + r + 1) * (p1 ^ 2 + p1 + 1) * (p2 ^ 2 + p2 + 1) := by
            rw [show (r * p1 * p2) ^ 2 = r ^ 2 * p1 ^ 2 * p2 ^ 2 by ring,
              Aux.sig3 hrp hp1 hp2 (ne_of_lt hrlt) hr2 h12.ne]
          rw [hsig] at hdvd
          exact Aux.excludeT hi19 hj19 hr7 hrlt h12 lo hb_le hdvd
        · by_cases hrp2 : r < p2
          · -- p1 < r < p2
            have hbr : p1 * p2 * r = p1 * r * p2 := by ring
            rw [hbr] at lo hb_le hdvd
            have hi19 : p1 < 19 := Aux.bound_third hp1_ge7 hrgt hrp2 hb_le
            have hj19 : r < 19 := Aux.bound_mid hp1_ge7 hrgt hrp2 hb_le
            have hsig : sigma 1 ((p1 * r * p2) ^ 2) =
                (p1 ^ 2 + p1 + 1) * (r ^ 2 + r + 1) * (p2 ^ 2 + p2 + 1) := by
              rw [show (p1 * r * p2) ^ 2 = p1 ^ 2 * r ^ 2 * p2 ^ 2 by ring,
                Aux.sig3 hp1 hrp hp2 hrgt.ne h12.ne hrp2.ne]
            rw [hsig] at hdvd
            exact Aux.excludeT hi19 hj19 hp1_ge7 hrgt hrp2 lo hb_le hdvd
          · -- p2 < r
            have hltpr : p2 < r := by omega
            have hi19 : p1 < 19 := Aux.bound_third hp1_ge7 h12 hltpr hb_le
            have hj19 : p2 < 19 := Aux.bound_mid hp1_ge7 h12 hltpr hb_le
            have hsig : sigma 1 ((p1 * p2 * r) ^ 2) =
                (p1 ^ 2 + p1 + 1) * (p2 ^ 2 + p2 + 1) * (r ^ 2 + r + 1) := by
              rw [show (p1 * p2 * r) ^ 2 = p1 ^ 2 * p2 ^ 2 * r ^ 2 by ring,
                Aux.sig3 hp1 hp2 hrp h12.ne (Ne.symm hr1) (Ne.symm hr2)]
            rw [hsig] at hdvd
            exact Aux.excludeT hi19 hj19 hp1_ge7 h12 hltpr lo hb_le hdvd
