import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1

/-!
Case check for `1200 < n ≤ 2400`: from `n + 12 = r ^ (2j) * s ^ d ≤ 2412` and
`r, s ≥ 3` we get `r ≤ 28`, so `r ∈ {3, 7, 11, 19, 23}`. In each case `d = 1`, `j ≤ 2`,
and the remaining possibilities for `s` are either composite or give `n` among
`1527, 1575, 2031, 2095, 2287` (fewer than three odd-exponent prime factors, or `n` prime)
and `1239, 1455, 1599, 1887, 2247` (for which `φ(n + 12) ≠ φ(n) + 12`).
-/

namespace Aux

lemma not_three_of_mul_prime {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hn : n = p * q)
    (hcard : 3 ≤ (n.primeFactors.filter fun z => Odd (n.factorization z)).card) : False := by
  have hsub : (n.primeFactors.filter fun z => Odd (n.factorization z)) ⊆ {p, q} := by
    intro z hz
    obtain ⟨hzpf, _⟩ := Finset.mem_filter.mp hz
    have hzp : z.Prime := Nat.prime_of_mem_primeFactors hzpf
    have hzd : z ∣ p * q := hn ▸ Nat.dvd_of_mem_primeFactors hzpf
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hzp.dvd_mul.mp hzd with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hzp hp).mp h)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hzp hq).mp h)
  have hle : (n.primeFactors.filter fun z => Odd (n.factorization z)).card ≤
      ({p, q} : Finset ℕ).card := Finset.card_le_card hsub
  have h2 : ({p, q} : Finset ℕ).card ≤ 2 := Finset.card_le_two
  omega

lemma factorization_eq_two_of {n p : ℕ} (hp : p.Prime) (hn : n ≠ 0) (h1 : p ^ 2 ∣ n)
    (h2 : ¬ (p ^ 3 ∣ n)) : n.factorization p = 2 := by
  have e1 : 2 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn).mp h1
  have e2 : ¬ (3 ≤ n.factorization p) := fun h =>
    h2 ((hp.pow_dvd_iff_le_factorization hn).mpr h)
  omega

lemma not_three_of_1575
    (hcard : 3 ≤ ((1575 : ℕ).primeFactors.filter fun z => Odd ((1575 : ℕ).factorization z)).card) :
    False := by
  have hfac3 : (1575 : ℕ).factorization 3 = 2 :=
    factorization_eq_two_of (p := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hfac5 : (1575 : ℕ).factorization 5 = 2 :=
    factorization_eq_two_of (p := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsub : ((1575 : ℕ).primeFactors.filter fun z => Odd ((1575 : ℕ).factorization z)) ⊆ {7} := by
    intro z hz
    obtain ⟨hzpf, hzodd⟩ := Finset.mem_filter.mp hz
    have hzp : z.Prime := Nat.prime_of_mem_primeFactors hzpf
    have hzd : z ∣ 1575 := Nat.dvd_of_mem_primeFactors hzpf
    have he : (1575 : ℕ) = 3 * (3 * (5 * (5 * 7))) := by norm_num
    rw [he] at hzd
    have key3 : z = 3 → False := by
      intro hz3
      rw [hz3, hfac3] at hzodd
      obtain ⟨k, hk⟩ := hzodd
      omega
    have key5 : z = 5 → False := by
      intro hz5
      rw [hz5, hfac5] at hzodd
      obtain ⟨k, hk⟩ := hzodd
      omega
    rw [Finset.mem_singleton]
    rcases hzp.dvd_mul.mp hzd with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hzp (by norm_num : Nat.Prime 3)).mp h) key3
    · rcases hzp.dvd_mul.mp h with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hzp (by norm_num : Nat.Prime 3)).mp h) key3
      · rcases hzp.dvd_mul.mp h with h | h
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hzp (by norm_num : Nat.Prime 5)).mp h) key5
        · rcases hzp.dvd_mul.mp h with h | h
          · exact absurd ((Nat.prime_dvd_prime_iff_eq hzp (by norm_num : Nat.Prime 5)).mp h) key5
          · exact (Nat.prime_dvd_prime_iff_eq hzp (by norm_num : Nat.Prime 7)).mp h
  have hcard_le : ((1575 : ℕ).primeFactors.filter fun z => Odd ((1575 : ℕ).factorization z)).card ≤ 1 := by
    calc ((1575 : ℕ).primeFactors.filter fun z => Odd ((1575 : ℕ).factorization z)).card
        ≤ ({7} : Finset ℕ).card := Finset.card_le_card hsub
      _ = 1 := by simp
  omega

end Aux

theorem OMA.solution :
    OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n r s j d hlo hhi hodd hA hr hs hrs hr4 hs8 hj hd4 heq hcard
  have hr3 : 3 ≤ r := by
    have h2 := hr.two_le
    omega
  have hs3 : 3 ≤ s := by
    have h2 := hs.two_le
    omega
  have hd1 : 1 ≤ d := by omega
  have hsd_ge : s ≤ s ^ d := by
    calc s = s ^ 1 := (pow_one s).symm
      _ ≤ s ^ d := Nat.pow_le_pow_right hs.pos hd1
  have hrp_ge : r ^ 2 ≤ r ^ (2 * j) := Nat.pow_le_pow_right hr.pos (by omega)
  have hmul : r ^ 2 * s ≤ 2412 := by
    have h1 : r ^ 2 * s ≤ r ^ (2 * j) * s ^ d := Nat.mul_le_mul hrp_ge hsd_ge
    omega
  have hmul3 : r ^ 2 * 3 ≤ 2412 := by
    have h1 : r ^ 2 * 3 ≤ r ^ 2 * s := Nat.mul_le_mul_left _ hs3
    omega
  have hr2_804 : r ^ 2 ≤ 804 := by nlinarith
  have hr_le : r ≤ 28 := by nlinarith
  obtain ⟨k, hk⟩ : ∃ k, r = 4 * k + 3 := ⟨r / 4, by omega⟩
  have hk_le : k ≤ 6 := by omega
  interval_cases k
  · -- r = 3
    have hr_eq : r = 3 := by omega
    subst hr_eq
    obtain ⟨m, hm⟩ : ∃ m, s = 8 * m + 3 := ⟨s / 8, by omega⟩
    have hne3 : s ≠ 3 := by omega
    have hm_pos : 1 ≤ m := by omega
    have hs11 : 11 ≤ s := by omega
    have hd_eq : d = 1 := by
      by_contra hne
      have hd5 : 5 ≤ d := by omega
      have h1 : (11 : ℕ) ^ 5 ≤ s ^ d :=
        le_trans (Nat.pow_le_pow_left hs11 5) (Nat.pow_le_pow_right hs.pos hd5)
      have h2 : 0 < 3 ^ (2 * j) := pow_pos (by norm_num) _
      have h3 : (11 : ℕ) ^ 5 ≤ 3 ^ (2 * j) * s ^ d := by
        calc (11 : ℕ) ^ 5 = 1 * 11 ^ 5 := by norm_num
          _ ≤ 3 ^ (2 * j) * s ^ d := Nat.mul_le_mul (by omega) h1
      omega
    subst hd_eq
    rw [pow_one] at heq
    have hj_le : j ≤ 2 := by
      by_contra h
      have hj3 : 3 ≤ j := by omega
      have h1 : (729 : ℕ) ≤ 3 ^ (2 * j) := by
        calc (729 : ℕ) = 3 ^ 6 := by norm_num
          _ ≤ 3 ^ (2 * j) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : (729 : ℕ) * 11 ≤ 3 ^ (2 * j) * s := Nat.mul_le_mul h1 hs11
      omega
    have hj_cases : j = 1 ∨ j = 2 := by omega
    rcases hj_cases with rfl | rfl
    · -- j = 1
      norm_num at heq
      have hm_lo : 17 ≤ m := by omega
      have hm_hi : m ≤ 33 := by omega
      interval_cases m
      · -- m = 17, s = 139
        have hs_eq : s = 139 := by omega
        subst hs_eq
        have hn : n = 1239 := by omega
        subst hn
        have ht1 : Nat.totient 1239 = 696 := by
          rw [show (1239 : ℕ) = 3 * 413 by norm_num,
            Nat.totient_mul (by decide : Nat.Coprime 3 413),
            show (413 : ℕ) = 7 * 59 by norm_num,
            Nat.totient_mul (by decide : Nat.Coprime 7 59),
            Nat.totient_prime (by norm_num : Nat.Prime 3),
            Nat.totient_prime (by norm_num : Nat.Prime 7),
            Nat.totient_prime (by norm_num : Nat.Prime 59)]
        have ht2 : Nat.totient 1251 = 828 := by
          rw [show (1251 : ℕ) = 9 * 139 by norm_num,
            Nat.totient_mul (by decide : Nat.Coprime 9 139),
            show (9 : ℕ) = 3 ^ 2 by norm_num,
            Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 3) 1,
            Nat.totient_prime (by norm_num : Nat.Prime 139)]
          norm_num
        have hAeq := hA.2.2.1
        norm_num at hAeq
        rw [ht1, ht2] at hAeq
        omega
      · -- m = 18, s = 147
        have hs_eq : s = 147 := by omega
        subst hs_eq
        exact absurd hs (by norm_num)
      · -- m = 19, s = 155
        have hs_eq : s = 155 := by omega
        subst hs_eq
        exact absurd hs (by norm_num)
      · -- m = 20, s = 163
        have hs_eq : s = 163 := by omega
        subst hs_eq
        have hn : n = 1455 := by omega
        subst hn
        have ht1 : Nat.totient 1455 = 768 := by
          rw [show (1455 : ℕ) = 3 * 485 by norm_num,
            Nat.totient_mul (by decide : Nat.Coprime 3 485),
            show (485 : ℕ) = 5 * 97 by norm_num,
            Nat.totient_mul (by decide : Nat.Coprime 5 97),
            Nat.totient_prime (by norm_num : Nat.Prime 3),
            Nat.totient_prime (by norm_num : Nat.Prime 5),
            Nat.totient_prime (by norm_num : Nat.Prime 97)]
        have ht2 : Nat.totient 1467 = 972 := by
          rw [show (1467 : ℕ) = 9 * 163 by norm_num,
            Nat.totient_mul (by decide : Nat.Coprime 9 163),
            show (9 : ℕ) = 3 ^ 2 by norm_num,
            Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 3) 1,
            Nat.totient_prime (by norm_num : Nat.Prime 163)]
          norm_num
        have hAeq := hA.2.2.1
        norm_num at hAeq
        rw [ht1, ht2] at hAeq
        omega
      · -- m = 21, s = 171
        have hs_eq : s = 171 := by omega
        subst hs_eq
        exact absurd hs (by norm_num)
      · -- m = 22, s = 179
        have hs_eq : s = 179 := by omega
        subst hs_eq
        have hn : n = 1599 := by omega
        subst hn
        have ht1 : Nat.totient 1599 = 960 := by
          rw [show (1599 : ℕ) = 3 * 533 by norm_num,
            Nat.totient_mul (by decide : Nat.Coprime 3 533),
            show (533 : ℕ) = 13 * 41 by norm_num,
            Nat.totient_mul (by decide : Nat.Coprime 13 41),
            Nat.totient_prime (by norm_num : Nat.Prime 3),
            Nat.totient_prime (by norm_num : Nat.Prime 13),
            Nat.totient_prime (by norm_num : Nat.Prime 41)]
        have ht2 : Nat.totient 1611 = 1068 := by
          rw [show (1611 : ℕ) = 9 * 179 by norm_num,
            Nat.totient_mul (by decide : Nat.Coprime 9 179),
            show (9 : ℕ) = 3 ^ 2 by norm_num,
            Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 3) 1,
            Nat.totient_prime (by norm_num : Nat.Prime 179)]
          norm_num
        have hAeq := hA.2.2.1
        norm_num at hAeq
        rw [ht1, ht2] at hAeq
        omega
      · -- m = 23, s = 187
        have hs_eq : s = 187 := by omega
        subst hs_eq
        exact absurd hs (by norm_num)
      · -- m = 24, s = 195
        have hs_eq : s = 195 := by omega
        subst hs_eq
        exact absurd hs (by norm_num)
      · -- m = 25, s = 203
        have hs_eq : s = 203 := by omega
        subst hs_eq
        exact absurd hs (by norm_num)
      · -- m = 26, s = 211
        have hs_eq : s = 211 := by omega
        subst hs_eq
        have hn : n = 1887 := by omega
        subst hn
        have ht1 : Nat.totient 1887 = 1152 := by
          rw [show (1887 : ℕ) = 3 * 629 by norm_num,
            Nat.totient_mul (by decide : Nat.Coprime 3 629),
            show (629 : ℕ) = 17 * 37 by norm_num,
            Nat.totient_mul (by decide : Nat.Coprime 17 37),
            Nat.totient_prime (by norm_num : Nat.Prime 3),
            Nat.totient_prime (by norm_num : Nat.Prime 17),
            Nat.totient_prime (by norm_num : Nat.Prime 37)]
        have ht2 : Nat.totient 1899 = 1260 := by
          rw [show (1899 : ℕ) = 9 * 211 by norm_num,
            Nat.totient_mul (by decide : Nat.Coprime 9 211),
            show (9 : ℕ) = 3 ^ 2 by norm_num,
            Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 3) 1,
            Nat.totient_prime (by norm_num : Nat.Prime 211)]
          norm_num
        have hAeq := hA.2.2.1
        norm_num at hAeq
        rw [ht1, ht2] at hAeq
        omega
      · -- m = 27, s = 219
        have hs_eq : s = 219 := by omega
        subst hs_eq
        exact absurd hs (by norm_num)
      · -- m = 28, s = 227
        have hs_eq : s = 227 := by omega
        subst hs_eq
        have hn : n = 2031 := by omega
        subst hn
        exact Aux.not_three_of_mul_prime (p := 3) (q := 677) (by norm_num) (by norm_num)
          (by norm_num) hcard
      · -- m = 29, s = 235
        have hs_eq : s = 235 := by omega
        subst hs_eq
        exact absurd hs (by norm_num)
      · -- m = 30, s = 243
        have hs_eq : s = 243 := by omega
        subst hs_eq
        exact absurd hs (by norm_num)
      · -- m = 31, s = 251
        have hs_eq : s = 251 := by omega
        subst hs_eq
        have hn : n = 2247 := by omega
        subst hn
        have ht1 : Nat.totient 2247 = 1272 := by
          rw [show (2247 : ℕ) = 3 * 749 by norm_num,
            Nat.totient_mul (by decide : Nat.Coprime 3 749),
            show (749 : ℕ) = 7 * 107 by norm_num,
            Nat.totient_mul (by decide : Nat.Coprime 7 107),
            Nat.totient_prime (by norm_num : Nat.Prime 3),
            Nat.totient_prime (by norm_num : Nat.Prime 7),
            Nat.totient_prime (by norm_num : Nat.Prime 107)]
        have ht2 : Nat.totient 2259 = 1500 := by
          rw [show (2259 : ℕ) = 9 * 251 by norm_num,
            Nat.totient_mul (by decide : Nat.Coprime 9 251),
            show (9 : ℕ) = 3 ^ 2 by norm_num,
            Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 3) 1,
            Nat.totient_prime (by norm_num : Nat.Prime 251)]
          norm_num
        have hAeq := hA.2.2.1
        norm_num at hAeq
        rw [ht1, ht2] at hAeq
        omega
      · -- m = 32, s = 259
        have hs_eq : s = 259 := by omega
        subst hs_eq
        exact absurd hs (by norm_num)
      · -- m = 33, s = 267
        have hs_eq : s = 267 := by omega
        subst hs_eq
        exact absurd hs (by norm_num)
    · -- j = 2
      norm_num at heq
      have hm_lo : 2 ≤ m := by omega
      have hm_hi : m ≤ 3 := by omega
      interval_cases m
      · -- m = 2, s = 19, n = 1527
        have hs_eq : s = 19 := by omega
        subst hs_eq
        have hn : n = 1527 := by omega
        subst hn
        exact Aux.not_three_of_mul_prime (p := 3) (q := 509) (by norm_num) (by norm_num)
          (by norm_num) hcard
      · -- m = 3, s = 27
        have hs_eq : s = 27 := by omega
        subst hs_eq
        exact absurd hs (by norm_num)
  · -- k = 1, r = 7
    have hr_eq : r = 7 := by omega
    subst hr_eq
    norm_num at hmul
    obtain ⟨m, hm⟩ : ∃ m, s = 8 * m + 3 := ⟨s / 8, by omega⟩
    have hj_eq : j = 1 := by
      by_contra hne
      have hj2 : 2 ≤ j := by omega
      have h1 : (2401 : ℕ) ≤ 7 ^ (2 * j) := by
        calc (2401 : ℕ) = 7 ^ 4 := by norm_num
          _ ≤ 7 ^ (2 * j) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : (2401 : ℕ) * 3 ≤ 7 ^ (2 * j) * s ^ d := Nat.mul_le_mul h1 (le_trans hs3 hsd_ge)
      omega
    subst hj_eq
    norm_num at heq
    have hd_eq : d = 1 := by
      by_contra hne
      have hd5 : 5 ≤ d := by omega
      have h1 : (243 : ℕ) ≤ s ^ d :=
        le_trans (Nat.pow_le_pow_left hs3 5) (Nat.pow_le_pow_right hs.pos hd5)
      have h2 : (49 : ℕ) * 243 ≤ 49 * s ^ d := Nat.mul_le_mul_left _ h1
      omega
    subst hd_eq
    rw [pow_one] at heq
    norm_num at heq
    have hm_lo : 3 ≤ m := by omega
    have hm_hi : m ≤ 5 := by omega
    interval_cases m
    · -- m = 3, s = 27
      have hs_eq : s = 27 := by omega
      subst hs_eq
      exact absurd hs (by norm_num)
    · -- m = 4, s = 35
      have hs_eq : s = 35 := by omega
      subst hs_eq
      exact absurd hs (by norm_num)
    · -- m = 5, s = 43, n = 2095
      have hs_eq : s = 43 := by omega
      subst hs_eq
      have hn : n = 2095 := by omega
      subst hn
      exact Aux.not_three_of_mul_prime (p := 5) (q := 419) (by norm_num) (by norm_num)
        (by norm_num) hcard
  · -- k = 2, r = 11
    have hr_eq : r = 11 := by omega
    subst hr_eq
    norm_num at hmul
    obtain ⟨m, hm⟩ : ∃ m, s = 8 * m + 3 := ⟨s / 8, by omega⟩
    have hj_eq : j = 1 := by
      by_contra hne
      have hj2 : 2 ≤ j := by omega
      have h1 : (14641 : ℕ) ≤ 11 ^ (2 * j) := by
        calc (14641 : ℕ) = 11 ^ 4 := by norm_num
          _ ≤ 11 ^ (2 * j) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : (14641 : ℕ) * 3 ≤ 11 ^ (2 * j) * s ^ d := Nat.mul_le_mul h1 (le_trans hs3 hsd_ge)
      omega
    subst hj_eq
    norm_num at heq
    have hd_eq : d = 1 := by
      by_contra hne
      have hd5 : 5 ≤ d := by omega
      have h1 : (243 : ℕ) ≤ s ^ d :=
        le_trans (Nat.pow_le_pow_left hs3 5) (Nat.pow_le_pow_right hs.pos hd5)
      have h2 : (121 : ℕ) * 243 ≤ 121 * s ^ d := Nat.mul_le_mul_left _ h1
      omega
    subst hd_eq
    rw [pow_one] at heq
    norm_num at heq
    have hm_lo : 1 ≤ m := by omega
    have hm_hi : m ≤ 2 := by omega
    interval_cases m
    · -- m = 1, s = 11
      have hs_eq : s = 11 := by omega
      subst hs_eq
      omega
    · -- m = 2, s = 19, n = 2287
      have hs_eq : s = 19 := by omega
      subst hs_eq
      have hn : n = 2287 := by omega
      subst hn
      exact hA.1 (by norm_num)
  · -- k = 3, r = 15
    have hr_eq : r = 15 := by omega
    subst hr_eq
    exact absurd hr (by norm_num)
  · -- k = 4, r = 19
    have hr_eq : r = 19 := by omega
    subst hr_eq
    norm_num at hmul
    obtain ⟨m, hm⟩ : ∃ m, s = 8 * m + 3 := ⟨s / 8, by omega⟩
    have hm_eq : m = 0 := by omega
    subst hm_eq
    have hs_eq : s = 3 := by omega
    subst hs_eq
    have hj_eq : j = 1 := by
      by_contra hne
      have hj2 : 2 ≤ j := by omega
      have h1 : (130321 : ℕ) ≤ 19 ^ (2 * j) := by
        calc (130321 : ℕ) = 19 ^ 4 := by norm_num
          _ ≤ 19 ^ (2 * j) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : (130321 : ℕ) * 3 ≤ 19 ^ (2 * j) * 3 ^ d := Nat.mul_le_mul h1 hsd_ge
      omega
    subst hj_eq
    norm_num at heq
    have hd_eq : d = 1 := by
      by_contra hne
      have hd5 : 5 ≤ d := by omega
      have h1 : (243 : ℕ) ≤ 3 ^ d := by
        calc (243 : ℕ) = 3 ^ 5 := by norm_num
          _ ≤ 3 ^ d := Nat.pow_le_pow_right (by norm_num) hd5
      have h2 : (361 : ℕ) * 243 ≤ 19 ^ 2 * 3 ^ d := by
        have h19 : (19 : ℕ) ^ 2 = 361 := by norm_num
        rw [h19]
        exact Nat.mul_le_mul_left 361 h1
      omega
    subst hd_eq
    rw [pow_one] at heq
    norm_num at heq
    omega
  · -- k = 5, r = 23
    have hr_eq : r = 23 := by omega
    subst hr_eq
    norm_num at hmul
    obtain ⟨m, hm⟩ : ∃ m, s = 8 * m + 3 := ⟨s / 8, by omega⟩
    have hm_eq : m = 0 := by omega
    subst hm_eq
    have hs_eq : s = 3 := by omega
    subst hs_eq
    have hj_eq : j = 1 := by
      by_contra hne
      have hj2 : 2 ≤ j := by omega
      have h1 : (279841 : ℕ) ≤ 23 ^ (2 * j) := by
        calc (279841 : ℕ) = 23 ^ 4 := by norm_num
          _ ≤ 23 ^ (2 * j) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : (279841 : ℕ) * 3 ≤ 23 ^ (2 * j) * 3 ^ d := Nat.mul_le_mul h1 hsd_ge
      omega
    subst hj_eq
    norm_num at heq
    have hd_eq : d = 1 := by
      by_contra hne
      have hd5 : 5 ≤ d := by omega
      have h1 : (243 : ℕ) ≤ 3 ^ d := by
        calc (243 : ℕ) = 3 ^ 5 := by norm_num
          _ ≤ 3 ^ d := Nat.pow_le_pow_right (by norm_num) hd5
      have h2 : (529 : ℕ) * 243 ≤ 23 ^ 2 * 3 ^ d := by
        have h23 : (23 : ℕ) ^ 2 = 529 := by norm_num
        rw [h23]
        exact Nat.mul_le_mul_left 529 h1
      omega
    subst hd_eq
    rw [pow_one] at heq
    norm_num at heq
    have hn : n = 1575 := by omega
    subst hn
    exact Aux.not_three_of_1575 hcard
  · -- k = 6, r = 27
    have hr_eq : r = 27 := by omega
    subst hr_eq
    exact absurd hr (by norm_num)
