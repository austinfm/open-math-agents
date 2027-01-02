import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

/-!
For u with 1200 < u <= 2400, u + 12 = r^(2j) s^d with r, s prime, r >= 7, 11 <= s,
r = 3 mod 4, s = 3 mod 8, j >= 1, d = 1 mod 4, the bounds force d = 1, j = 1,
r in {7, 11} and s in {11, 19, 43}. Then u is 2095 = 5 * 419 or 2287 (prime), whose
prime factors of odd exponent are at most two, contradicting the cardinality bound 3.
-/

namespace Aux

theorem small_r (r : Nat) (h : r.Prime) (h7 : 7 ≤ r) (hmod : r % 4 = 3) (hle : r ≤ 14) :
    r = 7 ∨ r = 11 := by
  interval_cases r <;> first | omega | (norm_num at h)

theorem small_s (s : Nat) (h : s.Prime) (h11 : 11 ≤ s) (hmod : s % 8 = 3) (hle : s ≤ 49) :
    s = 11 ∨ s = 19 ∨ s = 43 := by
  interval_cases s <;> first | omega | (norm_num at h)

theorem card2095 :
    ((2095 : Nat).primeFactors.filter fun p => Odd (Nat.factorization 2095 p)).card ≤ 2 := by
  have h5 : Nat.Prime 5 := by norm_num
  have h419 : Nat.Prime 419 := by norm_num
  have hsub : ((2095 : Nat).primeFactors.filter fun p => Odd (Nat.factorization 2095 p))
      ⊆ ({5, 419} : Finset Nat) := by
    intro p hp
    simp only [Finset.mem_filter, Nat.mem_primeFactors] at hp
    obtain ⟨⟨hpv, hpdiv, -⟩, -⟩ := hp
    have hd : p ∣ 5 * 419 := by
      rw [show 5 * 419 = 2095 by norm_num]
      exact hpdiv
    rcases (hpv.dvd_mul).mp hd with h | h
    · exact Finset.mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hpv h5).mp h))
    · exact Finset.mem_insert.mpr
        (Or.inr (Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hpv h419).mp h)))
  have hc := Finset.card_le_card hsub
  have h2 : ({5, 419} : Finset Nat).card = 2 := by decide
  omega

theorem card2287 :
    ((2287 : Nat).primeFactors.filter fun p => Odd (Nat.factorization 2287 p)).card ≤ 1 := by
  have hpr : Nat.Prime 2287 := by norm_num
  have hsub : ((2287 : Nat).primeFactors.filter fun p => Odd (Nat.factorization 2287 p))
      ⊆ ({2287} : Finset Nat) := by
    intro p hp
    simp only [Finset.mem_filter, Nat.mem_primeFactors] at hp
    obtain ⟨⟨hpv, hpdiv, -⟩, -⟩ := hp
    exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hpv hpr).mp hpdiv)
  have hc := Finset.card_le_card hsub
  have h1 : ({2287} : Finset Nat).card = 1 := by decide
  omega

end Aux

theorem OMA.solution :
    OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro u r s j d hu1 hu2 hodd h3 hrp hsp hrne hr7 hs11 hrmod hsmod hj hdmod hfac hphi hsig
    hcard hJ
  have hN : u + 12 ≤ 2412 := by omega
  have hd1 : d = 1 := by
    by_contra hne
    have h5d : 5 ≤ d := by omega
    have hpow11 : 11 ^ 5 ≤ s ^ d :=
      le_trans (Nat.pow_le_pow_right (by norm_num : 0 < 11) h5d)
        (Nat.pow_le_pow_left hs11 d)
    have hle : s ^ d ≤ u + 12 := by
      rw [hfac]
      calc s ^ d = 1 * s ^ d := (one_mul _).symm
        _ ≤ r ^ (2 * j) * s ^ d := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by omega))
    norm_num at hpow11
    omega
  have hj1 : j = 1 := by
    by_contra hne
    have h4 : 4 ≤ 2 * j := by omega
    have hpowr : 7 ^ 4 ≤ r ^ (2 * j) :=
      le_trans (Nat.pow_le_pow_right (by norm_num : 0 < 7) h4)
        (Nat.pow_le_pow_left hr7 (2 * j))
    have hpowd : 11 ≤ s ^ d := by
      have h1 : s ^ 1 ≤ s ^ d := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : s ≤ s ^ d := by simpa using h1
      omega
    have hge : 7 ^ 4 * 11 ≤ u + 12 := by
      rw [hfac]
      exact Nat.mul_le_mul hpowr hpowd
    norm_num at hge
    omega
  have hfac2 : u + 12 = r ^ 2 * s := by
    rw [hj1, hd1] at hfac
    simpa using hfac
  have hmul : r ^ 2 * s ≤ 2412 := by omega
  have hr2le : r ^ 2 ≤ 219 := by
    have h11le : r ^ 2 * 11 ≤ r ^ 2 * s := Nat.mul_le_mul_left _ hs11
    omega
  have hr14 : r ≤ 14 := by
    by_contra hgt
    have h15 : 15 ≤ r := by omega
    have hsq : 15 ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left h15 2
    norm_num at hsq
    omega
  rcases Aux.small_r r hrp hr7 hrmod hr14 with hr | hr
  · rw [hr] at hfac2
    norm_num at hfac2
    have hs25 : 25 ≤ s := by omega
    have hs49 : s ≤ 49 := by omega
    rcases Aux.small_s s hsp hs11 hsmod hs49 with h | h | h
    · omega
    · omega
    · rw [h] at hfac2
      have hu : u = 2095 := by omega
      rw [hu] at hcard
      have hc := Aux.card2095
      omega
  · rw [hr] at hfac2
    norm_num at hfac2
    have hs19 : s ≤ 19 := by omega
    rcases Aux.small_s s hsp hs11 hsmod (by omega) with h | h | h
    · exact hrne (by rw [hr, h])
    · rw [h] at hfac2
      have hu : u = 2287 := by omega
      rw [hu] at hcard
      have hc := Aux.card2287
      omega
    · omega
