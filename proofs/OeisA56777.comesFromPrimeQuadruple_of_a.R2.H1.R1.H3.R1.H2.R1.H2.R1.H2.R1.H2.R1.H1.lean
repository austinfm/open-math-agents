import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
On `1200 < n ≤ 2400`: if `n = p ^ a * q` with `p < q` primes both `3 mod 4` and `a ≥ 3`, then
`p = 3` (else `n ≥ 7 ^ 3 * 11 > 2400`), `a ≤ 5` (else `n ≥ 3 ^ 6 * 7 > 2400`) and `q ≤ 88`.
As `q` is odd, it lies in `45..88` (`a = 3`), `15..29` (`a = 4`) or `5..9` (`a = 5`); in each
range a finite check shows that the three prime-factor conditions on `n` and `n + 12` fail
together. The remaining hypotheses are not needed.
-/

namespace Aux

set_option maxRecDepth 4000 in
private lemma check3 : ∀ j : Fin 22,
    ¬ (3 ≤ (3 ^ 3 * (45 + 2 * j.val) + 12).primeFactors.card ∧
       4 ≤ (3 ^ 3 * (45 + 2 * j.val) + 12).primeFactorsList.length ∧
       (5 ≤ (3 ^ 3 * (45 + 2 * j.val)).primeFactorsList.length ∨
        5 ≤ (3 ^ 3 * (45 + 2 * j.val) + 12).primeFactorsList.length)) := by
  decide +kernel

set_option maxRecDepth 4000 in
private lemma check4 : ∀ j : Fin 8,
    ¬ (3 ≤ (3 ^ 4 * (15 + 2 * j.val) + 12).primeFactors.card ∧
       4 ≤ (3 ^ 4 * (15 + 2 * j.val) + 12).primeFactorsList.length ∧
       (5 ≤ (3 ^ 4 * (15 + 2 * j.val)).primeFactorsList.length ∨
        5 ≤ (3 ^ 4 * (15 + 2 * j.val) + 12).primeFactorsList.length)) := by
  decide +kernel

set_option maxRecDepth 4000 in
private lemma check5 : ∀ j : Fin 3,
    ¬ (3 ≤ (3 ^ 5 * (5 + 2 * j.val) + 12).primeFactors.card ∧
       4 ≤ (3 ^ 5 * (5 + 2 * j.val) + 12).primeFactorsList.length ∧
       (5 ≤ (3 ^ 5 * (5 + 2 * j.val)).primeFactorsList.length ∨
        5 ≤ (3 ^ 5 * (5 + 2 * j.val) + 12).primeFactorsList.length)) := by
  decide +kernel

end Aux

theorem OMA.solution :
    OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n p q a hlo hhi hodd hA hcard hlen hdisj h8 hphi hodd1 hp hq hpq hp4 hq4 ha hn
  have hpa : p ^ 3 ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha
  have hp3 : p = 3 := by
    by_contra hne
    have hp7 : 7 ≤ p := by omega
    have hq11 : 11 ≤ q := by omega
    have hmul : 7 ^ 3 * 11 ≤ p ^ a * q :=
      Nat.mul_le_mul ((Nat.pow_le_pow_left hp7 3).trans hpa) hq11
    have hnum : 7 ^ 3 * 11 = 3773 := by norm_num
    rw [hnum] at hmul
    omega
  subst hp3
  have hq7 : 7 ≤ q := by omega
  have ha5 : a ≤ 5 := by
    by_contra hgt
    have ha6 : 6 ≤ a := by omega
    have hpow : 3 ^ 6 ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) ha6
    have hmul : 3 ^ 6 * 7 ≤ 3 ^ a * q := Nat.mul_le_mul hpow hq7
    have hnum : 3 ^ 6 * 7 = 5103 := by norm_num
    rw [hnum] at hmul
    omega
  have hq88 : q ≤ 88 := by
    have hpow : 3 ^ 3 ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    have hmul : 3 ^ 3 * q ≤ 3 ^ a * q := Nat.mul_le_mul_right q hpow
    have hnum : 3 ^ 3 = 27 := by norm_num
    rw [hnum] at hmul
    omega
  have hqodd : q % 2 = 1 := by omega
  interval_cases a
  · rw [hn] at hcard hlen hdisj
    have hn27 : n = 27 * q := by rw [hn]; norm_num
    have h45 : 45 ≤ q := by omega
    have hi : (q - 45) / 2 < 22 := by omega
    have hqeq : q = 45 + 2 * ((q - 45) / 2) := by omega
    have hc := Aux.check3 ⟨(q - 45) / 2, hi⟩
    rw [hqeq] at hcard hlen hdisj
    exact hc ⟨hcard, hlen, hdisj⟩
  · rw [hn] at hcard hlen hdisj
    have hn81 : n = 81 * q := by rw [hn]; norm_num
    have h15 : 15 ≤ q := by omega
    have hi : (q - 15) / 2 < 8 := by omega
    have hqeq : q = 15 + 2 * ((q - 15) / 2) := by omega
    have hc := Aux.check4 ⟨(q - 15) / 2, hi⟩
    rw [hqeq] at hcard hlen hdisj
    exact hc ⟨hcard, hlen, hdisj⟩
  · rw [hn] at hcard hlen hdisj
    have hn243 : n = 243 * q := by rw [hn]; norm_num
    have h5 : 5 ≤ q := by omega
    have hi : (q - 5) / 2 < 3 := by omega
    have hqeq : q = 5 + 2 * ((q - 5) / 2) := by omega
    have hc := Aux.check5 ⟨(q - 5) / 2, hi⟩
    rw [hqeq] at hcard hlen hdisj
    exact hc ⟨hcard, hlen, hdisj⟩
