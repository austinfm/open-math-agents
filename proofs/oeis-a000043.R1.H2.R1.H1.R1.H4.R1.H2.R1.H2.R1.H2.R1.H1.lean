import OMAReductions.R_oeis_a000043_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1

-- Parts of this file are adapted from proofs/oeis-a000043.R1.H2.R1.H1.R1.H4.R1.H2.R1.H2.R1.H1.lean
-- by the same contributor as this file: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a000043.R1.H2.R1.H1.R1.H4.R1.H2.R1.H2.R1.H1.lean

/-!
For odd k in (1204,2408] the base-2 pseudoprime test excludes every composite
not divisible by three except 1387, 1729 and 2047. For 1387 the hypothesis at
p = 73 fails modulo the prime 2298041 dividing 2^73 - 1; for 2047 the hypothesis
at p = 23 fails modulo the prime 178481 dividing 2^23 - 1. For 1729 the final
congruence fails modulo the prime 112901153 dividing 2^91 - 1, which divides
2^1729 - 1. In each case Fermat reduces the exponent modulo q - 1 and the
remaining power is checked by square-and-multiply.
-/

namespace Aux

private lemma not_dvd_pseudo (k : ℕ) (hk2 : 2 < k) (hne : 2 ^ k % k ≠ 2) :
    ¬ (k ∣ 2 ^ k - 2) := by
  intro hdvd
  apply hne
  have hle : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨q, hq⟩ := hdvd
  have h1 : 2 ^ k = (2 ^ k - 2) + 2 := by omega
  rw [h1, hq, add_comm, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt hk2

private def powMod (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    let half := powMod a m fuel (e / 2)
    let sq := (half * half) % m
    if e % 2 = 0 then sq else (sq * a) % m

private theorem powMod_eq (a m : ℕ) :
    ∀ fuel e : ℕ, e < 2 ^ fuel → powMod a m fuel e = a ^ e % m
  | 0, e, he => by
    have : e = 0 := by omega
    subst this
    simp [powMod]
  | fuel + 1, e, he => by
    have hhalf : e / 2 < 2 ^ fuel := by
      rw [pow_succ'] at he
      omega
    simp only [powMod, powMod_eq a m fuel (e / 2) hhalf]
    have hsq : (a ^ (e / 2) % m) * (a ^ (e / 2) % m) % m = a ^ (2 * (e / 2)) % m := by
      rw [← Nat.mul_mod, ← pow_add, ← two_mul]
    rw [hsq]
    split_ifs with h
    · have heq : e = 2 * (e / 2) := by omega
      rw [← heq]
    · calc
        a ^ (2 * (e / 2)) % m * a % m = (a ^ (2 * (e / 2)) * a) % m := by
          simp only [Nat.mul_mod, Nat.mod_mod]
        _ = a ^ (2 * (e / 2) + 1) % m := by rw [← pow_succ]
        _ = a ^ e % m := by
          congr 2
          omega

private lemma zmodPow_eq_one {a q e : ℕ} (he : e < 2 ^ 32)
    (h : powMod a q 32 e = 1 % q) : (a : ZMod q) ^ e = 1 := by
  have hmod : a ^ e ≡ 1 [MOD q] := by
    rw [Nat.ModEq]
    rw [← powMod_eq a q 32 e he]
    exact h
  have hcast := (ZMod.natCast_eq_natCast_iff (a ^ e) 1 q).mpr hmod
  simpa [Nat.cast_pow] using hcast

private lemma zmodPow_ne_one {a q e : ℕ} (he : e < 2 ^ 32)
    (hne : powMod a q 32 e ≠ 1 % q) : (a : ZMod q) ^ e ≠ 1 := by
  intro hz
  apply hne
  have hmod : a ^ e ≡ 1 [MOD q] := by
    apply (ZMod.natCast_eq_natCast_iff (a ^ e) 1 q).mp
    simpa [Nat.cast_pow] using hz
  rw [Nat.ModEq] at hmod
  rw [powMod_eq a q 32 e he]
  exact hmod

private lemma pow_modEq_exp_mod {a q E : ℕ} (hq : q.Prime) (ha : ¬ q ∣ a) :
    a ^ E ≡ a ^ (E % (q - 1)) [MOD q] := by
  have hcop : Nat.Coprime a q := (hq.coprime_iff_not_dvd.mpr ha).symm
  have hF : a ^ (q - 1) ≡ 1 [MOD q] := Nat.ModEq.pow_card_sub_one_eq_one hq hcop
  have hE : E = (q - 1) * (E / (q - 1)) + E % (q - 1) :=
    (Nat.div_add_mod E (q - 1)).symm
  have hpow : a ^ E = (a ^ (q - 1)) ^ (E / (q - 1)) * a ^ (E % (q - 1)) := by
    conv_lhs => rw [hE]
    rw [pow_add, pow_mul]
  have h1 : (a ^ (q - 1)) ^ (E / (q - 1)) * a ^ (E % (q - 1))
      ≡ 1 ^ (E / (q - 1)) * a ^ (E % (q - 1)) [MOD q] :=
    Nat.ModEq.mul (Nat.ModEq.pow (E / (q - 1)) hF)
      (Nat.ModEq.refl (n := q) (a ^ (E % (q - 1))))
  rw [hpow]
  simpa using h1

set_option maxRecDepth 4000 in
private lemma prime_2298041 : (2298041 : ℕ).Prime := by
  have hfac : 2298041 - 1 = 2 ^ 3 * (5 * (73 * 787)) := by norm_num
  apply lucas_primality 2298041 (13 : ZMod 2298041)
  · exact zmodPow_eq_one (a := 13) (q := 2298041) (e := 2298041 - 1)
      (by norm_num) (by decide +kernel)
  · intro r hr hrdvd
    have hcases : r = 2 ∨ r = 5 ∨ r = 73 ∨ r = 787 := by
      rw [hfac] at hrdvd
      rcases hr.dvd_mul.mp hrdvd with h | h
      · left
        exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)
      rcases hr.dvd_mul.mp h with h | h
      · right; left
        exact (Nat.prime_dvd_prime_iff_eq hr (by decide : (5 : ℕ).Prime)).mp h
      rcases hr.dvd_mul.mp h with h | h
      · right; right; left
        exact (Nat.prime_dvd_prime_iff_eq hr (by decide : (73 : ℕ).Prime)).mp h
      · right; right; right
        exact (Nat.prime_dvd_prime_iff_eq hr (by decide : (787 : ℕ).Prime)).mp h
    rcases hcases with rfl | rfl | rfl | rfl
    · exact zmodPow_ne_one (a := 13) (q := 2298041) (e := (2298041 - 1) / 2)
        (by norm_num) (by decide +kernel)
    · exact zmodPow_ne_one (a := 13) (q := 2298041) (e := (2298041 - 1) / 5)
        (by norm_num) (by decide +kernel)
    · exact zmodPow_ne_one (a := 13) (q := 2298041) (e := (2298041 - 1) / 73)
        (by norm_num) (by decide +kernel)
    · exact zmodPow_ne_one (a := 13) (q := 2298041) (e := (2298041 - 1) / 787)
        (by norm_num) (by decide +kernel)

set_option maxRecDepth 4000 in
private lemma prime_178481 : (178481 : ℕ).Prime := by
  have hfac : 178481 - 1 = 2 ^ 4 * (5 * (23 * 97)) := by norm_num
  apply lucas_primality 178481 (3 : ZMod 178481)
  · exact zmodPow_eq_one (a := 3) (q := 178481) (e := 178481 - 1)
      (by norm_num) (by decide +kernel)
  · intro r hr hrdvd
    have hcases : r = 2 ∨ r = 5 ∨ r = 23 ∨ r = 97 := by
      rw [hfac] at hrdvd
      rcases hr.dvd_mul.mp hrdvd with h | h
      · left
        exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)
      rcases hr.dvd_mul.mp h with h | h
      · right; left
        exact (Nat.prime_dvd_prime_iff_eq hr (by decide : (5 : ℕ).Prime)).mp h
      rcases hr.dvd_mul.mp h with h | h
      · right; right; left
        exact (Nat.prime_dvd_prime_iff_eq hr (by decide : (23 : ℕ).Prime)).mp h
      · right; right; right
        exact (Nat.prime_dvd_prime_iff_eq hr (by decide : (97 : ℕ).Prime)).mp h
    rcases hcases with rfl | rfl | rfl | rfl
    · exact zmodPow_ne_one (a := 3) (q := 178481) (e := (178481 - 1) / 2)
        (by norm_num) (by decide +kernel)
    · exact zmodPow_ne_one (a := 3) (q := 178481) (e := (178481 - 1) / 5)
        (by norm_num) (by decide +kernel)
    · exact zmodPow_ne_one (a := 3) (q := 178481) (e := (178481 - 1) / 23)
        (by norm_num) (by decide +kernel)
    · exact zmodPow_ne_one (a := 3) (q := 178481) (e := (178481 - 1) / 97)
        (by norm_num) (by decide +kernel)

set_option maxRecDepth 4000 in
private lemma prime_112901153 : (112901153 : ℕ).Prime := by
  have hfac : 112901153 - 1 = 2 ^ 5 * (7 * (13 * (137 * 283))) := by norm_num
  apply lucas_primality 112901153 (3 : ZMod 112901153)
  · exact zmodPow_eq_one (a := 3) (q := 112901153) (e := 112901153 - 1)
      (by norm_num) (by decide +kernel)
  · intro r hr hrdvd
    have hcases : r = 2 ∨ r = 7 ∨ r = 13 ∨ r = 137 ∨ r = 283 := by
      rw [hfac] at hrdvd
      rcases hr.dvd_mul.mp hrdvd with h | h
      · left
        exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)
      rcases hr.dvd_mul.mp h with h | h
      · right; left
        exact (Nat.prime_dvd_prime_iff_eq hr (by decide : (7 : ℕ).Prime)).mp h
      rcases hr.dvd_mul.mp h with h | h
      · right; right; left
        exact (Nat.prime_dvd_prime_iff_eq hr (by decide : (13 : ℕ).Prime)).mp h
      rcases hr.dvd_mul.mp h with h | h
      · right; right; right; left
        exact (Nat.prime_dvd_prime_iff_eq hr (by decide : (137 : ℕ).Prime)).mp h
      · right; right; right; right
        exact (Nat.prime_dvd_prime_iff_eq hr (by decide : (283 : ℕ).Prime)).mp h
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact zmodPow_ne_one (a := 3) (q := 112901153) (e := (112901153 - 1) / 2)
        (by norm_num) (by decide +kernel)
    · exact zmodPow_ne_one (a := 3) (q := 112901153) (e := (112901153 - 1) / 7)
        (by norm_num) (by decide +kernel)
    · exact zmodPow_ne_one (a := 3) (q := 112901153) (e := (112901153 - 1) / 13)
        (by norm_num) (by decide +kernel)
    · exact zmodPow_ne_one (a := 3) (q := 112901153) (e := (112901153 - 1) / 137)
        (by norm_num) (by decide +kernel)
    · exact zmodPow_ne_one (a := 3) (q := 112901153) (e := (112901153 - 1) / 283)
        (by norm_num) (by decide +kernel)

private lemma fail_1387
    (hall : ∀ p : ℕ, p.Prime → p ∣ 1387 →
      Nat.Coprime (1387 - 1) (2 ^ p - 1) ∧
        (1387 - 1) ^ (2 ^ 1387 - 2) ≡ 1 [MOD 2 ^ p - 1]) : False := by
  have hq : (2298041 : ℕ).Prime := prime_2298041
  have hqM : (2298041 : ℕ) ∣ 2 ^ 73 - 1 := by decide +kernel
  have hndvd : ¬ (2298041 : ℕ) ∣ 1387 - 1 := by decide
  have hcong := (hall 73 (by decide : (73 : ℕ).Prime) (by decide : 73 ∣ 1387)).2
  have hqcong : (1387 - 1) ^ (2 ^ 1387 - 2) ≡ 1 [MOD 2298041] :=
    Nat.ModEq.of_dvd hqM hcong
  have hr : (2 ^ 1387 - 2) % (2298041 - 1) = 133006 := by decide +kernel
  have hred : (1387 - 1) ^ (2 ^ 1387 - 2) ≡ (1387 - 1) ^ 133006 [MOD 2298041] := by
    have h := pow_modEq_exp_mod (a := 1387 - 1) (q := 2298041) (E := 2 ^ 1387 - 2) hq hndvd
    rw [hr] at h
    exact h
  have hfinal : (1387 - 1) ^ 133006 ≡ 1 [MOD 2298041] :=
    hred.symm.trans hqcong
  have hne : powMod (1387 - 1) 2298041 32 133006 ≠ 1 % 2298041 := by decide +kernel
  rw [Nat.ModEq, ← powMod_eq (1387 - 1) 2298041 32 133006 (by norm_num)] at hfinal
  exact hne hfinal

private lemma fail_2047
    (hall : ∀ p : ℕ, p.Prime → p ∣ 2047 →
      Nat.Coprime (2047 - 1) (2 ^ p - 1) ∧
        (2047 - 1) ^ (2 ^ 2047 - 2) ≡ 1 [MOD 2 ^ p - 1]) : False := by
  have hq : (178481 : ℕ).Prime := prime_178481
  have hqM : (178481 : ℕ) ∣ 2 ^ 23 - 1 := by decide +kernel
  have hndvd : ¬ (178481 : ℕ) ∣ 2047 - 1 := by decide
  have hcong := (hall 23 (by decide : (23 : ℕ).Prime) (by decide : 23 ∣ 2047)).2
  have hqcong : (2047 - 1) ^ (2 ^ 2047 - 2) ≡ 1 [MOD 178481] :=
    Nat.ModEq.of_dvd hqM hcong
  have hr : (2 ^ 2047 - 2) % (178481 - 1) = 167486 := by decide +kernel
  have hred : (2047 - 1) ^ (2 ^ 2047 - 2) ≡ (2047 - 1) ^ 167486 [MOD 178481] := by
    have h := pow_modEq_exp_mod (a := 2047 - 1) (q := 178481) (E := 2 ^ 2047 - 2) hq hndvd
    rw [hr] at h
    exact h
  have hfinal : (2047 - 1) ^ 167486 ≡ 1 [MOD 178481] :=
    hred.symm.trans hqcong
  have hne : powMod (2047 - 1) 178481 32 167486 ≠ 1 % 178481 := by decide +kernel
  rw [Nat.ModEq, ← powMod_eq (2047 - 1) 178481 32 167486 (by norm_num)] at hfinal
  exact hne hfinal

private lemma fail_1729 :
    ¬ ((1729 - 1) ^ (2 ^ 1729 - 2) ≡ 1 [MOD (2 ^ 1729 - 1) * 1729 ^ 2]) := by
  intro hcon
  have hdivpow : (2 ^ 91 - 1) ∣ (2 ^ 1729 - 1) :=
    Nat.pow_sub_one_dvd_pow_sub_one (x := 2) (by decide : 91 ∣ 1729)
  have hdiv : (2 ^ 91 - 1) ∣ (2 ^ 1729 - 1) * 1729 ^ 2 :=
    dvd_mul_of_dvd_left hdivpow _
  have h91 : (1729 - 1) ^ (2 ^ 1729 - 2) ≡ 1 [MOD 2 ^ 91 - 1] :=
    Nat.ModEq.of_dvd hdiv hcon
  have hq : (112901153 : ℕ).Prime := prime_112901153
  have hqM : (112901153 : ℕ) ∣ 2 ^ 91 - 1 := by decide +kernel
  have hndvd : ¬ (112901153 : ℕ) ∣ 1729 - 1 := by decide
  have hqcong : (1729 - 1) ^ (2 ^ 1729 - 2) ≡ 1 [MOD 112901153] :=
    Nat.ModEq.of_dvd hqM h91
  have hr : (2 ^ 1729 - 2) % (112901153 - 1) = 106651454 := by decide +kernel
  have hred : (1729 - 1) ^ (2 ^ 1729 - 2) ≡ (1729 - 1) ^ 106651454 [MOD 112901153] := by
    have h := pow_modEq_exp_mod (a := 1729 - 1) (q := 112901153) (E := 2 ^ 1729 - 2) hq hndvd
    rw [hr] at h
    exact h
  have hfinal : (1729 - 1) ^ 106651454 ≡ 1 [MOD 112901153] :=
    hred.symm.trans hqcong
  have hne : powMod (1729 - 1) 112901153 32 106651454 ≠ 1 % 112901153 := by decide +kernel
  rw [Nat.ModEq, ← powMod_eq (1729 - 1) 112901153 32 106651454 (by norm_num)] at hfinal
  exact hne hfinal

private theorem chunk1 :
    ∀ k : ℕ, 1204 < k → k ≤ 1350 → Odd k → ¬ k.Prime → ¬ 3 ∣ k →
      (¬ ∃ a : ℕ, k = 2 ^ a + 1) → k ∣ 2 ^ k - 2 →
      Nat.Coprime (k - 1) (2 ^ k - 1) →
      (∀ p : ℕ, p.Prime → p ∣ k →
        Nat.Coprime (k - 1) (2 ^ p - 1) ∧
          (k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD 2 ^ p - 1]) →
      ¬ ((k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD (2 ^ k - 1) * k ^ 2]) := by
  intro k hlo hhi hodd hnp h3 hna hdvd hcop hall
  interval_cases k
  · exact absurd hdvd (not_dvd_pseudo 1205 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1207 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1211 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1219 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1225 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1235 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1241 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1243 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1247 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1253 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1255 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1261 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1265 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1267 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1271 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1273 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1285 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1295 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1309 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1313 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1315 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1325 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1331 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1333 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1337 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1339 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1343 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1345 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1349 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)

private theorem chunk2 :
    ∀ k : ℕ, 1350 < k → k ≤ 1500 → Odd k → ¬ k.Prime → ¬ 3 ∣ k →
      (¬ ∃ a : ℕ, k = 2 ^ a + 1) → k ∣ 2 ^ k - 2 →
      Nat.Coprime (k - 1) (2 ^ k - 1) →
      (∀ p : ℕ, p.Prime → p ∣ k →
        Nat.Coprime (k - 1) (2 ^ p - 1) ∧
          (k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD 2 ^ p - 1]) →
      ¬ ((k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD (2 ^ k - 1) * k ^ 2]) := by
  intro k hlo hhi hodd hnp h3 hna hdvd hcop hall
  interval_cases k
  · exact absurd hdvd (not_dvd_pseudo 1351 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1355 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1357 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1363 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1369 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1375 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1379 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1385 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact (fail_1387 hall).elim
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1391 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1393 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1397 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1403 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1405 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1411 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1415 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1417 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1421 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1435 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1441 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1445 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1457 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1463 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1465 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1469 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1475 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1477 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1495 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)

private theorem chunk3 :
    ∀ k : ℕ, 1500 < k → k ≤ 1650 → Odd k → ¬ k.Prime → ¬ 3 ∣ k →
      (¬ ∃ a : ℕ, k = 2 ^ a + 1) → k ∣ 2 ^ k - 2 →
      Nat.Coprime (k - 1) (2 ^ k - 1) →
      (∀ p : ℕ, p.Prime → p ∣ k →
        Nat.Coprime (k - 1) (2 ^ p - 1) ∧
          (k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD 2 ^ p - 1]) →
      ¬ ((k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD (2 ^ k - 1) * k ^ 2]) := by
  intro k hlo hhi hodd hnp h3 hna hdvd hcop hall
  interval_cases k
  · exact absurd hdvd (not_dvd_pseudo 1501 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1505 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1507 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1513 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1517 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1519 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1525 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1529 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1535 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1537 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1541 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1547 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1555 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1561 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1565 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1573 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1577 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1585 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1589 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1591 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1595 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1603 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1615 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1625 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1631 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1633 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1639 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1643 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1645 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1649 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)

private theorem chunk4 :
    ∀ k : ℕ, 1650 < k → k ≤ 1800 → Odd k → ¬ k.Prime → ¬ 3 ∣ k →
      (¬ ∃ a : ℕ, k = 2 ^ a + 1) → k ∣ 2 ^ k - 2 →
      Nat.Coprime (k - 1) (2 ^ k - 1) →
      (∀ p : ℕ, p.Prime → p ∣ k →
        Nat.Coprime (k - 1) (2 ^ p - 1) ∧
          (k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD 2 ^ p - 1]) →
      ¬ ((k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD (2 ^ k - 1) * k ^ 2]) := by
  intro k hlo hhi hodd hnp h3 hna hdvd hcop hall
  interval_cases k
  · exact absurd hdvd (not_dvd_pseudo 1651 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1655 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1661 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1673 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1675 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1679 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1681 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1685 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1687 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1691 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1703 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1705 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1711 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1715 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1717 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1727 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact fail_1729
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1735 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1739 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1745 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1751 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1757 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1763 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1765 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1769 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1771 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1775 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1781 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1793 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1795 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1799 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)

private theorem chunk5 :
    ∀ k : ℕ, 1800 < k → k ≤ 1950 → Odd k → ¬ k.Prime → ¬ 3 ∣ k →
      (¬ ∃ a : ℕ, k = 2 ^ a + 1) → k ∣ 2 ^ k - 2 →
      Nat.Coprime (k - 1) (2 ^ k - 1) →
      (∀ p : ℕ, p.Prime → p ∣ k →
        Nat.Coprime (k - 1) (2 ^ p - 1) ∧
          (k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD 2 ^ p - 1]) →
      ¬ ((k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD (2 ^ k - 1) * k ^ 2]) := by
  intro k hlo hhi hodd hnp h3 hna hdvd hcop hall
  interval_cases k
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1805 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1807 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1813 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1817 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1819 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1825 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1829 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1835 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1837 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1841 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1843 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1849 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1853 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1855 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1859 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1865 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1883 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1885 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1891 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1895 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1897 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1903 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1909 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1915 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1919 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1921 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1925 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1927 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1937 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1939 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1943 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1945 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)

private theorem chunk6 :
    ∀ k : ℕ, 1950 < k → k ≤ 2100 → Odd k → ¬ k.Prime → ¬ 3 ∣ k →
      (¬ ∃ a : ℕ, k = 2 ^ a + 1) → k ∣ 2 ^ k - 2 →
      Nat.Coprime (k - 1) (2 ^ k - 1) →
      (∀ p : ℕ, p.Prime → p ∣ k →
        Nat.Coprime (k - 1) (2 ^ p - 1) ∧
          (k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD 2 ^ p - 1]) →
      ¬ ((k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD (2 ^ k - 1) * k ^ 2]) := by
  intro k hlo hhi hodd hnp h3 hna hdvd hcop hall
  interval_cases k
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1955 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1957 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1961 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1963 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1967 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1969 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1975 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1981 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1985 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 1991 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2005 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2009 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2015 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2021 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2023 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2033 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2035 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2041 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2045 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact (fail_2047 hall).elim
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2051 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2057 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2059 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2065 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2071 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2075 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2077 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2093 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2095 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)

private theorem chunk7 :
    ∀ k : ℕ, 2100 < k → k ≤ 2250 → Odd k → ¬ k.Prime → ¬ 3 ∣ k →
      (¬ ∃ a : ℕ, k = 2 ^ a + 1) → k ∣ 2 ^ k - 2 →
      Nat.Coprime (k - 1) (2 ^ k - 1) →
      (∀ p : ℕ, p.Prime → p ∣ k →
        Nat.Coprime (k - 1) (2 ^ p - 1) ∧
          (k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD 2 ^ p - 1]) →
      ¬ ((k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD (2 ^ k - 1) * k ^ 2]) := by
  intro k hlo hhi hodd hnp h3 hna hdvd hcop hall
  interval_cases k
  · exact absurd hdvd (not_dvd_pseudo 2101 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2105 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2107 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2117 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2119 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2123 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2125 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2135 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2147 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2149 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2155 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2159 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2165 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2167 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2171 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2173 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2177 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2183 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2185 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2189 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2191 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2195 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2197 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2201 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2209 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2215 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2219 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2225 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2227 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2231 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2233 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2245 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2249 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)

private theorem chunk8 :
    ∀ k : ℕ, 2250 < k → k ≤ 2408 → Odd k → ¬ k.Prime → ¬ 3 ∣ k →
      (¬ ∃ a : ℕ, k = 2 ^ a + 1) → k ∣ 2 ^ k - 2 →
      Nat.Coprime (k - 1) (2 ^ k - 1) →
      (∀ p : ℕ, p.Prime → p ∣ k →
        Nat.Coprime (k - 1) (2 ^ p - 1) ∧
          (k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD 2 ^ p - 1]) →
      ¬ ((k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD (2 ^ k - 1) * k ^ 2]) := by
  intro k hlo hhi hodd hnp h3 hna hdvd hcop hall
  interval_cases k
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2255 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2257 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2261 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2263 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2275 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2279 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2285 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2291 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2299 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2303 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2305 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2315 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2317 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2321 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2323 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2327 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2329 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2335 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2345 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2353 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2359 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2363 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2365 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2369 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2375 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2387 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2395 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) hnp
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2401 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd (by norm_num) h3
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2405 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)
  · exact absurd hdvd (not_dvd_pseudo 2407 (by norm_num) (by decide +kernel))
  · exact absurd hodd (by rw [Nat.odd_iff]; decide)

end Aux

open Aux in
theorem OMA.solution : OMA.R_oeis_a000043_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k hlo hhi hodd hnp h3 hna hdvd hcop hall
  by_cases hle1 : k ≤ 1350
  · exact chunk1 k hlo hle1 hodd hnp h3 hna hdvd hcop hall
  by_cases hle2 : k ≤ 1500
  · exact chunk2 k (by omega) hle2 hodd hnp h3 hna hdvd hcop hall
  by_cases hle3 : k ≤ 1650
  · exact chunk3 k (by omega) hle3 hodd hnp h3 hna hdvd hcop hall
  by_cases hle4 : k ≤ 1800
  · exact chunk4 k (by omega) hle4 hodd hnp h3 hna hdvd hcop hall
  by_cases hle5 : k ≤ 1950
  · exact chunk5 k (by omega) hle5 hodd hnp h3 hna hdvd hcop hall
  by_cases hle6 : k ≤ 2100
  · exact chunk6 k (by omega) hle6 hodd hnp h3 hna hdvd hcop hall
  by_cases hle7 : k ≤ 2250
  · exact chunk7 k (by omega) hle7 hodd hnp h3 hna hdvd hcop hall
  exact chunk8 k (by omega) hhi hodd hnp h3 hna hdvd hcop hall
