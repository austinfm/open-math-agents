import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Suppose (a^k + b^k)/(a + b) = t^k.  Since k is odd, (a + b) divides a^k + b^k, so
a^k + b^k = (a + b) * t^k = (s * t)^k (as a + b = s^k).  Put c = s * t; then b < c.

The hypothesis ruling out a prime q with no two nonzero q-th powers summing to -1 and no
q-th power equal to k excludes k = 5 (take q = 11, where fifth powers are 0, 1, -1) and
k = 11 (take q = 23, where eleventh powers are 0, 1, -1).  So k >= 13, and then s >= 2
gives a + b = s^k >= 2^13, hence b >= 8192 - 2400 = 5792.

Write c^k = b^k + a^k.  Since c > b, (b + 1)^k <= c^k, while
(b + 1)^k >= (b + 1) * b^(k - 1) = b^k + b^(k - 1); so a^k >= b^(k - 1).
But a <= 2400 gives a^k <= 2400^k, while b >= 5792 and k >= 13 give
2400^k = 2400^13 * 2400^(k-13) < 5792^12 * 2400^(k-13) <= 5792^12 * 5792^(k-13) = 5792^(k-1) <= b^(k-1).
Contradiction.
-/

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a b k r s t ha1201 ha2400 ha0 hb0 hcop hkp hodd hk7 hk3 hr hkab hs hsr ht2 hkab2 hnex heq
  have hkcase : k = 5 ∨ k = 11 ∨ 13 ≤ k := by
    rcases hodd with ⟨m, hm⟩
    by_cases h5 : k = 5
    · exact Or.inl h5
    by_cases h11 : k = 11
    · exact Or.inr (Or.inl h11)
    right
    right
    have hkge2 := hkp.two_le
    by_contra hlt
    have hk12 : k < 13 := Nat.lt_of_not_ge hlt
    have h6 : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by
      omega
    rcases h6 with hk | hk | hk | hk | hk | hk | hk | hk | hk | hk
    · exact absurd hk hk3
    · omega
    · exact absurd hk h5
    · omega
    · exact absurd hk hk7
    · omega
    · subst hk; exact absurd hkp (by decide)
    · omega
    · exact absurd hk h11
    · omega
  rcases hkcase with hk5 | hk11 | hk13
  · subst hk5
    exact hnex ⟨11, by norm_num, by decide, by decide⟩
  · subst hk11
    exact hnex ⟨23, by norm_num, by decide, by decide⟩
  · rw [hsr] at hs heq
    have hdvd : a + b ∣ a ^ k + b ^ k := hodd.nat_add_dvd_pow_add_pow a b
    have hmul : (a + b) * t ^ k = a ^ k + b ^ k := by
      rw [← heq]
      exact Nat.mul_div_cancel' hdvd
    set c := s * t with hc
    have hceq : c ^ k = a ^ k + b ^ k := by
      rw [hc, mul_pow, ← hs, hmul]
    have hak_pos : 0 < a ^ k := pow_pos ha0 k
    have hck_gt : b ^ k < c ^ k := by
      rw [hceq]; omega
    have hbc : b < c := by
      by_contra h
      have hle : c ≤ b := Nat.le_of_not_lt h
      have hk_le : c ^ k ≤ b ^ k := Nat.pow_le_pow_left hle k
      omega
    have hs2 : 2 ≤ s := by
      by_contra h
      have hle1 : s ≤ 1 := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge h)
      have h1 : s ^ k ≤ 1 := by
        calc s ^ k ≤ 1 ^ k := Nat.pow_le_pow_left hle1 k
          _ = 1 := one_pow k
      omega
    have hb5792 : 5792 ≤ b := by
      have h2k : 2 ^ k ≤ s ^ k := Nat.pow_le_pow_left hs2 k
      have h8192 : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk13
      omega
    have hk1 : 1 ≤ k := by omega
    have hpowb : b ^ (k - 1) ≤ c ^ (k - 1) := Nat.pow_le_pow_left hbc.le (k - 1)
    have hprod : (b + 1) * b ^ (k - 1) ≤ c * c ^ (k - 1) :=
      Nat.mul_le_mul hbc hpowb
    have hcleft : (b + 1) * b ^ (k - 1) = b ^ k + b ^ (k - 1) := by
      rw [add_mul, one_mul, mul_comm b (b ^ (k - 1)), ← pow_succ, Nat.sub_add_cancel hk1]
    have hcright : c * c ^ (k - 1) = c ^ k := by
      rw [mul_comm c (c ^ (k - 1)), ← pow_succ, Nat.sub_add_cancel hk1]
    have hck_ge : b ^ k + b ^ (k - 1) ≤ c ^ k := by omega
    have ha_ge : b ^ (k - 1) ≤ a ^ k := by omega
    have ha_le : a ^ k ≤ 2400 ^ k := Nat.pow_le_pow_left ha2400 k
    have hAlt : 2400 ^ k < b ^ (k - 1) := by
      have hpow_b : 5792 ^ (k - 1) ≤ b ^ (k - 1) := Nat.pow_le_pow_left hb5792 (k - 1)
      have hbase : 2400 ^ k < 5792 ^ (k - 1) := by
        have h13 : 2400 ^ 13 < 5792 ^ 12 := by norm_num
        have h2 : 2400 ^ (k - 13) ≤ 5792 ^ (k - 13) :=
          Nat.pow_le_pow_left (by norm_num) (k - 13)
        calc 2400 ^ k = 2400 ^ 13 * 2400 ^ (k - 13) := by
              rw [← pow_add]; congr 1; omega
          _ < 5792 ^ 12 * 2400 ^ (k - 13) :=
              Nat.mul_lt_mul_of_pos_right h13 (pow_pos (by norm_num) (k - 13))
          _ ≤ 5792 ^ 12 * 5792 ^ (k - 13) := by
              apply Nat.mul_le_mul_left
              exact h2
          _ = 5792 ^ (k - 1) := by
              rw [← pow_add]; congr 1; omega
      exact lt_of_lt_of_le hbase hpow_b
    omega
