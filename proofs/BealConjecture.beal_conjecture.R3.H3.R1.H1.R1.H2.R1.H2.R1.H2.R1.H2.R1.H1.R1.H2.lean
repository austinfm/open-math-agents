import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Tactic

/-!
The hypotheses forbid the existence of a prime q with the two kth-power residue properties.
Taking q = 11 excludes k = 5 and q = 23 excludes k = 11, because for odd prime q = 2k + 1
every nonzero kth power is 1 or -1. Together with k prime and k different from 3 and 7 we get
k >= 13. If the quotient equalled t^k, then oddness of k would make a^k + b^k divisible by
a + b, so the equality would give a^k + b^k = (s*t)^k with s*t > b. Convexity then gives
k * b^(k-1) <= a^k, while a + b = s^k forces b >= 2^k - 1200 > 2400 >= 2a, which yields
k * 2^(k-1) * a^(k-1) <= a^k and hence a > k * 2^(k-1) > 1200, a contradiction.
-/

namespace Aux

lemma pow_eq_pm_one {q n : ℕ} [Fact q.Prime] (hq : q = 2 * n + 1)
    (x : ZMod q) (hx : x ^ n ≠ 0) : x ^ n = 1 ∨ x ^ n = -1 := by
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  have hn1 : 1 ≤ n := by omega
  have hx0 : x ≠ 0 := by
    intro hz
    apply hx
    rw [hz]
    exact zero_pow (by omega : n ≠ 0)
  have h2 : (x ^ n) ^ 2 = 1 := by
    rw [← pow_mul, show n * 2 = q - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hx0
  have hfac : (x ^ n - 1) * (x ^ n + 1) = 0 := by
    have hring : (x ^ n - 1) * (x ^ n + 1) = (x ^ n) ^ 2 - 1 := by ring
    rw [hring, h2, sub_self]
  rcases mul_eq_zero.mp hfac with h | h
  · left
    exact sub_eq_zero.mp h
  · right
    exact eq_neg_iff_add_eq_zero.mpr h

lemma witness_of_factor {q n c : ℕ} [Fact q.Prime] (hq : q = 2 * n + 1)
    (hc0 : (c : ZMod q) ≠ 0) (hc1 : (c : ZMod q) ≠ 1) (hcm1 : (c : ZMod q) ≠ -1)
    (h2 : (2 : ZMod q) ≠ 1) (h2m1 : (2 : ZMod q) ≠ -1) :
    (∀ x y : ZMod q, x ^ n ≠ 0 → y ^ n ≠ 0 → x ^ n + 1 ≠ y ^ n) ∧
      (∀ x : ZMod q, x ^ n ≠ (c : ZMod q)) := by
  constructor
  · intro x y hx hy hxy
    rcases pow_eq_pm_one hq x hx with hx' | hx' <;>
      rcases pow_eq_pm_one hq y hy with hy' | hy'
    · rw [hx', hy'] at hxy
      ring_nf at hxy
      exact h2 hxy
    · rw [hx', hy'] at hxy
      ring_nf at hxy
      exact h2m1 hxy
    · rw [hx', hy'] at hxy
      ring_nf at hxy
      exact one_ne_zero hxy.symm
    · rw [hx', hy'] at hxy
      ring_nf at hxy
      exact (neg_ne_zero.mpr one_ne_zero) hxy.symm
  · intro x
    by_cases hx0 : x ^ n = 0
    · rw [hx0]
      exact Ne.symm hc0
    · rcases pow_eq_pm_one hq x hx0 with hx' | hx'
      · rw [hx']
        exact Ne.symm hc1
      · rw [hx']
        exact Ne.symm hcm1

lemma linear_pow_le (b d n : ℕ) (hn : 1 ≤ n) :
    n * b ^ (n - 1) * d ≤ (b + d) ^ n - b ^ n := by
  have hle : b ^ n + n * b ^ (n - 1) * d ≤ (d + b) ^ n := by
    rw [add_pow]
    have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (n + 1) := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact Finset.mem_range.mpr (by omega)
      · exact Finset.mem_range.mpr (by omega)
    have hle2 := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun m => d ^ m * b ^ (n - m) * Nat.choose n m)
      (fun t _ _ => Nat.zero_le _)
    rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)] at hle2
    simp only [pow_zero, one_mul, mul_one, Nat.choose_zero_right, Nat.choose_one_right,
      Nat.sub_zero, pow_one] at hle2
    have hcomm : d * b ^ (n - 1) * n = n * b ^ (n - 1) * d := by ring
    rwa [hcomm] at hle2
  rw [add_comm d b] at hle
  omega

lemma z11_facts :
    ((5 : ZMod 11) ≠ 0) ∧ ((5 : ZMod 11) ≠ 1) ∧ ((5 : ZMod 11) ≠ -1) ∧
      ((2 : ZMod 11) ≠ 1) ∧ ((2 : ZMod 11) ≠ -1) := by decide

lemma z23_facts :
    ((11 : ZMod 23) ≠ 0) ∧ ((11 : ZMod 23) ≠ 1) ∧ ((11 : ZMod 23) ≠ -1) ∧
      ((2 : ZMod 23) ≠ 1) ∧ ((2 : ZMod 23) ≠ -1) := by decide

end Aux

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro a b k r s t h900 h1200 ha hb hcop hkp hkodd hk7 hk3 hr hnab hs hrk ht2 hnkab hnoq
  intro heq
  have hk5 : k ≠ 5 := by
    intro hk
    rw [hk] at hnoq
    haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    obtain ⟨h50, h51, h5m1, h21, h2m1⟩ := Aux.z11_facts
    obtain ⟨hA, hB⟩ := Aux.witness_of_factor (q := 11) (n := 5) (c := 5) (by norm_num)
      h50 h51 h5m1 h21 h2m1
    exact hnoq ⟨11, by norm_num, hA, hB⟩
  have hk11 : k ≠ 11 := by
    intro hk
    rw [hk] at hnoq
    haveI : Fact (Nat.Prime 23) := ⟨by norm_num⟩
    obtain ⟨h110, h111, h11m1, h21, h2m1⟩ := Aux.z23_facts
    obtain ⟨hA, hB⟩ := Aux.witness_of_factor (q := 23) (n := 11) (c := 11) (by norm_num)
      h110 h111 h11m1 h21 h2m1
    exact hnoq ⟨23, by norm_num, hA, hB⟩
  have hk2 : k ≠ 2 := by
    intro hk
    rw [hk] at hkodd
    norm_num at hkodd
  have hk13 : 13 ≤ k := by
    by_contra h
    have hk12 : k ≤ 12 := by omega
    have hvals : k = 2 ∨ k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 11 := by
      interval_cases k <;> first | decide | exact absurd hkp (by decide)
    omega
  have hsk : a + b = s ^ k := by
    rw [hrk] at hs
    exact hs
  have heq' : (a ^ k + b ^ k) / (a + b) = t ^ k := by
    rw [hrk] at heq
    exact heq
  have hkodd_k : Odd k := hkodd
  have hdvd : a + b ∣ a ^ k + b ^ k := hkodd_k.nat_add_dvd_pow_add_pow a b
  have hmul : a ^ k + b ^ k = (a + b) * t ^ k := by
    have h := Nat.div_mul_cancel hdvd
    rw [heq'] at h
    rw [mul_comm] at h
    exact h.symm
  have hst : (s * t) ^ k = a ^ k + b ^ k := by
    rw [mul_pow, ← hsk, ← hmul]
  have hkpos : 0 < k := by omega
  have hs2 : 2 ≤ s := by
    rcases Nat.lt_or_ge s 2 with hslow | hsge
    · interval_cases s
      · simp [hkpos.ne'] at hsk
        omega
      · simp at hsk
        omega
    · exact hsge
  have hsk_ge : 2 ^ k ≤ s ^ k := Nat.pow_le_pow_left hs2 k
  have h2k : 8192 ≤ 2 ^ k := by
    calc 8192 = (2 : ℕ) ^ 13 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk13
  have hb_big : 6992 ≤ b := by omega
  have hb2a : 2 * a ≤ b := by omega
  have hcgt : b < s * t := by
    by_contra h
    have hle : s * t ≤ b := by omega
    have hpowle : (s * t) ^ k ≤ b ^ k := Nat.pow_le_pow_left hle k
    have hapos : 0 < a ^ k := pow_pos ha k
    omega
  have hlow : k * b ^ (k - 1) ≤ a ^ k := by
    have hdpos : 1 ≤ s * t - b := by omega
    have hlin := Aux.linear_pow_le b (s * t - b) k (by omega)
    have hbadd : b + (s * t - b) = s * t := Nat.add_sub_of_le hcgt.le
    rw [hbadd] at hlin
    have hsub : (s * t) ^ k - b ^ k = a ^ k := by
      rw [hst, Nat.add_sub_cancel_right]
    rw [hsub] at hlin
    calc k * b ^ (k - 1) = k * b ^ (k - 1) * 1 := (mul_one _).symm
      _ ≤ k * b ^ (k - 1) * (s * t - b) := Nat.mul_le_mul_left _ hdpos
      _ ≤ a ^ k := hlin
  have hbigcoef : a < k * 2 ^ (k - 1) := by
    have h2km1 : 4096 ≤ 2 ^ (k - 1) := by
      have h12 : 12 ≤ k - 1 := by omega
      calc 4096 = (2 : ℕ) ^ 12 := by norm_num
        _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) h12
    have hmul13 : 13 * 4096 ≤ k * 2 ^ (k - 1) := Nat.mul_le_mul hk13 h2km1
    omega
  have hstrict : a ^ k < k * (2 * a) ^ (k - 1) := by
    have hk1 : k - 1 + 1 = k := by omega
    have hak : a ^ k = a * a ^ (k - 1) := by
      calc a ^ k = a ^ ((k - 1) + 1) := by
            rw [show (k - 1) + 1 = k by omega]
        _ = a * a ^ (k - 1) := pow_succ' a (k - 1)
    have htwo : (2 * a) ^ (k - 1) = 2 ^ (k - 1) * a ^ (k - 1) :=
      mul_pow 2 a (k - 1)
    rw [hak, htwo]
    have hpos : 0 < a ^ (k - 1) := pow_pos ha _
    calc a * a ^ (k - 1) < (k * 2 ^ (k - 1)) * a ^ (k - 1) :=
        Nat.mul_lt_mul_of_pos_right hbigcoef hpos
      _ = k * (2 ^ (k - 1) * a ^ (k - 1)) := by ring
  have hstep1 : k * (2 * a) ^ (k - 1) ≤ k * b ^ (k - 1) :=
    Nat.mul_le_mul_left k (Nat.pow_le_pow_left hb2a (k - 1))
  omega
