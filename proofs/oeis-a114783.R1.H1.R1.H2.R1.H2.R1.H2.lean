import OMAReductions.R_oeis_a114783_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
Split |c| = 3 into c = 3 and c = -3. For c = 3 the norm inequalities force
r = 0 and j^2 = 3p; then j*s = 3 forces j = 3 and p = 3, so t = 10^k >= 100,
which contradicts t^2 < 4q with q < 30. For c = -3, multiplying the norm
equation by 3 gives 30r^2 = 3j^2 + 9p, while 3r^2 < p gives 30r^2 < 10p;
hence 3j^2 < p.
-/

theorem OMA.solution :
    OMA.R_oeis_a114783_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro k p q j r s t c hk hq hc hj hjb hrb htb hn hx hy
  have hc_cases : c = 3 ∨ c = -3 :=
    (abs_eq (by norm_num : (0 : ℤ) ≤ 3)).mp hc
  rcases hc_cases with hc3 | hcm3
  · subst hc3
    have hr2le : 10 * r ^ 2 ≤ 0 := by nlinarith [hjb, hn]
    have hr2 : r ^ 2 = 0 := by nlinarith [hr2le, sq_nonneg r]
    have hr0 : r = 0 := by
      have := sq_eq_zero_iff.mp hr2
      exact this
    subst hr0
    have hj2 : j ^ 2 = 3 * (p : ℤ) := by nlinarith [hn]
    have hjs : j * s = 3 := by nlinarith [hx]
    have hs1 : (1 : ℤ) ≤ s := by
      have hspos : 0 < s := by
        by_contra hns
        have hsle : s ≤ 0 := by omega
        have hmul : j * s ≤ j * 0 := mul_le_mul_of_nonneg_left hsle (le_of_lt hj)
        nlinarith [hjs]
      omega
    have hj1 : (1 : ℤ) ≤ j := by omega
    have hj3 : j ≤ 3 := by
      have hmul : j * 1 ≤ j * s := mul_le_mul_of_nonneg_left hs1 (le_of_lt hj)
      nlinarith [hmul, hjs]
    interval_cases j
    · norm_num at hj2
      omega
    · norm_num at hjs
      omega
    · have hp3 : p = 3 := by omega
      have ht : t = (10 : ℤ) ^ k := by nlinarith [hy]
      have hk2 : 2 ≤ k := hk
      have hpowNat : (10 : ℕ) ^ 2 ≤ (10 : ℕ) ^ k :=
        Nat.pow_le_pow_right (by norm_num) hk2
      have hpowInt : (100 : ℤ) ≤ (10 : ℤ) ^ k := by
        norm_num at hpowNat
        exact_mod_cast hpowNat
      have ht100 : (100 : ℤ) ≤ t := by omega
      have hq30 : (q : ℤ) < 30 := by
        have hqnat : q < 30 := by omega
        exact_mod_cast hqnat
      have ht2 : t ^ 2 < 120 := by nlinarith [htb, hq30]
      nlinarith [ht100, ht2, sq_nonneg (t - 100)]
  · subst hcm3
    constructor
    · rfl
    · have hr30 : 30 * r ^ 2 < 10 * (p : ℤ) := by nlinarith [hrb]
      have heq : 30 * r ^ 2 = 3 * j ^ 2 + 9 * (p : ℤ) := by linarith [hn]
      linarith [hr30, heq]
