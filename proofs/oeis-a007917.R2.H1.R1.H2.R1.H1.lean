import OMAReductions.R_oeis_a007917_R2_H1_R1_H2_R1

-- Parts of this file are adapted from proofs/oeis-a007917.R2.H1.R1.H1.lean
-- by @vidyakin: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a007917.R2.H1.R1.H1.lean

/-!
For 302 < n <= 604 the prime square q^2 in (a n, n] must have q = 19 or 23.
q = 19 contradicts the gap inequality at n in [361, 366], while q = 23 forces
a n = 523 and n in [534, 540]. The prefix sum is below 2 exp 523 and the 17
remaining terms are at most exp 517, so the whole sum is below exp 524.
-/

open Finset
open OMA.S_oeis_a007917
open OMA.R_oeis_a007917_R2

private lemma sum_exp_le_two_mul_exp (n : ℕ) :
    (∑ k ∈ range (n + 1), Real.exp (k : ℝ)) ≤ 2 * Real.exp (n : ℝ) := by
  have he : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [sum_range_succ, Nat.cast_succ, Real.exp_add]
      have hmul := mul_le_mul_of_nonneg_left he.le (Real.exp_pos (n : ℝ)).le
      linarith

private lemma totient_prefix_le (n : ℕ) :
    (∑ k ∈ Icc 2 n, Real.exp ((k.totient : ℝ) + 1)) ≤ 2 * Real.exp (n : ℝ) := by
  calc
    (∑ k ∈ Icc 2 n, Real.exp ((k.totient : ℝ) + 1))
        ≤ ∑ k ∈ Icc 2 n, Real.exp (k : ℝ) := by
          apply sum_le_sum
          intro k hk
          apply Real.exp_le_exp.mpr
          have hk2 := (mem_Icc.mp hk).1
          have hφ := Nat.totient_lt k (by omega)
          exact_mod_cast (show k.totient + 1 ≤ k by omega)
    _ ≤ ∑ k ∈ range (n + 1), Real.exp (k : ℝ) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro k hk
            exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hk).2)
          · intro k _ _
            exact (Real.exp_pos (k : ℝ)).le
    _ ≤ 2 * Real.exp (n : ℝ) := sum_exp_le_two_mul_exp n

private lemma totient_mul_prime_add_le {r m : ℕ} (hr : r.Prime) (hm : 0 < m) :
    (r * m).totient + m ≤ r * m := by
  have h := Nat.totient_eq_mul_prod_factors (r * m)
  have hmem : r ∈ (r * m).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hr, dvd_mul_right _ _, (Nat.mul_pos hr.pos hm).ne'⟩
  rw [← prod_erase_mul _ _ hmem] at h
  let b := ∏ q ∈ (r * m).primeFactors.erase r, (1 - (q : ℚ)⁻¹)
  have hb : b ≤ 1 := by
    apply prod_le_one
    · intro q hq
      have hpos := Nat.pos_of_mem_primeFactors (mem_of_mem_erase hq)
      have hq1 : (1 : ℚ) ≤ q := by exact_mod_cast hpos
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hq1)
    · intro q _
      exact sub_le_self _ (by positivity)
  have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne_zero
  have hr1 : (1 : ℚ) ≤ r := by exact_mod_cast hr.one_lt.le
  have hfac : 0 ≤ (1 - (r : ℚ)⁻¹) := sub_nonneg.mpr (inv_le_one_of_one_le₀ hr1)
  have hc : ((r * m).totient : ℚ) ≤ (r : ℚ) * m - m := by
    calc
      _ = ((r : ℚ) * m * (1 - (r : ℚ)⁻¹)) * b := by
        rw [h]
        change (↑(r * m : ℕ) : ℚ) * (b * (1 - (r : ℚ)⁻¹)) = _
        push_cast
        ring
      _ ≤ (r : ℚ) * m * (1 - (r : ℚ)⁻¹) := by
        simpa using mul_le_mul_of_nonneg_left hb
          (mul_nonneg (by positivity : (0 : ℚ) ≤ (r : ℚ) * m) hfac)
      _ = _ := by field_simp [hr0]
  have hout : ((r * m).totient : ℚ) + m ≤ (r : ℚ) * m := by linarith
  exact_mod_cast hout

private lemma totient_add_one_le_of_mul {k r m b : ℕ} (hr : r.Prime) (hm : 0 < m)
    (hk : k = r * m) (hb : k - m + 1 ≤ b) :
    k.totient + 1 ≤ b := by
  have h := totient_mul_prime_add_le hr hm
  rw [← hk] at h
  omega

private lemma totient_add_one_le_of_even {k b : ℕ} (hk : 2 ∣ k) (hpos : 0 < k)
    (hb : k / 2 + 1 ≤ b) :
    k.totient + 1 ≤ b := by
  obtain ⟨m, rfl⟩ := hk
  have hm : 0 < m := by omega
  have h := totient_mul_prime_add_le Nat.prime_two hm
  omega

private lemma sum_Icc_le_of_le {n m : ℕ} (hnm : n ≤ m) :
    (∑ k ∈ Icc 2 n, Real.exp ((k.totient : ℝ) + 1)) ≤
      ∑ k ∈ Icc 2 m, Real.exp ((k.totient : ℝ) + 1) := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro k hk
    have := mem_Icc.mp hk
    exact mem_Icc.mpr ⟨this.1, this.2.trans hnm⟩
  · intro k _ _
    exact (Real.exp_pos _).le

private lemma sum_Icc_split {p m : ℕ} (hp : 2 ≤ p) (hpm : p ≤ m) :
    (∑ k ∈ Icc 2 m, Real.exp ((k.totient : ℝ) + 1)) =
      (∑ k ∈ Icc 2 p, Real.exp ((k.totient : ℝ) + 1)) +
      (∑ k ∈ Ioc p m, Real.exp ((k.totient : ℝ) + 1)) := by
  have hs : Icc 2 m = Icc 2 p ∪ Ioc p m := by
    ext k
    simp only [mem_Icc, mem_union, mem_Ioc]
    omega
  have hd : Disjoint (Icc 2 p) (Ioc p m) := by
    rw [disjoint_left]
    intro k hk₁ hk₂
    exact (mem_Ioc.mp hk₂).1.not_ge (mem_Icc.mp hk₁).2
  rw [hs, sum_union hd]

private lemma prefix_plus_five_exp_sub_two_lt (p : ℝ) :
    2 * Real.exp p + 5 * Real.exp (p - 2) < Real.exp (p + 1) := by
  have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he2 : (7.2 : ℝ) < Real.exp 1 * Real.exp 1 := by
    have h := mul_lt_mul he he.le (by norm_num) (by linarith)
    linarith
  have hmul_e : (7.2 : ℝ) * 0.7 < (Real.exp 1 * Real.exp 1) * (Real.exp 1 - 2) :=
    mul_lt_mul he2 (by linarith) (by norm_num) (by linarith)
  have hkey : 2 * (Real.exp 1 * Real.exp 1) + 5 < Real.exp 1 * Real.exp 1 * Real.exp 1 := by
    linarith
  have hp : Real.exp p = Real.exp (p - 2) * (Real.exp 1 * Real.exp 1) := by
    simp only [← Real.exp_add]
    congr 1
    ring
  have hp1 : Real.exp (p + 1) = Real.exp (p - 2) * (Real.exp 1 * Real.exp 1 * Real.exp 1) := by
    simp only [← Real.exp_add]
    congr 1
    ring
  rw [hp, hp1]
  have hmul := mul_lt_mul_of_pos_left hkey (Real.exp_pos (p - 2))
  linarith

private lemma not_prime_of_dvd {k d : ℕ} (hd1 : 1 < d) (hdk : d < k) (hdvd : d ∣ k) :
    ¬ k.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d hdvd with h | h <;> omega

private lemma eq_prime_and_le_of_sq {n p qsq p' : ℕ} (hn : 2 ≤ n)
    (hp : p.Prime) (hp' : p'.Prime) (hp_le_sq : p ≤ qsq) (hsq_lt_p' : qsq < p')
    (hsq_le_n : qsq ≤ n) (ha_lt_sq : a n < qsq)
    (hno : ∀ r : ℕ, p < r → r < qsq → ¬ r.Prime) :
    a n = p ∧ n ≤ p' - 1 := by
  have hle_m : n ≤ p' - 1 := by
    by_contra! hgt
    have hp'_le : p' ≤ a n := le_previousPrime_of_prime hp' (by omega)
    omega
  have hp_le : p ≤ a n := le_previousPrime_of_prime hp (le_trans hp_le_sq hsq_le_n)
  have ha_le : a n ≤ p := by
    by_contra! hgt
    exact hno (a n) hgt ha_lt_sq (previousPrime_mem n hn).1
  exact ⟨le_antisymm ha_le hp_le, hle_m⟩


private lemma seventeen_mul_exp_sub_six_le (p : ℝ) :
    17 * Real.exp (p - 6) ≤ Real.exp (p - 2) := by
  have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 : (7.2 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    have h := mul_lt_mul he he.le (by norm_num) (by linarith)
    linarith
  have h4 : (51 : ℝ) < Real.exp 4 := by
    rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]
    have h := mul_lt_mul h2 h2.le (by norm_num) (by linarith)
    linarith
  have h17 : (17 : ℝ) ≤ Real.exp 4 := by linarith
  have hsplit : Real.exp (p - 2) = Real.exp 4 * Real.exp (p - 6) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right h17 (Real.exp_pos (p - 6)).le

private lemma phi_tail_540 : ∀ k ∈ Ioc 523 540, k.totient + 1 ≤ 517 := by
  intro k hk
  have hk' := mem_Ioc.mp hk
  by_cases he : k % 2 = 0
  · exact totient_add_one_le_of_even (b := 517) (Nat.dvd_of_mod_eq_zero he) (by omega) (by omega)
  · have hodd : k = 525 ∨ k = 527 ∨ k = 529 ∨ k = 531 ∨ k = 533 ∨ k = 535 ∨ k = 537 ∨ k = 539 := by omega
    rcases hodd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact totient_add_one_le_of_mul (r := 3) (m := 175) (b := 517)
        (by norm_num : Nat.Prime 3) (by omega) (by norm_num : 525 = 3 * 175) (by omega)
    · exact totient_add_one_le_of_mul (r := 17) (m := 31) (b := 517)
        (by norm_num : Nat.Prime 17) (by omega) (by norm_num : 527 = 17 * 31) (by omega)
    · exact totient_add_one_le_of_mul (r := 23) (m := 23) (b := 517)
        (by norm_num : Nat.Prime 23) (by omega) (by norm_num : 529 = 23 * 23) (by omega)
    · exact totient_add_one_le_of_mul (r := 3) (m := 177) (b := 517)
        (by norm_num : Nat.Prime 3) (by omega) (by norm_num : 531 = 3 * 177) (by omega)
    · exact totient_add_one_le_of_mul (r := 13) (m := 41) (b := 517)
        (by norm_num : Nat.Prime 13) (by omega) (by norm_num : 533 = 13 * 41) (by omega)
    · exact totient_add_one_le_of_mul (r := 5) (m := 107) (b := 517)
        (by norm_num : Nat.Prime 5) (by omega) (by norm_num : 535 = 5 * 107) (by omega)
    · exact totient_add_one_le_of_mul (r := 3) (m := 179) (b := 517)
        (by norm_num : Nat.Prime 3) (by omega) (by norm_num : 537 = 3 * 179) (by omega)
    · exact totient_add_one_le_of_mul (r := 7) (m := 77) (b := 517)
        (by norm_num : Nat.Prime 7) (by omega) (by norm_num : 539 = 7 * 77) (by omega)

private lemma upper_540 :
    (∑ k ∈ Icc 2 540, Real.exp ((k.totient : ℝ) + 1)) < Real.exp ((523 : ℝ) + 1) := by
  rw [sum_Icc_split (p := 523) (m := 540) (by omega) (by omega)]
  have htail : (∑ k ∈ Ioc 523 540, Real.exp ((k.totient : ℝ) + 1)) ≤
      17 * Real.exp ((523 : ℝ) - 6) := by
    calc
      (∑ k ∈ Ioc 523 540, Real.exp ((k.totient : ℝ) + 1))
          ≤ ∑ _k ∈ Ioc 523 540, Real.exp ((523 : ℝ) - 6) := by
            apply sum_le_sum
            intro k hk
            apply Real.exp_le_exp.mpr
            have hφ := phi_tail_540 k hk
            have hc : (k.totient : ℝ) + 1 ≤ (517 : ℝ) := by exact_mod_cast hφ
            have hnum : (517 : ℝ) = (523 : ℝ) - 6 := by norm_num
            rw [← hnum]
            exact hc
      _ = 17 * Real.exp ((523 : ℝ) - 6) := by
            rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]
            norm_num
  have hpre : (∑ k ∈ Icc 2 523, Real.exp ((k.totient : ℝ) + 1)) ≤ 2 * Real.exp 523 := by
    simpa using totient_prefix_le 523
  have h17 := seventeen_mul_exp_sub_six_le (523 : ℝ)
  have hbudget := prefix_plus_five_exp_sub_two_lt (523 : ℝ)
  have hpos := Real.exp_pos ((523 : ℝ) - 2)
  linarith

theorem OMA.solution : OMA.R_oeis_a007917_R2_H1_R1_H2_R1.H1 := by
  intro n hn_gt hn_le hquad hsq
  have hn2 : 2 ≤ n := by omega
  obtain ⟨q, hq, ha_lt, hsq_le⟩ := hsq
  have hq_ge19 : 19 ≤ q := by
    by_contra hnot
    have hqle18 : q ≤ 18 := by omega
    have hq18p : ¬ (18 : ℕ).Prime := by
      exact not_prime_of_dvd (d := 2) (by omega) (by omega) (by norm_num)
    have hqle17 : q ≤ 17 := by
      rcases Nat.lt_or_ge q 18 with hlt | hge
      · omega
      · have hq18 : q = 18 := by omega
        subst q
        exact absurd hq hq18p
    have hq2le : q ^ 2 ≤ 17 ^ 2 := Nat.pow_le_pow_left hqle17 2
    norm_num at hq2le
    have h293 : Nat.Prime 293 := by norm_num
    have h293n : 293 ≤ n := by omega
    have hle := le_previousPrime_of_prime h293 h293n
    omega
  have hq_le23 : q ≤ 23 := by
    by_contra hnot
    have hqge24 : 24 ≤ q := by omega
    have hq24p : ¬ (24 : ℕ).Prime := by
      exact not_prime_of_dvd (d := 2) (by omega) (by omega) (by norm_num)
    have hqge25 : 25 ≤ q := by
      rcases Nat.lt_or_ge q 25 with hlt | hge
      · have hq24 : q = 24 := by omega
        subst q
        exact absurd hq hq24p
      · exact hge
    have h625 : 625 ≤ q ^ 2 := by
      have hh : 25 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hqge25 2
      norm_num at hh
      exact hh
    omega
  interval_cases q
  · have ⟨ha, hnle⟩ := eq_prime_and_le_of_sq (p := 359) (qsq := 361) (p' := 367) hn2
      (by norm_num) (by norm_num) (by omega) (by omega) hsq_le ha_lt
      (fun r h1 h2 => by
        have : r = 360 := by omega
        subst this
        exact not_prime_of_dvd (d := 2) (by omega) (by omega) (by norm_num))
    have hge : 361 ≤ n := hsq_le
    rw [ha] at hquad
    interval_cases n <;> (exfalso; norm_num at hquad)
  · exact absurd hq (not_prime_of_dvd (d := 2) (by omega) (by omega) (by norm_num))
  · exact absurd hq (not_prime_of_dvd (d := 3) (by omega) (by omega) (by norm_num))
  · exact absurd hq (not_prime_of_dvd (d := 2) (by omega) (by omega) (by norm_num))
  · have ⟨ha, hnle⟩ := eq_prime_and_le_of_sq (p := 523) (qsq := 529) (p' := 541) hn2
      (by norm_num) (by norm_num) (by omega) (by omega) hsq_le ha_lt
      (fun r h1 h2 => by
        interval_cases r
        · exact not_prime_of_dvd (d := 2) (by omega) (by omega) (by norm_num)
        · exact not_prime_of_dvd (d := 3) (by omega) (by omega) (by norm_num)
        · exact not_prime_of_dvd (d := 2) (by omega) (by omega) (by norm_num)
        · exact not_prime_of_dvd (d := 17) (by omega) (by omega) (by norm_num)
        · exact not_prime_of_dvd (d := 2) (by omega) (by omega) (by norm_num))
    rw [floor_eq_iff_upper n hn2, ha]
    simp only [Nat.cast_ofNat]
    exact (sum_Icc_le_of_le hnle).trans_lt upper_540
