import OMAReductions.R_oeis_a224274_R1_H2_R1_H1_R1_H2_R1
-- Parts of this file are adapted from proofs/oeis-a224274.R1.H2.R1.H1.R1.H1.lean
-- by @justinehler: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a224274.R1.H2.R1.H1.R1.H1.lean

/-!
The carry condition at p = 2 leaves only the five odd cofactors 1, 3, 11, 43, 171
for the even indices 304 < n <= 608, hence only n = 342, 344, 352, 384, 512.
Odd prime carries eliminate 342, 352 and 384; Lucas modulo 43 rejects 344, and
the power-of-two congruence modulo 4 rejects 512.
-/

open Finset Nat OMA.S_oeis_a224274

private theorem a_eq_choose {n : ℕ} (hn : 0 < n) :
    a n = (4 * n - 1).choose (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have htop : 4 * (k + 1) - 1 = 4 * k + 3 := by omega
  have hsucc : 4 * k + 3 + 1 = 4 * (k + 1) := by omega
  have h := Nat.add_one_mul_choose_eq (4 * k + 3) k
  rw [hsucc] at h
  have hchoose : 4 * (4 * k + 3).choose k = (4 * (k + 1)).choose (k + 1) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k)
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
  simp [a, htop, ← hchoose]

private theorem even_carry_filter_304 {m : ℕ} (hm304 : m ≤ 304) (hodd : Odd m)
    (hc : ∀ j : ℕ, 0 < j → (m - 1) % 2 ^ j + (3 * m) % 2 ^ j < 2 ^ j) :
    m = 1 ∨ m = 3 ∨ m = 11 ∨ m = 43 ∨ m = 171 := by
  obtain ⟨k, rfl⟩ := hodd
  have hmod_step : ∀ {P : ℕ}, 2 ∣ P → 0 < P →
      (2 * k) % P + (3 * (2 * k + 1)) % P < P →
      ((2 * k + 1) % P - 1) + (3 * ((2 * k + 1) % P)) % P < P := by
    intro P h2P hP h
    have hlt : (2 * k) % P + 1 < P := by
      have h1 : (2 * k) % P < P := Nat.mod_lt _ hP
      have h2 : (2 * k) % P % 2 = 0 := by rw [Nat.mod_mod_of_dvd _ h2P]; omega
      have h3 : P % 2 = 0 := Nat.mod_eq_zero_of_dvd h2P
      omega
    have hr : (2 * k + 1) % P = (2 * k) % P + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < P), Nat.mod_eq_of_lt hlt]
    have h3 : (3 * (2 * k + 1)) % P = (3 * ((2 * k + 1) % P)) % P := by
      rw [Nat.mul_mod, Nat.mul_mod (a := 3), Nat.mod_mod]
    rw [← h3, hr, Nat.add_sub_cancel]
    exact h
  have hstep : ∀ j : ℕ, 0 < j →
      ((2 * k + 1) % 2 ^ j - 1) + (3 * ((2 * k + 1) % 2 ^ j)) % 2 ^ j < 2 ^ j := by
    intro j hj
    exact hmod_step (dvd_pow_self 2 hj.ne') (by positivity) (by simpa using hc j hj)
  have hhalf : ∀ {P : ℕ}, 0 < P → (2 * k + 1) % (2 * P) = (2 * k + 1) % P ∨
      (2 * k + 1) % (2 * P) = (2 * k + 1) % P + P := by
    intro P hP
    have hdiv := Nat.mod_add_div ((2 * k + 1) % (2 * P)) P
    have hlt : (2 * k + 1) % (2 * P) < 2 * P := Nat.mod_lt _ (by omega)
    have hm : ((2 * k + 1) % (2 * P)) % P = (2 * k + 1) % P :=
      Nat.mod_mod_of_dvd _ ⟨2, by ring⟩
    have hqlt : ((2 * k + 1) % (2 * P)) / P < 2 :=
      Nat.div_lt_of_lt_mul (by linarith)
    rw [hm] at hdiv
    generalize ((2 * k + 1) % (2 * P)) / P = q at hqlt hdiv
    match q with
    | 0 => left; rw [mul_zero, add_zero] at hdiv; exact hdiv.symm
    | 1 => right; rw [mul_one] at hdiv; exact hdiv.symm
    | q + 2 => omega
  have h2 : (2 * k + 1) % 4 = 1 ∨ (2 * k + 1) % 4 = 3 := by
    have := hhalf (P := 2) (by decide)
    have h1 : (2 * k + 1) % 2 = 1 := by omega
    omega
  have h3 : (2 * k + 1) % 8 = 1 ∨ (2 * k + 1) % 8 = 3 := by
    have hs := hstep 3 (by decide); norm_num at hs
    have hh := hhalf (P := 4) (by decide)
    rcases h2 with h | h <;> rw [h] at hh <;>
      rcases hh with h' | h' <;> rw [h'] at hs ⊢ <;> norm_num at hs <;> omega
  have h4 : (2 * k + 1) % 16 = 1 ∨ (2 * k + 1) % 16 = 3 ∨ (2 * k + 1) % 16 = 11 := by
    have hs := hstep 4 (by decide); norm_num at hs
    have hh := hhalf (P := 8) (by decide)
    rcases h3 with h | h <;> rw [h] at hh <;>
      rcases hh with h' | h' <;> rw [h'] at hs ⊢ <;> norm_num at hs <;> omega
  have h5 : (2 * k + 1) % 32 = 1 ∨ (2 * k + 1) % 32 = 3 ∨ (2 * k + 1) % 32 = 11 := by
    have hs := hstep 5 (by decide); norm_num at hs
    have hh := hhalf (P := 16) (by decide)
    rcases h4 with h | h | h <;> rw [h] at hh <;>
      rcases hh with h' | h' <;> rw [h'] at hs ⊢ <;> norm_num at hs <;> omega
  have h6 : (2 * k + 1) % 64 = 1 ∨ (2 * k + 1) % 64 = 3 ∨ (2 * k + 1) % 64 = 11 ∨
      (2 * k + 1) % 64 = 43 := by
    have hs := hstep 6 (by decide); norm_num at hs
    have hh := hhalf (P := 32) (by decide)
    rcases h5 with h | h | h <;> rw [h] at hh <;>
      rcases hh with h' | h' <;> rw [h'] at hs ⊢ <;> norm_num at hs <;> omega
  have h7 : (2 * k + 1) % 128 = 1 ∨ (2 * k + 1) % 128 = 3 ∨ (2 * k + 1) % 128 = 11 ∨
      (2 * k + 1) % 128 = 43 := by
    have hs := hstep 7 (by decide); norm_num at hs
    have hh := hhalf (P := 64) (by decide)
    rcases h6 with h | h | h | h <;> rw [h] at hh <;>
      rcases hh with h' | h' <;> rw [h'] at hs ⊢ <;> norm_num at hs <;> omega
  have h8 : (2 * k + 1) % 256 = 1 ∨ (2 * k + 1) % 256 = 3 ∨ (2 * k + 1) % 256 = 11 ∨
      (2 * k + 1) % 256 = 43 ∨ (2 * k + 1) % 256 = 171 := by
    have hs := hstep 8 (by decide); norm_num at hs
    have hh := hhalf (P := 128) (by decide)
    rcases h7 with h | h | h | h <;> rw [h] at hh <;>
      rcases hh with h' | h' <;> rw [h'] at hs ⊢ <;> norm_num at hs <;> omega
  have h9 : (2 * k + 1) % 512 = 1 ∨ (2 * k + 1) % 512 = 3 ∨ (2 * k + 1) % 512 = 11 ∨
      (2 * k + 1) % 512 = 43 ∨ (2 * k + 1) % 512 = 171 := by
    have hs := hstep 9 (by decide); norm_num at hs
    have hh := hhalf (P := 256) (by decide)
    rcases h8 with h | h | h | h | h <;> rw [h] at hh <;>
      rcases hh with h' | h' <;> rw [h'] at hs ⊢ <;> norm_num at hs <;> omega
  have hlt : 2 * k + 1 < 512 := by omega
  rw [Nat.mod_eq_of_lt hlt] at h9
  exact h9

private theorem prod_Ico_two_mul (f : ℕ → ℕ) :
    ∀ n : ℕ, 1 ≤ n →
      ∏ i ∈ Finset.Ico 1 (2 * n), f i =
        (∏ j ∈ Finset.range n, f (2 * j + 1)) * (∏ j ∈ Finset.Ico 1 n, f (2 * j))
  | 0, h => by omega
  | 1, _ => by simp
  | n + 2, _ => by
    have ih := prod_Ico_two_mul f (n + 1) (by omega)
    have h1 : 2 * (n + 2) = (2 * (n + 1) + 1) + 1 := by omega
    rw [h1, Finset.prod_Ico_succ_top (by omega), Finset.prod_Ico_succ_top (by omega), ih]
    conv_rhs => rw [Finset.prod_range_succ, Finset.prod_Ico_succ_top (by omega)]
    ring

private theorem descFactorial_eq_prod_Ico (m k : ℕ) :
    (m + k).descFactorial k = ∏ i ∈ Finset.Ico 1 (k + 1), (m + i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Ico_succ_top (by omega)]
    have hstep : (m + (k + 1)).descFactorial (k + 1) =
        (m + (k + 1)) * (m + k).descFactorial k := by
      have hsucc := Nat.succ_descFactorial_succ (m + k) k
      simpa [Nat.add_assoc] using hsucc
    rw [hstep, ih]
    ring

private theorem choose_four_mul_two_mod_four {n : ℕ} (hn : 1 ≤ n) (heven : 2 ∣ n) :
    (4 * (2 * n) - 1).choose (2 * n - 1) ≡ (4 * n - 1).choose (n - 1) [MOD 4] := by
  have hL : (2 * n - 1)! * (4 * (2 * n) - 1).choose (2 * n - 1) =
      ∏ i ∈ Finset.Ico 1 (2 * n), (6 * n + i) := by
    have h1 := Nat.descFactorial_eq_factorial_mul_choose (4 * (2 * n) - 1) (2 * n - 1)
    rw [← h1]
    have h2 := descFactorial_eq_prod_Ico (6 * n) (2 * n - 1)
    have ha : 6 * n + (2 * n - 1) = 4 * (2 * n) - 1 := by omega
    have hb : 2 * n - 1 + 1 = 2 * n := by omega
    simpa [ha, hb] using h2
  have hR : (n - 1)! * (4 * n - 1).choose (n - 1) =
      ∏ i ∈ Finset.Ico 1 n, (3 * n + i) := by
    have h1 := Nat.descFactorial_eq_factorial_mul_choose (4 * n - 1) (n - 1)
    rw [← h1]
    have h2 := descFactorial_eq_prod_Ico (3 * n) (n - 1)
    have ha : 3 * n + (n - 1) = 4 * n - 1 := by omega
    have hb : n - 1 + 1 = n := by omega
    simpa [ha, hb] using h2
  have hfacL : (2 * n - 1)! = ∏ i ∈ Finset.Ico 1 (2 * n), i := by
    have h := descFactorial_eq_prod_Ico 0 (2 * n - 1)
    have hb : 2 * n - 1 + 1 = 2 * n := by omega
    simpa [hb, Nat.descFactorial_self] using h
  have hfacR : (n - 1)! = ∏ i ∈ Finset.Ico 1 n, i := by
    have h := descFactorial_eq_prod_Ico 0 (n - 1)
    have hb : n - 1 + 1 = n := by omega
    simpa [hb, Nat.descFactorial_self] using h
  have hsplitL := prod_Ico_two_mul (fun i => 6 * n + i) n hn
  have hsplitF := prod_Ico_two_mul (fun i => i) n hn
  have hevL : ∏ j ∈ Finset.Ico 1 n, (6 * n + 2 * j) =
      2 ^ (n - 1) * ∏ j ∈ Finset.Ico 1 n, (3 * n + j) := by
    calc ∏ j ∈ Finset.Ico 1 n, (6 * n + 2 * j)
        = ∏ j ∈ Finset.Ico 1 n, (2 * (3 * n + j)) := by
            refine Finset.prod_congr rfl fun j _ => by ring
      _ = (∏ _j ∈ Finset.Ico 1 n, 2) * ∏ j ∈ Finset.Ico 1 n, (3 * n + j) :=
            Finset.prod_mul_distrib
      _ = 2 ^ (n - 1) * ∏ j ∈ Finset.Ico 1 n, (3 * n + j) := by
            simp [Finset.prod_const, Nat.card_Ico]
  have hevF : ∏ j ∈ Finset.Ico 1 n, (2 * j) =
      2 ^ (n - 1) * ∏ j ∈ Finset.Ico 1 n, j := by
    calc ∏ j ∈ Finset.Ico 1 n, (2 * j)
        = (∏ _j ∈ Finset.Ico 1 n, 2) * ∏ j ∈ Finset.Ico 1 n, j :=
            Finset.prod_mul_distrib
      _ = 2 ^ (n - 1) * ∏ j ∈ Finset.Ico 1 n, j := by
            simp [Finset.prod_const, Nat.card_Ico]
  set P := ∏ j ∈ Finset.range n, (2 * j + 1)
  set Q := ∏ j ∈ Finset.range n, (6 * n + (2 * j + 1))
  have heq : (2 ^ (n - 1) * (n - 1)!) * ((4 * (2 * n) - 1).choose (2 * n - 1) * P) =
      (2 ^ (n - 1) * (n - 1)!) * ((4 * n - 1).choose (n - 1) * Q) := by
    have hL' : (2 * n - 1)! * (4 * (2 * n) - 1).choose (2 * n - 1) =
        Q * (2 ^ (n - 1) * ((n - 1)! * (4 * n - 1).choose (n - 1))) := by
      rw [hL, hsplitL, hevL, hR]
    have hF' : (2 * n - 1)! = P * (2 ^ (n - 1) * (n - 1)!) := by
      rw [hfacL, hsplitF, hevF, ← hfacR]
    rw [hF'] at hL'
    linarith
  have hcancel : (4 * (2 * n) - 1).choose (2 * n - 1) * P =
      (4 * n - 1).choose (n - 1) * Q :=
    Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by positivity) (Nat.factorial_pos _)) heq
  have hQP : Q ≡ P [MOD 4] := by
    refine Nat.ModEq.prod fun j _ => ?_
    obtain ⟨t, ht⟩ := heven
    rw [Nat.ModEq]
    omega
  have hPcop : Nat.Coprime P 4 := by
    have hodd : Odd P := by
      refine Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one fun j _ => ?_
      exact ⟨j, by ring⟩
    have : Nat.Coprime P 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by
      obtain ⟨k, hk⟩ := hodd; omega).symm
    exact this.pow_right 2
  have hmod : (4 * (2 * n) - 1).choose (2 * n - 1) * P ≡
      (4 * n - 1).choose (n - 1) * P [MOD 4] := by
    rw [hcancel]
    exact Nat.ModEq.mul_left _ hQP
  exact hmod.cancel_right_of_coprime hPcop.symm

private theorem choose_four_pow_two_mod_four :
    ∀ e : ℕ, 1 ≤ e → (4 * 2 ^ e - 1).choose (2 ^ e - 1) ≡ 3 [MOD 4]
  | 0, h => by omega
  | 1, _ => by
    change (7 : ℕ).choose 3 ≡ 3 [MOD 4]
    norm_num [Nat.ModEq, Nat.choose]
  | e + 2, _ => by
    have ih := choose_four_pow_two_mod_four (e + 1) (by omega)
    have hstep := choose_four_mul_two_mod_four (n := 2 ^ (e + 1)) Nat.one_le_two_pow
      ⟨2 ^ e, by ring⟩
    have hpow : 2 * 2 ^ (e + 1) = 2 ^ (e + 2) := by ring
    rw [hpow] at hstep
    exact hstep.trans ih

private theorem choose_mod_prime_step {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m) :
    (4 * (p * m) - 1).choose (p * m - 1) ≡ (4 * m - 1).choose (m - 1) [MOD p] := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have htop : 4 * (p * m) - 1 = (p - 1) + p * (4 * m - 1) := by
    have : 1 ≤ 4 * m := by omega
    zify [hp, this, show 1 ≤ 4 * (p * m) by nlinarith]
    ring
  have hbot : p * m - 1 = (p - 1) + p * (m - 1) := by
    zify [hp, hm, show 1 ≤ p * m by nlinarith]
    ring
  have hmod1 : (4 * (p * m) - 1) % p = p - 1 := by
    rw [htop, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hdiv1 : (4 * (p * m) - 1) / p = 4 * m - 1 := by
    rw [htop, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (by omega), zero_add]
  have hmod2 : (p * m - 1) % p = p - 1 := by
    rw [hbot, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hdiv2 : (p * m - 1) / p = m - 1 := by
    rw [hbot, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (by omega), zero_add]
  have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (p := p) (n := 4 * (p * m) - 1) (k := p * m - 1)
  simpa [hmod1, hdiv1, hmod2, hdiv2] using hluc

private theorem choose_31_7 : (31 : ℕ).choose 7 = 2629575 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a224274_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi heven hcarry hcong
  have hpos : 0 < n := by omega
  rw [a_eq_choose hpos] at hcong
  obtain ⟨e, m, hmodd, hn⟩ := Nat.exists_eq_two_pow_mul_odd hpos.ne'
  have hepos : 0 < e := by
    by_contra h
    have he0 : e = 0 := by omega
    rw [he0, pow_zero, one_mul] at hn
    subst hn
    obtain ⟨a, ha⟩ := heven
    obtain ⟨b, hb⟩ := hmodd
    omega
  have hm304 : m ≤ 304 := by
    have h2 : 2 ≤ 2 ^ e := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) hepos
    have hmul : 2 * m ≤ 2 ^ e * m := Nat.mul_le_mul_right m h2
    have hle : 2 ^ e * m ≤ 608 := hn ▸ hhi
    obtain ⟨b, hb⟩ := hmodd
    omega
  have hmcarry : ∀ j : ℕ, 0 < j → (m - 1) % 2 ^ j + (3 * m) % 2 ^ j < 2 ^ j :=
    fun j hj => hcarry 2 e m j Nat.prime_two hepos
      (fun h => by obtain ⟨b, hb⟩ := hmodd; omega) hn hj
  have hmcases := even_carry_filter_304 hm304 hmodd hmcarry
  have he_le9 : e ≤ 9 := by
    by_contra h
    have h10 : 10 ≤ e := by omega
    have h1024 : 1024 ≤ 2 ^ e := by
      calc 1024 = 2 ^ 10 := by norm_num
        _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) h10
    have hmpos : 1 ≤ m := by obtain ⟨b, hb⟩ := hmodd; omega
    have hle : 1024 ≤ 2 ^ e * m := by
      calc 1024 = 1024 * 1 := by norm_num
        _ ≤ 2 ^ e * m := Nat.mul_le_mul h1024 hmpos
    rw [← hn] at hle
    omega
  rcases hmcases with hm1 | hm3 | hm11 | hm43 | hm171
  · -- m = 1: n = 512
    rw [hm1, mul_one] at hn
    have he9 : e = 9 := by
      by_contra h
      interval_cases e <;> norm_num at hn <;> omega
    have hn512 : n = 512 := by rw [hn, he9]; norm_num
    rw [hn512] at hcong
    have hmod4 := choose_four_pow_two_mod_four 9 (by omega)
    have h4dvd : 4 ∣ 512 ^ 3 := by norm_num
    have h1 : (4 * 512 - 1).choose (512 - 1) ≡ 1 [MOD 4] := hcong.of_dvd h4dvd
    have : 3 ≡ 1 [MOD 4] := hmod4.symm.trans h1
    norm_num [Nat.ModEq] at this
  · -- m = 3: n = 384, carry at 3
    rw [hm3] at hn
    have he7 : e = 7 := by
      by_contra h
      interval_cases e <;> norm_num at hn <;> omega
    have hn384 : n = 384 := by rw [hn, he7]; norm_num
    rw [hn384] at hcong hcarry
    have h := hcarry 3 1 128 4 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    norm_num at h
  · -- m = 11: n = 352, carry at 11
    rw [hm11] at hn
    have he5 : e = 5 := by
      by_contra h
      interval_cases e <;> norm_num at hn <;> omega
    have hn352 : n = 352 := by rw [hn, he5]; norm_num
    rw [hn352] at hcong hcarry
    have h := hcarry 11 1 32 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    norm_num at h
  · -- m = 43: n = 344, Lucas modulo 43
    rw [hm43] at hn
    have he3 : e = 3 := by
      by_contra h
      interval_cases e <;> norm_num at hn <;> omega
    have hn344 : n = 344 := by rw [hn, he3]; norm_num
    rw [hn344] at hcong hcarry
    have : Fact (Nat.Prime 43) := ⟨by norm_num⟩
    have hluc := choose_mod_prime_step (p := 43) (m := 8) (by norm_num)
    have hdiv : 43 ∣ 344 ^ 3 := by norm_num
    have h1 : (1375 : ℕ).choose 343 ≡ 1 [MOD 43] := hcong.of_dvd hdiv
    have h2 : (31 : ℕ).choose 7 ≡ 1 [MOD 43] := hluc.symm.trans h1
    rw [choose_31_7] at h2
    norm_num [Nat.ModEq] at h2
  · -- m = 171: n = 342, carry at 19
    rw [hm171] at hn
    have he1 : e = 1 := by
      by_contra h
      interval_cases e <;> norm_num at hn <;> omega
    have hn342 : n = 342 := by rw [hn, he1]; norm_num
    rw [hn342] at hcong hcarry
    have h := hcarry 19 1 18 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    norm_num at h
