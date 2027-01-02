import OMAReductions.R_oeis_a107360_R1_H3_R1_H1_R1_H2_R1
-- Parts of this file are adapted from proofs/oeis-a107360.R1.H3.R1.H1.R1.H1.lean
-- by @wholien: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a107360.R1.H3.R1.H1.R1.H1.lean

/-!
For every prime `306 < p ≤ 612` with `p % 3 = 1`, we certify a small prime divisor of
either `2 ^ p - 1` (entries with flag true) or `(2 ^ p + 1) / 3` (entries with flag false),
except for `p = 409`, where `3 ^ (2 ^ 409 - 2) mod (2 ^ 409 - 1) ≠ 1` is a Fermat witness
that `2 ^ 409 - 1` is composite. Hence `small_witness` supplies a prime `q` with
`orderOf (4 : ZMod q) = p`, and the required bounds follow.
-/

open OMA.S_oeis_a107360 OMA.R_oeis_a107360_R1_H3_R1

private def cert : List (ℕ × ℕ × Bool) :=
  [(307, 14608903, true),
  (313, 10960009, true),
  (331, 5297, false),
  (337, 18199, true),
  (349, 131282633, false),
  (367, 2203, false),
  (373, 60427, false),
  (379, 180818808679, true),
  (397, 2383, true),
  (421, 4211, false),
  (433, 2837017, false),
  (439, 3740281, false),
  (457, 150327409, true),
  (463, 11113, true),
  (487, 4871, true),
  (499, 20959, true),
  (523, 36667531, false),
  (541, 86561, false),
  (547, 5471, true),
  (571, 5711, true),
  (577, 3463, true),
  (601, 3607, true),
  (607, 115331, false)]

private def certOk (p : ℕ) : Bool :=
  cert.any fun t =>
    t.1 == p &&
    if t.2.2 then
      decide (1 < t.2.1) && decide (t.2.1 < 2 ^ p - 1) &&
        decide (t.2.1 ∣ 2 ^ p - 1)
    else
      decide (1 < t.2.1) && decide (t.2.1 < (2 ^ p + 1) / 3) &&
        decide (t.2.1 ∣ (2 ^ p + 1) / 3)

set_option maxHeartbeats 4000000 in
private theorem sieve : ∀ i : Fin 306, let p := i.val + 307;
    p % 3 = 1 → p.Prime → p = 409 ∨ certOk p = true := by
  decide +kernel

private def modPow (a e m : ℕ) : ℕ :=
  if h : e = 0 then 1 % m
  else
    let r := modPow (a * a % m) (e / 2) m
    if e % 2 = 0 then r else a * r % m
termination_by e
decreasing_by omega

private lemma modPow_eq (a e m : ℕ) (hm : 0 < m) : modPow a e m = a ^ e % m := by
  induction e using Nat.strong_induction_on generalizing a with
  | h e ih =>
    rw [modPow]
    by_cases he : e = 0
    · subst e
      simp
    · rw [dif_neg he]
      have hlt : e / 2 < e := by omega
      have hrec := ih (e / 2) hlt (a * a % m)
      have hmod : ((a * a % m) ^ (e / 2)) % m = a ^ (2 * (e / 2)) % m := by
        have h := (Nat.mod_modEq (a * a) m).pow (e / 2)
        rw [Nat.ModEq] at h
        have hsq : a * a = a ^ 2 := by ring
        rw [hsq] at h ⊢
        rw [← pow_mul] at h
        exact h
      dsimp only
      rw [hrec, hmod]
      rcases Nat.mod_two_eq_zero_or_one e with hpar | hodd
      · have h2k : 2 * (e / 2) = e := by omega
        rw [if_pos hpar, h2k]
      · have hne0 : e % 2 ≠ 0 := by omega
        have h2k1 : 2 * (e / 2) + 1 = e := by omega
        rw [if_neg hne0]
        conv_rhs => rw [← h2k1]
        rw [pow_succ, Nat.mul_mod (a ^ (2 * (e / 2))) a m]
        rw [Nat.mul_mod a (a ^ (2 * (e / 2)) % m) m]
        simp only [Nat.mod_mod, mul_comm]

private lemma not_prime_of_pow_mod_ne_one {n a : ℕ} (hn : 2 ≤ n) (ha : ¬ n ∣ a)
    (h : a ^ (n - 1) % n ≠ 1 % n) : ¬ n.Prime := by
  intro hp
  let : Fact n.Prime := ⟨hp⟩
  have hne : (a : ZMod n) ≠ 0 := by
    intro hz
    exact ha ((ZMod.natCast_eq_zero_iff a n).mp hz)
  have hpow : (a : ZMod n) ^ (n - 1) = 1 := ZMod.pow_card_sub_one_eq_one hne
  have hnat : ((a ^ (n - 1) : ℕ) : ZMod n) = (1 : ℕ) := by
    push_cast
    exact hpow
  have hmod := (ZMod.natCast_eq_natCast_iff (a ^ (n - 1)) 1 n).mp hnat
  rw [Nat.ModEq] at hmod
  exact h hmod

private theorem witness_409 :
    modPow 3 (2 ^ 409 - 1 - 1) (2 ^ 409 - 1) ≠ 1 := by
  decide +kernel

private theorem not_prime_409 : ¬ (2 ^ 409 - 1).Prime := by
  have h8 : 8 ≤ 2 ^ 409 := by
    have hle : 2 ^ 3 ≤ 2 ^ 409 := Nat.pow_le_pow_right (by decide : 0 < 2) (by norm_num)
    norm_num at hle
    exact hle
  have hn : 2 ≤ 2 ^ 409 - 1 := by omega
  have hna : ¬ (2 ^ 409 - 1) ∣ 3 := by
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 3) hd
    omega
  apply not_prime_of_pow_mod_ne_one (n := 2 ^ 409 - 1) (a := 3) hn hna
  have hm : 0 < 2 ^ 409 - 1 := by omega
  have hone : 1 % (2 ^ 409 - 1) = 1 := Nat.mod_eq_of_lt (by omega)
  rw [hone]
  rw [← modPow_eq 3 (2 ^ 409 - 1 - 1) (2 ^ 409 - 1) hm]
  exact witness_409

theorem OMA.solution : OMA.R_oeis_a107360_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro p hp hle prime hres hna
  have hp6 : 6 ≤ p := by omega
  have ho : Odd p := prime.odd_of_ne_two (by omega)
  have hs := sieve ⟨p - 307, by omega⟩
  simp only [Nat.sub_add_cancel (by omega : 307 ≤ p)] at hs
  have hcase := hs hres prime
  have hbad : ¬ (2 ^ p - 1).Prime ∨ ¬ ((2 ^ p + 1) / 3).Prime := by
    rcases hcase with rfl | hcert
    · exact Or.inl not_prime_409
    unfold certOk at hcert
    rw [List.any_eq_true] at hcert
    rcases hcert with ⟨⟨q0, d, flag⟩, hmem, hq⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hq
    rcases hq with ⟨hqeq, hcond⟩
    subst hqeq
    cases flag
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨hgt, hlt⟩, hdvd⟩
      exact Or.inr (Nat.not_prime_of_dvd_of_ne hdvd (by omega) (by omega))
    · simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨hgt, hlt⟩, hdvd⟩
      exact Or.inl (Nat.not_prime_of_dvd_of_ne hdvd (by omega) (by omega))
  obtain ⟨q,hq,hq3,hsq,h4⟩ := small_witness hp6 prime ho hbad
  obtain ⟨hord, hdvd⟩ := orderOf_four_eq_and_two_mul_dvd prime ho hq hq3 h4
  have hpos := Nat.le_of_dvd (by omega : 0 < q-1) hdvd
  have hne' : q ≠ 2*p+1 := by
    rintro rfl
    exact Nat.not_prime_of_dvd_of_ne (by omega : 3 ∣ 2*p+1) (by decide) (by omega) hq
  exact ⟨q,hq,by omega,hdvd,hsq,hord⟩
