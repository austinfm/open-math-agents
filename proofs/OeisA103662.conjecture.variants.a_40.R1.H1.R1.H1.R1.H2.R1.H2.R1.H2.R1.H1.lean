import OMAReductions.R_OeisA103662_conjecture_variants_a_40_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-! For every k in 1201..2400 not divisible by 5, a zero occurs among the
last 73 decimal digits of 2^(40*k).  A kernel-checked recurrence modulo
10^73 scans these suffixes. -/

open OMA.R_OeisA103662_conjecture_variants_a_40_R1 (zero_mem_digits_of_div_mod_zero)

namespace Aux

private def M : ℕ := 10 ^ 73

private def step (r : ℕ) : ℕ := (r * 2 ^ 40) % M

private theorem step_res (k : ℕ) :
    step (2 ^ (40 * k) % M) = 2 ^ (40 * (k + 1)) % M := by
  unfold step
  have hb : 2 ^ 40 < M := by norm_num [M]
  calc
    ((2 ^ (40 * k) % M) * 2 ^ 40) % M
        = ((2 ^ (40 * k) % M) * (2 ^ 40 % M)) % M := by
            rw [Nat.mod_eq_of_lt hb]
    _ = (2 ^ (40 * k) * 2 ^ 40) % M := (Nat.mul_mod _ _ M).symm
    _ = 2 ^ (40 * k + 40) % M := by rw [← pow_add]
    _ = 2 ^ (40 * (k + 1)) % M := by
      rw [show 40 * k + 40 = 40 * (k + 1) by omega]

private def findZero (r : ℕ) : ℕ → Option ℕ
  | 0 => none
  | d + 1 =>
      if r % 10 = 0 then some 0
      else
        match findZero (r / 10) d with
        | some i => some (i + 1)
        | none => none

private theorem findZero_sound : ∀ d r i, findZero r d = some i →
    i < d ∧ (r / 10 ^ i) % 10 = 0 := by
  intro d
  induction d with
  | zero =>
      intro r i h
      simp [findZero] at h
  | succ d ih =>
      intro r i h
      simp only [findZero] at h
      split_ifs at h with hz
      · simp only [Option.some.injEq] at h
        subst i
        refine ⟨by omega, ?_⟩
        simpa using hz
      · cases hfind : findZero (r / 10) d with
        | none =>
            rw [hfind] at h
            simp at h
        | some j =>
            rw [hfind] at h
            simp only [Option.some.injEq] at h
            subst i
            obtain ⟨hjd, hdig⟩ := ih (r / 10) j hfind
            refine ⟨by omega, ?_⟩
            rw [pow_succ', ← Nat.div_div_eq_div_mul]
            exact hdig

private theorem div_pow_digit (X i : ℕ) :
    (X % 10 ^ (i + 1)) / 10 ^ i = (X / 10 ^ i) % 10 := by
  let q := 10 ^ i
  have hq : 0 < q := Nat.pow_pos (by decide)
  let A := X / q
  let r := X % q
  have hX : q * A + r = X := Nat.div_add_mod X q
  have hr : r < q := Nat.mod_lt X hq
  have hA : 10 * (A / 10) + A % 10 = A := Nat.div_add_mod A 10
  have hsplit : X = (q * (A % 10) + r) + (A / 10) * (q * 10) := by
    calc
      X = q * A + r := hX.symm
      _ = q * (10 * (A / 10) + A % 10) + r := by rw [hA]
      _ = (q * (A % 10) + r) + (A / 10) * (q * 10) := by ring
  have hlt : q * (A % 10) + r < q * 10 := by
    have hd : A % 10 < 10 := Nat.mod_lt A (by decide)
    calc
      q * (A % 10) + r < q * (A % 10) + q := Nat.add_lt_add_left hr _
      _ = q * (A % 10 + 1) := by ring
      _ ≤ q * 10 := Nat.mul_le_mul_left q (by omega)
  have hmod : X % (q * 10) = q * (A % 10) + r := by
    rw [hsplit, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  rw [show 10 ^ (i + 1) = q * 10 by rw [pow_succ]]
  rw [hmod]
  have hdiv : (q * (A % 10) + r) / q = A % 10 := by
    rw [add_comm, Nat.add_mul_div_left r (A % 10) hq]
    have hr0 : r / q = 0 := Nat.div_eq_of_lt hr
    rw [hr0, zero_add]
  rw [hdiv]

private theorem digit_mod_of_mod (N i : ℕ) (hi : i < 73) :
    ((N % M) / 10 ^ i) % 10 = (N / 10 ^ i) % 10 := by
  have hdvd : 10 ^ (i + 1) ∣ M := by
    unfold M
    exact Nat.pow_dvd_pow 10 (by omega)
  have hmod := Nat.mod_mod_of_dvd N hdvd
  calc
    ((N % M) / 10 ^ i) % 10
        = (N % M % 10 ^ (i + 1)) / 10 ^ i := by
            rw [div_pow_digit (N % M) i]
    _ = (N % 10 ^ (i + 1)) / 10 ^ i := by rw [hmod]
    _ = (N / 10 ^ i) % 10 := div_pow_digit N i

private def checkFrom : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, k, r =>
      if 1201 ≤ k ∧ k % 5 ≠ 0 then
        match findZero r 73 with
        | none => false
        | some _ => checkFrom fuel (k + 1) (step r)
      else checkFrom fuel (k + 1) (step r)

private theorem checkFrom_sound :
    ∀ fuel k r, r = 2 ^ (40 * k) % M → checkFrom fuel k r = true →
      ∀ j, k ≤ j → j < k + fuel → 1201 ≤ j → j % 5 ≠ 0 →
        ∃ i, i < 73 ∧ (2 ^ (40 * j) / 10 ^ i) % 10 = 0 := by
  intro fuel
  induction fuel with
  | zero =>
      intro k r _ _ j hkj hjf _ _
      omega
  | succ fuel ih =>
      intro k r hr h j hkj hjf h1201 h5
      have hstep : step r = 2 ^ (40 * (k + 1)) % M := by
        rw [hr]
        exact step_res k
      by_cases cond : 1201 ≤ k ∧ k % 5 ≠ 0
      · simp only [checkFrom, if_pos cond] at h
        cases hfz : findZero r 73 with
        | none =>
            rw [hfz] at h
            simp at h
        | some i0 =>
            rw [hfz] at h
            simp at h
            by_cases hjk : j = k
            · subst j
              obtain ⟨hi73, hdig⟩ := findZero_sound 73 r i0 hfz
              refine ⟨i0, hi73, ?_⟩
              rw [← digit_mod_of_mod _ i0 hi73, ← hr]
              exact hdig
            · exact ih (k + 1) (step r) hstep h j (by omega) (by omega) h1201 h5
      · simp only [checkFrom, if_neg cond] at h
        have hne : j ≠ k := by
          intro hjk
          subst j
          exact cond ⟨h1201, h5⟩
        exact ih (k + 1) (step r) hstep h j (by omega) (by omega) h1201 h5

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem scan_ok : checkFrom 2401 0 1 = true := by
  decide +kernel

private theorem pow10_lt (k i : ℕ) (hk : 1201 ≤ k) (hi : i < 73) :
    10 ^ i < 2 ^ (40 * k) := by
  calc
    10 ^ i ≤ 10 ^ 72 := Nat.pow_le_pow_right (by decide) (by omega)
    _ < 2 ^ 240 := by norm_num
    _ ≤ 2 ^ (40 * k) := Nat.pow_le_pow_right (by decide) (by omega)

end Aux

theorem OMA.solution :
    OMA.R_OeisA103662_conjecture_variants_a_40_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k s hlo hhi h1024 h5 hs hdiv hmod hno
  have h1201 : 1201 ≤ k := by omega
  have h5mod : k % 5 ≠ 0 := by
    intro hz
    exact h5 (Nat.dvd_iff_mod_eq_zero.mpr hz)
  have hr0 : (1 : ℕ) = 2 ^ (40 * 0) % Aux.M := by
    norm_num [Aux.M]
  have hw := Aux.checkFrom_sound 2401 0 1 hr0 Aux.scan_ok k
    (by omega) (by omega) h1201 h5mod
  obtain ⟨i, hi73, hdig⟩ := hw
  have hpos : 0 < 2 ^ (40 * k) / 10 ^ i := by
    apply Nat.div_pos
    · exact Nat.le_of_lt (Aux.pow10_lt k i h1201 hi73)
    · exact Nat.pow_pos (by decide)
  exact zero_mem_digits_of_div_mod_zero hpos hdig
