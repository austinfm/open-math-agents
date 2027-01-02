import OMAReductions.R_oeis_a079629_R2_H1_R1_H2_R1
-- Parts of this file are adapted from proofs/oeis-a079629.R2.H1.R1.H1.lean
-- by @emirhanbakir: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a079629.R2.H1.R1.H1.lean

/-!
Proof of `OMA.R_oeis_a079629_R2_H1_R1_H2_R1.H1`: for every `p ∈ (2023, 4046]` with
`p % 4 = 1`, if `p` and `p + 2` are both prime then `p` is one of the 22 explicit twin
primes with `p % 4 = 1` in that range. Each of these has an explicit twin prime witness `r` with
`p ^ 2 < r` and `r + 2 < (p + 2) ^ 2`; primality of `r` and `r + 2` (both below
`4003 ^ 2`) is certified by odd trial division up to `4001` via `decide +kernel`.
-/

namespace OMA.Proof_oeis_a079629_R2_H1_R1_H2_R1_H1

private def noOddDiv (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 => decide (n % d ≠ 0) && noOddDiv n (d + 2) fuel

private lemma noOddDiv_spec {n d fuel m : ℕ} (h : noOddDiv n d fuel = true)
    (hm_ge : d ≤ m) (hm_lt : m < d + 2 * fuel) (hodd : m % 2 = d % 2) :
    n % m ≠ 0 := by
  induction fuel generalizing d with
  | zero => omega
  | succ fuel ih =>
    simp only [noOddDiv, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases heq : m = d
    · subst heq
      exact h.1
    · exact ih h.2 (by omega) (by omega) (by omega)

private lemma noOddDiv_of_prime {p d fuel : ℕ} (hp : p.Prime)
    (hd : 2 ≤ d) (hlt : d + 2 * fuel ≤ p) : noOddDiv p d fuel = true := by
  induction fuel generalizing d with
  | zero => rfl
  | succ fuel ih =>
    simp only [noOddDiv, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, ih (by omega) (by omega)⟩
    intro hmod
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

private lemma prime_of_noOddDiv {n : ℕ} (hn2 : 2 ≤ n) (hodd : n % 2 = 1)
    (hlt : n < 4003 * 4003) (hnd : noOddDiv n 3 2000 = true) : n.Prime := by
  rw [Nat.prime_def_lt]
  refine ⟨hn2, fun d hd hdn => ?_⟩
  by_contra hd1
  have hd2 : 2 ≤ d := by
    have : d ≠ 0 := by
      rintro rfl
      rw [zero_dvd_iff] at hdn
      omega
    omega
  have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
  have hq2 : 2 ≤ n / d := by
    by_contra hq
    have hq1 : n / d ≤ 1 := by omega
    have : d * (n / d) ≤ d * 1 := Nat.mul_le_mul_left d hq1
    omega
  set m := min d (n / d)
  have hm2 : 2 ≤ m := le_min hd2 hq2
  have hmdvd : m ∣ n := by
    dsimp only [m]
    rcases min_cases d (n / d) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm]; exact hdn
    · rw [hm]; exact ⟨d, by rw [mul_comm, hmul]⟩
  have hmsq : m * m ≤ n := by
    have h1 : m ≤ d := min_le_left _ _
    have h2 : m ≤ n / d := min_le_right _ _
    calc m * m ≤ d * (n / d) := Nat.mul_le_mul h1 h2
      _ = n := hmul
  have hmlt : m < 4003 := by
    by_contra hge
    have : 4003 * 4003 ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hmodd : m % 2 = 1 := by
    by_contra heven
    have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
    have h2n : 2 ∣ n := dvd_trans h2m hmdvd
    omega
  have hne : n % m ≠ 0 := noOddDiv_spec hnd (by omega) (by omega) (by omega)
  exact hne (Nat.mod_eq_zero_of_dvd hmdvd)

private def witnesses : List (ℕ × ℕ) :=
  [(2081, 4330661),
  (2129, 4532951),
  (2141, 4584119),
  (2237, 5004401),
  (2309, 5331617),
  (2381, 5669537),
  (2549, 6497807),
  (2657, 7059737),
  (2729, 7447499),
  (2789, 7778591),
  (2801, 7845791),
  (2969, 8815307),
  (3257, 10608317),
  (3329, 11082371),
  (3389, 11485379),
  (3461, 11978579),
  (3557, 12652331),
  (3581, 12823607),
  (3821, 14600357),
  (3917, 15343019),
  (3929, 15437369),
  (4001, 16008449)]

private def checkWitness (pr : ℕ × ℕ) : Bool :=
  let p := pr.1
  let r := pr.2
  decide (2 ≤ r ∧ r % 2 = 1 ∧ r + 2 < 4003 * 4003 ∧ p ^ 2 < r ∧ r + 2 < (p + 2) ^ 2) &&
    noOddDiv r 3 2000 && noOddDiv (r + 2) 3 2000

private def checkStep (i : ℕ) : Bool :=
  let p := 2025 + 4 * i
  witnesses.any (fun pr => pr.1 == p) || !(noOddDiv p 3 31) || !(noOddDiv (p + 2) 3 31)

private def checkSteps : ℕ → Bool
  | 0 => true
  | n + 1 => checkStep n && checkSteps n

private lemma checkSteps_spec {n i : ℕ} (h : checkSteps n = true) (hi : i < n) :
    checkStep i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [checkSteps, Bool.and_eq_true] at h
    by_cases heq : i = n
    · subst heq
      exact h.1
    · exact ih h.2 (by omega)

private lemma h_steps : checkSteps 506 = true := by decide +kernel

private lemma h_wit_1 : (witnesses.take 11).all checkWitness = true := by decide +kernel

private lemma h_wit_2 : (witnesses.drop 11).all checkWitness = true := by decide +kernel

private lemma h_wit_all : witnesses.all checkWitness = true := by
  have h := List.take_append_drop 11 witnesses
  rw [← h, List.all_append, h_wit_1, h_wit_2]
  rfl

end OMA.Proof_oeis_a079629_R2_H1_R1_H2_R1_H1

open OMA.Proof_oeis_a079629_R2_H1_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a079629_R2_H1_R1_H2_R1.H1 := by
  intro p hlo hhi hp hp2 hmod
  have hi_lt : (p - 2025) / 4 < 506 := by omega
  have hp_eq : 2025 + 4 * ((p - 2025) / 4) = p := by omega
  have hstep := checkSteps_spec h_steps hi_lt
  simp only [checkStep, hp_eq, Bool.or_eq_true, Bool.not_eq_true'] at hstep
  have hnd1 : noOddDiv p 3 31 = true := noOddDiv_of_prime hp (by omega) (by omega)
  have hnd2 : noOddDiv (p + 2) 3 31 = true := noOddDiv_of_prime hp2 (by omega) (by omega)
  have hany : witnesses.any (fun pr => pr.1 == p) = true := by
    rcases hstep with (h | h) | h
    · exact h
    · rw [hnd1] at h; contradiction
    · rw [hnd2] at h; contradiction
  rw [List.any_eq_true] at hany
  rcases hany with ⟨⟨q, r⟩, hmem, hqp⟩
  simp only [beq_iff_eq] at hqp
  subst hqp
  have hcw : checkWitness (q, r) = true := List.all_eq_true.mp h_wit_all (q, r) hmem
  simp only [checkWitness, Bool.and_eq_true, decide_eq_true_eq] at hcw
  rcases hcw with ⟨⟨⟨hr2, hrodd, hrlt, hgt, hlt2⟩, hrnd⟩, hr2nd⟩
  refine ⟨r, ?_, ?_, hgt, hlt2⟩
  · exact prime_of_noOddDiv hr2 hrodd (by omega) hrnd
  · exact prime_of_noOddDiv (by omega) (by omega) hrlt hr2nd
