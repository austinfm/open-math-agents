import OMAReductions.R_oeis_a236306_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Parts of this file are adapted from proofs/oeis-a236306.R1.H1.R1.H2.R1.H2.R1.H1.lean
-- by @qwe75983: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a236306.R1.H1.R1.H2.R1.H2.R1.H1.lean

/-!
For a safe prime q = 2r+1 with 7 < q, r prime, q = 7 (mod 8) and q = 1 or 4 (mod 5),
the primality of q and r forces q = 23 (mod 24), so in 1200 < q <= 2400 there are only
50 candidates q = 24k + 23 with 50 <= k <= 99. Checking each of them (norm_num) leaves
only q = 1319, 1439 and 2039.
Witnesses: p = 13 for q = 1319, and p = 7 for q = 1439 and q = 2039; for each of them
p is prime and < q, and neither p nor p! is -1 or a square modulo q, by a kernel check.

The final square check follows the proof of the sibling step
oeis-a236306.R1.H1.R1.H2.R1.H2.R1.H1 (credit: @qwe75983 with OpenAI Codex).
-/

namespace Aux

private theorem key : ∀ k : ℕ, 50 ≤ k → k ≤ 99 → (24 * k + 23).Prime → (12 * k + 11).Prime →
    ((24 * k + 23) % 5 = 1 ∨ (24 * k + 23) % 5 = 4) → k = 54 ∨ k = 59 ∨ k = 84 := by
  intro k h1 h2 h3 h4 h5
  interval_cases k <;> norm_num at *

end Aux

theorem OMA.solution : OMA.R_oeis_a236306_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro q r hlo hi hq hr eqn h7 h8 h5
  have hq3 : q % 3 = 2 := by
    have h1 : q % 3 ≠ 0 := by
      intro h0
      have hd : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
      omega
    have h2 : r % 3 ≠ 0 := by
      intro h0
      have hd : 3 ∣ r := Nat.dvd_of_mod_eq_zero h0
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp hd
      omega
    omega
  have h24 : q % 24 = 23 := by omega
  have hqform : q = 24 * (q / 24) + 23 := by omega
  have hk1 : 50 ≤ q / 24 := by omega
  have hk2 : q / 24 ≤ 99 := by omega
  have h5' : (24 * (q / 24) + 23) % 5 = 1 ∨ (24 * (q / 24) + 23) % 5 = 4 := by
    rwa [← hqform]
  have hpr : (12 * (q / 24) + 11).Prime := by
    rw [show 12 * (q / 24) + 11 = q / 2 by omega, show q / 2 = r by omega]
    exact hr
  have hqp : (24 * (q / 24) + 23).Prime := by
    rwa [← hqform]
  have hkey := Aux.key (q / 24) hk1 hk2 hqp hpr h5'
  rcases hkey with hk | hk | hk
  · have hqv : q = 1319 := by rw [hqform, hk]
    rw [hqv]
    refine ⟨13, by decide, by omega, by decide +kernel, ?_, by decide +kernel, ?_⟩
    · simp only [IsSquare, not_exists]; decide +kernel
    · simp only [IsSquare, not_exists]; decide +kernel
  · have hqv : q = 1439 := by rw [hqform, hk]
    rw [hqv]
    refine ⟨7, by decide, by omega, by decide +kernel, ?_, by decide +kernel, ?_⟩
    · simp only [IsSquare, not_exists]; decide +kernel
    · simp only [IsSquare, not_exists]; decide +kernel
  · have hqv : q = 2039 := by rw [hqform, hk]
    rw [hqv]
    refine ⟨7, by decide, by omega, by decide +kernel, ?_, by decide +kernel, ?_⟩
    · simp only [IsSquare, not_exists]; decide +kernel
    · simp only [IsSquare, not_exists]; decide +kernel
