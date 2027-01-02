import OMAReductions.R_oeis_a332786_R1_H2_R1_H2_R1_H2_R1
-- Parts of this file are adapted from proofs/oeis-a332786.R1.H2.R1.H2.R1.H1.lean
-- by @wholien: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a332786.R1.H2.R1.H2.R1.H1.lean
/-!
For 301 ≤ n ≤ 600 every mixed composite coprime to 6 admits a witness with e = 0:
choose a prime divisor p (with v_p(n) = 1) and m = n/p; a finite kernel check
verifies p^3 does not divide the numerator a(m). Prime powers and numbers
divisible by 2 or 3 are filtered out by the hypotheses.
-/

open OMA.S_oeis_a332786

private def test (n : ℕ) : Bool :=
  decide (2 ∣ n ∨ 3 ∣ n ∨ n.Prime) ||
  [5, 7, 11, 13, 17, 19, 23].any (fun p : ℕ => decide (p.Prime ∧ (n = p^2 ∨ n = p^3))) ||
  (List.range 50).any fun m =>
    let p := n / m
    decide (1 < m ∧ n = p*m ∧ 5 ≤ p ∧ ¬ p ∣ m ∧ p.Prime ∧ ¬ (p : ℤ)^3 ∣ a m)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem checked : (List.range 300).all (fun i => test (i+301)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a332786_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn hle hnp h2 h3 hpow
  have h := List.all_eq_true.mp checked (n-301) (List.mem_range.mpr (by omega))
  change test (n-301+301) = true at h
  rw [Nat.sub_add_cancel (by omega : 301 ≤ n)] at h
  simp only [test, Bool.or_eq_true, decide_eq_true_eq, h2, h3, hnp, false_or] at h
  rcases h with h | h
  · obtain ⟨p, _, hp⟩ := List.any_eq_true.mp h
    obtain ⟨hp, he | he⟩ := of_decide_eq_true hp
    · exact (hpow ⟨p, 2, hp, he⟩).elim
    · exact (hpow ⟨p, 3, hp, he⟩).elim
  · obtain ⟨m, _, hm⟩ := List.any_eq_true.mp h
    obtain ⟨hm, he, h5, hd, hp, ha⟩ := of_decide_eq_true hm
    exact ⟨n / m, 0, m, hp, h5, hm, hd, by simpa using he, by simpa using ha⟩
