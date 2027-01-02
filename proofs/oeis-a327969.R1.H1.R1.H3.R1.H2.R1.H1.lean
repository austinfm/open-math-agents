import OMAReductions.R_oeis_a327969_R1_H1_R1_H3_R1_H2_R1

-- Parts of this file are adapted from proofs/oeis-a327969.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.lean
-- by @huurou: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a327969.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.lean

/-!
For 301 <= y <= 600 the arithmetic derivative is strictly below 2310 and is never
one of the first primorials 2, 6, 30, 210; this is checked by kernel reduction over
all 300 values. Every primorial k# for k >= 5 is at least 2310, so equality with a
primorial is impossible. Reachability of y is not needed.
-/

open OMA.S_oeis_a327969

private def arithDerivByCount (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, (n / p) * n.primeFactorsList.count p

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 20000 in
private theorem checked : ∀ i : Fin 300,
    let d := arithDerivByCount (301 + i.val)
    d < 2310 ∧ d ≠ 2 ∧ d ≠ 6 ∧ d ≠ 30 ∧ d ≠ 210 := by
  decide +kernel

private theorem large_product (k : ℕ) (hk : 5 ≤ k) :
    2310 ≤ ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [Finset.prod_range_succ]
  | succ k _ ih =>
    rw [Finset.prod_range_succ]
    exact ih.trans (Nat.le_mul_of_pos_right _ (Nat.prime_nth_prime k).pos)

theorem OMA.solution : OMA.R_oeis_a327969_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro y lo hi _ k hk
  have h := checked ⟨y - 301, by omega⟩
  simp only [show 301 + (y - 301) = y by omega, arithDerivByCount, Nat.primeFactorsList_count_eq] at h
  unfold ad
  by_cases big : 5 ≤ k
  · exact ne_of_lt (lt_of_lt_of_le h.1 (large_product k big))
  have hlast : k < 5 := Nat.lt_of_not_ge big
  interval_cases k <;> norm_num [Finset.prod_range_succ] <;> omega
