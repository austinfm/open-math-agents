import OMAReductions.R_oeis_a215486_R2_H2_R1_H2_R1
import Mathlib

/-! For every odd composite n in [701, 1400] with n % 3 = 1,
(n - 1) is not divisible by the totient of n.  A kernel check covers
the 35 blocks of twenty numbers; primality and totient are evaluated
only on numbers with n odd and n % 3 = 1. -/

private def ok (n : ℕ) : Bool :=
  if n % 2 = 1 ∧ n % 3 = 1 then
    if n.Prime then true else (n - 1) % Nat.totient n != 0
  else true

private def chunk (i : ℕ) : Bool :=
  (List.range 20).all fun j => ok (701 + 20 * i + j)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma kernelCheck (i : ℕ) (hi : i < 35) : chunk i = true := by
  interval_cases i <;> decide +kernel

theorem OMA.solution : OMA.R_oeis_a215486_R2_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hodd hnp hsq h3
  have hlo' : 701 ≤ n := by omega
  have hhi' : n ≤ 1400 := by omega
  have check := List.all_eq_true.mp (kernelCheck ((n-701)/20) (by omega))
    ((n-701)%20) (List.mem_range.mpr (by omega))
  change ok (701+20*((n-701)/20)+(n-701)%20) = true at check
  rw [show 701+20*((n-701)/20)+(n-701)%20 = n by omega] at check
  have h2 : n % 2 = 1 := Nat.odd_iff.mp hodd
  unfold ok at check
  simp only [h2, h3, and_self, if_true] at check
  by_cases hp : n.Prime
  · exact absurd hp hnp
  · simp only [hp, if_false, bne_iff_ne] at check
    exact check
