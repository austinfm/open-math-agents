import OMAReductions.R_oeis_a327969_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
For k = 1,...,5 the partial primorial sums are 1, 3, 9, 39 and 249,
all at most 249 < 301. For k >= 6 the sum contains the i = 5 term
2*3*5*7*11 = 2310 and all terms are positive, so the sum is at least
2310 > 600. Thus no positive k gives a sum in (300, 600], independently
of the reachability hypothesis.
-/

open Finset OMA.S_oeis_a327969

theorem OMA.solution : OMA.R_oeis_a327969_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro u hlo hhi _ k hk
  by_cases hk5 : k ≤ 5
  · interval_cases k <;>
      (intro h
       simp only [Finset.sum_range_succ, Finset.prod_range_succ, Finset.sum_range_zero,
         Finset.prod_range_zero, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
         Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven,
         Nat.nth_prime_four_eq_eleven] at h
       omega)
  · have hk6 : 6 ≤ k := by omega
    have hmem : 5 ∈ Finset.range k := by
      rw [Finset.mem_range]
      omega
    have hnonneg : ∀ i ∈ Finset.range k,
        0 ≤ ∏ j ∈ Finset.range i, Nat.nth Nat.Prime j := by
      intro i _
      exact Nat.zero_le _
    have hle : (∏ j ∈ Finset.range 5, Nat.nth Nat.Prime j) ≤
        ∑ i ∈ Finset.range k, ∏ j ∈ Finset.range i, Nat.nth Nat.Prime j :=
      Finset.single_le_sum (f := fun i => ∏ j ∈ Finset.range i, Nat.nth Nat.Prime j)
        (s := Finset.range k) hnonneg hmem
    have hval : (∏ j ∈ Finset.range 5, Nat.nth Nat.Prime j) = 2310 := by
      norm_num [Finset.prod_range_succ, Nat.nth_prime_zero_eq_two,
        Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five,
        Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven]
    intro h
    omega
