import OMAReductions.R_oeis_a243700_R1_H2_R1_H1_R1_H3_R1
import Mathlib

/-!
Take m = n / 2 in the counting inequality 2 T(n) + m <= n + T(m) + F(m) + 1.
Once 6 F(m) <= m holds for all m >= M, the bound 100 T(n) <= 39 n + 100 D with
D = T 0 + F 0 + 1 + (2 M + 2) is proved by strong induction on n: for n < 2M + 1 it comes
from the inequality at m = 0, and otherwise 266 m >= 133 (n - 1) makes the coefficient of
F(m) fit. For n >= 100 D this gives 100 T(n) <= 40 n, i.e. 5 T(n) <= 2 n.
-/

theorem OMA.solution :
    OMA.R_oeis_a243700_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro T F hrec hF
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hF
  set D := T 0 + F 0 + 1 + (2 * M + 2) with hD
  have key : ∀ n, 100 * T n ≤ 39 * n + 100 * D := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases lt_or_ge n (2 * M + 1) with hlt | hge
      · have h1 := hrec 0 n (by omega : 2 * 0 ≤ n)
        omega
      · set m := n / 2 with hm
        have h2m : 2 * m ≤ n := by
          rw [hm]
          exact Nat.mul_div_le n 2
        have hm_lt : m < n := by
          rw [hm]
          exact Nat.div_lt_self (by omega) (by decide)
        have hmM : M ≤ m := by
          rw [hm]
          exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega)
        have hFm : 6 * F m ≤ m := hM m hmM
        have hrecn := hrec m n h2m
        have ihm := ih m hm_lt
        have h2m' : n ≤ 2 * m + 1 := by
          have hdm := Nat.div_add_mod n 2
          rw [← hm] at hdm
          omega
        omega
  refine Filter.eventually_atTop.mpr ⟨100 * D, ?_⟩
  intro n hn
  have h := key n
  omega
