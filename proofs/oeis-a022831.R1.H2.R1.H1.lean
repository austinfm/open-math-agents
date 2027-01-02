import OMAReductions.R_oeis_a022831_R1_H2_R1
import Mathlib

/-! At a nonnegative value x = a n, if x exceeds the nth prime q n one
step subtracts q n, giving a smaller nonnegative value.  Otherwise one
step adds q n: if the sum still fits below the next prime we get the
double-addition case, and if not, the following step subtracts the next
prime, leaving a nonnegative value strictly below x. -/

open OMA.S_oeis_a022831

private noncomputable def q (n : ℕ) : ℤ := Nat.nth Nat.Prime n

theorem OMA.solution : OMA.R_oeis_a022831_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a022831_R1_H2_R1.H1
  change ∀ n : ℕ, 0 ≤ a n →
    (a n ≤ q n ∧ a n + q n ≤ q (n + 1)) ∨
    (0 ≤ a (n + 1) ∧ a (n + 1) < a n) ∨
    (0 ≤ a (n + 2) ∧ a (n + 2) < a n)
  have hprime : ∀ n, Nat.Prime (Nat.nth Nat.Prime n) :=
    fun n => Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
  have hpos : ∀ n, (0 : ℤ) < q n := by
    intro n
    have h := (hprime n).pos
    show (0 : ℤ) < (Nat.nth Nat.Prime n : ℤ)
    exact_mod_cast h
  have hmono : ∀ n, q n < q (n + 1) := by
    intro n
    have h := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr (Nat.lt_succ_self n)
    show (Nat.nth Nat.Prime n : ℤ) < (Nat.nth Nat.Prime (n + 1) : ℤ)
    exact_mod_cast h
  intro n hx
  have hqpos : (0 : ℤ) < q n := hpos n
  have hm : q n < q (n + 1) := hmono n
  by_cases hgt : q n < a n
  · have ha1 : a (n + 1) = a n - q n := by
      rw [OMA.S_oeis_a022831.a]
      change (if a n ≤ q n then a n + q n else a n - q n) = a n - q n
      rw [if_neg (by omega : ¬ a n ≤ q n)]
    right; left
    refine ⟨?_, ?_⟩ <;> rw [ha1] <;> omega
  · have hle : a n ≤ q n := by omega
    by_cases hsum : a n + q n ≤ q (n + 1)
    · exact Or.inl ⟨hle, hsum⟩
    · have hsumgt : q (n + 1) < a n + q n := by omega
      have ha1 : a (n + 1) = a n + q n := by
        rw [OMA.S_oeis_a022831.a]
        change (if a n ≤ q n then a n + q n else a n - q n) = a n + q n
        rw [if_pos hle]
      have hnext : q (n + 1) < a (n + 1) := by rw [ha1]; exact hsumgt
      have ha2 : a (n + 2) = a (n + 1) - q (n + 1) := by
        change a ((n + 1) + 1) = a (n + 1) - q (n + 1)
        rw [OMA.S_oeis_a022831.a]
        change (if a (n + 1) ≤ q (n + 1) then a (n + 1) + q (n + 1) else a (n + 1) - q (n + 1)) = a (n + 1) - q (n + 1)
        rw [if_neg (by omega : ¬ a (n + 1) ≤ q (n + 1))]
      right; right
      refine ⟨?_, ?_⟩
      · rw [ha2]; omega
      · rw [ha2, ha1]; omega
