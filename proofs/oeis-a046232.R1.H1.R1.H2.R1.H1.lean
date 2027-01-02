import OMAReductions.R_oeis_a046232_R1_H1_R1_H2_R1

/-!
For 301 < k <= 602 with k % 4 = 1, k is 4*q + 1 with 75 < q <= 150, so there are seventy-five
candidates and none of them is 4^n + 1 for n >= 1 (the nearest are 257 and 1025).
A single kernel computation checks that the base-4 digits of (4*q + 1)^3 are not a palindrome
for every q in that range, so the palindrome hypothesis fails and the step holds.
-/

theorem OMA.solution : OMA.R_oeis_a046232_R1_H1_R1_H2_R1.H1 := by
  intro k h1 h2 h3 h4
  have hkq : 4 * (k / 4) + 1 = k := by
    have h := Nat.div_add_mod k 4
    rw [h3] at h
    exact h
  have hcheck : (List.range 151).all (fun q =>
      decide (q ≤ 75) ||
        decide ((Nat.digits 4 ((4 * q + 1) ^ 3)).reverse ≠ Nat.digits 4 ((4 * q + 1) ^ 3)))
      = true := by decide +kernel
  have hq : k / 4 < 151 := by omega
  have hall := List.all_eq_true.mp hcheck (k / 4) (List.mem_range.mpr hq)
  have hle : ¬ (k / 4 ≤ 75) := by omega
  simp only [hle, decide_false, Bool.false_or, decide_eq_true_eq] at hall
  rw [← hkq] at h4
  exact absurd h4 hall
