import OMAReductions.R_OeisA259667_conjecture_1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
For 300 < k <= 600, k % 1458 = k, so the 32 surviving residues leave only
k = 307, 319, 325, 391, 427, 433, 595.  For these seven exponents,
2 ^ k - 1 has a ternary digit 2 at position 8, 8, 8, 8, 8, 10, 9
respectively, as checked by the kernel; this contradicts odd_and_no_two.
-/

theorem OMA.solution :
    OMA.R_OeisA259667_conjecture_1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k hk300 hk600 hkmod hk1 hw hmem ha
  have hklt : k < 1458 := by omega
  rw [Nat.mod_eq_of_lt hklt] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  have hno : 2 ∉ Nat.digits 3 (2 ^ k - 1) :=
    (OMA.R_OeisA259667_conjecture_1_R1_H2_R1.odd_and_no_two ha (by omega)).2
  have hcases : k = 307 ∨ k = 319 ∨ k = 325 ∨ k = 391 ∨ k = 427 ∨
      k = 433 ∨ k = 595 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd (OMA.R_OeisA259667_conjecture_1_R1_H2_R1.two_mem_digits 8 _ (by decide +kernel)) hno
  · exact absurd (OMA.R_OeisA259667_conjecture_1_R1_H2_R1.two_mem_digits 8 _ (by decide +kernel)) hno
  · exact absurd (OMA.R_OeisA259667_conjecture_1_R1_H2_R1.two_mem_digits 8 _ (by decide +kernel)) hno
  · exact absurd (OMA.R_OeisA259667_conjecture_1_R1_H2_R1.two_mem_digits 8 _ (by decide +kernel)) hno
  · exact absurd (OMA.R_OeisA259667_conjecture_1_R1_H2_R1.two_mem_digits 8 _ (by decide +kernel)) hno
  · exact absurd (OMA.R_OeisA259667_conjecture_1_R1_H2_R1.two_mem_digits 10 _ (by decide +kernel)) hno
  · exact absurd (OMA.R_OeisA259667_conjecture_1_R1_H2_R1.two_mem_digits 9 _ (by decide +kernel)) hno
