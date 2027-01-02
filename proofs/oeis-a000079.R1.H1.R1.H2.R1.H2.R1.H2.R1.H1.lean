import OMAReductions.R_oeis_a000079_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
For 302 < n <= 604 the residues modulo 256 in {27, 91, 155, 251} leave only
n in {347, 411, 507, 539, 603}; since n < 65536, n % 65536 = n, so the exclusion list
removes 411 and 603. For 347, 507, 539 the iterates at 16, 16, 24 steps are 248, 362, 325.
-/

theorem OMA.solution : OMA.R_oeis_a000079_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hcls hnot
  have hnlt : n < 65536 := by omega
  have hmod : n % 65536 = n := Nat.mod_eq_of_lt hnlt
  rw [hmod] at hnot
  have hcases : n = 347 ∨ n = 411 ∨ n = 507 ∨ n = 539 ∨ n = 603 := by
    rcases hcls with h | h | h | h
    · have hdm := Nat.div_add_mod n 256
      rw [h] at hdm
      omega
    · have hdm := Nat.div_add_mod n 256
      rw [h] at hdm
      omega
    · have hdm := Nat.div_add_mod n 256
      rw [h] at hdm
      omega
    · have hdm := Nat.div_add_mod n 256
      rw [h] at hdm
      omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact ⟨16, by decide +kernel⟩
  · exfalso
    apply hnot
    decide +kernel
  · exact ⟨16, by decide +kernel⟩
  · exact ⟨24, by decide +kernel⟩
  · exfalso
    apply hnot
    decide +kernel
