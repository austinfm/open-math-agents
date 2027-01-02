import OMAReductions.R_OeisA2426_conjecture_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-! The hypothesis p = 5 forces p to be 5, and a 5 = 51.
Since 5^4 = 625, 51 is not congruent to 1 modulo 625. -/

theorem OMA.solution : OMA.R_OeisA2426_conjecture_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro p hp h5 hp5
  subst p
  have ha : OeisA2426.a 5 = 51 := by decide +kernel
  rw [ha]
  norm_num
