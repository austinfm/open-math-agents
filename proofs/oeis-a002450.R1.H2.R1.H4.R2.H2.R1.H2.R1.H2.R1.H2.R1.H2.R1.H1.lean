import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! The bounds and the congruence force n = 1263 or n = 2287; explicit Collatz
iterates of 42 and 81 steps reach 811 < 1263 and 1256 < 2287. -/

theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H4_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hodd hmod hbit
  have hn : n = 1263 ∨ n = 2287 := by omega
  rcases hn with rfl | rfl
  · exact ⟨42, by decide +kernel⟩
  · exact ⟨81, by decide +kernel⟩
