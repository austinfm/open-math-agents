import OMAReductions.R_oeis_a002450_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
For 1204 < n <= 2408 we have n < 16384, so n % 16384 = n and membership
in the eleven-element list leaves only 1383, 1663, 1919, 2175.
The four Collatz trajectories below reach smaller numbers:
1383 at step 66 reaches 89, 1663 at step 43 reaches 89,
1919 at step 36 reaches 365, and 2175 at step 32 reaches 1103.
Thus the required witness t exists in every case.
-/

open OMA.S_oeis_a002450

theorem OMA.solution :
    OMA.R_oeis_a002450_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hodd hmem hbit
  have hnmod : n % 16384 = n := Nat.mod_eq_of_lt (by omega)
  rw [hnmod] at hmem
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · omega
  · omega
  · exact ⟨66, by decide +kernel⟩
  · exact ⟨43, by decide +kernel⟩
  · exact ⟨36, by decide +kernel⟩
  · exact ⟨32, by decide +kernel⟩
  · omega
  · omega
  · omega
