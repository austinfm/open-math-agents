import OMAReductions.R_oeis_a002450_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-!
For 1204 < n ≤ 2408 one has n % 16384 = n, so n is one of 1903, 1919, 2139, 2151,
2159, 2175, 2407 (the other four list members exceed 2408), and for each of them an
explicit number of Collatz steps (24, 34, 32, 70, 29, 32, 26) sends n below n.
The testBit hypothesis is not used.
-/

open OMA.S_oeis_a002450


theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hodd hmem hbit
  have hlt : n < 16384 := by omega
  rw [Nat.mod_eq_of_lt hlt] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | h | h | h | h
  · exact ⟨24, by decide +kernel⟩
  · exact ⟨34, by decide +kernel⟩
  · exact ⟨32, by decide +kernel⟩
  · exact ⟨70, by decide +kernel⟩
  · exact ⟨29, by decide +kernel⟩
  · exact ⟨32, by decide +kernel⟩
  · exact ⟨26, by decide +kernel⟩
  · exact absurd hhi (by omega)
  · exact absurd hhi (by omega)
  · exact absurd hhi (by omega)
  · exact absurd hhi (by omega)
