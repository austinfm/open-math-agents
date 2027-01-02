import OMAReductions.R_oeis_a002450_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! For 1204 < n <= 2408 and n odd, n % 16384 = n, so the residue list leaves only the
seven numbers 1383, 1407, 1627, 1639, 1663, 1883, 1895. For 1627 and 1883 the tested bit
of the mask (index 6*512 and 9*512, as n / 16384 % 512 = 0) is 0, so the bit hypothesis
fails. For the other five the bit is 1 and an explicit Collatz iterate drops below n:
1383 -> 712 (63 steps), 1407 -> 1256 (132 steps), 1639 -> 1424 (70 steps),
1663 -> 1424 (39 steps), 1895 -> 1622 (39 steps). -/

open OMA.S_oeis_a002450

open OMA.R_oeis_a002450_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

set_option maxRecDepth 100000 in
theorem OMA.solution :
    OMA.R_oeis_a002450_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hodd hmem hbit
  rw [Nat.mod_eq_of_lt (by omega : n < 16384)] at hmem hbit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · omega
  · omega
  · exact ⟨63, by decide⟩
  · exact ⟨132, by decide⟩
  · exfalso
    exact absurd hbit (by decide)
  · exact ⟨70, by decide⟩
  · exact ⟨39, by decide⟩
  · exfalso
    exact absurd hbit (by decide)
  · exact ⟨39, by decide⟩
