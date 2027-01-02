import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! For 1204 < n <= 2408 we have n < 131072, so n % 131072 = n and n / 131072 % 128 = 0;
the residue list leaves only 1255, 1263, 1279, 1503, 1511, 1767, 1791. Of these only 1263
has the tested bit of the mask (index 12*128 = 1536) set; for the other six the bit test
fails. For 1263 the Collatz map drops below 1263 after 42 steps: collatz^[42] 1263 = 811. -/

open OMA.S_oeis_a002450

open OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

set_option maxRecDepth 100000 in
theorem OMA.solution :
    OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hodd hmem hbit
  rw [Nat.mod_eq_of_lt (by omega : n < 131072)] at hmem hbit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso
    exact absurd hlo (by decide)
  · exfalso
    exact absurd hlo (by decide)
  · exfalso
    exact absurd hlo (by decide)
  · exfalso
    exact absurd hlo (by decide)
  · exfalso
    exact absurd hlo (by decide)
  · exfalso
    exact absurd hlo (by decide)
  · exfalso
    exact absurd hlo (by decide)
  · exfalso
    exact absurd hlo (by decide)
  · exfalso
    exact absurd hlo (by decide)
  · exfalso
    exact absurd hlo (by decide)
  · exfalso
    exact absurd hlo (by decide)
  · exfalso
    exact absurd hbit (by decide)
  · exact ⟨42, by decide⟩
  · exfalso
    exact absurd hbit (by decide)
  · exfalso
    exact absurd hbit (by decide)
  · exfalso
    exact absurd hbit (by decide)
  · exfalso
    exact absurd hbit (by decide)
  · exfalso
    exact absurd hbit (by decide)
