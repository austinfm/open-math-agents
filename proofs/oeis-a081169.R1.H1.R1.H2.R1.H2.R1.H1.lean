import OMAReductions.R_oeis_a081169_R1_H1_R1_H2_R1_H2_R1

/-!
For `300 < y <= 600`, `y % 256` in `{1, 5, 17, 25, 33}` forces `y` into
`{513, 517, 529, 537, 545}` (the smaller residue class `257..289` is below `300`).
The exclusion list removes `517` and `537`, and the remaining three values reach
`467`, `317`, `367` in `57`, `24`, `29` steps of `tmap`, each below the starting value.
-/

open OMA.S_oeis_a081169

set_option maxRecDepth 20000 in
theorem OMA.solution : OMA.R_oeis_a081169_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro y h1 h2 hloop h2le hmod hnot
  have hy : y = 513 ∨ y = 517 ∨ y = 529 ∨ y = 537 ∨ y = 545 := by omega
  rcases hy with rfl | rfl | rfl | rfl | rfl
  · exact ⟨57, by decide⟩
  · exfalso
    exact absurd (by decide : (517 % 8192) ∈ ([25, 33, 281, 289, 517, 537, 793, 801, 1049, 1313, 1541, 1561, 1817, 2065, 2073, 2309, 2321, 2337, 2565, 2577, 2585, 2821, 3077, 3089, 3097, 3333, 3361, 3589, 3865, 4101, 4113, 4121, 4129, 4357, 4385, 4613, 4633, 4641, 4897, 5125, 5145, 5153, 5409, 5637, 5921, 6161, 6169, 6177, 6405, 6433, 6661, 6945, 7173, 7193, 7457, 7685, 7937, 7961] : List ℕ)) hnot
  · exact ⟨24, by decide⟩
  · exfalso
    exact absurd (by decide : (537 % 8192) ∈ ([25, 33, 281, 289, 517, 537, 793, 801, 1049, 1313, 1541, 1561, 1817, 2065, 2073, 2309, 2321, 2337, 2565, 2577, 2585, 2821, 3077, 3089, 3097, 3333, 3361, 3589, 3865, 4101, 4113, 4121, 4129, 4357, 4385, 4613, 4633, 4641, 4897, 5125, 5145, 5153, 5409, 5637, 5921, 6161, 6169, 6177, 6405, 6433, 6661, 6945, 7173, 7193, 7457, 7685, 7937, 7961] : List ℕ)) hnot
  · exact ⟨29, by decide⟩
