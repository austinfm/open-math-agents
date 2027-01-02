import OMAReductions.R_oeis_a345005_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Parts of this file are adapted from proofs/oeis-a345005.R1.H2.R1.H1.R1.H1.lean
-- by @SultanovIlnur: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a345005.R1.H2.R1.H1.R1.H1.lean

/-!
Writing k = 36*m + 9 with 345 < k ≤ 690 leaves m = 10,...,18, that is,
k in {369, 405, 441, 477, 513, 549, 585, 621, 657}. For these nine values
the assumptions e = v_3(k), 2 ≤ e < 12 even and sigma(3^e) | k hold only
at k = 585 (e = 2, 13 | 585); there sigma(585) = 1092 ≠ 1170 = 2*585.
-/

set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_oeis_a345005_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro k h1 h2 h3 _ _ _ _ _ _ _
  obtain ⟨m, rfl⟩ : ∃ m, k = 36 * m + 9 := ⟨k / 36, by omega⟩
  have hm1 : 10 ≤ m := by omega
  have hm2 : m ≤ 18 := by omega
  interval_cases m <;> decide +kernel
