import OMAReductions.R_oeis_a166051_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Parts of this file are adapted from proofs/oeis-a166051.R1.H2.R1.H1.R1.H1.lean
-- by @emirhanbakir: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a166051.R1.H2.R1.H1.R1.H1.lean

/-!
# Proof of `oeis-a166051.R1.H2.R1.H1.R1.H2.R1.H1`

Among the 20 integers `k ∈ (465, 930]` with `k % 24 = 13`, two (`637, 925`) are not squarefree,
seven (`493, 517, 565, 685, 733, 853, 901`) fail one of the Jacobi-sum hypotheses, and each of the
remaining eleven (`469, 541, 589, 613, 661, 709, 757, 781, 805, 829, 877`) admits an explicit
`u ≤ 153` with `∑ i ∈ Finset.Icc 1 u, jacobiSym i k < 0`.
-/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a166051_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro k hlo hhi hmod hsq h57 h711
  have hk : k = 469 ∨ k = 493 ∨ k = 517 ∨ k = 541 ∨ k = 565 ∨ k = 589 ∨ k = 613 ∨ k = 637 ∨ k = 661 ∨ k = 685 ∨ k = 709 ∨ k = 733 ∨ k = 757 ∨ k = 781 ∨ k = 805 ∨ k = 829 ∨ k = 853 ∨ k = 877 ∨ k = 901 ∨ k = 925 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨59, by omega, by omega, by decide +kernel⟩
  · exact False.elim ((by decide +kernel : ¬ (0 ≤ jacobiSym 5 493 + jacobiSym 7 493)) h57)
  · exact False.elim ((by decide +kernel : ¬ (0 ≤ jacobiSym 5 517 + jacobiSym 7 517)) h57)
  · exact ⟨73, by omega, by omega, by decide +kernel⟩
  · exact False.elim ((by decide +kernel : ¬ (0 ≤ jacobiSym 5 565 + jacobiSym 7 565)) h57)
  · exact ⟨74, by omega, by omega, by decide +kernel⟩
  · exact ⟨15, by omega, by omega, by decide +kernel⟩
  · exact absurd (by norm_num : 7 * 7 ∣ 637) (Nat.squarefree_iff_prime_squarefree.mp hsq 7 (by norm_num))
  · exact ⟨103, by omega, by omega, by decide +kernel⟩
  · exact False.elim ((by decide +kernel : ¬ (0 ≤ jacobiSym 5 685 + jacobiSym 7 685)) h57)
  · exact ⟨97, by omega, by omega, by decide +kernel⟩
  · exact False.elim ((by decide +kernel : ¬ (0 ≤ jacobiSym 5 733 + jacobiSym 7 733)) h57)
  · exact ⟨43, by omega, by omega, by decide +kernel⟩
  · exact ⟨131, by omega, by omega, by decide +kernel⟩
  · exact ⟨153, by omega, by omega, by decide +kernel⟩
  · exact ⟨35, by omega, by omega, by decide +kernel⟩
  · exact False.elim ((by decide +kernel : ¬ (0 ≤ jacobiSym 5 853 + jacobiSym 7 853)) h57)
  · exact ⟨15, by omega, by omega, by decide +kernel⟩
  · exact False.elim ((by decide +kernel : ¬ (0 ≤ 1 + jacobiSym 7 901 + jacobiSym 11 901)) h711)
  · exact absurd (by norm_num : 5 * 5 ∣ 925) (Nat.squarefree_iff_prime_squarefree.mp hsq 5 (by norm_num))
