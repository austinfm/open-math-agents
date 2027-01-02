import OMAReductions.R_oeis_a166051_R2_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
For k with 465 < k <= 930 and k % 168 = 21, only 525, 693, 861 occur;
the first two are not squarefree (25 | 525 and 9 | 693), so k = 861.
Then u = 109 gives a negative Jacobi partial sum (-1), checked by kernel
reduction, and 1 <= 109 <= (861 - 1) / 2.
-/

namespace Aux

lemma candidates (k : ℕ) (hlo : 465 < k) (hhi : k ≤ 930) (hmod : k % 168 = 21) :
    k = 525 ∨ k = 693 ∨ k = 861 := by
  omega

lemma not_squarefree_525 : ¬ Squarefree 525 := by
  intro h
  exact (Nat.squarefree_iff_prime_squarefree.mp h) 5 (by norm_num) (by norm_num)

lemma not_squarefree_693 : ¬ Squarefree 693 := by
  intro h
  exact (Nat.squarefree_iff_prime_squarefree.mp h) 3 (by norm_num) (by norm_num)

lemma jacobi_partial :
    (∑ i ∈ Finset.Icc (1 : ℕ) 109, jacobiSym (i : ℤ) 861) = -1 := by
  decide +kernel

end Aux

theorem OMA.solution :
    OMA.R_oeis_a166051_R2_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro k hlo hhi hmod hsq h5 h11 h1113
  rcases Aux.candidates k hlo hhi hmod with rfl | rfl | rfl
  · exact absurd hsq Aux.not_squarefree_525
  · exact absurd hsq Aux.not_squarefree_693
  · refine ⟨109, by norm_num, by norm_num, ?_⟩
    rw [Aux.jacobi_partial]
    norm_num
