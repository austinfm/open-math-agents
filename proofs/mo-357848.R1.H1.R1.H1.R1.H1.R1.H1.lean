import OMAReductions.R_mo_357848_R1_H1_R1_H1_R1_H1_R1

/-!
A prime p <= 150 with p = 2 (mod 3) and p >= 5 is one of
5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149.
Thirteen of them lie in the given list (checked by a kernel decision over p < 151).
For the remaining five the representations are integral:
  5 = (-1)^3 + 6 * 1^3,  41 = (-7)^3 + 6 * 4^3,  47 = (-1)^3 + 6 * 2^3,
  131 = 5^3 + 6 * 1^3  (all Rep 1 6), and  83 = 2 * 1^3 + 3 * 3^3  (Rep 2 3).
-/

namespace Aux

private theorem check : ∀ i : Fin 151,
    i.val % 3 = 2 → 5 ≤ i.val → i.val.Prime →
      i.val ∈ ([11, 17, 23, 29, 53, 59, 71, 89, 101, 107, 113, 137, 149] : List ℕ) ∨
        i.val = 5 ∨ i.val = 41 ∨ i.val = 47 ∨ i.val = 83 ∨ i.val = 131 := by
  decide +kernel

end Aux

theorem OMA.solution : OMA.R_mo_357848_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro p h150 hp h5 hm
  have hchk := Aux.check ⟨p, by omega⟩
  dsimp only at hchk
  rcases hchk hm h5 hp with hmem | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl hmem
  · exact Or.inr (Or.inl ⟨(-1 : ℚ), (1 : ℚ), by norm_num⟩)
  · exact Or.inr (Or.inl ⟨(-7 : ℚ), (4 : ℚ), by norm_num⟩)
  · exact Or.inr (Or.inl ⟨(-1 : ℚ), (2 : ℚ), by norm_num⟩)
  · exact Or.inr (Or.inr ⟨(1 : ℚ), (3 : ℚ), by norm_num⟩)
  · exact Or.inr (Or.inl ⟨(5 : ℚ), (1 : ℚ), by norm_num⟩)
