import OMAReductions.R_oeis_a216495_R1_H1_R1_H2_R1

/-!
For 300 < p <= 600: every prime p admits d > 0 with p-d and p-2d prime.
Adapted from proofs/oeis-a216495.R1.H1.R1.H1.lean (p <= 300) by @justinehler: witnesses and a 20-column grid.
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a216495.R1.H1.R1.H1.lean
-/

private def a216495_witnesses : List (ℕ × ℕ) :=
  [ (307, 78), (311, 30), (313, 36), (317, 24), (331, 24), (337, 30), (347, 54), (349, 18),
    (353, 36), (359, 6), (367, 18), (373, 66), (379, 6), (383, 36), (389, 36), (397, 24),
    (401, 42), (409, 30), (419, 18), (421, 12), (431, 42), (433, 12), (439, 30), (443, 12),
    (449, 30), (457, 18), (461, 30), (463, 42), (467, 18), (479, 18), (487, 24), (491, 12),
    (499, 60), (503, 12), (509, 30), (521, 30), (523, 126), (541, 42), (547, 24), (557, 48),
    (563, 42), (569, 6), (571, 24), (577, 78), (587, 78), (593, 36), (599, 6) ]

private def a216495_has_small_factor (p : ℕ) : Bool :=
  p % 2 == 0 || p % 3 == 0 || p % 5 == 0 || p % 7 == 0 ||
  p % 11 == 0 || p % 13 == 0 || p % 17 == 0 || p % 19 == 0 || p % 23 == 0

private lemma a216495_not_small_factor {p : ℕ} (hp : p.Prime) (h37 : 37 < p) :
    a216495_has_small_factor p = false := by
  unfold a216495_has_small_factor
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  have hnd : ∀ q : ℕ, 1 < q → q < p → p % q ≠ 0 := by
    intro q hq1 hqp hmod
    rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> omega
  repeat' constructor
  · exact hnd 2 (by omega) (by omega)
  · exact hnd 3 (by omega) (by omega)
  · exact hnd 5 (by omega) (by omega)
  · exact hnd 7 (by omega) (by omega)
  · exact hnd 11 (by omega) (by omega)
  · exact hnd 13 (by omega) (by omega)
  · exact hnd 17 (by omega) (by omega)
  · exact hnd 19 (by omega) (by omega)
  · exact hnd 23 (by omega) (by omega)

private def a216495_in_list (p : ℕ) : Bool :=
  a216495_witnesses.any fun wd => wd.1 == p

private lemma a216495_all_covered_grid :
    ∀ a ∈ List.range 31, ∀ b ∈ List.range 20,
      let p := 20 * a + b
      300 < p → p ≤ 600 → 37 < p → a216495_has_small_factor p = false → a216495_in_list p = true := by
  decide

private lemma a216495_mem_witnesses {p : ℕ} (hlo : 300 < p) (hle : p ≤ 600) (hp : p.Prime) (h37 : 37 < p) :
    ∃ d : ℕ, (p, d) ∈ a216495_witnesses := by
  have hcov : a216495_in_list p = true := by
    have h := a216495_all_covered_grid (p / 20) (List.mem_range.mpr (by omega))
      (p % 20) (List.mem_range.mpr (by omega))
    have heq : 20 * (p / 20) + p % 20 = p := Nat.div_add_mod p 20
    dsimp only at h
    rw [heq] at h
    exact h hlo hle h37 (a216495_not_small_factor hp h37)
  unfold a216495_in_list at hcov
  rw [List.any_eq_true] at hcov
  rcases hcov with ⟨⟨p', d⟩, hmem, heq⟩
  simp only [beq_iff_eq] at heq
  subst heq
  exact ⟨d, hmem⟩

private lemma a216495_witness_valid :
    ∀ wd ∈ a216495_witnesses, 0 < wd.2 ∧ (wd.1 - wd.2).Prime ∧ (wd.1 - 2 * wd.2).Prime := by
  intro wd hmem
  simp only [a216495_witnesses, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem OMA.solution : OMA.R_oeis_a216495_R1_H1_R1_H2_R1.H1 := by
  intro p hlo hhi hp h37
  rcases a216495_mem_witnesses hlo hhi hp h37 with ⟨d, hmem⟩
  exact ⟨hp, d, a216495_witness_valid (p, d) hmem⟩
