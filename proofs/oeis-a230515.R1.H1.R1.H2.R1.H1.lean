import OMAReductions.R_oeis_a230515_R1_H1_R1_H2_R1

-- Parts of this file are adapted from proofs/oeis-a230515.R1.H1.R1.H1.lean
-- by @chrisneeley: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a230515.R1.H1.R1.H1.lean

-- Proof oeis-a230515.R1.H1.R1.H2.R1.H1:
-- Adapted from proof oeis-a230515.R1.H1.R1.H1 for the interval 316 < n <= 632.
-- Every even n in (316, 632] is a sum of three explicit terms of A230515;
-- terms are checked by norm_num and triples by a small reflected checker.

namespace OMA.P_oeis_a230515_R1_H1_R1_H2_R1_H1

private def isKnownTerm : ℕ → Bool
  | 2 => true
  | 3 => true
  | 5 => true
  | 6 => true
  | 9 => true
  | 11 => true
  | 15 => true
  | 20 => true
  | 38 => true
  | 39 => true
  | 45 => true
  | 48 => true
  | 50 => true
  | 54 => true
  | 59 => true
  | 93 => true
  | 126 => true
  | 131 => true
  | 144 => true
  | 149 => true
  | 153 => true
  | 174 => true
  | 176 => true
  | 218 => true
  | 231 => true
  | 236 => true
  | 240 => true
  | 246 => true
  | 248 => true
  | 263 => true
  | 285 => true
  | 306 => true
  | 309 => true
  | 330 => true
  | 335 => true
  | 374 => true
  | 380 => true
  | 395 => true
  | 396 => true
  | 401 => true
  | 419 => true
  | 423 => true
  | 449 => true
  | 455 => true
  | 468 => true
  | 471 => true
  | 474 => true
  | 495 => true
  | 501 => true
  | 506 => true
  | 549 => true
  | 551 => true
  | 560 => true
  | 588 => true
  | _ => false

private theorem isKnownTerm_sound {t : ℕ} (h : isKnownTerm t = true) :
    OMA.S_oeis_a230515.IsTerm t := by
  unfold isKnownTerm at h
  split at h <;> first | contradiction | norm_num [OMA.S_oeis_a230515.IsTerm]

private def checkList : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | target, (x, y, z) :: rest =>
    (x + y + z == target) && isKnownTerm x && isKnownTerm y && isKnownTerm z &&
      checkList (target + 2) rest

private theorem checkList_spec :
    ∀ (l : List (ℕ × ℕ × ℕ)) (target k : ℕ),
      checkList target l = true → k < l.length →
      ∃ x y z : ℕ, x + y + z = target + 2 * k ∧
        OMA.S_oeis_a230515.IsTerm x ∧
        OMA.S_oeis_a230515.IsTerm y ∧
        OMA.S_oeis_a230515.IsTerm z
  | [], _, _, _, hk => by simp at hk
  | (x, y, z) :: rest, target, 0, h, _ => by
    simp only [checkList, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨hsum, hx⟩, hy⟩, hz⟩, _⟩
    exact ⟨x, y, z, by omega, isKnownTerm_sound hx, isKnownTerm_sound hy, isKnownTerm_sound hz⟩
  | (x, y, z) :: rest, target, k + 1, h, hk => by
    simp only [checkList, Bool.and_eq_true] at h
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
    obtain ⟨a, b, c, hsum, ha, hb, hc⟩ := checkList_spec rest (target + 2) k h.2 hk
    exact ⟨a, b, c, by omega, ha, hb, hc⟩

private def triples0 : List (ℕ × ℕ × ℕ) := [(3, 6, 309), (2, 9, 309), (2, 11, 309), (2, 59, 263), (2, 15, 309), (2, 20, 306), (3, 153, 174), (2, 45, 285), (2, 2, 330), (3, 3, 330), (2, 6, 330), (2, 3, 335), (2, 5, 335), (3, 6, 335), (2, 9, 335), (2, 11, 335), (2, 39, 309), (2, 15, 335), (2, 176, 176), (2, 45, 309), (2, 50, 306), (3, 48, 309), (2, 54, 306), (2, 126, 236), (3, 54, 309), (2, 126, 240), (2, 38, 330), (3, 39, 330), (2, 126, 246), (2, 39, 335), (2, 2, 374), (2, 48, 330), (2, 6, 374), (2, 2, 380), (2, 54, 330), (2, 6, 380), (5, 5, 380), (2, 144, 246), (2, 144, 248), (2, 20, 374)]
private def triples1 : List (ℕ × ℕ × ℕ) := [(3, 15, 380), (2, 2, 396), (2, 5, 395), (2, 6, 396), (2, 3, 401), (2, 5, 401), (3, 6, 401), (2, 9, 401), (2, 11, 401), (2, 174, 240), (2, 15, 401), (2, 38, 380), (2, 174, 246), (2, 3, 419), (2, 5, 419), (2, 3, 423), (2, 5, 423), (2, 11, 419), (2, 9, 423), (2, 11, 423), (2, 218, 218), (2, 15, 423), (2, 39, 401), (3, 45, 396), (2, 48, 396), (2, 45, 401), (5, 50, 395), (2, 54, 396), (2, 3, 449), (2, 5, 449), (2, 126, 330), (2, 3, 455), (2, 5, 455), (2, 39, 423), (2, 9, 455), (2, 11, 455), (2, 45, 423), (2, 2, 468), (2, 236, 236), (2, 3, 471)]
private def triples2 : List (ℕ × ℕ × ℕ) := [(2, 2, 474), (2, 59, 419), (2, 6, 474), (2, 11, 471), (2, 149, 335), (2, 15, 471), (2, 20, 468), (3, 15, 474), (2, 246, 246), (2, 20, 474), (2, 248, 248), (2, 3, 495), (2, 5, 495), (3, 6, 495), (2, 3, 501), (2, 5, 501), (2, 2, 506), (2, 9, 501), (2, 6, 506), (2, 59, 455), (2, 15, 501), (2, 50, 468), (3, 45, 474), (2, 48, 474), (2, 50, 474), (2, 20, 506), (2, 54, 474), (2, 59, 471), (2, 131, 401), (2, 39, 495), (5, 38, 495), (3, 231, 306), (2, 39, 501), (2, 93, 449), (2, 38, 506), (2, 45, 501), (2, 93, 455), (2, 131, 419), (2, 3, 549), (2, 3, 551)]
private def triples3 : List (ℕ × ℕ × ℕ) := [(2, 5, 551), (2, 9, 549), (2, 9, 551), (2, 2, 560), (2, 15, 549), (2, 6, 560), (2, 149, 419), (2, 174, 396), (2, 149, 423), (5, 11, 560), (2, 153, 423), (2, 248, 330), (2, 20, 560), (3, 126, 455), (3, 248, 335), (2, 131, 455), (2, 39, 549), (2, 2, 588), (2, 218, 374), (2, 6, 588), (2, 45, 551), (2, 38, 560), (2, 126, 474), (2, 131, 471), (2, 149, 455), (3, 45, 560), (2, 20, 588), (2, 50, 560), (2, 144, 468), (2, 54, 560), (2, 236, 380), (2, 144, 474), (2, 149, 471), (2, 248, 374), (2, 153, 471), (2, 38, 588), (2, 248, 380), (3, 174, 455)]
private theorem ok0 : checkList 318 triples0 = true ∧ triples0.length = 40 := by decide
private theorem ok1 : checkList 398 triples1 = true ∧ triples1.length = 40 := by decide
private theorem ok2 : checkList 478 triples2 = true ∧ triples2.length = 40 := by decide
private theorem ok3 : checkList 558 triples3 = true ∧ triples3.length = 38 := by decide

private theorem main : OMA.R_oeis_a230515_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi heven
  obtain ⟨m, rfl⟩ := heven
  by_cases h1 : m - 159 < 40
  · obtain ⟨x, y, z, hsum, hx, hy, hz⟩ :=
      checkList_spec triples0 318 (m - 159) ok0.1 (by rw [ok0.2]; exact h1)
    exact ⟨x, y, z, by omega, hx, hy, hz⟩
  · by_cases h2 : m - 159 < 80
    · obtain ⟨x, y, z, hsum, hx, hy, hz⟩ :=
        checkList_spec triples1 398 (m - 199) ok1.1 (by rw [ok1.2]; omega)
      exact ⟨x, y, z, by omega, hx, hy, hz⟩
    · by_cases h3 : m - 159 < 120
      · obtain ⟨x, y, z, hsum, hx, hy, hz⟩ :=
          checkList_spec triples2 478 (m - 239) ok2.1 (by rw [ok2.2]; omega)
        exact ⟨x, y, z, by omega, hx, hy, hz⟩
      · obtain ⟨x, y, z, hsum, hx, hy, hz⟩ :=
          checkList_spec triples3 558 (m - 279) ok3.1 (by rw [ok3.2]; omega)
        exact ⟨x, y, z, by omega, hx, hy, hz⟩

end OMA.P_oeis_a230515_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a230515_R1_H1_R1_H2_R1.H1 :=
  OMA.P_oeis_a230515_R1_H1_R1_H2_R1_H1.main
