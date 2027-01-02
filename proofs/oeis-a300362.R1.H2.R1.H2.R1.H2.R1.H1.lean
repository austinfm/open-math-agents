import OMAReductions.R_oeis_a300362_R1_H2_R1_H2_R1_H2_R1

/-!
For 300 < n <= 600 satisfying the stated shape condition, two distinct tuples are
exhibited in each of the 199 admissible cases, checked by norm_num; the remaining 101
values fail a computable shape check evaluated by decide +kernel.
-/

open OMA.S_oeis_a300362 OMA.R_oeis_a300362_R1

namespace Aux

def shapeList : List ℕ := [7, 14, 19, 22, 26, 34, 41, 1, 2, 3, 5, 10, 11, 13, 15]

def checkOne (n p m : ℕ) : Bool :=
  if n = p * p * m ∧ 2 < p ∧ p.Prime ∧ (m = 7 → p % 4 = 3) then true else false

def checkList (n p : ℕ) : List ℕ → Bool
  | [] => false
  | m :: ms => if checkOne n p m then true else checkList n p ms

def checkP (n : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 => checkList n k shapeList || checkP n k

def shapeCheck (n : ℕ) : Bool :=
  decide (Squarefree n) || checkP n 25

lemma shapeList_mem {m : ℕ} (h : m ∈ ({7, 14, 19, 22, 26, 34, 41} : Finset ℕ) ∨
    m ∈ ({1, 2, 3, 5, 10, 11, 13, 15} : Finset ℕ)) : m ∈ shapeList := by
  simp only [shapeList, List.mem_cons, List.not_mem_nil, or_false,
    Finset.mem_insert, Finset.mem_singleton] at h ⊢
  tauto

lemma shapeList_pos {m : ℕ} (h : m ∈ shapeList) : 1 ≤ m := by
  simp only [shapeList, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> norm_num

lemma checkOne_true {n p m : ℕ} (h1 : n = p * p * m) (h2 : 2 < p)
    (h3 : p.Prime) (h4 : m = 7 → p % 4 = 3) : checkOne n p m = true := by
  have hc : n = p * p * m ∧ 2 < p ∧ p.Prime ∧ (m = 7 → p % 4 = 3) := ⟨h1, h2, h3, h4⟩
  unfold checkOne
  exact if_pos hc

lemma checkList_true (n p : ℕ) (L : List ℕ) (m : ℕ) (hm : m ∈ L)
    (h1 : n = p * p * m) (h2 : 2 < p) (h3 : p.Prime) (h4 : m = 7 → p % 4 = 3) :
    checkList n p L = true := by
  induction L with
  | nil => simp at hm
  | cons a as ih =>
    rcases List.mem_cons.mp hm with rfl | htail
    · simp [checkList, checkOne_true h1 h2 h3 h4]
    · by_cases hc : checkOne n p a = true
      · simp [checkList, hc]
      · have hcf : checkOne n p a = false := by simpa using hc
        simp only [checkList, hcf, Bool.false_eq_true, if_false]
        exact ih htail

lemma checkP_sound (n p : ℕ) : ∀ k, p < k → checkList n p shapeList = true → checkP n k = true := by
  intro k
  induction k with
  | zero => intro hp _; omega
  | succ k ih =>
    intro hp hL
    rw [show checkP n (k + 1) = (checkList n k shapeList || checkP n k) from rfl]
    by_cases hpk : p = k
    · subst p; simp [hL]
    · have hplt : p < k := by omega
      have hik : checkP n k = true := ih hplt hL
      simp [hik]

def GoodShape (n : ℕ) : Prop :=
  Squarefree n ∨ ∃ p m : ℕ, p.Prime ∧ 2 < p ∧ n = p * p * m ∧
    (m ∈ ({7, 14, 19, 22, 26, 34, 41} : Finset ℕ) ∨
     m ∈ ({1, 2, 3, 5, 10, 11, 13, 15} : Finset ℕ)) ∧
    (m = 7 → p % 4 = 3)

lemma shapeCheck_sound (n : ℕ) (hn : n ≤ 600) (h : GoodShape n) : shapeCheck n = true := by
  rcases h with hsq | ⟨p, m, hp, hgt, e, hm, h7⟩
  · have hd : decide (Squarefree n) = true := decide_eq_true hsq
    simp [shapeCheck, hd]
  · have hmem : m ∈ shapeList := shapeList_mem hm
    have hmpos : 1 ≤ m := shapeList_pos hmem
    have hp2le : p * p ≤ n := by
      calc p * p = p * p * 1 := (mul_one _).symm
        _ ≤ p * p * m := Nat.mul_le_mul_left _ hmpos
        _ = n := e.symm
    have hp_lt : p < 25 := by
      by_contra hnot
      have hp25 : 25 ≤ p := by omega
      have h625 : 25 * 25 ≤ p * p := Nat.mul_le_mul hp25 hp25
      norm_num at h625
      omega
    have hL : checkList n p shapeList = true := checkList_true n p shapeList m hmem e hgt hp h7
    have hP : checkP n 25 = true := checkP_sound n p 25 hp_lt hL
    simp [shapeCheck, hP]

end Aux

theorem OMA.solution : OMA.R_oeis_a300362_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hnotA hnotB hshape
  have hshapeC : Aux.shapeCheck n = true := Aux.shapeCheck_sound n (by omega) hshape
  interval_cases n
  · refine (Set.one_lt_ncard (finite_reps 301)).mpr ?_
    exact ⟨(14, 1, 248, 170), ⟨by norm_num, ⟨4, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨85, by norm_num⟩⟩,
      (104, 20, 251, 128), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨13, by norm_num⟩, ⟨64, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 302)).mpr ?_
    exact ⟨(28, 4, 248, 170), ⟨by norm_num, ⟨6, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨85, by norm_num⟩⟩,
      (100, 22, 284, 8), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨10, by norm_num⟩, ⟨4, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 303)).mpr ?_
    exact ⟨(9, 0, 252, 168), ⟨by norm_num, ⟨3, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨84, by norm_num⟩⟩,
      (37, 6, 248, 170), ⟨by norm_num, ⟨7, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨85, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 304 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 305)).mpr ?_
    exact ⟨(33, 44, 300, 0), ⟨by norm_num, ⟨11, by norm_num⟩, by norm_num, ⟨10, by norm_num⟩, ⟨0, by norm_num⟩⟩,
      (149, 38, 104, 242), ⟨by norm_num, ⟨15, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨121, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 306)).mpr ?_
    exact ⟨(144, 26, 68, 260), ⟨by norm_num, ⟨14, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨130, by norm_num⟩⟩,
      (16, 90, 292, 4), ⟨by norm_num, ⟨14, by norm_num⟩, by norm_num, ⟨10, by norm_num⟩, ⟨2, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 307)).mpr ?_
    exact ⟨(34, 1, 256, 166), ⟨by norm_num, ⟨6, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨83, by norm_num⟩⟩,
      (62, 1, 248, 170), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨85, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 308 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 309)).mpr ?_
    exact ⟨(24, 20, 187, 244), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨15, by norm_num⟩, ⟨122, by norm_num⟩⟩,
      (24, 20, 83, 296), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨15, by norm_num⟩, ⟨148, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 310)).mpr ?_
    exact ⟨(40, 12, 300, 66), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨12, by norm_num⟩, ⟨33, by norm_num⟩⟩,
      (92, 4, 296, 2), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨10, by norm_num⟩, ⟨1, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 311)).mpr ?_
    exact ⟨(94, 3, 240, 174), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨87, by norm_num⟩⟩,
      (93, 14, 240, 174), ⟨by norm_num, ⟨11, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨87, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 312 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 313)).mpr ?_
    exact ⟨(45, 2, 264, 162), ⟨by norm_num, ⟨7, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨81, by norm_num⟩⟩,
      (17, 16, 268, 160), ⟨by norm_num, ⟨7, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨80, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 314)).mpr ?_
    exact ⟨(128, 34, 20, 284), ⟨by norm_num, ⟨14, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨142, by norm_num⟩⟩,
      (176, 40, 256, 22), ⟨by norm_num, ⟨16, by norm_num⟩, by norm_num, ⟨10, by norm_num⟩, ⟨11, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 315 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · exfalso
    have hf : Aux.shapeCheck 316 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 317)).mpr ?_
    exact ⟨(4, 16, 299, 104), ⟨by norm_num, ⟨6, by norm_num⟩, by norm_num, ⟨13, by norm_num⟩, ⟨52, by norm_num⟩⟩,
      (88, 6, 303, 30), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨11, by norm_num⟩, ⟨15, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 318)).mpr ?_
    exact ⟨(24, 6, 276, 156), ⟨by norm_num, ⟨6, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨78, by norm_num⟩⟩,
      (0, 72, 264, 162), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨81, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 319)).mpr ?_
    exact ⟨(106, 19, 292, 70), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨12, by norm_num⟩, ⟨35, by norm_num⟩⟩,
      (101, 34, 248, 170), ⟨by norm_num, ⟨13, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨85, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 320 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 321)).mpr ?_
    exact ⟨(22, 21, 280, 154), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨77, by norm_num⟩⟩,
      (117, 54, 0, 294), ⟨by norm_num, ⟨15, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨147, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 322)).mpr ?_
    exact ⟨(20, 8, 316, 58), ⟨by norm_num, ⟨6, by norm_num⟩, by norm_num, ⟨12, by norm_num⟩, ⟨29, by norm_num⟩⟩,
      (52, 6, 312, 60), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨12, by norm_num⟩, ⟨30, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 323)).mpr ?_
    exact ⟨(8, 4, 307, 100), ⟨by norm_num, ⟨4, by norm_num⟩, by norm_num, ⟨13, by norm_num⟩, ⟨50, by norm_num⟩⟩,
      (142, 1, 8, 290), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨145, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 324 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 325)).mpr ?_
    exact ⟨(100, 0, 195, 240), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨15, by norm_num⟩, ⟨120, by norm_num⟩⟩,
      (100, 0, 75, 300), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨15, by norm_num⟩, ⟨150, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 326)).mpr ?_
    exact ⟨(16, 24, 288, 150), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨75, by norm_num⟩⟩,
      (140, 2, 236, 176), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨88, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 327)).mpr ?_
    exact ⟨(138, 3, 240, 174), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨87, by norm_num⟩⟩,
      (145, 72, 284, 8), ⟨by norm_num, ⟨17, by norm_num⟩, by norm_num, ⟨10, by norm_num⟩, ⟨4, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 328 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 329)).mpr ?_
    exact ⟨(181, 22, 260, 86), ⟨by norm_num, ⟨15, by norm_num⟩, by norm_num, ⟨12, by norm_num⟩, ⟨43, by norm_num⟩⟩,
      (173, 26, 200, 194), ⟨by norm_num, ⟨15, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨97, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 330)).mpr ?_
    exact ⟨(120, 12, 300, 66), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨12, by norm_num⟩, ⟨33, by norm_num⟩⟩,
      (84, 30, 312, 60), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨12, by norm_num⟩, ⟨30, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 331)).mpr ?_
    exact ⟨(86, 7, 280, 154), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨77, by norm_num⟩⟩,
      (104, 20, 211, 232), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨15, by norm_num⟩, ⟨116, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 332 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · exfalso
    have hf : Aux.shapeCheck 333 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 334)).mpr ?_
    exact ⟨(12, 26, 300, 144), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨72, by norm_num⟩⟩,
      (204, 26, 108, 240), ⟨by norm_num, ⟨16, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨120, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 335)).mpr ?_
    exact ⟨(161, 32, 292, 4), ⟨by norm_num, ⟨15, by norm_num⟩, by norm_num, ⟨10, by norm_num⟩, ⟨2, by norm_num⟩⟩,
      (161, 32, 4, 292), ⟨by norm_num, ⟨15, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨146, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 336 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 337)).mpr ?_
    exact ⟨(90, 5, 288, 150), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨75, by norm_num⟩⟩,
      (58, 69, 288, 150), ⟨by norm_num, ⟨14, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨75, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 338)).mpr ?_
    exact ⟨(100, 22, 284, 152), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨76, by norm_num⟩⟩,
      (76, 124, 256, 166), ⟨by norm_num, ⟨18, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨83, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 339)).mpr ?_
    exact ⟨(46, 9, 332, 50), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨12, by norm_num⟩, ⟨25, by norm_num⟩⟩,
      (40, 30, 335, 14), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨11, by norm_num⟩, ⟨7, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 340 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 341)).mpr ?_
    exact ⟨(44, 10, 271, 202), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨15, by norm_num⟩, ⟨101, by norm_num⟩⟩,
      (124, 10, 223, 226), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨15, by norm_num⟩, ⟨113, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 342 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 343)).mpr ?_
    exact ⟨(217, 36, 108, 240), ⟨by norm_num, ⟨17, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨120, by norm_num⟩⟩,
      (185, 52, 284, 8), ⟨by norm_num, ⟨17, by norm_num⟩, by norm_num, ⟨10, by norm_num⟩, ⟨4, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 344 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 345)).mpr ?_
    exact ⟨(21, 14, 172, 298), ⟨by norm_num, ⟨7, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨149, by norm_num⟩⟩,
      (22, 21, 164, 302), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨151, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 346)).mpr ?_
    exact ⟨(4, 16, 188, 290), ⟨by norm_num, ⟨6, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨145, by norm_num⟩⟩,
      (40, 12, 156, 306), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨153, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 347)).mpr ?_
    exact ⟨(14, 1, 196, 286), ⟨by norm_num, ⟨4, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨143, by norm_num⟩⟩,
      (2, 7, 320, 134), ⟨by norm_num, ⟨4, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨67, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 348 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 349)).mpr ?_
    exact ⟨(16, 0, 291, 192), ⟨by norm_num, ⟨4, by norm_num⟩, by norm_num, ⟨15, by norm_num⟩, ⟨96, by norm_num⟩⟩,
      (32, 34, 335, 86), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨13, by norm_num⟩, ⟨43, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 350)).mpr ?_
    exact ⟨(4, 16, 212, 278), ⟨by norm_num, ⟨6, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨139, by norm_num⟩⟩,
      (64, 18, 144, 312), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨156, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 351 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · exfalso
    have hf : Aux.shapeCheck 352 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 353)).mpr ?_
    exact ⟨(5, 10, 328, 130), ⟨by norm_num, ⟨5, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨65, by norm_num⟩⟩,
      (77, 22, 140, 314), ⟨by norm_num, ⟨11, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨157, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 354)).mpr ?_
    exact ⟨(36, 0, 84, 342), ⟨by norm_num, ⟨6, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨171, by norm_num⟩⟩,
      (16, 24, 328, 130), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨65, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 355)).mpr ?_
    exact ⟨(22, 7, 76, 346), ⟨by norm_num, ⟨6, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨173, by norm_num⟩⟩,
      (50, 7, 220, 274), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨137, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 356 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 357)).mpr ?_
    exact ⟨(120, 12, 267, 204), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨15, by norm_num⟩, ⟨102, by norm_num⟩⟩,
      (120, 12, 3, 336), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨15, by norm_num⟩, ⟨168, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 358)).mpr ?_
    exact ⟨(80, 10, 208, 280), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨140, by norm_num⟩⟩,
      (52, 24, 228, 270), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨135, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 359)).mpr ?_
    exact ⟨(10, 3, 336, 126), ⟨by norm_num, ⟨4, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨63, by norm_num⟩⟩,
      (26, 5, 356, 38), ⟨by norm_num, ⟨6, by norm_num⟩, by norm_num, ⟨12, by norm_num⟩, ⟨19, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 360 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 361)).mpr ?_
    exact ⟨(37, 6, 60, 354), ⟨by norm_num, ⟨7, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨177, by norm_num⟩⟩,
      (69, 26, 228, 270), ⟨by norm_num, ⟨11, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨135, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 362)).mpr ?_
    exact ⟨(12, 2, 360, 36), ⟨by norm_num, ⟨4, by norm_num⟩, by norm_num, ⟨12, by norm_num⟩, ⟨18, by norm_num⟩⟩,
      (24, 20, 252, 258), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨129, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 363)).mpr ?_
    exact ⟨(0, 0, 363, 0), ⟨by norm_num, ⟨0, by norm_num⟩, by norm_num, ⟨11, by norm_num⟩, ⟨0, by norm_num⟩⟩,
      (66, 17, 68, 350), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨175, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 364 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 365)).mpr ?_
    exact ⟨(2, 1, 344, 122), ⟨by norm_num, ⟨2, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨61, by norm_num⟩⟩,
      (92, 4, 299, 188), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨15, by norm_num⟩, ⟨94, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 366)).mpr ?_
    exact ⟨(24, 20, 44, 362), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨181, by norm_num⟩⟩,
      (96, 2, 80, 344), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨172, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 367)).mpr ?_
    exact ⟨(26, 19, 364, 34), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨12, by norm_num⟩, ⟨17, by norm_num⟩⟩,
      (61, 10, 52, 358), ⟨by norm_num, ⟨9, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨179, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 368 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 369)).mpr ?_
    exact ⟨(30, 3, 36, 366), ⟨by norm_num, ⟨6, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨183, by norm_num⟩⟩,
      (54, 5, 344, 122), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨61, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 370)).mpr ?_
    exact ⟨(136, 4, 172, 298), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨149, by norm_num⟩⟩,
      (68, 64, 356, 38), ⟨by norm_num, ⟨14, by norm_num⟩, by norm_num, ⟨12, by norm_num⟩, ⟨19, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 371)).mpr ?_
    exact ⟨(94, 25, 356, 38), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨12, by norm_num⟩, ⟨19, by norm_num⟩⟩,
      (94, 25, 244, 262), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨131, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 372 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 373)).mpr ?_
    exact ⟨(134, 31, 196, 286), ⟨by norm_num, ⟨14, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨143, by norm_num⟩⟩,
      (130, 33, 204, 282), ⟨by norm_num, ⟨14, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨141, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 374)).mpr ?_
    exact ⟨(4, 30, 24, 372), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨186, by norm_num⟩⟩,
      (140, 2, 344, 44), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨12, by norm_num⟩, ⟨22, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 375)).mpr ?_
    exact ⟨(9, 0, 288, 240), ⟨by norm_num, ⟨3, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨120, by norm_num⟩⟩,
      (37, 6, 284, 242), ⟨by norm_num, ⟨7, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨121, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 376 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 377)).mpr ?_
    exact ⟨(37, 22, 20, 374), ⟨by norm_num, ⟨9, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨187, by norm_num⟩⟩,
      (46, 27, 372, 30), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨12, by norm_num⟩, ⟨15, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 378 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 379)).mpr ?_
    exact ⟨(142, 1, 220, 274), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨137, by norm_num⟩⟩,
      (14, 65, 284, 242), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨121, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 380 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 381)).mpr ?_
    exact ⟨(18, 9, 300, 234), ⟨by norm_num, ⟨6, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨117, by norm_num⟩⟩,
      (84, 30, 327, 174), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨15, by norm_num⟩, ⟨87, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 382)).mpr ?_
    exact ⟨(20, 22, 364, 112), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨56, by norm_num⟩⟩,
      (8, 28, 380, 26), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨12, by norm_num⟩, ⟨13, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 383)).mpr ?_
    exact ⟨(38, 13, 380, 26), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨12, by norm_num⟩, ⟨13, by norm_num⟩⟩,
      (77, 22, 20, 374), ⟨by norm_num, ⟨11, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨187, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 384 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 385)).mpr ?_
    exact ⟨(26, 5, 368, 110), ⟨by norm_num, ⟨6, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨55, by norm_num⟩⟩,
      (25, 12, 0, 384), ⟨by norm_num, ⟨7, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨192, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 386)).mpr ?_
    exact ⟨(100, 48, 276, 246), ⟨by norm_num, ⟨14, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨123, by norm_num⟩⟩,
      (92, 52, 352, 118), ⟨by norm_num, ⟨14, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨59, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 387 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · exfalso
    have hf : Aux.shapeCheck 388 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 389)).mpr ?_
    exact ⟨(16, 10, 151, 358), ⟨by norm_num, ⟨6, by norm_num⟩, by norm_num, ⟨17, by norm_num⟩, ⟨179, by norm_num⟩⟩,
      (2, 17, 388, 22), ⟨by norm_num, ⟨6, by norm_num⟩, by norm_num, ⟨12, by norm_num⟩, ⟨11, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 390)).mpr ?_
    exact ⟨(132, 32, 364, 34), ⟨by norm_num, ⟨14, by norm_num⟩, by norm_num, ⟨12, by norm_num⟩, ⟨17, by norm_num⟩⟩,
      (84, 56, 292, 238), ⟨by norm_num, ⟨14, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨119, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 391)).mpr ?_
    exact ⟨(17, 4, 320, 224), ⟨by norm_num, ⟨5, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨112, by norm_num⟩⟩,
      (10, 13, 376, 106), ⟨by norm_num, ⟨6, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨53, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 392 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 393)).mpr ?_
    exact ⟨(153, 8, 340, 124), ⟨by norm_num, ⟨13, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨62, by norm_num⟩⟩,
      (129, 48, 348, 120), ⟨by norm_num, ⟨15, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨60, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 394)).mpr ?_
    exact ⟨(24, 20, 324, 222), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨111, by norm_num⟩⟩,
      (88, 6, 0, 384), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨192, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 395)).mpr ?_
    exact ⟨(12, 26, 111, 378), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨17, by norm_num⟩, ⟨189, by norm_num⟩⟩,
      (32, 34, 359, 158), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨15, by norm_num⟩, ⟨79, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 396 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 397)).mpr ?_
    exact ⟨(64, 0, 123, 372), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨17, by norm_num⟩, ⟨186, by norm_num⟩⟩,
      (254, 1, 256, 166), ⟨by norm_num, ⟨16, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨83, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 398)).mpr ?_
    exact ⟨(16, 90, 372, 108), ⟨by norm_num, ⟨14, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨54, by norm_num⟩⟩,
      (72, 92, 300, 234), ⟨by norm_num, ⟨16, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨117, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 399)).mpr ?_
    exact ⟨(21, 30, 384, 102), ⟨by norm_num, ⟨9, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨51, by norm_num⟩⟩,
      (9, 56, 328, 220), ⟨by norm_num, ⟨11, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨110, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 400 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 401)).mpr ?_
    exact ⟨(17, 16, 400, 16), ⟨by norm_num, ⟨7, by norm_num⟩, by norm_num, ⟨12, by norm_num⟩, ⟨8, by norm_num⟩⟩,
      (54, 5, 384, 102), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨51, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 402)).mpr ?_
    exact ⟨(192, 2, 80, 344), ⟨by norm_num, ⟨14, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨172, by norm_num⟩⟩,
      (144, 26, 356, 116), ⟨by norm_num, ⟨14, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨58, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 403)).mpr ?_
    exact ⟨(52, 6, 87, 390), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨17, by norm_num⟩, ⟨195, by norm_num⟩⟩,
      (44, 10, 263, 302), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨17, by norm_num⟩, ⟨151, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 404 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · exfalso
    have hf : Aux.shapeCheck 405 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 406)).mpr ?_
    exact ⟨(164, 16, 28, 370), ⟨by norm_num, ⟨14, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨185, by norm_num⟩⟩,
      (36, 80, 396, 18), ⟨by norm_num, ⟨14, by norm_num⟩, by norm_num, ⟨12, by norm_num⟩, ⟨9, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 407)).mpr ?_
    exact ⟨(21, 2, 348, 210), ⟨by norm_num, ⟨5, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨105, by norm_num⟩⟩,
      (38, 53, 340, 214), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨107, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 408 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 409)).mpr ?_
    exact ⟨(157, 6, 360, 114), ⟨by norm_num, ⟨13, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨57, by norm_num⟩⟩,
      (122, 37, 388, 22), ⟨by norm_num, ⟨14, by norm_num⟩, by norm_num, ⟨12, by norm_num⟩, ⟨11, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 410)).mpr ?_
    exact ⟨(36, 14, 408, 12), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨12, by norm_num⟩, ⟨6, by norm_num⟩⟩,
      (52, 46, 344, 212), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨106, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 411)).mpr ?_
    exact ⟨(36, 0, 291, 288), ⟨by norm_num, ⟨6, by norm_num⟩, by norm_num, ⟨17, by norm_num⟩, ⟨144, by norm_num⟩⟩,
      (4, 30, 383, 146), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨15, by norm_num⟩, ⟨73, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 412 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 413)).mpr ?_
    exact ⟨(0, 8, 387, 144), ⟨by norm_num, ⟨4, by norm_num⟩, by norm_num, ⟨15, by norm_num⟩, ⟨72, by norm_num⟩⟩,
      (8, 14, 47, 410), ⟨by norm_num, ⟨6, by norm_num⟩, by norm_num, ⟨17, by norm_num⟩, ⟨205, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 414 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 415)).mpr ?_
    exact ⟨(17, 16, 404, 92), ⟨by norm_num, ⟨7, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨46, by norm_num⟩⟩,
      (5, 58, 400, 94), ⟨by norm_num, ⟨11, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨47, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 416 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 417)).mpr ?_
    exact ⟨(25, 12, 416, 8), ⟨by norm_num, ⟨7, by norm_num⟩, by norm_num, ⟨12, by norm_num⟩, ⟨4, by norm_num⟩⟩,
      (217, 36, 352, 40), ⟨by norm_num, ⟨17, by norm_num⟩, by norm_num, ⟨12, by norm_num⟩, ⟨20, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 418)).mpr ?_
    exact ⟨(68, 16, 412, 10), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨12, by norm_num⟩, ⟨5, by norm_num⟩⟩,
      (268, 28, 280, 154), ⟨by norm_num, ⟨18, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨77, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 419)).mpr ?_
    exact ⟨(32, 16, 35, 416), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨17, by norm_num⟩, ⟨208, by norm_num⟩⟩,
      (128, 34, 95, 386), ⟨by norm_num, ⟨14, by norm_num⟩, by norm_num, ⟨17, by norm_num⟩, ⟨193, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 420 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 421)).mpr ?_
    exact ⟨(76, 34, 47, 410), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨17, by norm_num⟩, ⟨205, by norm_num⟩⟩,
      (254, 1, 332, 50), ⟨by norm_num, ⟨16, by norm_num⟩, by norm_num, ⟨12, by norm_num⟩, ⟨25, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 422)).mpr ?_
    exact ⟨(164, 16, 316, 226), ⟨by norm_num, ⟨14, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨113, by norm_num⟩⟩,
      (128, 34, 388, 100), ⟨by norm_num, ⟨14, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨50, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 423 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · exfalso
    have hf : Aux.shapeCheck 424 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · exfalso
    have hf : Aux.shapeCheck 425 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 426)).mpr ?_
    exact ⟨(0, 32, 416, 86), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨43, by norm_num⟩⟩,
      (112, 42, 352, 208), ⟨by norm_num, ⟨14, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨104, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 427)).mpr ?_
    exact ⟨(2, 17, 380, 194), ⟨by norm_num, ⟨6, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨97, by norm_num⟩⟩,
      (40, 30, 327, 270), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨17, by norm_num⟩, ⟨135, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 428 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 429)).mpr ?_
    exact ⟨(18, 23, 428, 2), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨12, by norm_num⟩, ⟨1, by norm_num⟩⟩,
      (22, 39, 380, 194), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨97, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 430)).mpr ?_
    exact ⟨(192, 2, 384, 24), ⟨by norm_num, ⟨14, by norm_num⟩, by norm_num, ⟨12, by norm_num⟩, ⟨12, by norm_num⟩⟩,
      (164, 16, 332, 218), ⟨by norm_num, ⟨14, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨109, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 431)).mpr ?_
    exact ⟨(237, 26, 60, 354), ⟨by norm_num, ⟨17, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨177, by norm_num⟩⟩,
      (145, 72, 336, 216), ⟨by norm_num, ⟨17, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨108, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 432 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 433)).mpr ?_
    exact ⟨(161, 32, 388, 100), ⟨by norm_num, ⟨15, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨50, by norm_num⟩⟩,
      (14, 155, 392, 98), ⟨by norm_num, ⟨18, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨49, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 434)).mpr ?_
    exact ⟨(136, 4, 412, 10), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨12, by norm_num⟩, ⟨5, by norm_num⟩⟩,
      (116, 40, 364, 202), ⟨by norm_num, ⟨14, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨101, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 435)).mpr ?_
    exact ⟨(6, 15, 192, 390), ⟨by norm_num, ⟨6, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨195, by norm_num⟩⟩,
      (76, 12, 11, 428), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨17, by norm_num⟩, ⟨214, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 436 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 437)).mpr ?_
    exact ⟨(22, 7, 160, 406), ⟨by norm_num, ⟨6, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨203, by norm_num⟩⟩,
      (22, 39, 192, 390), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨195, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 438)).mpr ?_
    exact ⟨(12, 12, 240, 366), ⟨by norm_num, ⟨6, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨183, by norm_num⟩⟩,
      (40, 30, 212, 380), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨190, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 439)).mpr ?_
    exact ⟨(29, 26, 152, 410), ⟨by norm_num, ⟨9, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨205, by norm_num⟩⟩,
      (1, 40, 236, 368), ⟨by norm_num, ⟨9, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨184, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 440 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · exfalso
    have hf : Aux.shapeCheck 441 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 442)).mpr ?_
    exact ⟨(32, 2, 260, 356), ⟨by norm_num, ⟨6, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨178, by norm_num⟩⟩,
      (32, 56, 152, 410), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨205, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 443)).mpr ?_
    exact ⟨(50, 7, 256, 358), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨179, by norm_num⟩⟩,
      (24, 20, 363, 252), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨17, by norm_num⟩, ⟨126, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 444 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 445)).mpr ?_
    exact ⟨(28, 58, 439, 34), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨13, by norm_num⟩, ⟨17, by norm_num⟩⟩,
      (8, 94, 415, 130), ⟨by norm_num, ⟨14, by norm_num⟩, by norm_num, ⟨15, by norm_num⟩, ⟨65, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 446)).mpr ?_
    exact ⟨(4, 6, 408, 180), ⟨by norm_num, ⟨4, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨90, by norm_num⟩⟩,
      (28, 4, 280, 346), ⟨by norm_num, ⟨6, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨173, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 447)).mpr ?_
    exact ⟨(21, 14, 104, 434), ⟨by norm_num, ⟨7, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨217, by norm_num⟩⟩,
      (69, 6, 264, 354), ⟨by norm_num, ⟨9, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨177, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 448 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 449)).mpr ?_
    exact ⟨(26, 59, 112, 430), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨215, by norm_num⟩⟩,
      (81, 44, 252, 360), ⟨by norm_num, ⟨13, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨180, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 450 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 451)).mpr ?_
    exact ⟨(2, 17, 88, 442), ⟨by norm_num, ⟨6, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨221, by norm_num⟩⟩,
      (64, 40, 427, 124), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨15, by norm_num⟩, ⟨62, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 452 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 453)).mpr ?_
    exact ⟨(0, 32, 451, 28), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨13, by norm_num⟩, ⟨14, by norm_num⟩⟩,
      (30, 57, 96, 438), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨219, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 454)).mpr ?_
    exact ⟨(32, 2, 308, 332), ⟨by norm_num, ⟨6, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨166, by norm_num⟩⟩,
      (28, 4, 80, 446), ⟨by norm_num, ⟨6, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨223, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 455)).mpr ?_
    exact ⟨(17, 16, 76, 448), ⟨by norm_num, ⟨7, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨224, by norm_num⟩⟩,
      (17, 52, 416, 176), ⟨by norm_num, ⟨11, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨88, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 456 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 457)).mpr ?_
    exact ⟨(25, 28, 316, 328), ⟨by norm_num, ⟨9, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨164, by norm_num⟩⟩,
      (42, 29, 312, 330), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨165, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 458)).mpr ?_
    exact ⟨(28, 36, 72, 450), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨225, by norm_num⟩⟩,
      (12, 44, 72, 450), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨225, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 459 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · exfalso
    have hf : Aux.shapeCheck 460 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 461)).mpr ?_
    exact ⟨(28, 4, 395, 236), ⟨by norm_num, ⟨6, by norm_num⟩, by norm_num, ⟨17, by norm_num⟩, ⟨118, by norm_num⟩⟩,
      (62, 1, 320, 326), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨163, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 462)).mpr ?_
    exact ⟨(12, 26, 332, 320), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨160, by norm_num⟩⟩,
      (144, 0, 432, 78), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨39, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 463)).mpr ?_
    exact ⟨(5, 38, 56, 458), ⟨by norm_num, ⟨9, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨229, by norm_num⟩⟩,
      (90, 5, 312, 330), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨165, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 464 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 465)).mpr ?_
    exact ⟨(25, 12, 340, 316), ⟨by norm_num, ⟨7, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨158, by norm_num⟩⟩,
      (9, 36, 432, 168), ⟨by norm_num, ⟨9, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨84, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 466)).mpr ?_
    exact ⟨(92, 4, 320, 326), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨163, by norm_num⟩⟩,
      (56, 44, 428, 170), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨85, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 467)).mpr ?_
    exact ⟨(34, 1, 344, 314), ⟨by norm_num, ⟨6, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨157, by norm_num⟩⟩,
      (194, 1, 416, 86), ⟨by norm_num, ⟨14, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨43, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 468 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 469)).mpr ?_
    exact ⟨(14, 25, 464, 62), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨31, by norm_num⟩⟩,
      (244, 40, 91, 388), ⟨by norm_num, ⟨18, by norm_num⟩, by norm_num, ⟨17, by norm_num⟩, ⟨194, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 470)).mpr ?_
    exact ⟨(12, 92, 456, 66), ⟨by norm_num, ⟨14, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨33, by norm_num⟩⟩,
      (68, 94, 316, 328), ⟨by norm_num, ⟨16, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨164, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 471)).mpr ?_
    exact ⟨(57, 12, 348, 312), ⟨by norm_num, ⟨9, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨156, by norm_num⟩⟩,
      (13, 54, 40, 466), ⟨by norm_num, ⟨11, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨233, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 472 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 473)).mpr ?_
    exact ⟨(13, 18, 360, 306), ⟨by norm_num, ⟨7, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨153, by norm_num⟩⟩,
      (10, 67, 464, 62), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨31, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 474)).mpr ?_
    exact ⟨(36, 0, 444, 162), ⟨by norm_num, ⟨6, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨81, by norm_num⟩⟩,
      (28, 18, 28, 472), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨236, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 475)).mpr ?_
    exact ⟨(80, 10, 455, 110), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨15, by norm_num⟩, ⟨55, by norm_num⟩⟩,
      (52, 24, 459, 108), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨15, by norm_num⟩, ⟨54, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 476 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · exfalso
    have hf : Aux.shapeCheck 477 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 478)).mpr ?_
    exact ⟨(92, 4, 352, 310), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨155, by norm_num⟩⟩,
      (32, 34, 448, 160), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨80, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 479)).mpr ?_
    exact ⟨(26, 5, 16, 478), ⟨by norm_num, ⟨6, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨239, by norm_num⟩⟩,
      (78, 11, 360, 306), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨153, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 480 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 481)).mpr ?_
    exact ⟨(90, 5, 360, 306), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨153, by norm_num⟩⟩,
      (58, 69, 360, 306), ⟨by norm_num, ⟨14, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨153, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 482)).mpr ?_
    exact ⟨(4, 6, 456, 156), ⟨by norm_num, ⟨4, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨78, by norm_num⟩⟩,
      (64, 40, 368, 302), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨151, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 483)).mpr ?_
    exact ⟨(0, 2, 431, 218), ⟨by norm_num, ⟨2, by norm_num⟩, by norm_num, ⟨17, by norm_num⟩, ⟨109, by norm_num⟩⟩,
      (40, 78, 463, 106), ⟨by norm_num, ⟨14, by norm_num⟩, by norm_num, ⟨15, by norm_num⟩, ⟨53, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 484 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 485)).mpr ?_
    exact ⟨(0, 8, 195, 444), ⟨by norm_num, ⟨4, by norm_num⟩, by norm_num, ⟨19, by norm_num⟩, ⟨222, by norm_num⟩⟩,
      (8, 14, 199, 442), ⟨by norm_num, ⟨6, by norm_num⟩, by norm_num, ⟨19, by norm_num⟩, ⟨221, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 486 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 487)).mpr ?_
    exact ⟨(37, 22, 460, 154), ⟨by norm_num, ⟨9, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨77, by norm_num⟩⟩,
      (109, 6, 24, 474), ⟨by norm_num, ⟨11, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨237, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 488 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 489)).mpr ?_
    exact ⟨(58, 21, 460, 154), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨77, by norm_num⟩⟩,
      (198, 29, 440, 74), ⟨by norm_num, ⟨16, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨37, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 490)).mpr ?_
    exact ⟨(140, 2, 440, 164), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨82, by norm_num⟩⟩,
      (96, 50, 372, 300), ⟨by norm_num, ⟨14, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨150, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 491)).mpr ?_
    exact ⟨(44, 10, 479, 98), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨15, by norm_num⟩, ⟨49, by norm_num⟩⟩,
      (80, 10, 215, 434), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨19, by norm_num⟩, ⟨217, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 492 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 493)).mpr ?_
    exact ⟨(12, 2, 135, 474), ⟨by norm_num, ⟨4, by norm_num⟩, by norm_num, ⟨19, by norm_num⟩, ⟨237, by norm_num⟩⟩,
      (60, 2, 279, 402), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨19, by norm_num⟩, ⟨201, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 494)).mpr ?_
    exact ⟨(188, 4, 320, 326), ⟨by norm_num, ⟨14, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨163, by norm_num⟩⟩,
      (172, 76, 320, 326), ⟨by norm_num, ⟨18, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨163, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 495 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · exfalso
    have hf : Aux.shapeCheck 496 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 497)).mpr ?_
    exact ⟨(117, 2, 480, 54), ⟨by norm_num, ⟨11, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨27, by norm_num⟩⟩,
      (58, 43, 400, 286), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨143, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 498)).mpr ?_
    exact ⟨(132, 6, 12, 480), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨240, by norm_num⟩⟩,
      (72, 36, 468, 150), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨75, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 499)).mpr ?_
    exact ⟨(4, 16, 323, 380), ⟨by norm_num, ⟨6, by norm_num⟩, by norm_num, ⟨19, by norm_num⟩, ⟨190, by norm_num⟩⟩,
      (36, 32, 315, 384), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨19, by norm_num⟩, ⟨192, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 500 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 501)).mpr ?_
    exact ⟨(0, 8, 331, 376), ⟨by norm_num, ⟨4, by norm_num⟩, by norm_num, ⟨19, by norm_num⟩, ⟨188, by norm_num⟩⟩,
      (222, 17, 412, 178), ⟨by norm_num, ⟨16, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨89, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 502)).mpr ?_
    exact ⟨(124, 66, 456, 156), ⟨by norm_num, ⟨16, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨78, by norm_num⟩⟩,
      (280, 22, 416, 8), ⟨by norm_num, ⟨18, by norm_num⟩, by norm_num, ⟨12, by norm_num⟩, ⟨4, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 503)).mpr ?_
    exact ⟨(109, 58, 392, 290), ⟨by norm_num, ⟨15, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨145, by norm_num⟩⟩,
      (197, 46, 428, 170), ⟨by norm_num, ⟨17, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨85, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 504 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 505)).mpr ?_
    exact ⟨(205, 10, 56, 458), ⟨by norm_num, ⟨15, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨229, by norm_num⟩⟩,
      (170, 115, 56, 458), ⟨by norm_num, ⟨20, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨229, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 506)).mpr ?_
    exact ⟨(16, 0, 504, 42), ⟨by norm_num, ⟨4, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨21, by norm_num⟩⟩,
      (64, 40, 416, 278), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨139, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 507)).mpr ?_
    exact ⟨(0, 0, 507, 0), ⟨by norm_num, ⟨0, by norm_num⟩, by norm_num, ⟨13, by norm_num⟩, ⟨0, by norm_num⟩⟩,
      (46, 9, 424, 274), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨137, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 508 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 509)).mpr ?_
    exact ⟨(68, 38, 503, 2), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨13, by norm_num⟩, ⟨1, by norm_num⟩⟩,
      (132, 32, 147, 468), ⟨by norm_num, ⟨14, by norm_num⟩, by norm_num, ⟨19, by norm_num⟩, ⟨234, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 510)).mpr ?_
    exact ⟨(384, 8, 304, 142), ⟨by norm_num, ⟨20, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨71, by norm_num⟩⟩,
      (256, 72, 176, 398), ⟨by norm_num, ⟨20, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨199, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 511)).mpr ?_
    exact ⟨(74, 35, 484, 142), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨71, by norm_num⟩⟩,
      (70, 37, 424, 274), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨137, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 512 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · exfalso
    have hf : Aux.shapeCheck 513 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 514)).mpr ?_
    exact ⟨(304, 10, 404, 92), ⟨by norm_num, ⟨18, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨46, by norm_num⟩⟩,
      (344, 28, 380, 26), ⟨by norm_num, ⟨20, by norm_num⟩, by norm_num, ⟨12, by norm_num⟩, ⟨13, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 515)).mpr ?_
    exact ⟨(8, 28, 371, 356), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨19, by norm_num⟩, ⟨178, by norm_num⟩⟩,
      (92, 4, 499, 88), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨15, by norm_num⟩, ⟨44, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 516 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 517)).mpr ?_
    exact ⟨(76, 12, 363, 360), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨19, by norm_num⟩, ⟨180, by norm_num⟩⟩,
      (140, 2, 319, 382), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨19, by norm_num⟩, ⟨191, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 518)).mpr ?_
    exact ⟨(36, 14, 444, 264), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨132, by norm_num⟩⟩,
      (364, 18, 348, 120), ⟨by norm_num, ⟨20, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨60, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 519)).mpr ?_
    exact ⟨(37, 6, 500, 134), ⟨by norm_num, ⟨7, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨67, by norm_num⟩⟩,
      (189, 18, 480, 54), ⟨by norm_num, ⟨15, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨27, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 520 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 521)).mpr ?_
    exact ⟨(1, 0, 504, 132), ⟨by norm_num, ⟨1, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨66, by norm_num⟩⟩,
      (109, 6, 432, 270), ⟨by norm_num, ⟨11, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨135, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 522 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 523)).mpr ?_
    exact ⟨(8, 14, 487, 190), ⟨by norm_num, ⟨6, by norm_num⟩, by norm_num, ⟨17, by norm_num⟩, ⟨95, by norm_num⟩⟩,
      (32, 16, 43, 520), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨19, by norm_num⟩, ⟨260, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 524 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · exfalso
    have hf : Aux.shapeCheck 525 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 526)).mpr ?_
    exact ⟨(68, 64, 500, 134), ⟨by norm_num, ⟨14, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨67, by norm_num⟩⟩,
      (184, 36, 468, 150), ⟨by norm_num, ⟨16, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨75, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 527)).mpr ?_
    exact ⟨(53, 58, 520, 34), ⟨by norm_num, ⟨13, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨17, by norm_num⟩⟩,
      (202, 27, 0, 486), ⟨by norm_num, ⟨16, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨243, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 528 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 529)).mpr ?_
    exact ⟨(5, 2, 464, 254), ⟨by norm_num, ⟨3, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨127, by norm_num⟩⟩,
      (17, 32, 512, 128), ⟨by norm_num, ⟨9, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨64, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 530)).mpr ?_
    exact ⟨(240, 8, 360, 306), ⟨by norm_num, ⟨16, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨153, by norm_num⟩⟩,
      (208, 58, 4, 484), ⟨by norm_num, ⟨18, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨242, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 531 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · exfalso
    have hf : Aux.shapeCheck 532 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 533)).mpr ?_
    exact ⟨(20, 22, 527, 74), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨15, by norm_num⟩, ⟨37, by norm_num⟩⟩,
      (188, 4, 323, 380), ⟨by norm_num, ⟨14, by norm_num⟩, by norm_num, ⟨19, by norm_num⟩, ⟨190, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 534)).mpr ?_
    exact ⟨(108, 44, 520, 34), ⟨by norm_num, ⟨14, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨17, by norm_num⟩⟩,
      (84, 56, 508, 130), ⟨by norm_num, ⟨14, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨65, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 535)).mpr ?_
    exact ⟨(29, 10, 472, 250), ⟨by norm_num, ⟨7, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨125, by norm_num⟩⟩,
      (77, 22, 464, 254), ⟨by norm_num, ⟨11, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨127, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 536 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 537)).mpr ?_
    exact ⟨(13, 54, 472, 250), ⟨by norm_num, ⟨11, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨125, by norm_num⟩⟩,
      (241, 24, 476, 56), ⟨by norm_num, ⟨17, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨28, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 538)).mpr ?_
    exact ⟨(20, 8, 268, 466), ⟨by norm_num, ⟨6, by norm_num⟩, by norm_num, ⟨20, by norm_num⟩, ⟨233, by norm_num⟩⟩,
      (20, 8, 212, 494), ⟨by norm_num, ⟨6, by norm_num⟩, by norm_num, ⟨20, by norm_num⟩, ⟨247, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 539)).mpr ?_
    exact ⟨(32, 2, 7, 538), ⟨by norm_num, ⟨6, by norm_num⟩, by norm_num, ⟨19, by norm_num⟩, ⟨269, by norm_num⟩⟩,
      (50, 7, 536, 26), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨13, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 540 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 541)).mpr ?_
    exact ⟨(50, 47, 536, 26), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨13, by norm_num⟩⟩,
      (34, 55, 260, 470), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨20, by norm_num⟩, ⟨235, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 542)).mpr ?_
    exact ⟨(92, 4, 472, 250), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨125, by norm_num⟩⟩,
      (40, 52, 524, 122), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨61, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 543)).mpr ?_
    exact ⟨(45, 18, 300, 450), ⟨by norm_num, ⟨9, by norm_num⟩, by norm_num, ⟨20, by norm_num⟩, ⟨225, by norm_num⟩⟩,
      (45, 18, 180, 510), ⟨by norm_num, ⟨9, by norm_num⟩, by norm_num, ⟨20, by norm_num⟩, ⟨255, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 544 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 545)).mpr ?_
    exact ⟨(13, 6, 324, 438), ⟨by norm_num, ⟨5, by norm_num⟩, by norm_num, ⟨20, by norm_num⟩, ⟨219, by norm_num⟩⟩,
      (13, 6, 156, 522), ⟨by norm_num, ⟨5, by norm_num⟩, by norm_num, ⟨20, by norm_num⟩, ⟨261, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 546)).mpr ?_
    exact ⟨(36, 0, 324, 438), ⟨by norm_num, ⟨6, by norm_num⟩, by norm_num, ⟨20, by norm_num⟩, ⟨219, by norm_num⟩⟩,
      (36, 0, 156, 522), ⟨by norm_num, ⟨6, by norm_num⟩, by norm_num, ⟨20, by norm_num⟩, ⟨261, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 547)).mpr ?_
    exact ⟨(0, 2, 543, 66), ⟨by norm_num, ⟨2, by norm_num⟩, by norm_num, ⟨15, by norm_num⟩, ⟨33, by norm_num⟩⟩,
      (50, 73, 292, 454), ⟨by norm_num, ⟨14, by norm_num⟩, by norm_num, ⟨20, by norm_num⟩, ⟨227, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 548 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · exfalso
    have hf : Aux.shapeCheck 549 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 550)).mpr ?_
    exact ⟨(100, 0, 300, 450), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨20, by norm_num⟩, ⟨225, by norm_num⟩⟩,
      (100, 0, 180, 510), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨20, by norm_num⟩, ⟨255, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 551)).mpr ?_
    exact ⟨(29, 10, 496, 238), ⟨by norm_num, ⟨7, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨119, by norm_num⟩⟩,
      (41, 20, 344, 428), ⟨by norm_num, ⟨9, by norm_num⟩, by norm_num, ⟨20, by norm_num⟩, ⟨214, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 552 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 553)).mpr ?_
    exact ⟨(65, 8, 344, 428), ⟨by norm_num, ⟨9, by norm_num⟩, by norm_num, ⟨20, by norm_num⟩, ⟨214, by norm_num⟩⟩,
      (65, 8, 136, 532), ⟨by norm_num, ⟨9, by norm_num⟩, by norm_num, ⟨20, by norm_num⟩, ⟨266, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 554)).mpr ?_
    exact ⟨(4, 30, 360, 420), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨20, by norm_num⟩, ⟨210, by norm_num⟩⟩,
      (4, 30, 120, 540), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨20, by norm_num⟩, ⟨270, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 555)).mpr ?_
    exact ⟨(0, 0, 459, 312), ⟨by norm_num, ⟨0, by norm_num⟩, by norm_num, ⟨19, by norm_num⟩, ⟨156, by norm_num⟩⟩,
      (76, 60, 443, 320), ⟨by norm_num, ⟨14, by norm_num⟩, by norm_num, ⟨19, by norm_num⟩, ⟨160, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 556 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 557)).mpr ?_
    exact ⟨(0, 8, 531, 168), ⟨by norm_num, ⟨4, by norm_num⟩, by norm_num, ⟨17, by norm_num⟩, ⟨84, by norm_num⟩⟩,
      (56, 22, 527, 170), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨17, by norm_num⟩, ⟨85, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 558 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 559)).mpr ?_
    exact ⟨(9, 80, 360, 420), ⟨by norm_num, ⟨13, by norm_num⟩, by norm_num, ⟨20, by norm_num⟩, ⟨210, by norm_num⟩⟩,
      (9, 80, 120, 540), ⟨by norm_num, ⟨13, by norm_num⟩, by norm_num, ⟨20, by norm_num⟩, ⟨270, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 560 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 561)).mpr ?_
    exact ⟨(22, 21, 560, 14), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨14, by norm_num⟩, ⟨7, by norm_num⟩⟩,
      (1, 60, 376, 412), ⟨by norm_num, ⟨11, by norm_num⟩, by norm_num, ⟨20, by norm_num⟩, ⟨206, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 562)).mpr ?_
    exact ⟨(28, 4, 512, 230), ⟨by norm_num, ⟨6, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨115, by norm_num⟩⟩,
      (20, 8, 388, 406), ⟨by norm_num, ⟨6, by norm_num⟩, by norm_num, ⟨20, by norm_num⟩, ⟨203, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 563)).mpr ?_
    exact ⟨(36, 14, 471, 306), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨19, by norm_num⟩, ⟨153, by norm_num⟩⟩,
      (80, 10, 463, 310), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨19, by norm_num⟩, ⟨155, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 564 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 565)).mpr ?_
    exact ⟨(62, 1, 388, 406), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨20, by norm_num⟩, ⟨203, by norm_num⟩⟩,
      (62, 1, 92, 554), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨20, by norm_num⟩, ⟨277, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 566)).mpr ?_
    exact ⟨(16, 10, 400, 400), ⟨by norm_num, ⟨6, by norm_num⟩, by norm_num, ⟨20, by norm_num⟩, ⟨200, by norm_num⟩⟩,
      (16, 10, 80, 560), ⟨by norm_num, ⟨6, by norm_num⟩, by norm_num, ⟨20, by norm_num⟩, ⟨280, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 567 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · exfalso
    have hf : Aux.shapeCheck 568 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 569)).mpr ?_
    exact ⟨(9, 20, 408, 396), ⟨by norm_num, ⟨7, by norm_num⟩, by norm_num, ⟨20, by norm_num⟩, ⟨198, by norm_num⟩⟩,
      (9, 20, 72, 564), ⟨by norm_num, ⟨7, by norm_num⟩, by norm_num, ⟨20, by norm_num⟩, ⟨282, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 570)).mpr ?_
    exact ⟨(12, 2, 524, 224), ⟨by norm_num, ⟨4, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨112, by norm_num⟩⟩,
      (52, 24, 404, 398), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨20, by norm_num⟩, ⟨199, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 571)).mpr ?_
    exact ⟨(14, 65, 404, 398), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨20, by norm_num⟩, ⟨199, by norm_num⟩⟩,
      (14, 65, 76, 562), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨20, by norm_num⟩, ⟨281, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 572 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 573)).mpr ?_
    exact ⟨(6, 15, 528, 222), ⟨by norm_num, ⟨6, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨111, by norm_num⟩⟩,
      (196, 0, 427, 328), ⟨by norm_num, ⟨14, by norm_num⟩, by norm_num, ⟨19, by norm_num⟩, ⟨164, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 574)).mpr ?_
    exact ⟨(24, 20, 564, 102), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨51, by norm_num⟩⟩,
      (24, 20, 420, 390), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨20, by norm_num⟩, ⟨195, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 575 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · exfalso
    have hf : Aux.shapeCheck 576 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 577)).mpr ?_
    exact ⟨(17, 4, 568, 100), ⟨by norm_num, ⟨5, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨50, by norm_num⟩⟩,
      (89, 16, 524, 224), ⟨by norm_num, ⟨11, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨112, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 578)).mpr ?_
    exact ⟨(0, 2, 432, 384), ⟨by norm_num, ⟨2, by norm_num⟩, by norm_num, ⟨20, by norm_num⟩, ⟨192, by norm_num⟩⟩,
      (0, 2, 48, 576), ⟨by norm_num, ⟨2, by norm_num⟩, by norm_num, ⟨20, by norm_num⟩, ⟨288, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 579)).mpr ?_
    exact ⟨(24, 20, 499, 292), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨19, by norm_num⟩, ⟨146, by norm_num⟩⟩,
      (78, 33, 528, 222), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨111, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 580 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 581)).mpr ?_
    exact ⟨(4, 0, 579, 48), ⟨by norm_num, ⟨2, by norm_num⟩, by norm_num, ⟨15, by norm_num⟩, ⟨24, by norm_num⟩⟩,
      (44, 50, 575, 50), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨15, by norm_num⟩, ⟨25, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 582)).mpr ?_
    exact ⟨(112, 42, 560, 104), ⟨by norm_num, ⟨14, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨52, by norm_num⟩⟩,
      (220, 18, 280, 460), ⟨by norm_num, ⟨16, by norm_num⟩, by norm_num, ⟨20, by norm_num⟩, ⟨230, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 583)).mpr ?_
    exact ⟨(25, 72, 432, 384), ⟨by norm_num, ⟨13, by norm_num⟩, by norm_num, ⟨20, by norm_num⟩, ⟨192, by norm_num⟩⟩,
      (25, 72, 48, 576), ⟨by norm_num, ⟨13, by norm_num⟩, by norm_num, ⟨20, by norm_num⟩, ⟨288, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 584 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · exfalso
    have hf : Aux.shapeCheck 585 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 586)).mpr ?_
    exact ⟨(104, 20, 428, 386), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨20, by norm_num⟩, ⟨193, by norm_num⟩⟩,
      (104, 20, 52, 574), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨20, by norm_num⟩, ⟨287, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 587)).mpr ?_
    exact ⟨(110, 17, 428, 386), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨20, by norm_num⟩, ⟨193, by norm_num⟩⟩,
      (110, 17, 52, 574), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨20, by norm_num⟩, ⟨287, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 588 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 589)).mpr ?_
    exact ⟨(98, 23, 572, 98), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨49, by norm_num⟩⟩,
      (4, 70, 583, 46), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨15, by norm_num⟩, ⟨23, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 590)).mpr ?_
    exact ⟨(124, 10, 568, 100), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨50, by norm_num⟩⟩,
      (148, 54, 408, 396), ⟨by norm_num, ⟨16, by norm_num⟩, by norm_num, ⟨20, by norm_num⟩, ⟨198, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 591)).mpr ?_
    exact ⟨(85, 18, 544, 214), ⟨by norm_num, ⟨11, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨107, by norm_num⟩⟩,
      (126, 35, 428, 386), ⟨by norm_num, ⟨14, by norm_num⟩, by norm_num, ⟨20, by norm_num⟩, ⟨193, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 592 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 593)).mpr ?_
    exact ⟨(46, 27, 552, 210), ⟨by norm_num, ⟨10, by norm_num⟩, by norm_num, ⟨18, by norm_num⟩, ⟨105, by norm_num⟩⟩,
      (77, 22, 580, 94), ⟨by norm_num, ⟨11, by norm_num⟩, by norm_num, ⟨16, by norm_num⟩, ⟨47, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 594 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 595)).mpr ?_
    exact ⟨(8, 14, 319, 502), ⟨by norm_num, ⟨6, by norm_num⟩, by norm_num, ⟨21, by norm_num⟩, ⟨251, by norm_num⟩⟩,
      (20, 22, 215, 554), ⟨by norm_num, ⟨8, by norm_num⟩, by norm_num, ⟨21, by norm_num⟩, ⟨277, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 596 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
  · refine (Set.one_lt_ncard (finite_reps 597)).mpr ?_
    exact ⟨(12, 2, 335, 494), ⟨by norm_num, ⟨4, by norm_num⟩, by norm_num, ⟨21, by norm_num⟩, ⟨247, by norm_num⟩⟩,
      (12, 12, 195, 564), ⟨by norm_num, ⟨6, by norm_num⟩, by norm_num, ⟨21, by norm_num⟩, ⟨282, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 598)).mpr ?_
    exact ⟨(140, 2, 440, 380), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨20, by norm_num⟩, ⟨190, by norm_num⟩⟩,
      (140, 2, 40, 580), ⟨by norm_num, ⟨12, by norm_num⟩, by norm_num, ⟨20, by norm_num⟩, ⟨290, by norm_num⟩⟩, by decide⟩
  · refine (Set.one_lt_ncard (finite_reps 599)).mpr ?_
    exact ⟨(101, 10, 460, 370), ⟨by norm_num, ⟨11, by norm_num⟩, by norm_num, ⟨20, by norm_num⟩, ⟨185, by norm_num⟩⟩,
      (101, 10, 20, 590), ⟨by norm_num, ⟨11, by norm_num⟩, by norm_num, ⟨20, by norm_num⟩, ⟨295, by norm_num⟩⟩, by decide⟩
  · exfalso
    have hf : Aux.shapeCheck 600 = false := by decide +kernel
    rw [hf] at hshapeC
    exact Bool.false_ne_true hshapeC
