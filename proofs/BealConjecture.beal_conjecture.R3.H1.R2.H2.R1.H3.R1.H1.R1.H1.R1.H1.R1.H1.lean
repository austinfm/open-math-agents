import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1

/-!
Write `z = u * t ^ (4 * j)`. For the sum `S = ∑ k < j, z ^ k * b ^ (j - 1 - k)` one has
`z ^ (j - 1) ≤ S` (the term `k = j - 1`).

If `j ∣ a`, then `j * (2 * j + 1) ≤ a ≤ 75` forces `j = 5`; then `2 * 5 + 1 ≤ y`, `y % 10 = 1`
and `a = 5 * x * y ≤ 75` give `y = 11`, `x = 1`, so `S = 5 * 11 ^ 4 = 73205`, while
`z - b = 5 ^ 3 * 1 ^ 4 = 125` gives `S ≥ z ^ 4 ≥ 126 ^ 4`.

Otherwise `a = x * y` gives `y ≤ 75`, so with `S = y ^ 4` we get `z ^ (j - 1) ≤ 75 ^ 4`;
hence `j ≤ 25`, `z ≤ 75` and `x ^ 4 < z ≤ 75` gives `x ≤ 2`. A kernel check over the
boxes `j = 5, 7, 11, 13, 17, 19, 23` with `z ≤ 75, 17, 5, 4, 2, 2, 2` (160 pairs) shows
`y ^ 4 ≠ S` for all `y ≤ 75` with `y % (2 * j) = 1`. The hypotheses `b < z`, `2 ≤ z`,
`a ^ 4 + b ^ j = z ^ j` and the parity and coprimality conditions are not needed.
-/

namespace Aux

private def Sf (j z x : ℕ) : ℕ :=
  ∑ k ∈ Finset.range j, z ^ k * (z - x ^ 4) ^ (j - 1 - k)

private lemma check5 : ∀ i : Fin 74, ∀ x : Fin 2, (1 + x.val) ^ 4 < 2 + i.val →
    ∀ y : Fin 76, y.val % 10 = 1 → 11 ≤ y.val →
      y.val ^ 4 ≠ Sf 5 (2 + i.val) (1 + x.val) := by
  decide +kernel

private lemma check7 : ∀ i : Fin 16, ∀ x : Fin 2, (1 + x.val) ^ 4 < 2 + i.val →
    ∀ y : Fin 76, y.val % 14 = 1 → 15 ≤ y.val →
      y.val ^ 4 ≠ Sf 7 (2 + i.val) (1 + x.val) := by
  decide +kernel

private lemma check11 : ∀ i : Fin 4, ∀ x : Fin 2, (1 + x.val) ^ 4 < 2 + i.val →
    ∀ y : Fin 76, y.val % 22 = 1 → 23 ≤ y.val →
      y.val ^ 4 ≠ Sf 11 (2 + i.val) (1 + x.val) := by
  decide +kernel

private lemma check13 : ∀ i : Fin 3, ∀ x : Fin 2, (1 + x.val) ^ 4 < 2 + i.val →
    ∀ y : Fin 76, y.val % 26 = 1 → 27 ≤ y.val →
      y.val ^ 4 ≠ Sf 13 (2 + i.val) (1 + x.val) := by
  decide +kernel

private lemma check17 : ∀ x : Fin 2, (1 + x.val) ^ 4 < 2 →
    ∀ y : Fin 76, y.val % 34 = 1 → 35 ≤ y.val → y.val ^ 4 ≠ Sf 17 2 (1 + x.val) := by
  decide +kernel

private lemma check19 : ∀ x : Fin 2, (1 + x.val) ^ 4 < 2 →
    ∀ y : Fin 76, y.val % 38 = 1 → 39 ≤ y.val → y.val ^ 4 ≠ Sf 19 2 (1 + x.val) := by
  decide +kernel

private lemma check23 : ∀ x : Fin 2, (1 + x.val) ^ 4 < 2 →
    ∀ y : Fin 76, y.val % 46 = 1 → 47 ≤ y.val → y.val ^ 4 ≠ Sf 23 2 (1 + x.val) := by
  decide +kernel

private lemma prime_cases : ∀ i : Fin 21, Nat.Prime (5 + i.val) →
    (5 + i.val = 5 ∨ 5 + i.val = 7 ∨ 5 + i.val = 11 ∨ 5 + i.val = 13 ∨
      5 + i.val = 17 ∨ 5 + i.val = 19 ∨ 5 + i.val = 23) := by
  decide

end Aux

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro a b u t j x y ha75 ha0 hb0 hu0 ht0 hx0 hy0 hjP hjO hj5 hblt h2j1
    hc1 hc2 hc3 h2z hub hpar hEA hEB hEC hyx hyO hjnyd hy2j1 hyq hyy hdisj hne
  obtain ⟨z, hzdef⟩ : ∃ z : ℕ, z = u * t ^ (4 * j) := ⟨_, rfl⟩
  have hSge : z ^ (j - 1) ≤ ∑ k ∈ Finset.range j, z ^ k * b ^ (j - 1 - k) := by
    have hmem : j - 1 ∈ Finset.range j := Finset.mem_range.mpr (by omega)
    have h := Finset.single_le_sum (f := fun k => z ^ k * b ^ (j - 1 - k))
      (fun k _ => Nat.zero_le _) hmem
    simpa using h
  rcases hdisj with ⟨hjn, hax, hzb, hS, hEa⟩ | ⟨hja, hj2j1, hax, hzb, hS⟩
  · -- case `¬ j ∣ a`
    rw [← hzdef] at hzb hS
    have hy75 : y ≤ 75 := by
      calc y = 1 * y := (one_mul y).symm
        _ ≤ x * y := Nat.mul_le_mul_right y hx0
        _ = a := hax.symm
        _ ≤ 75 := ha75
    have hble : z ^ (j - 1) ≤ 75 ^ 4 := by
      have h1 : z ^ (j - 1) ≤ y ^ 4 := by rw [← hS]; exact hSge
      have h2 : y ^ 4 ≤ 75 ^ 4 := Nat.pow_le_pow_left hy75 4
      exact le_trans h1 h2
    have hz75 : z ≤ 75 := by
      by_contra h
      have h76 : 76 ≤ z := by omega
      have h1 : 76 ^ 4 ≤ z ^ 4 := Nat.pow_le_pow_left h76 4
      have h2 : z ^ 4 ≤ z ^ (j - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : 76 ^ 4 ≤ 75 ^ 4 := le_trans h1 (le_trans h2 hble)
      norm_num at h3
    have hj25 : j ≤ 25 := by
      by_contra h
      have h26 : 26 ≤ j := by omega
      have h1 : 2 ^ 25 ≤ 2 ^ (j - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 2 ^ (j - 1) ≤ z ^ (j - 1) := Nat.pow_le_pow_left (by omega) (j - 1)
      have h3 : 2 ^ 25 ≤ 75 ^ 4 := le_trans h1 (le_trans h2 hble)
      norm_num at h3
    have hx4pos : 0 < x ^ 4 := pow_pos hx0 4
    have hx4 : x ^ 4 < z := by omega
    have hx2 : x ≤ 2 := by
      by_contra h
      have h3 : 3 ≤ x := by omega
      have h4 : 3 ^ 4 ≤ x ^ 4 := Nat.pow_le_pow_left h3 4
      norm_num at h4
      omega
    have hbz : b = z - x ^ 4 := by omega
    have hx1 : 1 + (x - 1) = x := by omega
    have hz2 : 2 + (z - 2) = z := by omega
    have hxlt : x - 1 < 2 := by omega
    have hylt : y < 76 := by omega
    have h5j : 5 + (j - 5) = j := by omega
    have hjcases := Aux.prime_cases ⟨j - 5, by omega⟩ (by rw [h5j]; exact hjP)
    rw [h5j] at hjcases
    rcases hjcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h := Aux.check5 ⟨z - 2, by omega⟩ ⟨x - 1, hxlt⟩
        (by rw [hx1, hz2]; exact hx4) ⟨y, hylt⟩ (by omega) (by omega)
      rw [hx1, hz2] at h
      refine h ?_
      rw [hbz] at hS
      exact hS.symm
    · have hb : z ^ 6 ≤ 75 ^ 4 := by simpa using hble
      norm_num at hb
      have hz17 : z ≤ 17 := by
        by_contra h
        have h18 : 18 ≤ z := by omega
        have h1 : 18 ^ 6 ≤ z ^ 6 := Nat.pow_le_pow_left h18 6
        norm_num at h1
        omega
      have h := Aux.check7 ⟨z - 2, by omega⟩ ⟨x - 1, hxlt⟩
        (by rw [hx1, hz2]; exact hx4) ⟨y, hylt⟩ (by omega) (by omega)
      rw [hx1, hz2] at h
      refine h ?_
      rw [hbz] at hS
      exact hS.symm
    · have hb : z ^ 10 ≤ 75 ^ 4 := by simpa using hble
      norm_num at hb
      have hz5 : z ≤ 5 := by
        by_contra h
        have h6 : 6 ≤ z := by omega
        have h1 : 6 ^ 10 ≤ z ^ 10 := Nat.pow_le_pow_left h6 10
        norm_num at h1
        omega
      have h := Aux.check11 ⟨z - 2, by omega⟩ ⟨x - 1, hxlt⟩
        (by rw [hx1, hz2]; exact hx4) ⟨y, hylt⟩ (by omega) (by omega)
      rw [hx1, hz2] at h
      refine h ?_
      rw [hbz] at hS
      exact hS.symm
    · have hb : z ^ 12 ≤ 75 ^ 4 := by simpa using hble
      norm_num at hb
      have hz4 : z ≤ 4 := by
        by_contra h
        have h5 : 5 ≤ z := by omega
        have h1 : 5 ^ 12 ≤ z ^ 12 := Nat.pow_le_pow_left h5 12
        norm_num at h1
        omega
      have h := Aux.check13 ⟨z - 2, by omega⟩ ⟨x - 1, hxlt⟩
        (by rw [hx1, hz2]; exact hx4) ⟨y, hylt⟩ (by omega) (by omega)
      rw [hx1, hz2] at h
      refine h ?_
      rw [hbz] at hS
      exact hS.symm
    · have hb : z ^ 16 ≤ 75 ^ 4 := by simpa using hble
      norm_num at hb
      have hz2' : z = 2 := by
        by_contra h
        have h3 : 3 ≤ z := by omega
        have h1 : 3 ^ 16 ≤ z ^ 16 := Nat.pow_le_pow_left h3 16
        norm_num at h1
        omega
      subst hz2'
      have h := Aux.check17 ⟨x - 1, hxlt⟩ (by rw [hx1]; exact hx4)
        ⟨y, hylt⟩ (by omega) (by omega)
      rw [hx1] at h
      refine h ?_
      rw [hbz] at hS
      exact hS.symm
    · have hb : z ^ 18 ≤ 75 ^ 4 := by simpa using hble
      norm_num at hb
      have hz2' : z = 2 := by
        by_contra h
        have h3 : 3 ≤ z := by omega
        have h1 : 3 ^ 18 ≤ z ^ 18 := Nat.pow_le_pow_left h3 18
        norm_num at h1
        omega
      subst hz2'
      have h := Aux.check19 ⟨x - 1, hxlt⟩ (by rw [hx1]; exact hx4)
        ⟨y, hylt⟩ (by omega) (by omega)
      rw [hx1] at h
      refine h ?_
      rw [hbz] at hS
      exact hS.symm
    · have hb : z ^ 22 ≤ 75 ^ 4 := by simpa using hble
      norm_num at hb
      have hz2' : z = 2 := by
        by_contra h
        have h3 : 3 ≤ z := by omega
        have h1 : 3 ^ 22 ≤ z ^ 22 := Nat.pow_le_pow_left h3 22
        norm_num at h1
        omega
      subst hz2'
      have h := Aux.check23 ⟨x - 1, hxlt⟩ (by rw [hx1]; exact hx4)
        ⟨y, hylt⟩ (by omega) (by omega)
      rw [hx1] at h
      refine h ?_
      rw [hbz] at hS
      exact hS.symm
  · -- case `j ∣ a`
    rw [← hzdef] at hzb hS
    have hj5' : j = 5 := by
      by_contra h
      have hjodd : j % 2 = 1 := by
        rcases hjO with ⟨k, hk⟩
        omega
      have h7 : 7 ≤ j := by omega
      have h1 : 15 ≤ 2 * j + 1 := by omega
      have h2 : j * 15 ≤ j * (2 * j + 1) := Nat.mul_le_mul_left j h1
      have h3 : 7 * 15 ≤ j * 15 := Nat.mul_le_mul_right 15 h7
      omega
    subst hj5'
    have hyxy : y ≤ x * y := by
      calc y = 1 * y := (one_mul y).symm
        _ ≤ x * y := Nat.mul_le_mul_right y hx0
    have ha5 : a = 5 * (x * y) := by rw [hax]; ring
    have hy15 : y ≤ 15 := by omega
    have hy11 : y = 11 := by omega
    have hx1' : x = 1 := by
      have h2 : a = 5 * (x * 11) := by rw [ha5, hy11]
      omega
    have hz126 : 126 ≤ z := by
      rw [hx1'] at hzb
      norm_num at hzb
      omega
    have h1 : 126 ^ 4 ≤ z ^ 4 := Nat.pow_le_pow_left hz126 4
    have h2 : z ^ 4 ≤ ∑ k ∈ Finset.range 5, z ^ k * b ^ (5 - 1 - k) := hSge
    have h3 : (∑ k ∈ Finset.range 5, z ^ k * b ^ (5 - 1 - k)) = 5 * 11 ^ 4 := by
      rw [hS, hy11]
    have h4 : (126 : ℕ) ^ 4 ≤ ∑ k ∈ Finset.range 5, z ^ k * b ^ (5 - 1 - k) :=
      le_trans h1 h2
    rw [h3] at h4
    norm_num at h4
