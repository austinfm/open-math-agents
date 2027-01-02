import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
Suppose a^4 + b^j = C^j with C = u * t^(4*j) and 75 < a <= 150.  The given dichotomy is either
a = x*y, C - b = x^4, sum = y^4 or a = j*x*y, C - b = j^3*x^4, sum = j*y^4, where the sum is
(sum over k < j of C^k * b^(j-1-k)) and is at least C^(j-1).  In the first case C^(j-1) <= y^4
gives C <= y <= 150; in the second j*(2*j+1) <= a <= 150 forces j <= 8 and C <= 300.
A finite check over these bounds refutes the resulting equation in both cases.
-/

namespace Aux

def ysF (j : ℕ) : List ℕ :=
  (List.range 151).filter (fun y => decide (2 * j + 1 ≤ y ∧ y % (2 * j) = 1))

def numA (j y x C : ℕ) : Bool :=
  decide (x ^ 4 < C) && decide (x * y ≤ 150) &&
    decide (C ^ j - (C - x ^ 4) ^ j = (x * y) ^ 4)

def allA : Bool :=
  (List.range 75).all fun j =>
    decide (j < 5) ||
      (ysF j).all fun y => ([1, 2, 3] : List ℕ).all fun x =>
        (List.range (y + 1)).all fun C => !(numA j y x C)

lemma allA_ok : allA = true := by decide +kernel

lemma caseA_no (j y x C : ℕ) (hj5 : 5 ≤ j) (hj74 : j ≤ 74)
    (hy2j : 2 * j + 1 ≤ y) (hy150 : y ≤ 150) (hymod : y % (2 * j) = 1)
    (hx1 : 1 ≤ x) (hx3 : x ≤ 3) (hxC : x ^ 4 < C) (hCy : C ≤ y)
    (hxy : x * y ≤ 150)
    (heq : C ^ j - (C - x ^ 4) ^ j = (x * y) ^ 4) : False := by
  have hjmem : j ∈ List.range 75 := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp allA_ok j hjmem
  rcases (by simpa only [Bool.or_eq_true, decide_eq_true_eq] using h1) with hlt | h1
  · omega
  have hymem : y ∈ ysF j := by
    simp only [ysF, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨by omega, hy2j, hymod⟩
  have h2 := List.all_eq_true.mp h1 y hymem
  have hxmem : x ∈ ([1, 2, 3] : List ℕ) := by
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    omega
  have h3 := List.all_eq_true.mp h2 x hxmem
  have hCmem : C ∈ List.range (y + 1) := List.mem_range.mpr (by omega)
  have h4 := List.all_eq_true.mp h3 C hCmem
  have hfalse : numA j y x C = false := by
    simpa using h4
  have htrue : numA j y x C = true := by
    simp only [numA, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hxC, hxy⟩, heq⟩
  rw [htrue] at hfalse
  exact Bool.noConfusion hfalse

def numB (j y x C : ℕ) : Bool :=
  decide (j ^ 3 * x ^ 4 < C) && decide (j * x * y ≤ 150) &&
    decide (C ^ j - (C - j ^ 3 * x ^ 4) ^ j = (j * x * y) ^ 4)

def allB : Bool :=
  ([5, 7] : List ℕ).all fun j => (ysF j).all fun y => ([1, 2, 3] : List ℕ).all fun x =>
    (List.range 301).all fun C => !(numB j y x C)

lemma allB_ok : allB = true := by decide +kernel

lemma caseB_no (j y x C : ℕ) (hj5 : 5 ≤ j) (hj8 : j ≤ 8) (hjmod : j % 2 = 1)
    (hy2j : 2 * j + 1 ≤ y) (hy150 : y ≤ 150) (hymod : y % (2 * j) = 1)
    (hx1 : 1 ≤ x) (hx3 : x ≤ 3) (hxC : j ^ 3 * x ^ 4 < C) (hC300 : C ≤ 300)
    (hxy : j * x * y ≤ 150)
    (heq : C ^ j - (C - j ^ 3 * x ^ 4) ^ j = (j * x * y) ^ 4) : False := by
  have hjmem : j ∈ ([5, 7] : List ℕ) := by
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    omega
  have h1 := List.all_eq_true.mp allB_ok j hjmem
  have hymem : y ∈ ysF j := by
    simp only [ysF, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨by omega, hy2j, hymod⟩
  have h2 := List.all_eq_true.mp h1 y hymem
  have hxmem : x ∈ ([1, 2, 3] : List ℕ) := by
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    omega
  have h3 := List.all_eq_true.mp h2 x hxmem
  have hCmem : C ∈ List.range 301 := List.mem_range.mpr (by omega)
  have h4 := List.all_eq_true.mp h3 C hCmem
  have hfalse : numB j y x C = false := by
    simpa using h4
  have htrue : numB j y x C = true := by
    simp only [numB, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hxC, hxy⟩, heq⟩
  rw [htrue] at hfalse
  exact Bool.noConfusion hfalse

end Aux

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro a b u t j x y ha1 ha2 ha3 hb0 hu0 ht0 hx0 hy0 hjp hjodd hj5 hbU h2j hcopab hcopau
    hcopbu hU2 hnoV hpar hparA hparB hparC hxy hoddY hnjy hy2j hqmod hymod hdisj heq
  set C := u * t ^ (4 * j) with hC
  have hbC : b ≤ C := by omega
  have hoddj : j % 2 = 1 := by rcases hjodd with ⟨m, hm⟩; omega
  rcases hdisj with ⟨hnja, haxy, hCb, hS, hparE⟩ | ⟨hja, hjb, haxy, hCb, hS⟩
  · -- Case A: a = x * y, C - b = x^4, sum = y^4
    have hSge : C ^ (j - 1) ≤ ∑ k ∈ Finset.range j, C ^ k * b ^ (j - 1 - k) := by
      have hmem : j - 1 ∈ Finset.range j := by simp only [Finset.mem_range]; omega
      have h := Finset.single_le_sum (f := fun k => C ^ k * b ^ (j - 1 - k))
        (fun k _ => Nat.zero_le _) hmem
      simpa using h
    rw [hS] at hSge
    have hy150 : y ≤ 150 := by
      have hyx : y ≤ x * y := by
        have := Nat.mul_le_mul_right y (by omega : 1 ≤ x)
        simpa using this
      omega
    have hC4 : C ^ 4 ≤ y ^ 4 := by
      calc C ^ 4 ≤ C ^ (j - 1) := Nat.pow_le_pow_right (by omega : 0 < C) (by omega)
        _ ≤ y ^ 4 := hSge
    have hCy : C ≤ y := (Nat.pow_le_pow_iff_left (by norm_num : (4 : ℕ) ≠ 0)).mp hC4
    have hx3 : x ≤ 3 := by
      by_contra h
      have hx4 : 4 ≤ x := by omega
      have h1 : (4 : ℕ) ^ 4 ≤ x ^ 4 := Nat.pow_le_pow_left hx4 4
      norm_num at h1
      omega
    have hj74 : j ≤ 74 := by omega
    have hxy150 : x * y ≤ 150 := by omega
    have hxC : x ^ 4 < C := by omega
    have hbval : b = C - x ^ 4 := by omega
    have heqA : C ^ j - (C - x ^ 4) ^ j = (x * y) ^ 4 := by
      rw [← hbval]
      have h1 : (x * y) ^ 4 + b ^ j = C ^ j := by rw [← haxy]; exact heq
      have h2 : b ^ j ≤ C ^ j := Nat.pow_le_pow_left hbC j
      omega
    exact Aux.caseA_no j y x C hj5 hj74 hy2j hy150 hymod (by omega) hx3 hxC hCy hxy150 heqA
  · -- Case B: a = j * x * y, C - b = j^3 * x^4, sum = j * y^4
    have hSge : C ^ (j - 1) ≤ j * y ^ 4 := by
      have hmem : j - 1 ∈ Finset.range j := by simp only [Finset.mem_range]; omega
      have h := Finset.single_le_sum (f := fun k => C ^ k * b ^ (j - 1 - k))
        (fun k _ => Nat.zero_le _) hmem
      have h' : C ^ (j - 1) ≤ ∑ k ∈ Finset.range j, C ^ k * b ^ (j - 1 - k) := by
        simpa using h
      rw [hS] at h'
      exact h'
    have ha' : a = j * (x * y) := by rw [← mul_assoc]; exact haxy
    have hy150 : y ≤ 150 := by
      have hyx : y ≤ x * y := by
        have := Nat.mul_le_mul_right y (by omega : 1 ≤ x)
        simpa using this
      have h2 : j * y ≤ j * (x * y) := Nat.mul_le_mul_left j hyx
      have h3 : y ≤ j * y := by
        have := Nat.mul_le_mul_right y (by omega : 1 ≤ j)
        simpa using this
      omega
    have hx3 : x ≤ 3 := by
      by_contra h
      have hx4 : 4 ≤ x := by omega
      have hy11 : 11 ≤ y := by omega
      have h1 : 5 * (4 * 11) ≤ j * (x * y) := Nat.mul_le_mul hj5 (Nat.mul_le_mul hx4 hy11)
      norm_num at h1
      omega
    have hj8 : j ≤ 8 := by
      by_contra h
      have hj9 : 9 ≤ j := by omega
      have h19 : 19 ≤ 2 * j + 1 := by omega
      have h171 : 9 * 19 ≤ j * (2 * j + 1) := Nat.mul_le_mul hj9 h19
      norm_num at h171
      omega
    have hC300 : C ≤ 300 := by
      by_contra h
      have hC301 : 301 ≤ C := by omega
      have hexp : C ^ 4 ≤ C ^ (j - 1) := Nat.pow_le_pow_right (by omega : 0 < C) (by omega)
      have h1 : (301 : ℕ) ^ 4 ≤ C ^ 4 := Nat.pow_le_pow_left hC301 4
      have h2 : y ^ 4 ≤ 150 ^ 4 := Nat.pow_le_pow_left hy150 4
      have h3 : j * y ^ 4 ≤ 8 * 150 ^ 4 := by
        have ha := Nat.mul_le_mul_right (y ^ 4) hj8
        have hb := Nat.mul_le_mul_left 8 h2
        omega
      norm_num at h1 h3
      omega
    have hxy150 : j * x * y ≤ 150 := by omega
    have hbval : b = C - j ^ 3 * x ^ 4 := by omega
    have hCx : j ^ 3 * x ^ 4 < C := by omega
    have heqB : C ^ j - (C - j ^ 3 * x ^ 4) ^ j = (j * x * y) ^ 4 := by
      have h1 : a ^ 4 + b ^ j = C ^ j := heq
      have h2 : b ^ j ≤ C ^ j := Nat.pow_le_pow_left hbC j
      have h3 : a ^ 4 = C ^ j - b ^ j := by omega
      rw [hbval, haxy] at h3
      exact h3.symm
    exact Aux.caseB_no j y x C hj5 hj8 hoddj hy2j hy150 hymod (by omega) hx3 hCx hC300 hxy150 heqB
