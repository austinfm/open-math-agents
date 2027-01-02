import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
Suppose a^i + b^j = C^j with C = u * t^(i*j) and a <= 75, where i < j are odd primes, 3 <= i,
5 <= j.  The dichotomy gives either a = x*y, C - b = x^i, sum = y^i, or a = j*x*y,
C - b = j^(i-1)*x^i, sum = j*y^i, where sum (over k < j of C^k * b^(j-1-k)) is at least C^(j-1).
In the first case C^(j-1) <= y^i <= y^(j-1) gives C <= y <= 75 and x <= 4; in the second
j*(2*j+1) <= a <= 75 forces j = 5, i = 3, and the same bound gives C <= 40.
Finite checks over these small bounds refute the resulting equation in both cases.
-/

namespace Aux

def ysF (j : ℕ) : List ℕ :=
  (List.range 76).filter (fun y => decide (2 * j + 1 ≤ y ∧ y % (2 * j) = 1))

def iList : List ℕ :=
  (List.range 37).filter (fun i => decide (i.Prime ∧ i % 2 = 1 ∧ 3 ≤ i))

def jList : List ℕ :=
  (List.range 38).filter (fun j => decide (j.Prime ∧ j % 2 = 1 ∧ 5 ≤ j))

def numA (i j y x C : ℕ) : Bool :=
  decide (x ^ i < C) && decide (x * y ≤ 75) &&
    decide (C ^ j - (C - x ^ i) ^ j = (x * y) ^ i)

def allA : Bool :=
  iList.all fun i => jList.all fun j =>
    decide (¬ i < j) || (ysF j).all fun y => ([1, 2, 3, 4] : List ℕ).all fun x =>
      (List.range (y + 1)).all fun C => !(numA i j y x C)

lemma allA_ok : allA = true := by decide +kernel

lemma caseA_no (i j y x C : ℕ) (hip : i.Prime) (hiodd : i % 2 = 1) (hi3 : 3 ≤ i)
    (hjp : j.Prime) (hjodd : j % 2 = 1) (hij : i < j) (hj5 : 5 ≤ j) (hj37 : j ≤ 37)
    (hy2j : 2 * j + 1 ≤ y) (hy75 : y ≤ 75) (hymod : y % (2 * j) = 1)
    (hx1 : 1 ≤ x) (hx4 : x ≤ 4) (hxC : x ^ i < C) (hCy : C ≤ y)
    (hxy : x * y ≤ 75)
    (heq : C ^ j - (C - x ^ i) ^ j = (x * y) ^ i) : False := by
  have hi36 : i ≤ 36 := by omega
  have himem : i ∈ iList := by
    simp only [iList, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨by omega, hip, hiodd, hi3⟩
  have h1 := List.all_eq_true.mp allA_ok i himem
  have hjmem : j ∈ jList := by
    simp only [jList, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨by omega, hjp, hjodd, hj5⟩
  have h2 := List.all_eq_true.mp h1 j hjmem
  have hij' : i < j := hij
  rcases (by simpa only [Bool.or_eq_true, decide_eq_true_eq] using h2) with hlt | h2
  · exact absurd hij' hlt
  have hymem : y ∈ ysF j := by
    simp only [ysF, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨by omega, hy2j, hymod⟩
  have h3 := List.all_eq_true.mp h2 y hymem
  have hxmem : x ∈ ([1, 2, 3, 4] : List ℕ) := by
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    omega
  have h4 := List.all_eq_true.mp h3 x hxmem
  have hCmem : C ∈ List.range (y + 1) := List.mem_range.mpr (by omega)
  have h5 := List.all_eq_true.mp h4 C hCmem
  have hfalse : numA i j y x C = false := by
    simpa using h5
  have htrue : numA i j y x C = true := by
    simp only [numA, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hxC, hxy⟩, heq⟩
  rw [htrue] at hfalse
  exact Bool.noConfusion hfalse

def numB (y x C : ℕ) : Bool :=
  decide (25 * x ^ 3 < C) && decide (5 * x * y ≤ 75) &&
    decide (C ^ 5 - (C - 25 * x ^ 3) ^ 5 = (5 * x * y) ^ 3)

def allB : Bool :=
  (ysF 5).all fun y => ([1, 2, 3, 4] : List ℕ).all fun x =>
    (List.range 41).all fun C => !(numB y x C)

lemma allB_ok : allB = true := by decide +kernel

lemma caseB_no (y x C : ℕ) (hy2j : 11 ≤ y) (hy75 : y ≤ 75) (hymod : y % 10 = 1)
    (hx1 : 1 ≤ x) (hx4 : x ≤ 4) (hxC : 25 * x ^ 3 < C) (hC40 : C ≤ 40)
    (hxy : 5 * x * y ≤ 75)
    (heq : C ^ 5 - (C - 25 * x ^ 3) ^ 5 = (5 * x * y) ^ 3) : False := by
  have hymem : y ∈ ysF 5 := by
    simp only [ysF, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨by omega, hy2j, hymod⟩
  have h2 := List.all_eq_true.mp allB_ok y hymem
  have hxmem : x ∈ ([1, 2, 3, 4] : List ℕ) := by
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    omega
  have h3 := List.all_eq_true.mp h2 x hxmem
  have hCmem : C ∈ List.range 41 := List.mem_range.mpr (by omega)
  have h4 := List.all_eq_true.mp h3 C hCmem
  have hfalse : numB y x C = false := by
    simpa using h4
  have htrue : numB y x C = true := by
    simp only [numB, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hxC, hxy⟩, heq⟩
  rw [htrue] at hfalse
  exact Bool.noConfusion hfalse

end Aux

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro a b u t i j x y ha75 ha0 hb0 hu0 ht0 hx0 hy0 hcopab hcopau hcopbu hip hiodd hi3
    hjp hjodd hij hj5 hbU h2j h1332 hU2 hnoV hpar hparA hparB hparC hxy hoddY hnjy hy2j
    hqmod hymod hdisj heq
  set C := u * t ^ (i * j) with hC
  have hbC : b ≤ C := by omega
  have hi2 : i % 2 = 1 := by rcases hiodd with ⟨m, hm⟩; omega
  have hj2 : j % 2 = 1 := by rcases hjodd with ⟨m, hm⟩; omega
  rcases hdisj with ⟨hnja, haxy, hCb, hS⟩ | ⟨hja, hjb, haxy, hCb, hS⟩
  · -- Case A: a = x * y, C - b = x^i, sum = y^i
    have hSge : C ^ (j - 1) ≤ ∑ k ∈ Finset.range j, C ^ k * b ^ (j - 1 - k) := by
      have hmem : j - 1 ∈ Finset.range j := by simp only [Finset.mem_range]; omega
      have h := Finset.single_le_sum (f := fun k => C ^ k * b ^ (j - 1 - k))
        (fun k _ => Nat.zero_le _) hmem
      simpa using h
    rw [hS] at hSge
    have hij1 : i ≤ j - 1 := by omega
    have hpow : y ^ i ≤ y ^ (j - 1) := Nat.pow_le_pow_right (by omega : 0 < y) hij1
    have hCj : C ^ (j - 1) ≤ y ^ (j - 1) := hSge.trans hpow
    have hCy : C ≤ y := (Nat.pow_le_pow_iff_left (by omega : j - 1 ≠ 0)).mp hCj
    have hy75 : y ≤ 75 := by
      have hyx : y ≤ x * y := by
        have := Nat.mul_le_mul_right y (by omega : 1 ≤ x)
        simpa using this
      omega
    have hj37 : j ≤ 37 := by omega
    have hx4 : x ≤ 4 := by
      by_contra h
      have hx5 : 5 ≤ x := by omega
      have h1 : x ^ 3 ≤ x ^ i := Nat.pow_le_pow_right (by omega : 0 < x) hi3
      have h2 : (5 : ℕ) ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left hx5 3
      norm_num at h2
      omega
    have hxy75 : x * y ≤ 75 := by omega
    have hCx : x ^ i < C := by omega
    have hbval : b = C - x ^ i := by omega
    have heqA : C ^ j - (C - x ^ i) ^ j = (x * y) ^ i := by
      rw [← hbval]
      have h1 : (x * y) ^ i + b ^ j = C ^ j := by rw [← haxy]; exact heq
      have h2 : b ^ j ≤ C ^ j := Nat.pow_le_pow_left hbC j
      omega
    exact Aux.caseA_no i j y x C hip hi2 hi3 hjp hj2 hij hj5 hj37 hy2j hy75 hymod
      (by omega) hx4 hCx hCy hxy75 heqA
  · -- Case B: j = 5, i = 3, a = j * x * y
    have ha' : a = j * (x * y) := by rw [← mul_assoc]; exact haxy
    have hj8 : j ≤ 8 := by
      by_contra h
      have hj9 : 9 ≤ j := by omega
      have h19 : 19 ≤ 2 * j + 1 := by omega
      have h171 : 9 * 19 ≤ j * (2 * j + 1) := Nat.mul_le_mul hj9 h19
      norm_num at h171
      omega
    have hj5eq : j = 5 := by
      by_contra h
      have hj7 : j = 7 := by omega
      subst hj7
      norm_num at hjb
      omega
    subst hj5eq
    have hi3eq : i = 3 := by omega
    subst hi3eq
    norm_num at hCb
    have hy75 : y ≤ 75 := by
      have hyx : y ≤ x * y := by
        have := Nat.mul_le_mul_right y (by omega : 1 ≤ x)
        simpa using this
      have h2 : 5 * y ≤ 5 * (x * y) := Nat.mul_le_mul_left 5 hyx
      have h3 : y ≤ 5 * y := by
        have := Nat.mul_le_mul_right y (by norm_num : 1 ≤ 5)
        simpa using this
      omega
    have hx4 : x ≤ 4 := by
      by_contra h
      have hx5 : 5 ≤ x := by omega
      have hy11 : 11 ≤ y := by omega
      have h1 : 5 * (5 * 11) ≤ 5 * (x * y) := Nat.mul_le_mul_left 5 (Nat.mul_le_mul hx5 hy11)
      norm_num at h1
      omega
    have hSge : C ^ 4 ≤ 5 * y ^ 3 := by
      have hmem : 5 - 1 ∈ Finset.range 5 := by simp only [Finset.mem_range]; omega
      have h := Finset.single_le_sum (f := fun k => C ^ k * b ^ (5 - 1 - k))
        (fun k _ => Nat.zero_le _) hmem
      have h' : C ^ (5 - 1) ≤ ∑ k ∈ Finset.range 5, C ^ k * b ^ (5 - 1 - k) := by
        simpa using h
      rw [hS] at h'
      exact h'
    have hC40 : C ≤ 40 := by
      by_contra h
      have hC41 : 41 ≤ C := by omega
      have h1 : (41 : ℕ) ^ 4 ≤ C ^ 4 := Nat.pow_le_pow_left hC41 4
      have h2 : y ^ 3 ≤ 75 ^ 3 := Nat.pow_le_pow_left hy75 3
      have h3 : 5 * y ^ 3 ≤ 5 * 75 ^ 3 := Nat.mul_le_mul_left 5 h2
      norm_num at h1 h3
      omega
    have hxy75 : 5 * x * y ≤ 75 := by omega
    have hCx : 25 * x ^ 3 < C := by omega
    have hbval : b = C - 25 * x ^ 3 := by omega
    have heqB : C ^ 5 - (C - 25 * x ^ 3) ^ 5 = (5 * x * y) ^ 3 := by
      have h1 : a ^ 3 + b ^ 5 = C ^ 5 := heq
      have h2 : b ^ 5 ≤ C ^ 5 := Nat.pow_le_pow_left hbC 5
      have h3 : a ^ 3 = C ^ 5 - b ^ 5 := by omega
      rw [hbval, haxy] at h3
      exact h3.symm
    exact Aux.caseB_no y x C hy2j hy75 hymod (by omega) hx4 hCx hC40 hxy75 heqB
