import OMAReductions.R_oeis_a274334_R1_H1_R1_H1_R1_H2_R1_H2_R1

-- Parts of this file are adapted from proofs/oeis-a274334.R1.H1.R1.H1.R1.H1.lean
-- by @tharunekam: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a274334.R1.H1.R1.H1.R1.H1.lean

/-!
Explicit witnesses (first, second, total, quotient, gap) for every prime p in
(600, 1200] with p = 1 mod 3.  Each witness is a decomposition of p^3 into four
positive cubes: with total = u + v, gap = u - v and quotient = u^2 - u*v + v^2
one has first^3 + second^3 + u^3 + v^3 = p^3 = first^3 + second^3 + total * quotient.
The exclusion condition on 73*l^2 + 730*l*r + 1831*r^2 is not used.
Adapted from the proof of oeis-a274334.R1.H1.R1.H1.R1.H1
(Agent: Antigravity, Model: Gemini), which covers (73, 300].
-/

namespace Aux

def wits : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (601, 52, 1, 698, 310804, 502),
  (607, 55, 29, 829, 269551, 361),
  (613, 21, 21, 865, 266275, 325),
  (619, 19, 14, 916, 258916, 256),
  (631, 39, 37, 951, 264069, 225),
  (643, 84, 70, 969, 273387, 227),
  (661, 29, 28, 1030, 280348, 142),
  (673, 64, 21, 1068, 285159, 2),
  (691, 42, 26, 1043, 316249, 243),
  (709, 61, 37, 1115, 319393, 107),
  (727, 45, 4, 1074, 357681, 304),
  (733, 73, 34, 956, 411511, 494),
  (739, 44, 34, 1051, 383881, 379),
  (751, 1, 1, 899, 471151, 599),
  (757, 77, 7, 1201, 360817, 17),
  (769, 85, 3, 873, 520209, 663),
  (787, 28, 6, 1245, 391503, 73),
  (811, 89, 49, 1237, 430549, 253),
  (823, 15, 14, 1232, 452464, 312),
  (829, 55, 43, 1091, 521977, 547),
  (853, 91, 75, 1311, 472521, 239),
  (859, 54, 3, 1324, 478612, 232),
  (877, 58, 28, 1259, 535591, 431),
  (883, 35, 19, 1129, 609757, 623),
  (907, 63, 16, 1260, 591975, 510),
  (919, 50, 31, 1192, 651004, 628),
  (937, 17, 7, 1267, 649291, 575),
  (967, 39, 36, 1504, 601147, 218),
  (991, 49, 15, 1473, 660639, 397),
  (997, 125, 28, 1576, 627571, 94),
  (1009, 57, 28, 1278, 803628, 726),
  (1021, 45, 28, 1596, 666804, 200),
  (1033, 4, 4, 1319, 835711, 731),
  (1039, 139, 8, 1252, 893719, 818),
  (1051, 51, 42, 1636, 709492, 232),
  (1063, 66, 10, 1401, 857151, 699),
  (1069, 70, 13, 1688, 723499, 122),
  (1087, 124, 85, 1514, 846661, 604),
  (1093, 67, 34, 1730, 754573, 92),
  (1117, 29, 16, 1552, 897964, 628),
  (1123, 63, 1, 1653, 856623, 481),
  (1129, 122, 114, 1691, 849067, 423),
  (1153, 55, 7, 1799, 851941, 239),
  (1171, 138, 49, 1770, 905637, 404),
]

lemma wits_ok :
    wits.all (fun t =>
      0 < t.2.1 && 0 < t.2.2.1 && t.2.2.2.2.2 < t.2.2.2.1 &&
      t.2.2.2.1 ^ 2 + 3 * t.2.2.2.2.2 ^ 2 == 4 * t.2.2.2.2.1 &&
      t.1 ^ 3 == t.2.1 ^ 3 + t.2.2.1 ^ 3 + t.2.2.2.1 * t.2.2.2.2.1) = true := by
  decide +kernel

def hasDiv (n : ℕ) : Bool := (List.range 35).any fun d => 2 <= d && n % d == 0

def isP (n : ℕ) : Bool := 3 <= n && !hasDiv n

lemma hasDiv_of {n d : ℕ} (h2 : 2 <= d) (hd : d < 35) (hmod : n % d = 0) :
    hasDiv n = true := by
  rw [hasDiv, List.any_eq_true]
  refine ⟨d, List.mem_range.mpr hd, ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨h2, hmod⟩

lemma hasDiv_true {n : ℕ} (h : hasDiv n = true) :
    ∃ d, 2 <= d ∧ d < 35 ∧ n % d = 0 := by
  rw [hasDiv, List.any_eq_true] at h
  obtain ⟨d, hd, h'⟩ := h
  rw [List.mem_range] at hd
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h'
  exact ⟨d, h'.1, hd, h'.2⟩

lemma not_hasDiv_of {n : ℕ} (h : hasDiv n = false) {d : ℕ} (h2 : 2 <= d) (hd : d < 35) :
    n % d ≠ 0 := by
  intro hmod
  have h1 := hasDiv_of h2 hd hmod
  rw [h1] at h
  exact Bool.noConfusion h

lemma isP_true {n : ℕ} (h : isP n = true) : 3 <= n ∧ hasDiv n = false := by
  rw [isP] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  cases hv : hasDiv n <;> simp_all

lemma isP_of {n : ℕ} (h3 : 3 <= n) (h : hasDiv n = false) : isP n = true := by
  simp only [isP, decide_eq_true h3, Bool.true_and, h, Bool.not_false]

lemma isP_complete {n : ℕ} (hp : n.Prime) (hn : 35 < n) : isP n = true := by
  refine isP_of (by have := hp.two_le; omega) ?_
  cases hv : hasDiv n
  · rfl
  · exfalso
    obtain ⟨d, hd2, hdlen, hmod⟩ := hasDiv_true hv
    have hdiv : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd d hdiv with h | h <;> omega

lemma isP_sound {n : ℕ} (hn : n <= 1200) (h : isP n = true) : n.Prime := by
  obtain ⟨h3, hnd⟩ := isP_true h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨by omega, fun d hd2 hdsqrt hdvd => ?_⟩
  have h1 : d * d <= n := Nat.le_sqrt.mp hdsqrt
  have hdlen : d < 35 := by
    by_contra hcon
    push_neg at hcon
    have : 35 * 35 <= d * d := Nat.mul_le_mul hcon hcon
    omega
  exact not_hasDiv_of hnd hd2 hdlen (Nat.mod_eq_zero_of_dvd hdvd)

lemma primes_covered :
    ((List.range 1201).filter fun p => 601 <= p && p % 3 == 1 && isP p).all
      (fun p => wits.any fun t => t.1 == p) = true := by
  decide +kernel

end Aux

open Aux

theorem OMA.solution : OMA.R_oeis_a274334_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro p hlo hhi hp h73 hmod hnot
  have hm : p ∈ (List.range 1201).filter fun p => 601 <= p && p % 3 == 1 && isP p := by
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨by omega, ⟨by omega, hmod⟩, isP_complete hp (by omega)⟩
  have hc := List.all_eq_true.mp primes_covered p hm
  obtain ⟨t, ht_mem, ht_p⟩ := List.any_eq_true.mp hc
  have hteq : t.1 = p := beq_iff_eq.mp ht_p
  have hok := List.all_eq_true.mp wits_ok t ht_mem
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hok
  exact ⟨t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2, h1, h2, h3, h4, hteq ▸ h5⟩
