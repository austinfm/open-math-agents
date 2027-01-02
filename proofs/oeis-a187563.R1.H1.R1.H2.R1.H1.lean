import OMAReductions.R_oeis_a187563_R1_H1_R1_H2_R1

/-!
For each of the 47 primes p in (300, 600] an explicit multiple m of 6 with 0 < m < p has
both p*m - 1 and p*m + 1 prime, so with k = p - m the second part of the antecedent
fails; the conclusion (p one of 5, 11, ..., 127) is never reached for p > 300.
Primality is decided by trial division by all d < 416, since 416^2 > 171469.
-/

namespace Aux

def hasDiv (n : ℕ) : Bool := (List.range 416).any fun d => 2 <= d && n % d == 0

def isP (n : ℕ) : Bool := 3 <= n && !hasDiv n

lemma hasDiv_of {n d : ℕ} (h2 : 2 <= d) (hd : d < 416) (hmod : n % d = 0) :
    hasDiv n = true := by
  rw [hasDiv, List.any_eq_true]
  refine ⟨d, List.mem_range.mpr hd, ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨h2, hmod⟩

lemma hasDiv_true {n : ℕ} (h : hasDiv n = true) :
    ∃ d, 2 <= d ∧ d < 416 ∧ n % d = 0 := by
  rw [hasDiv, List.any_eq_true] at h
  obtain ⟨d, hd, h'⟩ := h
  rw [List.mem_range] at hd
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h'
  exact ⟨d, h'.1, hd, h'.2⟩

lemma not_hasDiv_of {n : ℕ} (h : hasDiv n = false) {d : ℕ} (h2 : 2 <= d) (hd : d < 416) :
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

lemma isP_complete {n : ℕ} (hp : n.Prime) (hn : 416 < n) : isP n = true := by
  refine isP_of (by have := hp.two_le; omega) ?_
  cases hv : hasDiv n
  · rfl
  · exfalso
    obtain ⟨d, hd2, hdlen, hmod⟩ := hasDiv_true hv
    have hdiv : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd d hdiv with h | h <;> omega

lemma isP_sound {n : ℕ} (hn : n <= 171469) (h : isP n = true) : n.Prime := by
  obtain ⟨h3, hnd⟩ := isP_true h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨by omega, fun d hd2 hdsqrt hdvd => ?_⟩
  have h1 : d * d <= n := Nat.le_sqrt.mp hdsqrt
  have hdlen : d < 416 := by
    by_contra hcon
    push_neg at hcon
    have : 416 * 416 <= d * d := Nat.mul_le_mul hcon hcon
    omega
  exact not_hasDiv_of hnd hd2 hdlen (Nat.mod_eq_zero_of_dvd hdvd)

def wits : List (ℕ × ℕ) := [
  (307, 150),
  (311, 102),
  (313, 6),
  (317, 210),
  (331, 30),
  (337, 24),
  (347, 6),
  (349, 108),
  (353, 90),
  (359, 72),
  (367, 150),
  (373, 6),
  (379, 12),
  (383, 30),
  (389, 120),
  (397, 6),
  (401, 120),
  (409, 168),
  (419, 42),
  (421, 42),
  (431, 18),
  (433, 396),
  (439, 90),
  (443, 6),
  (449, 252),
  (457, 30),
  (461, 30),
  (463, 66),
  (467, 6),
  (479, 78),
  (487, 66),
  (491, 18),
  (499, 78),
  (503, 24),
  (509, 30),
  (521, 78),
  (523, 210),
  (541, 30),
  (547, 156),
  (557, 90),
  (563, 216),
  (569, 12),
  (571, 48),
  (577, 6),
  (587, 156),
  (593, 6),
  (599, 48),
]

lemma wits_ok :
    wits.all (fun t => decide (0 < t.2) && decide (t.2 < t.1) &&
      decide (t.1 * t.2 + 1 <= 171469) && isP (t.1 * t.2 - 1) && isP (t.1 * t.2 + 1)) = true := by
  decide +kernel

lemma covered :
    ((List.range 601).filter fun p => decide (300 < p) && decide p.Prime).all
      (fun p => wits.any fun t => t.1 == p) = true := by
  decide +kernel

end Aux

open Aux

theorem OMA.solution : OMA.R_oeis_a187563_R1_H1_R1_H2_R1.H1 := by
  intro p hlo hhi hp
  obtain ⟨hpP, hno⟩ := hp
  have hmem : p ∈ (List.range 601).filter fun p => decide (300 < p) && decide p.Prime := by
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, by omega, hpP⟩
  obtain ⟨t, ht, ht1⟩ := List.any_eq_true.mp (List.all_eq_true.mp covered p hmem)
  have hok := List.all_eq_true.mp wits_ok t ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hm0, hmlt⟩, hbig⟩, hp1⟩, hp2⟩ := hok
  have hteq : t.1 = p := beq_iff_eq.mp ht1
  refine absurd ?_ hno
  refine ⟨p - t.2, by omega, ?_, ?_⟩
  · have hsub : p - (p - t.2) = t.2 := by omega
    rw [hsub, ← hteq]
    exact isP_sound (by omega) hp1
  · have hsub : p - (p - t.2) = t.2 := by omega
    rw [hsub, ← hteq]
    exact isP_sound (by omega) hp2
