import OMAReductions.R_OeisA401006_eventually_prime_R2_H1_R1_H2_R1
import Mathlib

/-!
Finite check for the 151 odd n in (302,604].
primeB trials divisors up to 421 (enough below 175000); semiB
finds a prime factor p > 2 with prime cofactor; traj 5 applies a at most
five times. Every n reaches a prime or an odd semiprime within five steps.
-/

open OeisA401006

namespace Aux

/-- Trial division by 2 through 421, enough below 175000. -/
def primeB (n : ℕ) : Bool :=
  Nat.blt 1 n && (List.range 420).all (fun d =>
    if d + 2 < n then Nat.blt 0 (n % (d + 2)) else true)

lemma primeB_sound {n : ℕ} (hn : n < 175000) (h : primeB n = true) : Nat.Prime n := by
  simp only [primeB, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine Nat.prime_def_le_sqrt.2 ⟨by omega, fun m hm2 hms hdvd => ?_⟩
  have hmlt : m < 422 := by
    have hsq : m * m ≤ n := Nat.le_sqrt.1 hms
    nlinarith
  have hm_mem : m - 2 ∈ List.range 420 := by
    rw [List.mem_range]; omega
  have hmltn : m < n := lt_of_le_of_lt hms (Nat.sqrt_lt_self h1)
  have hpos : 0 < n % (m - 2 + 2) := by
    have hlt : m - 2 + 2 < n := by omega
    have := h2 (m - 2) hm_mem
    simp only [hlt, if_true, Nat.blt_eq] at this
    exact this
  have hm_eq : m - 2 + 2 = m := by omega
  rw [hm_eq, Nat.mod_eq_zero_of_dvd hdvd] at hpos
  omega

/-- One odd trial divisor 2*j+3. -/
def semiAt (x j : ℕ) : Bool :=
  decide (2 < 2 * j + 3) && decide (2 * j + 3 ≤ x / (2 * j + 3)) &&
    decide (x % (2 * j + 3) = 0) && primeB (2 * j + 3) &&
    primeB (x / (2 * j + 3))

/-- Search for an odd prime divisor d <= cofactor, d <= 421. -/
def semiB (x : ℕ) : Bool :=
  (List.range 210).any (semiAt x)

lemma semiAt_sound {x j : ℕ} (hx : x < 175000) (hj : j < 210) (h : semiAt x j = true) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ p ≤ q ∧ x = p * q := by
  unfold semiAt at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨h2, hle⟩, hmod⟩, hpd⟩, hqd⟩
  let d := 2 * j + 3
  have hdvd : d ∣ x := Nat.dvd_of_mod_eq_zero hmod
  have hxeq : x = d * (x / d) := (Nat.mul_div_cancel' hdvd).symm
  have hdlt : d < 175000 := by dsimp [d]; omega
  have hqlt : x / d < 175000 := by
    have : x / d ≤ x := Nat.div_le_self _ _
    omega
  exact ⟨d, x / d, primeB_sound hdlt hpd, primeB_sound hqlt hqd,
    h2, hle, hxeq⟩

lemma semiB_sound {x : ℕ} (hx : x < 175000) (h : semiB x = true) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ p ≤ q ∧ x = p * q := by
  rw [semiB] at h
  obtain ⟨j, hj, hf⟩ := List.any_eq_true.mp h
  exact semiAt_sound hx (List.mem_range.mp hj) hf

def good (x : ℕ) : Bool :=
  Nat.blt x 175000 && (primeB x || semiB x)

lemma good_sound {x : ℕ} (h : good x = true) :
    x < 175000 ∧ (x.Prime ∨ ∃ p q : ℕ,
      p.Prime ∧ q.Prime ∧ 2 < p ∧ p ≤ q ∧ x = p * q) := by
  simp only [good, Bool.and_eq_true, Nat.blt_eq, Bool.or_eq_true] at h
  obtain ⟨hx, hp | hs⟩ := h
  · exact ⟨hx, Or.inl (primeB_sound hx hp)⟩
  · exact ⟨hx, Or.inr (semiB_sound hx hs)⟩

def traj : ℕ → ℕ → Bool
  | 0, x => good x
  | fuel + 1, x =>
    good x || (Nat.blt (a x) 175000 && traj fuel (a x))

lemma traj_sound : ∀ (fuel n : ℕ), traj fuel n = true →
    ∃ t : ℕ, ((a^[t]) n).Prime ∨ ∃ p q : ℕ,
      p.Prime ∧ q.Prime ∧ 2 < p ∧ p ≤ q ∧ (a^[t]) n = p * q := by
  intro fuel
  induction fuel with
  | zero =>
    intro n h
    obtain ⟨hx, hw⟩ := good_sound h
    exact ⟨0, by simpa using hw⟩
  | succ f ih =>
    intro n h
    by_cases hg : good n = true
    · obtain ⟨hx, hw⟩ := good_sound hg
      exact ⟨0, by simpa using hw⟩
    · have hg' : good n = false := Bool.eq_false_of_not_eq_true hg
      simp only [traj, hg', Bool.false_or, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨hlt, hrec⟩ := h
      obtain ⟨t, hw⟩ := ih (a n) hrec
      refine ⟨t + 1, ?_⟩
      rw [Function.iterate_succ_apply]
      exact hw

set_option maxRecDepth 100000 in
theorem checked :
    (List.range 151).all (fun j => traj 5 (303 + 2 * j)) = true := by
  decide +kernel

end Aux

open Aux in
theorem OMA.solution :
    OMA.R_OeisA401006_eventually_prime_R2_H1_R1_H2_R1.H1 := by
  intro n hlo hhi hodd
  let j := (n - 303) / 2
  have hj : j < 151 := by omega
  have hn : n = 303 + 2 * j := by dsimp [j]; omega
  have hall := List.all_eq_true.mp checked j (List.mem_range.mpr hj)
  have htr : traj 5 (303 + 2 * j) = true := by simpa using hall
  rw [hn]
  exact traj_sound 5 (303 + 2 * j) htr
