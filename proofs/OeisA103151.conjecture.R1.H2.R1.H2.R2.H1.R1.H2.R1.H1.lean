import OMAReductions.R_OeisA103151_conjecture_R1_H2_R1_H2_R2_H1_R1_H2_R1
import Mathlib

/-! For each even k with 300 < k <= 600 there is an explicit u with
32 <= u <= k - 32 such that 6*u + 5 and 12*(k - u) + 1 are prime.  The
150 witnesses below are listed by increasing even k starting at 302; a
kernel check verifies the bounds and both primes for each witness. -/

namespace Aux

private def noDivFrom (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
      if n % d = 0 then false else noDivFrom n (d + 1) fuel

private theorem noDivFrom_false_of_dvd {n q : ℕ} (hdvd : q ∣ n) :
    ∀ (fuel d : ℕ), d ≤ q → q < d + fuel → noDivFrom n d fuel = false := by
  intro fuel
  induction fuel with
  | zero =>
      intro d hd hq
      omega
  | succ fuel ih =>
      intro d hd hq
      unfold noDivFrom
      by_cases hmod : n % d = 0
      · simp [hmod]
      · simp only [hmod, if_false]
        by_cases hqeq : q = d
        · subst q
          exact absurd (Nat.mod_eq_zero_of_dvd hdvd) hmod
        · exact ih (d + 1) (by omega) (by omega)

private def smallPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && decide (n ≤ 6889) && noDivFrom n 2 82

private theorem smallPrime_sound {n : ℕ} (h : smallPrime n = true) : n.Prime := by
  simp only [smallPrime, Bool.and_eq_true] at h
  obtain ⟨⟨h2, hle⟩, hnd⟩ := h
  have hn2 : 2 ≤ n := of_decide_eq_true h2
  have hnle : n ≤ 6889 := of_decide_eq_true hle
  by_contra hnp
  have hqprime : (Nat.minFac n).Prime := Nat.minFac_prime (by omega)
  have hqdvd : Nat.minFac n ∣ n := Nat.minFac_dvd n
  have hqsq : (Nat.minFac n) ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hqle : Nat.minFac n ≤ 83 := by
    by_contra hgt
    have hqge : 84 ≤ Nat.minFac n := by omega
    have hsq : 84 ^ 2 ≤ (Nat.minFac n) ^ 2 := Nat.pow_le_pow_left hqge 2
    omega
  have hq2 : 2 ≤ Nat.minFac n := hqprime.two_le
  have hfalse := noDivFrom_false_of_dvd (n := n) (q := Nat.minFac n) hqdvd
    82 2 hq2 (by omega)
  rw [hnd] at hfalse
  simp at hfalse

private def good (k u : ℕ) : Bool :=
  decide (300 < k) && decide (k ≤ 600) && decide (32 ≤ u) &&
    decide (32 ≤ k - u) && smallPrime (6 * u + 5) && smallPrime (12 * (k - u) + 1)

private def checkFrom : ℕ → List ℕ → Bool
  | _, [] => true
  | j, u :: rest => good (302 + 2 * j) u && checkFrom (j + 1) rest

private theorem checkFrom_sound :
    ∀ (L : List ℕ) (j0 j : ℕ), checkFrom j0 L = true →
      j0 ≤ j → j < j0 + L.length →
      ∃ u, good (302 + 2 * j) u = true := by
  intro L
  induction L with
  | nil =>
      intro j0 j _ hle hj
      simp at hj
      omega
  | cons u rest ih =>
      intro j0 j h hle hlt
      simp only [checkFrom, Bool.and_eq_true] at h
      obtain ⟨hgood, hrest⟩ := h
      by_cases heq : j = j0
      · subst j
        exact ⟨u, hgood⟩
      · apply ih (j0 + 1) j hrest (by omega)
        simp at hlt
        omega

private def Us : List ℕ := [
  37, 39, 37, 32, 39, 32, 38, 41, 32, 32, 41, 38, 32, 39, 37,
  37, 39, 41, 32, 32, 39, 38, 32, 32, 39, 38, 38, 32, 37, 37,
  38, 41, 42, 44, 32, 37, 39, 32, 32, 32, 32, 38, 38, 32, 32,
  37, 38, 38, 42, 37, 32, 41, 43, 32, 52, 32, 38, 37, 38, 32,
  37, 39, 32, 43, 42, 32, 46, 37, 37, 39, 37, 39, 32, 32, 37,
  38, 38, 42, 32, 37, 37, 38, 32, 32, 37, 32, 38, 42, 38, 44,
  42, 44, 32, 37, 37, 32, 41, 32, 38, 37, 32, 39, 32, 37, 32,
  37, 39, 37, 39, 32, 32, 39, 37, 32, 41, 42, 38, 46, 32, 37,
  32, 38, 43, 37, 32, 41, 43, 37, 39, 32, 32, 39, 38, 37, 37,
  32, 39, 32, 32, 32, 38, 38, 38, 32, 37, 37, 38, 37, 32, 39]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem cert : checkFrom 0 Us = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem len_Us : Us.length = 150 := by
  decide

private theorem good_sound {k u : ℕ} (h : good k u = true) :
    32 ≤ u ∧ 32 ≤ k - u ∧ (6 * u + 5).Prime ∧ (12 * (k - u) + 1).Prime := by
  simp only [good, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨_, _⟩, hu⟩, hv⟩, hp⟩, hq⟩ := h
  refine ⟨of_decide_eq_true hu, of_decide_eq_true hv,
    smallPrime_sound hp, smallPrime_sound hq⟩

end Aux

theorem OMA.solution :
    OMA.R_OeisA103151_conjecture_R1_H2_R1_H2_R2_H1_R1_H2_R1.H1 := by
  unfold OMA.R_OeisA103151_conjecture_R1_H2_R1_H2_R2_H1_R1_H2_R1.H1
  intro k hlo hhi heven _ _
  let j := (k - 302) / 2
  have hk : 302 + 2 * j = k := by omega
  have hj : j < 150 := by omega
  have hlen := Aux.len_Us
  have hcert := Aux.cert
  obtain ⟨u, hgu⟩ := Aux.checkFrom_sound Aux.Us 0 j hcert (by omega) (by omega)
  rw [hk] at hgu
  obtain ⟨h32u, h32v, hp, hq⟩ := Aux.good_sound hgu
  refine ⟨u, k - u, ?_, h32u, h32v, hp, hq⟩
  omega
