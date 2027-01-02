import OMAReductions.R_oeis_a050412_R1_H2_R2_H1_R1_H2_R1
import Mathlib

/-! For the fifty odd `n` with `300 < n ≤ 600` and `n % 3 = 1` (so `n = 301, 307, ..., 595`)
an explicit odd exponent `2j+1` gives the prime `n * 2^(2j+1) - 1`.  Writing `n = 6q + 1`
with `50 ≤ q ≤ 99`, `interval_cases` lists the cases; all but `n = 343` give primes below
`2^25` checked by `norm_num`, and `2877292543 = 343 * 2^23 - 1` is certified prime by a
trial-division Boolean check below its square root, evaluated in the kernel. -/

namespace Aux

/-- `noDivUp p k = true` means no `d` with `2 ≤ d ≤ k + 1` divides `p`. -/
def noDivUp (p : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => noDivUp p k && !(p % (k + 2) == 0)

lemma noDivUp_spec : ∀ (k p : ℕ), noDivUp p k = true →
    ∀ d, 2 ≤ d → d ≤ k + 1 → p % d ≠ 0
  | 0, p, h, d, hd2, hdle => by omega
  | k + 1, p, h, d, hd2, hdle => by
      rw [noDivUp] at h
      rw [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      rcases Nat.lt_or_ge d (k + 2) with hlt | hge
      · exact noDivUp_spec k p h1 d hd2 (by omega)
      · have hd : d = k + 2 := by omega
        subst hd
        have h3 : (p % (k + 2) == 0) = false := by
          cases hb : (p % (k + 2) == 0) <;> simp_all
        simpa [beq_iff_eq] using h3

lemma prime_of_noDivUp {p : ℕ} (hp : 2 ≤ p) (hbound : p < 53641 * 53641)
    (h : noDivUp p 53639 = true) : Nat.Prime p := by
  rw [Nat.prime_def_le_sqrt]
  refine ⟨hp, fun m hm2 hmle hdvd => ?_⟩
  have hle : m ≤ 53640 := by
    have h1 : m * m ≤ p := Nat.le_sqrt.mp hmle
    by_contra hcon
    push Not at hcon
    have h2 : 53641 * 53641 ≤ m * m := Nat.mul_le_mul hcon hcon
    omega
  have hne := noDivUp_spec 53639 p h m hm2 (by omega)
  exact hne (Nat.mod_eq_zero_of_dvd hdvd)

set_option maxRecDepth 300000 in
lemma prime_2877292543 : Nat.Prime 2877292543 := by
  refine prime_of_noDivUp (by norm_num) (by norm_num) ?_
  decide +kernel

end Aux


theorem OMA.solution :
    OMA.R_oeis_a050412_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro n h1 h2 h3 hodd hmod hne
  have hodd2 : n % 2 = 1 := by
    obtain ⟨t, ht⟩ := hodd
    omega
  have h6 : n % 6 = 1 := by omega
  set q := n / 6 with hq
  have hnq : n = 6 * q + 1 := by omega
  have hqlo : 50 ≤ q := by omega
  have hqhi : q ≤ 99 := by omega
  interval_cases q <;> rw [hnq]
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · refine ⟨11, ?_⟩
    have hh : (6 * 57 + 1) * (4 ^ 11 * 2) - 1 = 2877292543 := by norm_num
    rw [hh]
    exact Aux.prime_2877292543
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨1, by norm_num⟩

