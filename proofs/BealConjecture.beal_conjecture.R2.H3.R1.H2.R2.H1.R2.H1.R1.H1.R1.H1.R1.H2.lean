import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H1_R2_H1_R1_H1_R1_H1_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
Assume a^3 + b^5 = (2^m)^2 with 75 < a <= 150, a odd and 3 | a.
Modulo 11, 31 and 41 the fifth powers of b are restricted to explicit residue sets.
Since 4^10 = 1 in all three rings, (2^m)^2 = 4^m = 4^(m % 10), so the equation
depends only on a mod 11,31,41 and r = m % 10.  A kernel check over a < 151, r < 10
shows no a satisfying 75 < a <= 150, a odd, 3 | a can satisfy all three residue
conditions simultaneously.
-/

namespace AuxBeal

def fifth11 (x : ZMod 11) : Bool :=
  x == 0 || x == 1 || x == 10

def fifth31 (x : ZMod 31) : Bool :=
  x == 0 || x == 1 || x == 5 || x == 6 || x == 25 || x == 26 || x == 30

def fifth41 (x : ZMod 41) : Bool :=
  x == 0 || x == 1 || x == 3 || x == 9 || x == 14 || x == 27 || x == 32 || x == 38 || x == 40

lemma fifth11_sound : ∀ x : ZMod 11, fifth11 (x ^ 5) = true := by
  decide +kernel

lemma fifth31_sound : ∀ x : ZMod 31, fifth31 (x ^ 5) = true := by
  decide +kernel

lemma fifth41_sound : ∀ x : ZMod 41, fifth41 (x ^ 5) = true := by
  decide +kernel

def isCand (a : ℕ) : Bool :=
  decide (75 < a ∧ a ≤ 150 ∧ a % 2 = 1 ∧ a % 3 = 0)

def pass (a r : ℕ) : Bool :=
  fifth11 ((4 : ZMod 11) ^ r - (a : ZMod 11) ^ 3) &&
  fifth31 ((4 : ZMod 31) ^ r - (a : ZMod 31) ^ 3) &&
  fifth41 ((4 : ZMod 41) ^ r - (a : ZMod 41) ^ 3)

lemma table :
    (List.range 151).all (fun a => (List.range 10).all (fun r =>
      !(isCand a) || !(pass a r))) = true := by
  decide +kernel

lemma eq_mod_gen (p : ℕ) (hp : (4 : ZMod p) ^ 10 = 1) {a b m : ℕ}
    (hEq : a ^ 3 + b ^ 5 = (2 ^ m) ^ 2) :
    (a : ZMod p) ^ 3 + (b : ZMod p) ^ 5 = (4 : ZMod p) ^ (m % 10) := by
  have hcast : ((a ^ 3 + b ^ 5 : ℕ) : ZMod p) = (((2 ^ m) ^ 2 : ℕ) : ZMod p) := by
    rw [hEq]
  push_cast at hcast
  have h2 : ((2 : ZMod p) ^ m) ^ 2 = (4 : ZMod p) ^ m := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    ring
  rw [h2] at hcast
  have h4 : (4 : ZMod p) ^ m = (4 : ZMod p) ^ (m % 10) :=
    pow_eq_pow_mod (a := (4 : ZMod p)) (n := 10) m hp
  rw [h4] at hcast
  exact hcast

lemma pass_of_eq {a b m : ℕ} (hEq : a ^ 3 + b ^ 5 = (2 ^ m) ^ 2) :
    pass a (m % 10) = true := by
  unfold pass
  have h11 := eq_mod_gen 11 (by decide +kernel) hEq
  have h31 := eq_mod_gen 31 (by decide +kernel) hEq
  have h41 := eq_mod_gen 41 (by decide +kernel) hEq
  have f11 : fifth11 ((4 : ZMod 11) ^ (m % 10) - (a : ZMod 11) ^ 3) = true := by
    have h := fifth11_sound (b : ZMod 11)
    have hb : (b : ZMod 11) ^ 5 =
        (4 : ZMod 11) ^ (m % 10) - (a : ZMod 11) ^ 3 := by
      rw [← h11]
      ring
    rwa [hb] at h
  have f31 : fifth31 ((4 : ZMod 31) ^ (m % 10) - (a : ZMod 31) ^ 3) = true := by
    have h := fifth31_sound (b : ZMod 31)
    have hb : (b : ZMod 31) ^ 5 =
        (4 : ZMod 31) ^ (m % 10) - (a : ZMod 31) ^ 3 := by
      rw [← h31]
      ring
    rwa [hb] at h
  have f41 : fifth41 ((4 : ZMod 41) ^ (m % 10) - (a : ZMod 41) ^ 3) = true := by
    have h := fifth41_sound (b : ZMod 41)
    have hb : (b : ZMod 41) ^ 5 =
        (4 : ZMod 41) ^ (m % 10) - (a : ZMod 41) ^ 3 := by
      rw [← h41]
      ring
    rwa [hb] at h
  simp [f11, f31, f41]

end AuxBeal

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H1_R2_H1_R1_H1_R1_H1_R1.H2 := by
  intro a b m h75 h150 ha1 hb1 haodd hbodd hcop hm11 h8 h3b h3a hb3 h27 hb9 h1024 h419 hpar
  intro hEq
  have hcand : AuxBeal.isCand a = true := by
    simp only [AuxBeal.isCand, decide_eq_true_eq]
    exact ⟨h75, h150, haodd, Nat.dvd_iff_mod_eq_zero.mp h3a⟩
  have hpass : AuxBeal.pass a (m % 10) = true := AuxBeal.pass_of_eq hEq
  have hlt : a < 151 := by omega
  have hm10 : m % 10 < 10 := Nat.mod_lt _ (by norm_num)
  have hc := List.all_eq_true.mp AuxBeal.table a (List.mem_range.mpr hlt)
  have hcr := List.all_eq_true.mp hc (m % 10) (List.mem_range.mpr hm10)
  simpa [hcand, hpass] using hcr
