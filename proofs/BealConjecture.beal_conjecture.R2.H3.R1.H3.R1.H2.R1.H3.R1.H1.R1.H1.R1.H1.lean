import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
import Mathlib.Tactic

/-!
If (v + a^3)^7 = v^7 + (a b)^3 then b^3 = Q v (a^3), where Q is the
degree-six quotient. For 5 v ≤ a one has 125 v^3 ≤ a^3 and the integer N =
9 (a^3)^2 + 21 v a^3 + 14 v^2 satisfies N^3 < 729 b^3 < (N+1)^3, impossible.
Thus a < 5 v. For v ≤ 75 and a < 5 v, one of the primes 109, 157, 163, 67,
103, 97, 37 makes Q v (a^3) a non-cube modulo that prime; the kernel checks
the table of all such pairs and the cube-residue masks.
-/

namespace Aux

def Q (v A : ℕ) : ℕ :=
  A^6 + 7*v*A^5 + 21*v^2*A^4 + 35*v^3*A^3 + 35*v^4*A^2 + 21*v^5*A + 7*v^6

def NN (v A : ℕ) : ℕ := 9*A^2 + 21*v*A + 14*v^2

def cubeMask (p : ℕ) : ℕ :=
  match p with
  | 109 => 0x1A203444389580C06A47088B0117
  | 157 => 0x1A60A047205190AC3404C80B0D42628138814197
  | 163 => 0x4684475B0E808434C006060032C210170DAE22163
  | 67 => 0x54C302D000B40C32B
  | 103 => 0x50E6039325200004A4C9C0670B
  | 97 => 0x10220E869809CE406585C1103
  | 37 => 0x10AC804D43
  | _ => 0

def isCube (p r : ℕ) : Bool := (cubeMask p).testBit r

def good (v a : ℕ) : Bool :=
  (!isCube 109 (Q v (a^3) % 109)) || (!isCube 157 (Q v (a^3) % 157)) ||
  (!isCube 163 (Q v (a^3) % 163)) || (!isCube 67 (Q v (a^3) % 67)) ||
  (!isCube 103 (Q v (a^3) % 103)) || (!isCube 97 (Q v (a^3) % 97)) ||
  (!isCube 37 (Q v (a^3) % 37))

def rowOK (v : ℕ) : Bool :=
  (List.range (5*v - 1)).all fun i => good v (i+1)

def allRows : Bool :=
  (List.range 75).all fun i => rowOK (i+1)

theorem allRows_ok : allRows = true := by
  decide +kernel

lemma rowOK_spec {v a : ℕ} (ha0 : 0 < a) (hav : a < 5*v) (hrow : rowOK v = true) :
    good v a = true := by
  unfold rowOK at hrow
  have hmem : a - 1 ∈ List.range (5*v - 1) :=
    List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp hrow (a - 1) hmem
  have he : (a - 1) + 1 = a := by omega
  simpa [he] using h

lemma not_bool_false {b : Bool} (h : (!b) = true) : b = false := by
  cases b <;> simp_all

lemma good_spec {v a : ℕ} (h : good v a = true) :
    isCube 109 (Q v (a^3) % 109) = false ∨
    isCube 157 (Q v (a^3) % 157) = false ∨
    isCube 163 (Q v (a^3) % 163) = false ∨
    isCube 67 (Q v (a^3) % 67) = false ∨
    isCube 103 (Q v (a^3) % 103) = false ∨
    isCube 97 (Q v (a^3) % 97) = false ∨
    isCube 37 (Q v (a^3) % 37) = false := by
  unfold good at h
  rcases Bool.or_eq_true_iff.mp h with h6 | h7
  · rcases Bool.or_eq_true_iff.mp h6 with h5 | h6
    · rcases Bool.or_eq_true_iff.mp h5 with h4 | h5
      · rcases Bool.or_eq_true_iff.mp h4 with h3 | h4
        · rcases Bool.or_eq_true_iff.mp h3 with h2 | h3
          · rcases Bool.or_eq_true_iff.mp h2 with h1 | h2
            · left; exact not_bool_false h1
            · right; left; exact not_bool_false h2
          · right; right; left; exact not_bool_false h3
        · right; right; right; left; exact not_bool_false h4
      · right; right; right; right; left; exact not_bool_false h5
    · right; right; right; right; right; left; exact not_bool_false h6
  · right; right; right; right; right; right; exact not_bool_false h7

lemma Q_identity (v a b : ℕ) (ha0 : 0 < a)
    (h : (v + a^3)^7 = v^7 + (a*b)^3) : b^3 = Q v (a^3) := by
  have h1 : ((v + a^3)^7 : ℤ) = (v:ℤ)^7 + (a:ℤ)^3 * (Q v (a^3) : ℤ) := by
    unfold Q
    push_cast
    ring
  have hh : ((v + a^3)^7 : ℤ) = ((v^7 + (a*b)^3 : ℕ) : ℤ) := by exact_mod_cast h
  have h2 : ((v + a^3)^7 : ℤ) = (v:ℤ)^7 + (a:ℤ)^3 * (b:ℤ)^3 := by
    rw [hh]
    push_cast
    ring
  have h3 : (a:ℤ)^3 * (b:ℤ)^3 = (a:ℤ)^3 * (Q v (a^3) : ℤ) := by linarith
  have h4 : (a : ℤ)^3 ≠ 0 := by
    have ha : (a : ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt ha0)
    exact pow_ne_zero 3 ha
  have := mul_left_cancel₀ h4 h3
  exact_mod_cast this

lemma N_cube_lt (v A : ℕ) (hv : 0 < v) : (NN v A)^3 < 729 * Q v A := by
  let T := 54*A^3 + 243*A^2*v + 423*A*v^2 + 337*v^3
  have hid : (NN v A)^3 + 7 * v^3 * T = 729 * Q v A := by
    unfold NN Q T
    ring
  have hpos : 0 < 7 * v^3 * T := by
    have h1 : 0 < v^3 := Nat.pow_pos hv
    have h2 : 0 < 7 * v^3 := Nat.mul_pos (by norm_num) h1
    have h3 : 0 < T := by
      unfold T
      positivity
    exact Nat.mul_pos h2 h3
  omega

lemma N_cube_gt (v A a : ℕ) (hv : 0 < v) (hA : A = a^3) (ha5 : 5*v ≤ a) :
    729 * Q v A < (NN v A + 1)^3 := by
  have hA125 : 125 * v^3 ≤ A := by
    have hp : (5*v)^3 ≤ a^3 := Nat.pow_le_pow_left ha5 3
    have he : (5*v)^3 = 125 * v^3 := by ring
    omega
  have hvA : v ≤ A := by
    have h1 : 1 ≤ v^2 := Nat.one_le_pow 2 v (by omega)
    nlinarith
  let T := 54*A^3 + 243*A^2*v + 423*A*v^2 + 337*v^3
  have hT : T ≤ 1057 * A^3 := by
    have h1 : A^2 * v ≤ A^3 := by
      have := Nat.mul_le_mul_left (A^2) hvA
      nlinarith
    have h2 : A * v^2 ≤ A^3 := by
      have hv2 : v^2 ≤ A^2 := Nat.pow_le_pow_left hvA 2
      have := Nat.mul_le_mul_left A hv2
      nlinarith
    have h3 : v^3 ≤ A^3 := Nat.pow_le_pow_left hvA 3
    unfold T
    nlinarith
  have hdiff_le : 7 * v^3 * T ≤ 7399 * v^3 * A^3 := by
    have hmul := Nat.mul_le_mul_left (7 * v^3) hT
    nlinarith
  have hNge : 9 * A^2 ≤ NN v A := by
    unfold NN; omega
  have hN2 : (9 * A^2) * (9 * A^2) ≤ (NN v A) * (NN v A) :=
    Nat.mul_le_mul hNge hNge
  have hN2' : 81 * A^4 ≤ (NN v A)^2 := by
    have hsq : (NN v A)^2 = (NN v A) * (NN v A) := by ring
    nlinarith
  have hA4 : 7399 * v^3 * A^3 < 243 * A^4 := by
    have hm : 125 * v^3 * A^3 ≤ A * A^3 := by
      have := Nat.mul_le_mul_right (A^3) hA125
      nlinarith
    have hA4eq : A * A^3 = A^4 := by ring
    nlinarith
  have hdiff_lt : 7 * v^3 * T < 3 * (NN v A)^2 := by
    nlinarith
  have hid : (NN v A)^3 + 7 * v^3 * T = 729 * Q v A := by
    unfold NN Q T
    ring
  have hcube : (NN v A + 1)^3 = (NN v A)^3 + 3*(NN v A)^2 + 3*(NN v A) + 1 := by
    ring
  omega

lemma cubeMask_109 : ∀ y : Fin 109, (cubeMask 109).testBit (y.val^3 % 109) = true := by decide +kernel
lemma cubeMask_157 : ∀ y : Fin 157, (cubeMask 157).testBit (y.val^3 % 157) = true := by decide +kernel
lemma cubeMask_163 : ∀ y : Fin 163, (cubeMask 163).testBit (y.val^3 % 163) = true := by decide +kernel
lemma cubeMask_67 : ∀ y : Fin 67, (cubeMask 67).testBit (y.val^3 % 67) = true := by decide +kernel
lemma cubeMask_103 : ∀ y : Fin 103, (cubeMask 103).testBit (y.val^3 % 103) = true := by decide +kernel
lemma cubeMask_97 : ∀ y : Fin 97, (cubeMask 97).testBit (y.val^3 % 97) = true := by decide +kernel
lemma cubeMask_37 : ∀ y : Fin 37, (cubeMask 37).testBit (y.val^3 % 37) = true := by decide +kernel

lemma mod_cube (p b : ℕ) : (b % p)^3 % p = b^3 % p := by
  have h : b % p ≡ b [MOD p] := Nat.mod_modEq b p
  exact Nat.ModEq.pow 3 h

lemma isCube_cube (p b : ℕ) (hp : 0 < p)
    (hok : ∀ y : Fin p, (cubeMask p).testBit (y.val^3 % p) = true) :
    isCube p (b^3 % p) = true := by
  let y : Fin p := ⟨b % p, Nat.mod_lt b hp⟩
  have h := hok y
  have hm : y.val^3 % p = b^3 % p := by
    dsimp [y]
    exact mod_cube p b
  unfold isCube
  rwa [hm] at h

end Aux

open Aux in
theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro v a b hvle hv0 ha0 hb29 hcva hcab hcvb hn7a hn7b hb14 hq hEq
  have hbQ : b^3 = Q v (a^3) := Q_identity v a b ha0 hEq
  by_cases ha5 : 5*v ≤ a
  · have h1 : (NN v (a^3))^3 < 729 * b^3 := by
      rw [hbQ]
      exact N_cube_lt v (a^3) hv0
    have h2 : 729 * b^3 < (NN v (a^3) + 1)^3 := by
      rw [hbQ]
      exact N_cube_gt v (a^3) a hv0 rfl ha5
    have hlt1 : NN v (a^3) < 9*b := by
      by_contra hle
      have hge : 9*b ≤ NN v (a^3) := by omega
      have hp := Nat.pow_le_pow_left hge 3
      have he : (9*b)^3 = 729 * b^3 := by ring
      omega
    have hlt2 : 9*b < NN v (a^3) + 1 := by
      by_contra hle
      have hge : NN v (a^3) + 1 ≤ 9*b := by omega
      have hp := Nat.pow_le_pow_left hge 3
      have he : (9*b)^3 = 729 * b^3 := by ring
      omega
    omega
  · have ha_lt : a < 5*v := by omega
    have hrow : rowOK v = true := by
      have hmem : v - 1 ∈ List.range 75 := List.mem_range.mpr (by omega)
      have h := List.all_eq_true.mp allRows_ok (v - 1) hmem
      have he : (v - 1) + 1 = v := by omega
      simpa [allRows, he] using h
    have hgood : good v a = true := rowOK_spec ha0 ha_lt hrow
    have hspec := good_spec hgood
    have hmod_cube : ∀ p : ℕ, 0 < p →
        (∀ y : Fin p, (cubeMask p).testBit (y.val^3 % p) = true) →
        isCube p (Q v (a^3) % p) = true := by
      intro p hp hok
      rw [← hbQ]
      exact isCube_cube p b hp hok
    rcases hspec with h109 | h157 | h163 | h67 | h103 | h97 | h37
    · have ht := hmod_cube 109 (by norm_num) cubeMask_109
      rw [h109] at ht; exact Bool.false_ne_true ht
    · have ht := hmod_cube 157 (by norm_num) cubeMask_157
      rw [h157] at ht; exact Bool.false_ne_true ht
    · have ht := hmod_cube 163 (by norm_num) cubeMask_163
      rw [h163] at ht; exact Bool.false_ne_true ht
    · have ht := hmod_cube 67 (by norm_num) cubeMask_67
      rw [h67] at ht; exact Bool.false_ne_true ht
    · have ht := hmod_cube 103 (by norm_num) cubeMask_103
      rw [h103] at ht; exact Bool.false_ne_true ht
    · have ht := hmod_cube 97 (by norm_num) cubeMask_97
      rw [h97] at ht; exact Bool.false_ne_true ht
    · have ht := hmod_cube 37 (by norm_num) cubeMask_37
      rw [h37] at ht; exact Bool.false_ne_true ht
