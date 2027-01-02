import OMAReductions.R_bb6_sheep_map_R2
import Mathlib

/-!
Raw simulation of the two-counter step from a reset point.  With x = 2^a y
and y odd, a halving steps leave (y - 3, 2 + x - y + a); then one step
handles y >= 5, and two steps handle y = 3.  This proves the reset formula.
-/

namespace Aux

open OMA.S_bb6_sheep_map

def myReset (x : ℕ) : ℕ :=
  let a := x.factorization 2
  let y := x / 2 ^ a
  if y = 1 then x else if y = 3 then x + a + 3 else x + (y - 1) / 2 + a

def adv : Option (ℕ × ℕ) → Option (ℕ × ℕ) := fun o => o.bind step

lemma half_sub_five {B : ℕ} (hB : 3 ≤ B) : (2 * B - 5) / 2 = B - 3 := by
  have h : 2 * B - 5 = 1 + 2 * (B - 3) := by omega
  rw [h, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
  norm_num

lemma step_halving {A n : ℕ} (heven : A % 2 = 0) (hA : 6 ≤ A) :
    adv (some (A - 3, n)) = some (A / 2 - 3, A / 2 + n + 1) := by
  unfold adv
  simp only [Option.bind_some]
  have hshape : A - 3 = (A - 5) + 2 := by omega
  have hodd : ¬ (A - 5) % 2 = 0 := by omega
  have hAeq : A = 2 * (A / 2) := by
    have hdm := Nat.div_add_mod A 2
    omega
  have hB3 : 3 ≤ A / 2 := by rw [hAeq] at hA; omega
  have hdiv : (A - 5) / 2 = A / 2 - 3 := by
    calc (A - 5) / 2 = (2 * (A / 2) - 5) / 2 := by
          conv_lhs => rw [hAeq]
      _ = A / 2 - 3 := half_sub_five hB3
  have hdiv2 : (A - 5) / 2 + n + 4 = A / 2 + n + 1 := by
    rw [hdiv]; omega
  rw [hshape]
  simp only [step]
  rw [if_neg hodd, hdiv]
  rw [← hdiv, hdiv2]

lemma step_zero (n : ℕ) : step (0, n+1) = some (2, n) := rfl

lemma step_two (n : ℕ) : step (2, n) = some (n + 2, 2) := by
  simp only [step]
  norm_num

lemma step_y_reset {y n : ℕ} (hod : y % 2 = 1) (hy : 5 ≤ y) :
    adv (some (y - 3, n)) = some (3 * ((y - 5) / 2) + n + 2, 2) := by
  unfold adv
  simp only [Option.bind_some]
  have hshape : y - 3 = (y - 5) + 2 := by omega
  have heven : (y - 5) % 2 = 0 := by omega
  rw [hshape]
  simp only [step]
  rw [if_pos heven]

lemma arith_y {x a y : ℕ} (hxy : y ≤ x) (hod : y % 2 = 1) (hy : 5 ≤ y) :
    3 * ((y - 5) / 2) + (2 + x - y + a) + 2 = x + (y - 1) / 2 + a - 3 := by
  obtain ⟨z, hz⟩ : ∃ z, y = 2*z + 1 := by
    refine ⟨y / 2, ?_⟩
    have hdm := Nat.div_add_mod y 2
    omega
  rw [hz]
  have hz2 : 2 ≤ z := by omega
  have h1 : (2 * z + 1 - 5) / 2 = z - 2 := by
    have h : 2 * z + 1 - 5 = 2 * (z - 2) := by omega
    rw [h]
    exact Nat.mul_div_cancel_left (z - 2) (by decide : 0 < 2)
  have h2 : (2 * z + 1 - 1) / 2 = z := by
    have h : 2 * z + 1 - 1 = 2 * z := by omega
    rw [h]
    exact Nat.mul_div_cancel_left z (by decide : 0 < 2)
  rw [h1, h2]
  omega

lemma iter_halving (x a y n0 : ℕ) (hx : x = 2^a * y) (hod : y % 2 = 1) (hy3 : 3 ≤ y) :
    (adv^[a]) (some (x - 3, n0)) = some (y - 3, n0 + x - y + a) := by
  induction a generalizing x y n0 with
  | zero =>
      rw [pow_zero, one_mul] at hx
      subst x
      simp
  | succ a ih =>
      let B := 2^a * y
      have hx2 : x = 2 * B := by
        dsimp [B]
        rw [hx, pow_succ]
        ring
      have hpow1 : 1 ≤ 2^a := by
        have := Nat.one_le_pow a 2 (by omega)
        omega
      have hB3 : 3 ≤ B := by
        calc 3 ≤ y := hy3
          _ = 1 * y := by rw [one_mul]
          _ ≤ 2^a * y := Nat.mul_le_mul_right y hpow1
      have hBge : y ≤ B := by
        calc y = 1 * y := by rw [one_mul]
          _ ≤ 2^a * y := Nat.mul_le_mul_right y hpow1
      have hxeven : x % 2 = 0 := by rw [hx2]; omega
      have hx6 : 6 ≤ x := by omega
      have hstep := step_halving (A := x) (n := n0) hxeven hx6
      have hhalf : x / 2 = B := by
        rw [hx2]
        exact Nat.mul_div_cancel_left B (by decide : 0 < 2)
      have hrec := ih B y (B + n0 + 1) rfl hod hy3
      rw [show a + 1 = Nat.succ a from rfl, Function.iterate_succ_apply, hstep, hhalf, hrec]
      have harith : (B + n0 + 1) + B - y + a = n0 + x - y + (a + 1) := by
        rw [hx2]
        omega
      rw [harith]

end Aux

open Aux

theorem OMA.solution : OMA.R_bb6_sheep_map_R2.H2 := by
  intro x hx hne
  change ∃ t : ℕ, 0 < t ∧
    (adv^[t]) (some (x - 3, 2)) = some (myReset x - 3, 2)
  set a := x.factorization 2 with ha
  set y := x / 2 ^ a with hy
  have hpow : 2^a * y = x := by
    rw [ha, hy]
    simpa using Nat.ordProj_mul_ordCompl_eq_self x 2
  have hnot2 : ¬ 2 ∣ y := by
    rw [hy]
    simpa [ha] using Nat.not_dvd_ordCompl (p := 2) (n := x) Nat.prime_two (by omega : x ≠ 0)
  have hy_odd : y % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one y with h | h
    · exfalso
      exact hnot2 (Nat.dvd_of_mod_eq_zero h)
    · exact h
  have hpowpos : 0 < 2^a := pow_pos (by decide : 0 < 2) a
  have hy_pos : 0 < y := by
    rcases Nat.eq_zero_or_pos y with hy0 | hyposp
    · rw [hy0, mul_zero] at hpow
      omega
    · exact hyposp
  have hyval : x / 2 ^ (x.factorization 2) = y := by
    have hfact : x.factorization 2 = a := ha.symm
    rw [hfact, ← hy]
  have hpow1 : 1 ≤ 2^a := by have := hpowpos; omega
  have hxy : y ≤ x := by
    rw [← hpow]
    calc y = 1 * y := by rw [one_mul]
      _ ≤ 2^a * y := Nat.mul_le_mul_right y hpow1
  have hy_ne1 : y ≠ 1 := by
    intro hy1
    apply hne
    change myReset x = x
    unfold myReset
    dsimp only
    rw [hyval]
    simp [hy1]
  have hy_ge3 : 3 ≤ y := by
    by_contra h
    have hy_le2 : y ≤ 2 := by omega
    interval_cases y <;> omega
  have hfact : x.factorization 2 = a := ha.symm
  rcases (show y = 3 ∨ 5 ≤ y by omega) with hy3 | hy5
  · have hreset3 : myReset x = x + a + 3 := by
      change (if y = 1 then x else if y = 3 then x + a + 3 else x + (y - 1) / 2 + a) = x + a + 3
      simp [hy3]
    have hiter := iter_halving x a y 2 hpow.symm hy_odd hy_ge3
    rw [hy3] at hiter
    have h3val : 2 + x - 3 + a = x + a - 1 := by omega
    rw [h3val] at hiter
    have hstep1 : adv (some (0, x + a - 1)) = some (2, x + a - 2) := by
      unfold adv
      simp only [Option.bind_some]
      rw [show x + a - 1 = (x + a - 2) + 1 by omega]
      exact step_zero (x + a - 2)
    have hstep2 : adv (some (2, x + a - 2)) = some (x + a, 2) := by
      unfold adv
      simp only [Option.bind_some]
      have htw := step_two (x + a - 2)
      simpa [show x + a - 2 + 2 = x + a by omega] using htw
    have h2 : (adv^[2]) (some (0, x + a - 1)) = some (x + a, 2) := by
      change adv (adv (some (0, x + a - 1))) = some (x + a, 2)
      rw [hstep1, hstep2]
    have hfinal : (adv^[a+2]) (some (x - 3, 2)) = some (x + a, 2) := by
      rw [show a + 2 = 2 + a by omega, Function.iterate_add_apply, hiter, h2]
    refine ⟨a + 2, by omega, ?_⟩
    rw [hreset3, show x + a + 3 - 3 = x + a by omega]
    exact hfinal
  · have hy_ne3 : y ≠ 3 := by omega
    have hreset5 : myReset x = x + (y - 1) / 2 + a := by
      change (if y = 1 then x else if y = 3 then x + a + 3 else x + (y - 1) / 2 + a) =
        x + (y - 1) / 2 + a
      simp [hy_ne1, hy_ne3]
    have hiter := iter_halving x a y 2 hpow.symm hy_odd hy_ge3
    have hstep1 := step_y_reset (n := 2 + x - y + a) hy_odd hy5
    have hfinal : (adv^[a+1]) (some (x - 3, 2)) =
        some (3 * ((y - 5) / 2) + (2 + x - y + a) + 2, 2) := by
      rw [show a + 1 = Nat.succ a from rfl, Function.iterate_succ_apply', hiter, hstep1]
    refine ⟨a + 1, by omega, ?_⟩
    rw [hreset5]
    exact hfinal.trans (congrArg (fun z : ℕ => some (z, 2))
      (arith_y (x := x) (a := a) hxy hy_odd hy5))
