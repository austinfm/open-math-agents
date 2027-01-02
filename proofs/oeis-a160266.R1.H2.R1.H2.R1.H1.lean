import OMAReductions.R_oeis_a160266_R1_H2_R1_H2_R1

-- Parts of this file are adapted from proofs/oeis-a160266.R1.H1.R1.H1.lean
-- by @emirhanbakir: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a160266.R1.H1.R1.H1.lean

/-!
For every n in (300, 600] with n % 4 = 3, the odd-part Collatz map reaches 1.
We check the 75 starts 2*n+1 = 8*i+7 for i in [75,149] using a bounded
odd-part map that agrees with f while 3m+1 < 2^18; the kernel evaluates all
trajectories with fuel 100.
-/

namespace Aux

open OMA.S_oeis_a160266

private def stripTwo : ℕ → ℕ → ℕ
  | 0, x => x
  | fuel + 1, x => if x % 2 = 0 then stripTwo fuel (x / 2) else x

private theorem stripTwo_eq :
    ∀ fuel x, 0 < x → padicValNat 2 x ≤ fuel → stripTwo fuel x = x / 2 ^ padicValNat 2 x := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro fuel
  induction fuel with
  | zero =>
    intro x _ hv
    have h0 : padicValNat 2 x = 0 := by omega
    simp [stripTwo, h0]
  | succ fuel ih =>
    intro x hx hv
    by_cases h2 : x % 2 = 0
    · have hx2 : 2 ∣ x := Nat.dvd_of_mod_eq_zero h2
      have hpos : 0 < x / 2 := Nat.div_pos (Nat.le_of_dvd hx hx2) (by omega)
      have hmul : 2 * (x / 2) = x := Nat.mul_div_cancel' hx2
      have hval : padicValNat 2 x = padicValNat 2 (x / 2) + 1 := by
        have h1 := padicValNat.mul (p := 2) (a := 2) (b := x / 2) (by omega) (by omega)
        rw [hmul, padicValNat.self (by omega)] at h1
        omega
      simp only [stripTwo, h2, ↓reduceIte]
      rw [ih (x / 2) hpos (by omega), Nat.div_div_eq_div_mul, hval, pow_succ']
    · have hndvd : ¬ (2 ∣ x) := fun hd => h2 (Nat.mod_eq_zero_of_dvd hd)
      have hval : padicValNat 2 x = 0 := padicValNat.eq_zero_of_not_dvd hndvd
      simp [stripTwo, h2, hval]

private theorem padicValNat_le_of_lt {x : ℕ} (hx : 0 < x) (hlt : x < 2 ^ 18) :
    padicValNat 2 x ≤ 18 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle : 2 ^ padicValNat 2 x ≤ x := Nat.le_of_dvd hx pow_padicValNat_dvd
  have hlt2 : 2 ^ padicValNat 2 x < 2 ^ 18 := lt_of_le_of_lt hle hlt
  exact le_of_lt ((Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt2)

private def fFast (m : ℕ) : ℕ := stripTwo 18 (3 * m + 1)

private theorem fFast_eq (m : ℕ) (h : 3 * m + 1 < 2 ^ 18) : fFast m = f m :=
  stripTwo_eq 18 (3 * m + 1) (by omega) (padicValNat_le_of_lt (by omega) h)

private def reachesOne : ℕ → ℕ → Bool
  | 0, m => m == 1
  | fuel + 1, m =>
    if m == 1 then true
    else decide (3 * m + 1 < 2 ^ 18) && reachesOne fuel (fFast m)

private theorem reachesOne_sound :
    ∀ fuel m, reachesOne fuel m = true → ∃ k : ℕ, f^[k] m = 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro m h
    simp only [reachesOne, beq_iff_eq] at h
    exact ⟨0, h⟩
  | succ fuel ih =>
    intro m h
    unfold reachesOne at h
    by_cases hm : m = 1
    · exact ⟨0, hm⟩
    · have hbeq : (m == 1) = false := beq_false_of_ne hm
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases ih (fFast m) h.2 with ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply, ← fFast_eq m h.1]
      exact hk

private def checkAll : ℕ → ℕ → Bool
  | 0, _ => true
  | count + 1, k => reachesOne 100 (8 * (75 + k) + 7) && checkAll count (k + 1)

private theorem checkAll_sound :
    ∀ count lo, checkAll count lo = true →
      ∀ k, lo ≤ k → k < lo + count → reachesOne 100 (8 * (75 + k) + 7) = true := by
  intro count
  induction count with
  | zero => intro lo _ k h1 h2; omega
  | succ count ih =>
    intro lo h k h1 h2
    unfold checkAll at h
    simp only [Bool.and_eq_true] at h
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact ih (lo + 1) h.2 k (by omega) (by omega)

private theorem all_ok : checkAll 75 0 = true := by decide +kernel

end Aux

theorem OMA.solution :
    OMA.R_oeis_a160266_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hmod
  have hq : n / 4 - 75 < 75 := by omega
  have hres := Aux.checkAll_sound 75 0 Aux.all_ok (n / 4 - 75) (Nat.zero_le _) hq
  have hidx : 75 + (n / 4 - 75) = n / 4 := by omega
  rw [hidx] at hres
  have hval : 2 * n + 1 = 8 * (n / 4) + 7 := by omega
  rw [hval]
  exact Aux.reachesOne_sound 100 (8 * (n / 4) + 7) hres
