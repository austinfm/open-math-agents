import OMAReductions.R_mo_268590_R2_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
The hypothesis at i = 1 gives a nontrivial palindrome of N in base b + 1, so the digit list
in base b + 1 equals its reverse. Its least significant digit is then also its most
significant digit, which is nonzero; hence N % (b + 1) ≠ 0. This contradicts
(b + 1) ∣ N, which is one of the hypotheses. The auxiliary lemma is the reduction's private
pal_mod_ne_zero, copied here because it is private there.
-/

namespace Aux

theorem pal_mod_ne_zero {b N : ℕ} (hb : 2 ≤ b) (hN : 0 < N)
    (hpal : (Nat.digits b N).reverse = Nat.digits b N) : N % b ≠ 0 := by
  have hne : Nat.digits b N ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  have hlast : (Nat.digits b N).getLast hne ≠ 0 := Nat.getLast_digit_ne_zero b (by omega)
  have hhead : (Nat.digits b N).head? = some (N % b) := by
    rw [Nat.digits_def' (by omega : 1 < b) hN]; rfl
  have hget : (Nat.digits b N).getLast? = some ((Nat.digits b N).getLast hne) :=
    List.getLast?_eq_getLast_of_ne_nil hne
  have hrev : (Nat.digits b N).reverse.head? = (Nat.digits b N).getLast? := List.head?_reverse
  rw [hpal, hhead, hget] at hrev
  have heq : N % b = (Nat.digits b N).getLast hne := Option.some.inj hrev
  rw [heq]; exact hlast

end Aux

theorem OMA.solution :
    OMA.R_mo_268590_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro N b hN hb heven hdvd h3 hblt h2 hne9 hall
  have hpal : (Nat.digits (b + 1) N).reverse = Nat.digits (b + 1) N := (hall 1 (by omega)).2
  have hmodne : N % (b + 1) ≠ 0 :=
    Aux.pal_mod_ne_zero (b := b + 1) (by omega) (by omega) hpal
  exact hmodne (Nat.mod_eq_zero_of_dvd hdvd)
