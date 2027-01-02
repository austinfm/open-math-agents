import OMAReductions.R_oeis_a000043_R1_H2_R2_H1_R1_H2_R1
import Mathlib

/-!
For 301 < k <= 602, composite and k | 2^k - 2, a finite check of the 301 values
leaves only k = 341 and k = 561. For k = 561, 7 divides 2^561 - 1 and 560, so the
left side is 0 modulo 7 while the right side is 1. For k = 341, the prime
2147483647 = 2^31 - 1 divides 2^341 - 1; reducing the exponent modulo 2147483646
leaves 2046, and 340^2046 = 1942917053 modulo 2147483647, not 1.
-/

namespace Aux

lemma candidates (k : ℕ) (hk1 : 301 < k) (hk2 : k ≤ 602) (hnp : ¬ k.Prime)
    (hd : k ∣ 2^k - 2) : k = 341 ∨ k = 561 := by
  interval_cases k
  all_goals
    first
      | (exfalso; norm_num at hnp; done)
      | (exfalso; have hm := Nat.dvd_iff_mod_eq_zero.mp hd;
         exact absurd hm (by decide +kernel); done)
      | (left; rfl)
      | (right; rfl)

set_option maxRecDepth 100000 in
lemma qprime : Nat.Prime 2147483647 := by norm_num

lemma ne340 : (340 : ZMod 2147483647) ≠ 0 := by decide +kernel

lemma pow2046val :
    ((340 : ZMod 2147483647) ^ 2046).val = 1942917053 := by decide +kernel

lemma case561 : ¬ ((560 : ℕ) ^ (2^561 - 2) ≡ 1 [MOD 2^561 - 1]) := by
  intro h
  have h7dvd : 7 ∣ 2^561 - 1 :=
    Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel)
  have hexp : 2^561 - 2 ≠ 0 := by decide +kernel
  have h7pow : 7 ∣ (560 : ℕ) ^ (2^561 - 2) := by
    exact dvd_pow (by norm_num : 7 ∣ 560) hexp
  have h0 : (560 : ℕ) ^ (2^561 - 2) ≡ 0 [MOD 7] :=
    Nat.modEq_zero_iff_dvd.mpr h7pow
  have h1 : (560 : ℕ) ^ (2^561 - 2) ≡ 1 [MOD 7] := h.of_dvd h7dvd
  have hbad : (1 : ℕ) ≡ 0 [MOD 7] := h1.symm.trans h0
  exact absurd hbad (by decide)

lemma case341 : ¬ ((340 : ℕ) ^ (2^341 - 2) ≡ 1 [MOD 2^341 - 1]) := by
  intro h
  have hq_dvd : 2147483647 ∣ 2^341 - 1 :=
    Nat.dvd_iff_mod_eq_zero.mpr (by decide +kernel)
  have hq_mod : (340 : ℕ) ^ (2^341 - 2) ≡ 1 [MOD 2147483647] := h.of_dvd hq_dvd
  have h340 : (340 : ZMod 2147483647) ≠ 0 := ne340
  have hExp : (2^341 - 2) % (2147483647 - 1) = 2046 := by decide +kernel
  have hq : Nat.Prime 2147483647 := qprime
  haveI : Fact (Nat.Prime 2147483647) := ⟨hq⟩
  have h1 : (340 : ZMod 2147483647) ^ (2^341 - 2) = 1 := by
    have hcast : ((340 ^ (2^341 - 2) : ℕ) : ZMod 2147483647) =
        ((1 : ℕ) : ZMod 2147483647) := by
      rw [ZMod.natCast_eq_natCast_iff]
      exact hq_mod
    simpa only [Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using hcast
  have hper : (340 : ZMod 2147483647) ^ (2147483647 - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one h340
  have h2 : (340 : ZMod 2147483647) ^ (2^341 - 2) =
      (340 : ZMod 2147483647) ^ 2046 := by
    rw [pow_eq_pow_mod (a := (340 : ZMod 2147483647)) (n := 2147483647 - 1)
      (m := 2^341 - 2) hper, hExp]
  have h3 : ((340 : ZMod 2147483647) ^ 2046).val = 1942917053 := pow2046val
  have h4 : ((340 : ZMod 2147483647) ^ 2046).val = 1 := by
    have hh := congrArg ZMod.val (h2.symm.trans h1)
    rw [hh, ZMod.val_one'' (by norm_num)]
  omega

end Aux

theorem OMA.solution : OMA.R_oeis_a000043_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro k hk1 hk2 hnp hd _ _ _
  have hk := Aux.candidates k hk1 hk2 hnp hd
  rcases hk with hk | hk
  · subst k
    rw [show (341 - 1 : ℕ) = 340 by norm_num]
    exact Aux.case341
  · subst k
    rw [show (561 - 1 : ℕ) = 560 by norm_num]
    exact Aux.case561
