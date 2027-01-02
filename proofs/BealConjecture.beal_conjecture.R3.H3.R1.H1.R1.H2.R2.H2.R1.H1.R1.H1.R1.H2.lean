import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
The quotient equality, together with a + b = s ^ k and odd k, gives
a ^ k + b ^ k = (s * t) ^ k; since a > 0 this forces b < s * t.
With d = s ^ (k - 1) - t, the hypothesis t < s ^ (k - 1) gives d > 0,
and b = s ^ k - a forces s * d = s ^ k - s * t < a, so 0 < d < a <= 150 < k.
Fermat's little theorem (k does not divide s) and t % (2 * k) = 1 give
s ^ (k - 1) congruent to t congruent to 1 modulo k, so k divides d,
contradicting 0 < d < k.
-/

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.H2 := by
  intro a b k s t ha75 ha150 ha hb hab hk hk197 hknab hkna hknb hn2 hn4 hn8 hn10 hn14
    hn16 hs htk htodd htmod has hbs hst hks hkt hfactors htlt hbig hcase haplus hquot
  exfalso
  have hko : Odd k := hk.odd_of_ne_two (by omega)
  have hdvd : a + b ∣ a ^ k + b ^ k := hko.nat_add_dvd_pow_add_pow a b
  have hflt : a ^ k + b ^ k = (s * t) ^ k := by
    calc
      a ^ k + b ^ k = (a + b) * ((a ^ k + b ^ k) / (a + b)) :=
        (Nat.mul_div_cancel' hdvd).symm
      _ = s ^ k * t ^ k := by rw [hquot, haplus]
      _ = (s * t) ^ k := (Nat.mul_pow s t k).symm
  have hbpow : b ^ k < (s * t) ^ k := by
    rw [← hflt]
    have hapos : 0 < a ^ k := pow_pos ha k
    omega
  have hbst : b < s * t := lt_of_pow_lt_pow_left' k hbpow
  have hk1 : 1 ≤ k := hk.one_lt.le
  have hpow : s ^ k = s * s ^ (k - 1) := by
    rw [← Nat.sub_add_cancel hk1]
    exact pow_succ' s (k - 1)
  let d : ℕ := s ^ (k - 1) - t
  have hdpos : 0 < d := Nat.sub_pos_of_lt htlt
  have hsd : s * d = s ^ k - s * t := by
    dsimp [d]
    rw [Nat.mul_sub_left_distrib, ← hpow]
  have hsd_lt : s * d < a := by
    omega
  have hd_lt : d < a := by
    have hd_le : d ≤ s * d := by
      calc d = 1 * d := by ring
        _ ≤ s * d := Nat.mul_le_mul_right d (by omega)
    omega
  have hdltk : d < k := by
    omega
  have hscop : s.Coprime k := (hk.coprime_iff_not_dvd.mpr hks).symm
  have hfltmod : s ^ (k - 1) ≡ 1 [MOD k] :=
    Nat.ModEq.pow_card_sub_one_eq_one hk hscop
  have htmod2 : t ≡ 1 [MOD 2 * k] := by
    unfold Nat.ModEq
    rw [htmod]
    symm
    exact Nat.mod_eq_of_lt (by omega)
  have htmod : t ≡ 1 [MOD k] := htmod2.of_dvd (⟨2, by ring⟩ : k ∣ 2 * k)
  have hdmod : d ≡ 0 [MOD k] := by
    have hsub := hfltmod.sub (le_of_lt htlt) (le_refl 1) htmod
    simpa [d] using hsub
  have hkdvd : k ∣ d := Nat.modEq_zero_iff_dvd.mp hdmod
  have hkle : k ≤ d := Nat.le_of_dvd hdpos hkdvd
  omega
