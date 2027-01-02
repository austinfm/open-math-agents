import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
For the interval 1200 < u <= 2400:
the geometric-sum identity and c - 1 = z^(e-1) x^e imply z^(e-1) | y^e - 1.
Then y^e = 1 mod z and the order of y in ZMod z divides gcd(e, z-1) = 1,
so z | y-1. Lifting the exponent gives z^(e-1) | y-1. Since u = zxy and
y <= 800, this forces z = 3, e = 5 and 162 | y-1. The remaining five
(x,y) pairs contradict the geometric-sum equality by direct computation.
-/

namespace Aux

lemma pow_dvd_sub_one_of_geom {z e x y c : ℕ} (hz3 : 3 ≤ z) (he5 : 5 ≤ e)
    (hypos : 0 < y) (hzodd : Odd z) (hcpos : 1 ≤ c)
    (hc : c - 1 = z ^ (e - 1) * x ^ e)
    (hs : (∑ k ∈ Finset.range z, c ^ k) = z * y ^ e) :
    z ^ (e - 1) ∣ y ^ e - 1 := by
  have he1 : 1 ≤ e := by omega
  have he2 : e ≤ (e - 1) * 2 := by omega
  let A : ℕ := z ^ (e - 1) * x ^ e
  have hcA : c - 1 = A := hc
  have hc_eq : c = A + 1 := by omega
  have hA2 : z ^ e ∣ A ^ 2 := by
    dsimp [A]
    rw [mul_pow, ← pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow z he2) _
  have hA2R : ((A : ZMod (z ^ e)) ^ 2) = 0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff (A ^ 2) (z ^ e)).mpr hA2
  have hcR : ((c : ZMod (z ^ e))) = 1 + (A : ZMod (z ^ e)) := by
    rw [hc_eq, Nat.cast_add, Nat.cast_one, add_comm]
  have hpowR : ∀ k : ℕ, (c : ZMod (z ^ e)) ^ k
      = 1 + (k : ZMod (z ^ e)) * (A : ZMod (z ^ e)) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
        rw [pow_succ, ih, hcR]
        have hsq : ((k : ZMod (z ^ e)) * (A : ZMod (z ^ e))) * (A : ZMod (z ^ e)) = 0 := by
          rw [mul_assoc, ← sq, hA2R, mul_zero]
        have hk1 : ((k + 1 : ℕ) : ZMod (z ^ e)) = (k : ZMod (z ^ e)) + 1 := by
          push_cast; ring
        rw [hk1]
        calc
          (1 + (k : ZMod (z ^ e)) * (A : ZMod (z ^ e))) * (1 + (A : ZMod (z ^ e)))
              = 1 + ((k : ZMod (z ^ e)) + 1) * (A : ZMod (z ^ e))
                  + ((k : ZMod (z ^ e)) * (A : ZMod (z ^ e))) * (A : ZMod (z ^ e)) := by ring
          _ = 1 + ((k : ZMod (z ^ e)) + 1) * (A : ZMod (z ^ e)) := by rw [hsq, add_zero]
  have hsum_cast : ((∑ k ∈ Finset.range z, c ^ k : ℕ) : ZMod (z ^ e)) = (z : ZMod (z ^ e)) := by
    trans ∑ k ∈ Finset.range z, (c : ZMod (z ^ e)) ^ k
    · rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Nat.cast_pow]
    · trans ∑ k ∈ Finset.range z, (1 + (k : ZMod (z ^ e)) * (A : ZMod (z ^ e)))
      · apply Finset.sum_congr rfl
        intro k hk
        exact hpowR k
      · rw [Finset.sum_add_distrib]
        have h1 : (∑ k ∈ Finset.range z, (1 : ZMod (z ^ e))) = (z : ZMod (z ^ e)) := by simp
        have hsumid : (∑ k ∈ Finset.range z, (k : ZMod (z ^ e)))
            = ((z * (z - 1) / 2 : ℕ) : ZMod (z ^ e)) := by
          rw [← Nat.cast_sum, Finset.sum_range_id]
        have h2 : (∑ k ∈ Finset.range z, (k : ZMod (z ^ e)) * (A : ZMod (z ^ e)))
            = (((z * (z - 1) / 2 : ℕ) : ZMod (z ^ e)) * (A : ZMod (z ^ e))) := by
          rw [← Finset.sum_mul, hsumid]
        rw [h1, h2]
        have hcoef : z ^ e ∣ (z * (z - 1) / 2) * A := by
          obtain ⟨t, ht⟩ := hzodd
          have hzt : z * (z - 1) / 2 = z * t := by
            have hz1 : z - 1 = 2 * t := by omega
            rw [hz1, show z * (2 * t) = (z * t) * 2 by ring, Nat.mul_div_cancel _ Nat.zero_lt_two]
          have hAeq : A = z ^ (e - 1) * x ^ e := rfl
          have hze : z ^ e = z * z ^ (e - 1) := by
            calc z ^ e = z ^ ((e - 1) + 1) := by rw [Nat.sub_add_cancel he1]
              _ = z * z ^ (e - 1) := by rw [pow_succ']
          refine ⟨t * x ^ e, ?_⟩
          rw [hzt, hAeq, hze]
          ring
        have hcoefR : (((z * (z - 1) / 2 : ℕ) : ZMod (z ^ e)) * (A : ZMod (z ^ e))) = 0 := by
          rw [← Nat.cast_mul]
          exact (ZMod.natCast_eq_zero_iff ((z * (z - 1) / 2) * A) (z ^ e)).mpr hcoef
        rw [hcoefR, add_zero]
  have hzyR0 : ((z * y ^ e : ℕ) : ZMod (z ^ e)) = (z : ZMod (z ^ e)) := by
    rwa [hs] at hsum_cast
  have hzyR : (z : ZMod (z ^ e)) * ((y : ZMod (z ^ e)) ^ e) = (z : ZMod (z ^ e)) := by
    simpa using hzyR0
  have hye_ge1 : 1 ≤ y ^ e := by
    have hpos : 0 < y ^ e := pow_pos hypos e
    omega
  have hzeroR : ((z * (y ^ e - 1) : ℕ) : ZMod (z ^ e)) = 0 := by
    rw [Nat.cast_mul]
    have hcastsub : ((y ^ e - 1 : ℕ) : ZMod (z ^ e))
        = (y : ZMod (z ^ e)) ^ e - 1 := by
      rw [Nat.cast_sub hye_ge1, Nat.cast_pow, Nat.cast_one]
    rw [hcastsub]
    have hmul : (z : ZMod (z ^ e)) * ((y : ZMod (z ^ e)) ^ e - 1)
        = (z : ZMod (z ^ e)) * (y : ZMod (z ^ e)) ^ e - (z : ZMod (z ^ e)) := by ring
    rw [hmul, hzyR, sub_self]
  have hdvd_z : z ^ e ∣ z * (y ^ e - 1) := (ZMod.natCast_eq_zero_iff _ _).mp hzeroR
  have hzpos : 0 < z := by omega
  have hze : z ^ e = z * z ^ (e - 1) := by
    calc z ^ e = z ^ ((e - 1) + 1) := by rw [Nat.sub_add_cancel he1]
      _ = z * z ^ (e - 1) := by rw [pow_succ']
  rw [hze] at hdvd_z
  exact (Nat.mul_dvd_mul_iff_left hzpos).mp hdvd_z

end Aux

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro u c e z x y hlo hhi h3 hc82 hep heodd hzp hzodd hzel he5 hucop
    hzu hx0 hy21 hyodd hzy hxy hzxy hzc hcm1 hs hqr hpar h2u h2c hgoal
  have hz3 : 3 ≤ z := by
    have := hzp.two_le
    obtain ⟨t, ht⟩ := hzodd
    omega
  have hy7 : 7 ≤ y := by omega
  have hle800 : y ≤ 800 := by
    have hzx : 3 ≤ z * x := by
      calc 3 = 3 * 1 := (mul_one 3).symm
        _ ≤ z * x := Nat.mul_le_mul hz3 (by omega)
    have hprod : 3 * y ≤ z * x * y := by
      simpa using Nat.mul_le_mul_right y hzx
    have hu : 3 * y ≤ u := by rwa [hzxy] at hprod
    omega
  have hdiv := Aux.pow_dvd_sub_one_of_geom hz3 he5 (by omega : 0 < y) hzodd (by omega : 1 ≤ c) hcm1 hs
  have hzye : z ∣ y ^ e - 1 := by
    have hz_dvd_pow : z ∣ z ^ (e - 1) := by
      exact dvd_pow_self z (by omega : e - 1 ≠ 0)
    exact hz_dvd_pow.trans hdiv
  have hpow : (y : ZMod z) ^ e = 1 := by
    have h0 : ((y ^ e - 1 : ℕ) : ZMod z) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hzye
    have hye_ge1 : 1 ≤ y ^ e := by
      have hpos : 0 < y ^ e := pow_pos (by omega : 0 < y) e
      omega
    rw [Nat.cast_sub hye_ge1, Nat.cast_pow, Nat.cast_one] at h0
    exact sub_eq_zero.mp h0
  have hyne : (y : ZMod z) ≠ 0 := by
    intro h0
    exact hzy ((ZMod.natCast_eq_zero_iff y z).mp h0)
  haveI : Fact z.Prime := ⟨hzp⟩
  have hord_e : orderOf (y : ZMod z) ∣ e := orderOf_dvd_of_pow_eq_one hpow
  have hord_z : orderOf (y : ZMod z) ∣ z - 1 := ZMod.orderOf_dvd_card_sub_one hyne
  have hnotdvd : ¬ e ∣ z - 1 := by
    exact Nat.not_dvd_of_pos_of_lt (by omega : 0 < z - 1) (by omega : z - 1 < e)
  have hcop : Nat.Coprime e (z - 1) := hep.coprime_iff_not_dvd.mpr hnotdvd
  have hord_gcd : orderOf (y : ZMod z) ∣ Nat.gcd e (z - 1) := Nat.dvd_gcd hord_e hord_z
  have hgcd1 : Nat.gcd e (z - 1) = 1 := hcop
  have hord1 : orderOf (y : ZMod z) = 1 := Nat.dvd_one.mp (by simpa [hgcd1] using hord_gcd)
  have hyz1 : (y : ZMod z) = 1 := orderOf_eq_one_iff.mp hord1
  have hzy1 : z ∣ y - 1 := by
    have hmod : y ≡ 1 [MOD z] :=
      (ZMod.natCast_eq_natCast_iff y 1 z).mp (by simpa using hyz1)
    exact (Nat.modEq_iff_dvd' (by omega : 1 ≤ y)).mp hmod.symm
  have hne0 : y ^ e - 1 ≠ 0 := by
    have hbig : 1 < y ^ e := one_lt_pow₀ (by omega : 1 < y) (by omega : e ≠ 0)
    omega
  have hne1 : y - 1 ≠ 0 := by omega
  have hznotdvd_e : ¬ z ∣ e := by
    intro h
    have heq : z = e := (Nat.prime_dvd_prime_iff_eq hzp hep).mp h
    omega
  have hlte := padicValNat.pow_sub_pow (p := z) hzodd (by omega : 1 < y) hzy1 hzy (by omega : e ≠ 0)
  have hpz_e : padicValNat z e = 0 := padicValNat.eq_zero_of_not_dvd hznotdvd_e
  rw [one_pow, hpz_e, add_zero] at hlte
  have hle_padic : e - 1 ≤ padicValNat z (y ^ e - 1) :=
    (padicValNat_dvd_iff_le (p := z) (a := y ^ e - 1) (n := e - 1) hne0).mp hdiv
  rw [hlte] at hle_padic
  have hy_div : z ^ (e - 1) ∣ y - 1 :=
    (padicValNat_dvd_iff_le (p := z) (a := y - 1) (n := e - 1) hne1).mpr hle_padic
  have hpow_le799 : z ^ (e - 1) ≤ 799 := by
    have hle := Nat.le_of_dvd (by omega : 0 < y - 1) hy_div
    omega
  have hz3eq : z = 3 := by
    by_contra hne
    have hz5 : 5 ≤ z := by
      have := hzp.two_le
      obtain ⟨t, ht⟩ := hzodd
      omega
    have he6 : 6 ≤ e := by omega
    have h1 : 5 ^ 5 ≤ z ^ (e - 1) := by
      have hexp : 5 ≤ e - 1 := by omega
      have ha : 5 ^ 5 ≤ 5 ^ (e - 1) := Nat.pow_le_pow_right (by norm_num : 1 ≤ 5) hexp
      have hb : 5 ^ (e - 1) ≤ z ^ (e - 1) := Nat.pow_le_pow_left hz5 _
      exact ha.trans hb
    norm_num at h1
    omega
  subst z
  have he_le7 : e ≤ 7 := by
    by_contra h
    have hexp : 7 ≤ e - 1 := by omega
    have h1 : 3 ^ 7 ≤ 3 ^ (e - 1) := Nat.pow_le_pow_right (by norm_num : 1 ≤ 3) hexp
    norm_num at h1
    omega
  have he_eq5 : e = 5 := by
    have he57 : e = 5 ∨ e = 7 := by
      have h5 := he5
      interval_cases e
      · exact Or.inl rfl
      · norm_num at hep
      · exact Or.inr rfl
    rcases he57 with h5 | h7
    · exact h5
    · subst e
      have hdiv7 : 3 ^ 6 ∣ y - 1 := by simpa using hy_div
      have hy2 : 2 ∣ y - 1 := by
        obtain ⟨t, ht⟩ := hyodd
        exact ⟨t, by omega⟩
      have h1458 : 2 * 3 ^ 6 ∣ y - 1 :=
        (show Nat.Coprime 2 (3 ^ 6) by decide).mul_dvd_of_dvd_of_dvd hy2 hdiv7
      have hle := Nat.le_of_dvd (by omega : 0 < y - 1) h1458
      norm_num at hle
      omega
  subst e
  have h81 : 81 ∣ y - 1 := by simpa using hy_div
  have hy2 : 2 ∣ y - 1 := by
    obtain ⟨t, ht⟩ := hyodd
    exact ⟨t, by omega⟩
  have h162 : 162 ∣ y - 1 :=
    (show Nat.Coprime 2 81 by decide).mul_dvd_of_dvd_of_dvd hy2 h81
  obtain ⟨m, hm⟩ := h162
  have hy_eq : y = 162 * m + 1 := by omega
  have hm1 : 1 ≤ m := by omega
  have hm4 : m ≤ 4 := by omega
  have hcform : c = 1 + 81 * x ^ 5 := by
    norm_num at hcm1
    omega
  have hsum3 : 1 + c + c ^ 2 = 3 * y ^ 5 := by
    simpa [Finset.sum_range_succ, add_assoc, add_comm, add_left_comm] using hs
  rw [hcform] at hsum3
  have hy_cases : y = 163 ∨ y = 325 ∨ y = 487 ∨ y = 649 := by
    interval_cases m
    · left; omega
    · right; left; omega
    · right; right; left; omega
    · right; right; right; omega
  rcases hy_cases with rfl | rfl | rfl | rfl
  · have hx_cases : x = 3 ∨ x = 4 := by
      have hxl : 3 ≤ x := by omega
      have hxh : x ≤ 4 := by omega
      interval_cases x
      · left; rfl
      · right; rfl
    rcases hx_cases with rfl | rfl <;> norm_num at hsum3
  · have hx : x = 2 := by omega
    subst x
    norm_num at hsum3
  · have hx : x = 1 := by omega
    subst x
    norm_num at hsum3
  · have hx : x = 1 := by omega
    subst x
    norm_num at hsum3
