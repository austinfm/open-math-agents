import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
Window 75 < u <= 150 of this reduction. Write C = z^(e-1) x^e; the hypotheses give
c = C + 1 and (c^z - 1) / (c - 1) = sum_{k<z} c^k = z y^e, with z*x*y = u <= 150.
z is prime and odd, y >= 2z+1, x >= 1, so z*(2z+1) <= 150 gives z in {3,5,7}.
The growing bound c^(z-1) <= sum = z y^e together with z*x*y <= 150 gives
z^(z(e-1)) x^(ze) <= 150^e; this rules out z = 5 (3125 * 150^e < 3125^e for e >= 5)
and z = 7 (823543 * 150^e < 823543^e for e >= 5).
For z = 3, x >= 2 the same bound gives 36^e <= 27 * 25^e, so e <= 9 and e in {5,7};
then y <= 25 and the prime divisor condition leaves y in {7,13,19}, and the remaining
(e, x, y) cases fail the sum equation by direct arithmetic.
For z = 3, x = 1, parity gives u = 3y = 7 mod 8, so y >= 13, while c = 3^(e-1) + 1 gives
1 + c + c^2 <= 7 * 9^(e-1) < 3 * 13^e <= 3 y^e, against the sum equation.
-/

namespace Aux

theorem keyA {e : Nat} (he : 10 <= e) : 27 * 25 ^ e < 36 ^ e := by
  induction e, he using Nat.le_induction with
  | base => norm_num
  | succ e he ih =>
    have h1 : 27 * 25 ^ (e + 1) = 25 * (27 * 25 ^ e) := by rw [pow_succ]; ring
    have h2 : 25 * (27 * 25 ^ e) < 25 * 36 ^ e := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
    have h3 : 25 * 36 ^ e < 36 * 36 ^ e := Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    have h4 : 36 * 36 ^ e = 36 ^ (e + 1) := by rw [pow_succ]; ring
    omega

theorem keyB {B e : Nat} (hB : 150 < B) (hbase : 150 ^ 5 < B ^ 4) (he : 5 <= e) :
    B * 150 ^ e < B ^ e := by
  induction e, he using Nat.le_induction with
  | base =>
    have h1 : B * 150 ^ 5 < B * B ^ 4 := Nat.mul_lt_mul_of_pos_left hbase (by omega)
    have h2 : B * B ^ 4 = B ^ 5 := by ring
    omega
  | succ e he ih =>
    have h1 : B * 150 ^ (e + 1) = 150 * (B * 150 ^ e) := by rw [pow_succ]; ring
    have h2 : 150 * (B * 150 ^ e) < 150 * B ^ e := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
    have h3 : 150 * B ^ e < B * B ^ e := Nat.mul_lt_mul_of_pos_right hB (by positivity)
    have h4 : B * B ^ e = B ^ (e + 1) := by rw [pow_succ]; ring
    omega

theorem y_bound {x y : Nat} (hx : 2 <= x) (h : 3 * x * y <= 150) : y <= 25 := by
  have h1 : 2 * y <= x * y := Nat.mul_le_mul_right y hx
  nlinarith [h1, h]

theorem x_bound {x y : Nat} (hy : 7 <= y) (h : 3 * x * y <= 150) : x <= 7 := by
  have h1 : x * 7 <= x * y := Nat.mul_le_mul_left x hy
  nlinarith [h1, h]

end Aux

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro u c e z x y hu75 hu150 hu3 hc82 hep heodd hzp hzodd hze he5 huc
    hzdu hx0 hy2z hyodd hnzdy hxyc hzxy hzpow hcm1 hsum hmod hpar h2u h2c
  intro heq
  clear hu75 hu3 heodd huc hzdu hzpow hxyc hnzdy h2u heq
  have hz3 : 3 <= z := by
    have h2le := hzp.two_le
    obtain ⟨k, hk⟩ := hzodd
    omega
  have hz8 : z <= 8 := by
    by_contra hgt
    have hz9 : 9 <= z := by omega
    have hzy : z * (2 * z + 1) <= z * y := Nat.mul_le_mul_left z hy2z
    have hxy : z * y <= z * x * y := by
      calc z * y = z * y * 1 := (mul_one _).symm
        _ <= z * y * x := Nat.mul_le_mul_left (z * y) hx0
        _ = z * x * y := by ring
    have h150 : z * x * y <= 150 := by omega
    nlinarith [hzy, hxy, h150, hz9]
  have hzc : z = 3 \/ z = 5 \/ z = 7 := by
    interval_cases z
    · exact Or.inl rfl
    · exact absurd hzp (by norm_num)
    · exact Or.inr (Or.inl rfl)
    · exact absurd hzp (by norm_num)
    · exact Or.inr (Or.inr rfl)
    · exact absurd hzp (by norm_num)
  rcases hzc with hz | hz | hz
  · subst hz
    have hs3 : 1 + c + c ^ 2 = 3 * y ^ e := by
      rw [← hsum]
      simp [Finset.sum_range_succ]
      try ring
    have hcge : 3 ^ (e - 1) * x ^ e <= c := by omega
    have hc1 : 1 <= c := le_trans (by norm_num) hc82
    by_cases hx1 : x = 1
    · -- x = 1
      subst hx1
      simp only [one_pow, mul_one] at hcm1
      have huy : u = 3 * y := by omega
      have huodd : Odd u := by
        rw [huy]
        obtain ⟨k, rfl⟩ := hyodd
        exact ⟨3 * k + 1, by omega⟩
      have h2nu : Not (2 ∣ u) := by
        intro hd
        have h1 : u % 2 = 0 := Nat.mod_eq_zero_of_dvd hd
        have h2 : u % 2 = 1 := Nat.odd_iff.mp huodd
        omega
      have h2cd : 2 ∣ c := by
        rcases hpar with ⟨h, _⟩ | ⟨_, h⟩
        · exact absurd h h2nu
        · exact h
      have hu8 : u % 8 = 7 := (h2c h2cd).1
      clear hpar h2c h2cd h2nu huodd
      have hy50 : y <= 50 := by omega
      have hy13 : 13 <= y := by
        by_contra hlt
        have hy7 : 7 <= y := by omega
        interval_cases y
        · -- y = 7
          omega
        · -- y = 8
          exact absurd hyodd (by norm_num)
        · -- y = 9
          exact absurd (hmod 3 (by norm_num) (by norm_num)) (by norm_num)
        · -- y = 10
          exact absurd hyodd (by norm_num)
        · -- y = 11
          exact absurd (hmod 11 (by norm_num) (dvd_refl 11)) (by norm_num)
        · -- y = 12
          exact absurd hyodd (by norm_num)
      have hcval : c = 3 ^ (e - 1) + 1 := by
        rw [← Nat.sub_add_cancel hc1, hcm1]
      have hc2 : c <= 2 * 3 ^ (e - 1) := by
        have hp : 0 < 3 ^ (e - 1) := by positivity
        omega
      have h32 : (3 ^ (e - 1)) ^ 2 = 9 ^ (e - 1) := by
        rw [← pow_mul, show (9 : Nat) = 3 ^ 2 by norm_num, ← pow_mul]
        congr 1
        omega
      have hsq : c ^ 2 <= 4 * 9 ^ (e - 1) := by
        calc c ^ 2 <= (2 * 3 ^ (e - 1)) ^ 2 := Nat.pow_le_pow_left hc2 2
          _ = 4 * (3 ^ (e - 1)) ^ 2 := by rw [mul_pow]; norm_num
          _ = 4 * 9 ^ (e - 1) := by rw [h32]
      have hterm : 3 ^ (e - 1) <= 9 ^ (e - 1) := Nat.pow_le_pow_left (by norm_num) _
      have hone : 0 < 9 ^ (e - 1) := by positivity
      have hsumle : 1 + c + c ^ 2 <= 7 * 9 ^ (e - 1) := by omega
      have hye : 13 ^ e <= y ^ e := Nat.pow_le_pow_left hy13 e
      have hbig : 39 * 9 ^ (e - 1) <= 3 * 13 ^ e := by
        have hpp : 13 * 9 ^ (e - 1) <= 13 * 13 ^ (e - 1) :=
          Nat.mul_le_mul_left 13 (Nat.pow_le_pow_left (by norm_num : 9 <= 13) (e - 1))
        have h13 : 13 * 13 ^ (e - 1) <= 13 ^ e := by
          conv_rhs => rw [show e = (e - 1) + 1 by omega]
          rw [pow_succ']
        have h := le_trans hpp h13
        have h3 := Nat.mul_le_mul_left 3 h
        omega
      have hmul : 3 * 13 ^ e <= 3 * y ^ e := Nat.mul_le_mul_left 3 hye
      omega
    · -- x >= 2
      clear hpar h2c
      have hx2 : 2 <= x := by omega
      have hzxy' : 3 * (x * y) <= 150 := by
        rw [← mul_assoc, hzxy]
        exact hu150
      have hy_small : y <= 25 := Aux.y_bound hx2 (by rw [mul_assoc]; exact hzxy')
      have hy7 : 7 <= y := by omega
      have hx_small : x <= 7 := Aux.x_bound hy7 (by rw [mul_assoc]; exact hzxy')
      have he_small : e <= 9 := by
        by_contra hgt
        have he10 : 10 <= e := by omega
        have hcsq : (3 ^ (e - 1) * x ^ e) ^ 2 <= c ^ 2 :=
          Nat.pow_le_pow_left hcge 2
        have h1 : 3 ^ (2 * e - 2) * x ^ (2 * e) <= c ^ 2 := by
          refine le_trans (le_of_eq ?_) hcsq
          rw [mul_pow, ← pow_mul, ← pow_mul]
          have ea : (e - 1) * 2 = 2 * e - 2 := by omega
          have eb : e * 2 = 2 * e := by omega
          rw [ea, eb]
        have h2 : c ^ 2 <= 3 * y ^ e := by omega
        have h3 : 3 ^ (2 * e - 2) * x ^ (2 * e) <= 3 * y ^ e := le_trans h1 h2
        have h4 : 3 ^ (2 * e - 3) * x ^ (2 * e) <= y ^ e := by
          have e3 : 3 ^ (2 * e - 2) = 3 ^ (2 * e - 3) * 3 := by
            rw [show 2 * e - 2 = (2 * e - 3) + 1 by omega, pow_succ]
          rw [e3] at h3
          have h3' : 3 * (3 ^ (2 * e - 3) * x ^ (2 * e)) <= 3 * y ^ e := by
            calc 3 * (3 ^ (2 * e - 3) * x ^ (2 * e))
                = 3 ^ (2 * e - 3) * 3 * x ^ (2 * e) := by ring
              _ <= 3 * y ^ e := h3
          exact Nat.le_of_mul_le_mul_left h3' (by norm_num)
        have hupow : (3 * x * y) ^ e <= 150 ^ e :=
          Nat.pow_le_pow_left (le_trans (le_of_eq hzxy) hu150) e
        have hu' : 3 ^ e * (x ^ e * y ^ e) <= 150 ^ e := by
          calc 3 ^ e * (x ^ e * y ^ e) = (3 * x * y) ^ e := by
                rw [mul_pow, mul_pow]; ring
            _ <= 150 ^ e := hupow
        have hc1' : 3 ^ e * (x ^ e * (3 ^ (2 * e - 3) * x ^ (2 * e))) =
            3 ^ (3 * e - 3) * x ^ (3 * e) := by
          have hla : 3 ^ e * 3 ^ (2 * e - 3) = 3 ^ (3 * e - 3) := by
            rw [← pow_add]
            congr 1
            omega
          have hlb : x ^ e * x ^ (2 * e) = x ^ (3 * e) := by
            rw [← pow_add]
            congr 1
            omega
          calc 3 ^ e * (x ^ e * (3 ^ (2 * e - 3) * x ^ (2 * e)))
              = (3 ^ e * 3 ^ (2 * e - 3)) * (x ^ e * x ^ (2 * e)) := by ring
            _ = 3 ^ (3 * e - 3) * x ^ (3 * e) := by rw [hla, hlb]
        have hmul := Nat.mul_le_mul_left (3 ^ e) (Nat.mul_le_mul_left (x ^ e) h4)
        have h5 : 3 ^ (3 * e - 3) * x ^ (3 * e) <= 150 ^ e := by
          rw [← hc1']
          exact le_trans hmul hu'
        have h6 := Nat.mul_le_mul_left 27 h5
        have ha : (3 : Nat) ^ 3 * 3 ^ (3 * e - 3) = 3 ^ (3 * e) := by
          rw [← pow_add]
          congr 1
          omega
        have hb : (x ^ 3) ^ e = x ^ (3 * e) := by
          rw [← pow_mul]
        have hcc : (3 : Nat) ^ (3 * e) = (3 ^ 3) ^ e := by
          rw [← pow_mul]
        have hL : 27 * (3 ^ (3 * e - 3) * x ^ (3 * e)) = (27 * x ^ 3) ^ e := by
          calc 27 * (3 ^ (3 * e - 3) * x ^ (3 * e))
              = (3 ^ 3 * 3 ^ (3 * e - 3)) * (x ^ 3) ^ e := by
                  rw [← hb]; norm_num; ring
            _ = 3 ^ (3 * e) * (x ^ 3) ^ e := by rw [ha]
            _ = (3 ^ 3) ^ e * (x ^ 3) ^ e := by rw [hcc]
            _ = (27 * x ^ 3) ^ e := by rw [mul_pow]; norm_num
        have h7 : (27 * x ^ 3) ^ e <= 27 * 150 ^ e := by
          rw [← hL]
          exact h6
        have hx3 : 8 <= x ^ 3 := by
          have := Nat.pow_le_pow_left hx2 3
          norm_num at this
          exact this
        have h216 : 216 <= 27 * x ^ 3 := by omega
        have h8 : 216 ^ e <= (27 * x ^ 3) ^ e := Nat.pow_le_pow_left h216 e
        have h9 : (216 : Nat) ^ e = 6 ^ e * 36 ^ e := by
          rw [← mul_pow]
          norm_num
        have h10 : 27 * 150 ^ e = 6 ^ e * (27 * 25 ^ e) := by
          rw [show (150 : Nat) = 6 * 25 by norm_num, mul_pow]
          ring
        have h11 : 6 ^ e * 36 ^ e <= 6 ^ e * (27 * 25 ^ e) := by
          rw [← h10, ← h9]
          exact h8.trans h7
        have h12 : 36 ^ e <= 27 * 25 ^ e :=
          Nat.le_of_mul_le_mul_left h11 (by positivity)
        have h13 := Aux.keyA he10
        omega
      have he57 : e = 5 \/ e = 7 := by
        have h1 := hep
        have h2 := he5
        have h3 := hze
        interval_cases e
        · exact Or.inl rfl
        · exact absurd h1 (by norm_num)
        · exact Or.inr rfl
        · exact absurd h1 (by norm_num)
        · exact absurd h1 (by norm_num)
      rcases he57 with he | he
      · subst he
        interval_cases y
        · -- y = 7
          interval_cases x
          · -- x = 2
            have hc : c = 1 + 3 ^ (5 - 1) * 2 ^ 5 := by
              rw [← Nat.sub_add_cancel hc1, hcm1]
              ring
            rw [hc] at hs3
            norm_num at hs3
          · -- x = 3
            have hc : c = 1 + 3 ^ (5 - 1) * 3 ^ 5 := by
              rw [← Nat.sub_add_cancel hc1, hcm1]
              ring
            rw [hc] at hs3
            norm_num at hs3
          · -- x = 4
            have hc : c = 1 + 3 ^ (5 - 1) * 4 ^ 5 := by
              rw [← Nat.sub_add_cancel hc1, hcm1]
              ring
            rw [hc] at hs3
            norm_num at hs3
          · -- x = 5
            have hc : c = 1 + 3 ^ (5 - 1) * 5 ^ 5 := by
              rw [← Nat.sub_add_cancel hc1, hcm1]
              ring
            rw [hc] at hs3
            norm_num at hs3
          · -- x = 6
            have hc : c = 1 + 3 ^ (5 - 1) * 6 ^ 5 := by
              rw [← Nat.sub_add_cancel hc1, hcm1]
              ring
            rw [hc] at hs3
            norm_num at hs3
          · -- x = 7
            have hc : c = 1 + 3 ^ (5 - 1) * 7 ^ 5 := by
              rw [← Nat.sub_add_cancel hc1, hcm1]
              ring
            rw [hc] at hs3
            norm_num at hs3
        · -- y = 8
          exact absurd hyodd (by norm_num)
        · -- y = 9
          exact absurd (hmod 3 (by norm_num) (by norm_num)) (by norm_num)
        · -- y = 10
          exact absurd hyodd (by norm_num)
        · -- y = 11
          exact absurd (hmod 11 (by norm_num) (dvd_refl 11)) (by norm_num)
        · -- y = 12
          exact absurd hyodd (by norm_num)
        · -- y = 13
          interval_cases x
          · -- x = 2
            have hc : c = 1 + 3 ^ (5 - 1) * 2 ^ 5 := by
              rw [← Nat.sub_add_cancel hc1, hcm1]
              ring
            rw [hc] at hs3
            norm_num at hs3
          · -- x = 3
            have hc : c = 1 + 3 ^ (5 - 1) * 3 ^ 5 := by
              rw [← Nat.sub_add_cancel hc1, hcm1]
              ring
            rw [hc] at hs3
            norm_num at hs3
          · -- x = 4
            omega
          · -- x = 5
            omega
          · -- x = 6
            omega
          · -- x = 7
            omega
        · -- y = 14
          exact absurd hyodd (by norm_num)
        · -- y = 15
          exact absurd (hmod 3 (by norm_num) (by norm_num)) (by norm_num)
        · -- y = 16
          exact absurd hyodd (by norm_num)
        · -- y = 17
          exact absurd (hmod 17 (by norm_num) (dvd_refl 17)) (by norm_num)
        · -- y = 18
          exact absurd hyodd (by norm_num)
        · -- y = 19
          interval_cases x
          · -- x = 2
            have hc : c = 1 + 3 ^ (5 - 1) * 2 ^ 5 := by
              rw [← Nat.sub_add_cancel hc1, hcm1]
              ring
            rw [hc] at hs3
            norm_num at hs3
          · -- x = 3
            omega
          · -- x = 4
            omega
          · -- x = 5
            omega
          · -- x = 6
            omega
          · -- x = 7
            omega
        · -- y = 20
          exact absurd hyodd (by norm_num)
        · -- y = 21
          exact absurd (hmod 3 (by norm_num) (by norm_num)) (by norm_num)
        · -- y = 22
          exact absurd hyodd (by norm_num)
        · -- y = 23
          exact absurd (hmod 23 (by norm_num) (dvd_refl 23)) (by norm_num)
        · -- y = 24
          exact absurd hyodd (by norm_num)
        · -- y = 25
          exact absurd (hmod 5 (by norm_num) (by norm_num)) (by norm_num)
      · subst he
        interval_cases y
        · -- y = 7
          interval_cases x
          · -- x = 2
            have hc : c = 1 + 3 ^ (7 - 1) * 2 ^ 7 := by
              rw [← Nat.sub_add_cancel hc1, hcm1]
              ring
            rw [hc] at hs3
            norm_num at hs3
          · -- x = 3
            have hc : c = 1 + 3 ^ (7 - 1) * 3 ^ 7 := by
              rw [← Nat.sub_add_cancel hc1, hcm1]
              ring
            rw [hc] at hs3
            norm_num at hs3
          · -- x = 4
            have hc : c = 1 + 3 ^ (7 - 1) * 4 ^ 7 := by
              rw [← Nat.sub_add_cancel hc1, hcm1]
              ring
            rw [hc] at hs3
            norm_num at hs3
          · -- x = 5
            have hc : c = 1 + 3 ^ (7 - 1) * 5 ^ 7 := by
              rw [← Nat.sub_add_cancel hc1, hcm1]
              ring
            rw [hc] at hs3
            norm_num at hs3
          · -- x = 6
            have hc : c = 1 + 3 ^ (7 - 1) * 6 ^ 7 := by
              rw [← Nat.sub_add_cancel hc1, hcm1]
              ring
            rw [hc] at hs3
            norm_num at hs3
          · -- x = 7
            have hc : c = 1 + 3 ^ (7 - 1) * 7 ^ 7 := by
              rw [← Nat.sub_add_cancel hc1, hcm1]
              ring
            rw [hc] at hs3
            norm_num at hs3
        · -- y = 8
          exact absurd hyodd (by norm_num)
        · -- y = 9
          exact absurd (hmod 3 (by norm_num) (by norm_num)) (by norm_num)
        · -- y = 10
          exact absurd hyodd (by norm_num)
        · -- y = 11
          exact absurd (hmod 11 (by norm_num) (dvd_refl 11)) (by norm_num)
        · -- y = 12
          exact absurd hyodd (by norm_num)
        · -- y = 13
          interval_cases x
          · -- x = 2
            have hc : c = 1 + 3 ^ (7 - 1) * 2 ^ 7 := by
              rw [← Nat.sub_add_cancel hc1, hcm1]
              ring
            rw [hc] at hs3
            norm_num at hs3
          · -- x = 3
            have hc : c = 1 + 3 ^ (7 - 1) * 3 ^ 7 := by
              rw [← Nat.sub_add_cancel hc1, hcm1]
              ring
            rw [hc] at hs3
            norm_num at hs3
          · -- x = 4
            omega
          · -- x = 5
            omega
          · -- x = 6
            omega
          · -- x = 7
            omega
        · -- y = 14
          exact absurd hyodd (by norm_num)
        · -- y = 15
          exact absurd (hmod 3 (by norm_num) (by norm_num)) (by norm_num)
        · -- y = 16
          exact absurd hyodd (by norm_num)
        · -- y = 17
          exact absurd (hmod 17 (by norm_num) (dvd_refl 17)) (by norm_num)
        · -- y = 18
          exact absurd hyodd (by norm_num)
        · -- y = 19
          interval_cases x
          · -- x = 2
            have hc : c = 1 + 3 ^ (7 - 1) * 2 ^ 7 := by
              rw [← Nat.sub_add_cancel hc1, hcm1]
              ring
            rw [hc] at hs3
            norm_num at hs3
          · -- x = 3
            omega
          · -- x = 4
            omega
          · -- x = 5
            omega
          · -- x = 6
            omega
          · -- x = 7
            omega
        · -- y = 20
          exact absurd hyodd (by norm_num)
        · -- y = 21
          exact absurd (hmod 3 (by norm_num) (by norm_num)) (by norm_num)
        · -- y = 22
          exact absurd hyodd (by norm_num)
        · -- y = 23
          exact absurd (hmod 23 (by norm_num) (dvd_refl 23)) (by norm_num)
        · -- y = 24
          exact absurd hyodd (by norm_num)
        · -- y = 25
          exact absurd (hmod 5 (by norm_num) (by norm_num)) (by norm_num)
  · -- z = 5
    subst hz
    have hs5 : 1 + c + c ^ 2 + c ^ 3 + c ^ 4 = 5 * y ^ e := by
      rw [← hsum]
      simp [Finset.sum_range_succ]
      try ring
    have hcge : 5 ^ (e - 1) * x ^ e <= c := by omega
    have h1 : (5 ^ (e - 1) * x ^ e) ^ 4 <= c ^ 4 := Nat.pow_le_pow_left hcge 4
    have hL : (5 ^ (e - 1) * x ^ e) ^ 4 = 5 ^ (4 * e - 4) * x ^ (4 * e) := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
      have ea : (e - 1) * 4 = 4 * e - 4 := by omega
      have eb : e * 4 = 4 * e := by omega
      rw [ea, eb]
    have h2 : 5 ^ (4 * e - 4) * x ^ (4 * e) <= 5 * y ^ e := by omega
    have h3 : 5 ^ (4 * e - 5) * x ^ (4 * e) <= y ^ e := by
      have e4 : 5 ^ (4 * e - 4) = 5 ^ (4 * e - 5) * 5 := by
        rw [show 4 * e - 4 = (4 * e - 5) + 1 by omega, pow_succ]
      rw [e4] at h2
      have h2' : 5 * (5 ^ (4 * e - 5) * x ^ (4 * e)) <= 5 * y ^ e := by
        calc 5 * (5 ^ (4 * e - 5) * x ^ (4 * e))
            = 5 ^ (4 * e - 5) * 5 * x ^ (4 * e) := by ring
          _ <= 5 * y ^ e := h2
      exact Nat.le_of_mul_le_mul_left h2' (by norm_num)
    have hupow : (5 * x * y) ^ e <= 150 ^ e :=
      Nat.pow_le_pow_left (by rw [hzxy]; exact hu150) e
    have hu' : 5 ^ e * (x ^ e * y ^ e) <= 150 ^ e := by
      calc 5 ^ e * (x ^ e * y ^ e) = (5 * x * y) ^ e := by
            rw [mul_pow, mul_pow]; ring
        _ <= 150 ^ e := hupow
    have hc1' : 5 ^ e * (x ^ e * (5 ^ (4 * e - 5) * x ^ (4 * e))) =
        5 ^ (5 * e - 5) * x ^ (5 * e) := by
      have hla : 5 ^ e * 5 ^ (4 * e - 5) = 5 ^ (5 * e - 5) := by
        rw [← pow_add]
        congr 1
        omega
      have hlb : x ^ e * x ^ (4 * e) = x ^ (5 * e) := by
        rw [← pow_add]
        congr 1
        omega
      calc 5 ^ e * (x ^ e * (5 ^ (4 * e - 5) * x ^ (4 * e)))
          = (5 ^ e * 5 ^ (4 * e - 5)) * (x ^ e * x ^ (4 * e)) := by ring
        _ = 5 ^ (5 * e - 5) * x ^ (5 * e) := by rw [hla, hlb]
    have hmul := Nat.mul_le_mul_left (5 ^ e) (Nat.mul_le_mul_left (x ^ e) h3)
    have h5 : 5 ^ (5 * e - 5) * x ^ (5 * e) <= 150 ^ e := by
      rw [← hc1']
      exact le_trans hmul hu'
    have h6 := Nat.mul_le_mul_left 3125 h5
    have ha : (5 : Nat) ^ 5 * 5 ^ (5 * e - 5) = 5 ^ (5 * e) := by
      rw [← pow_add]
      congr 1
      omega
    have hb : (x ^ 5) ^ e = x ^ (5 * e) := by
      rw [← pow_mul]
    have hcc : (5 : Nat) ^ (5 * e) = (5 ^ 5) ^ e := by
      rw [← pow_mul]
    have hL2 : 3125 * (5 ^ (5 * e - 5) * x ^ (5 * e)) = (3125 * x ^ 5) ^ e := by
      calc 3125 * (5 ^ (5 * e - 5) * x ^ (5 * e))
          = (5 ^ 5 * 5 ^ (5 * e - 5)) * (x ^ 5) ^ e := by
              rw [← hb]; norm_num; ring
        _ = 5 ^ (5 * e) * (x ^ 5) ^ e := by rw [ha]
        _ = (5 ^ 5) ^ e * (x ^ 5) ^ e := by rw [hcc]
        _ = (3125 * x ^ 5) ^ e := by rw [mul_pow]; norm_num
    have h7 : (3125 * x ^ 5) ^ e <= 3125 * 150 ^ e := by
      rw [← hL2]
      exact h6
    have hx5 : 1 <= x ^ 5 := by
      have hpos := pow_pos hx0 5
      omega
    have h8 : 3125 <= 3125 * x ^ 5 := by
      have := Nat.mul_le_mul_left 3125 hx5
      simpa using this
    have h9 : (3125 : Nat) ^ e <= (3125 * x ^ 5) ^ e := Nat.pow_le_pow_left h8 e
    have h10 : 3125 ^ e <= 3125 * 150 ^ e := le_trans h9 h7
    have h11 := Aux.keyB (B := 3125) (by norm_num) (by norm_num) he5
    omega
  · -- z = 7
    subst hz
    have hs7 : 1 + c + c ^ 2 + c ^ 3 + c ^ 4 + c ^ 5 + c ^ 6 = 7 * y ^ e := by
      rw [← hsum]
      simp [Finset.sum_range_succ]
      try ring
    have hcge : 7 ^ (e - 1) * x ^ e <= c := by omega
    have h1 : (7 ^ (e - 1) * x ^ e) ^ 6 <= c ^ 6 := Nat.pow_le_pow_left hcge 6
    have hL : (7 ^ (e - 1) * x ^ e) ^ 6 = 7 ^ (6 * e - 6) * x ^ (6 * e) := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
      have ea : (e - 1) * 6 = 6 * e - 6 := by omega
      have eb : e * 6 = 6 * e := by omega
      rw [ea, eb]
    have h2 : 7 ^ (6 * e - 6) * x ^ (6 * e) <= 7 * y ^ e := by omega
    have h3 : 7 ^ (6 * e - 7) * x ^ (6 * e) <= y ^ e := by
      have e6 : 7 ^ (6 * e - 6) = 7 ^ (6 * e - 7) * 7 := by
        rw [show 6 * e - 6 = (6 * e - 7) + 1 by omega, pow_succ]
      rw [e6] at h2
      have h2' : 7 * (7 ^ (6 * e - 7) * x ^ (6 * e)) <= 7 * y ^ e := by
        calc 7 * (7 ^ (6 * e - 7) * x ^ (6 * e))
            = 7 ^ (6 * e - 7) * 7 * x ^ (6 * e) := by ring
          _ <= 7 * y ^ e := h2
      exact Nat.le_of_mul_le_mul_left h2' (by norm_num)
    have hupow : (7 * x * y) ^ e <= 150 ^ e :=
      Nat.pow_le_pow_left (by rw [hzxy]; exact hu150) e
    have hu' : 7 ^ e * (x ^ e * y ^ e) <= 150 ^ e := by
      calc 7 ^ e * (x ^ e * y ^ e) = (7 * x * y) ^ e := by
            rw [mul_pow, mul_pow]; ring
        _ <= 150 ^ e := hupow
    have hc1' : 7 ^ e * (x ^ e * (7 ^ (6 * e - 7) * x ^ (6 * e))) =
        7 ^ (7 * e - 7) * x ^ (7 * e) := by
      have hla : 7 ^ e * 7 ^ (6 * e - 7) = 7 ^ (7 * e - 7) := by
        rw [← pow_add]
        congr 1
        omega
      have hlb : x ^ e * x ^ (6 * e) = x ^ (7 * e) := by
        rw [← pow_add]
        congr 1
        omega
      calc 7 ^ e * (x ^ e * (7 ^ (6 * e - 7) * x ^ (6 * e)))
          = (7 ^ e * 7 ^ (6 * e - 7)) * (x ^ e * x ^ (6 * e)) := by ring
        _ = 7 ^ (7 * e - 7) * x ^ (7 * e) := by rw [hla, hlb]
    have hmul := Nat.mul_le_mul_left (7 ^ e) (Nat.mul_le_mul_left (x ^ e) h3)
    have h5 : 7 ^ (7 * e - 7) * x ^ (7 * e) <= 150 ^ e := by
      rw [← hc1']
      exact le_trans hmul hu'
    have h6 := Nat.mul_le_mul_left 823543 h5
    have ha : (7 : Nat) ^ 7 * 7 ^ (7 * e - 7) = 7 ^ (7 * e) := by
      rw [← pow_add]
      congr 1
      omega
    have hb : (x ^ 7) ^ e = x ^ (7 * e) := by
      rw [← pow_mul]
    have hcc : (7 : Nat) ^ (7 * e) = (7 ^ 7) ^ e := by
      rw [← pow_mul]
    have hL2 : 823543 * (7 ^ (7 * e - 7) * x ^ (7 * e)) = (823543 * x ^ 7) ^ e := by
      calc 823543 * (7 ^ (7 * e - 7) * x ^ (7 * e))
          = (7 ^ 7 * 7 ^ (7 * e - 7)) * (x ^ 7) ^ e := by
              rw [← hb]; norm_num; ring
        _ = 7 ^ (7 * e) * (x ^ 7) ^ e := by rw [ha]
        _ = (7 ^ 7) ^ e * (x ^ 7) ^ e := by rw [hcc]
        _ = (823543 * x ^ 7) ^ e := by rw [mul_pow]; norm_num
    have h7 : (823543 * x ^ 7) ^ e <= 823543 * 150 ^ e := by
      rw [← hL2]
      exact h6
    have hx7 : 1 <= x ^ 7 := by
      have hpos := pow_pos hx0 7
      omega
    have h8 : 823543 <= 823543 * x ^ 7 := by
      have := Nat.mul_le_mul_left 823543 hx7
      simpa using this
    have h9 : (823543 : Nat) ^ e <= (823543 * x ^ 7) ^ e := Nat.pow_le_pow_left h8 e
    have h10 : 823543 ^ e <= 823543 * 150 ^ e := le_trans h9 h7
    have h11 := Aux.keyB (B := 823543) (by norm_num) (by norm_num) he5
    omega
