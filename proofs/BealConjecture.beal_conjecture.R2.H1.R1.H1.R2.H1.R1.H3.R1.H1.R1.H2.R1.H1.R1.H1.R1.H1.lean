import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Tactic

-- Parts of this file are adapted from proofs/BealConjecture.beal_conjecture.R2.H1.R1.H1.R2.H1.R1.H3.R1.H1.R1.H2.R1.H1.R1.H2.lean
-- by the same contributor as this file: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/BealConjecture.beal_conjecture.R2.H1.R1.H1.R2.H1.R1.H3.R1.H1.R1.H2.R1.H1.R1.H2.lean

-- Credit: adapted from the existing proof of
-- BealConjecture.beal_conjecture.R2.H1.R1.H1.R2.H1.R1.H3.R1.H1.R1.H2.R1.H1.R1.H2
-- (no author or link stated there).

/-!
Nothing meets all the conditions in the band 300 < u ≤ 375. Multiplying
c - 1 = z^(e-1) x^e by sum_{k<z} c^k = z y^e gives c^z = 1 + u^e.
If z ≥ 5 then c^z > z^((e-1)*z) ≥ 3125^(e-1) > 375^e + 1 ≥ u^e + 1, impossible,
so z = 3. Then T = 3^(e-1) x^e satisfies 3*y^e = T^2 + 3T + 3, which gives
y < 9x^2 and T^3 < u^e ≤ 375^e; the latter forces x ≤ 3 (x ≥ 4 gives
64*1728^(e-1) ≤ T^3). With u = 3xy in (300, 375]: x = 1 or 2 gives u < 301,
so x = 3. Then 34 ≤ y ≤ 41, u = 9y is odd, so 2 | c and u % 8 = 7, hence
y % 8 = 7 and y = 39; but 3 is a prime divisor of y with 3 % 6 ≠ 1.
-/

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro u c e z x y h375 h375 h3 hc82 hep heodd hzp hzodd hzel he5 hucop
    hzu hx0 hy21 hyodd hzy hxy hzxy hzc hcm1 hs hqr hpar h2u h2c
  -- (1) c^z = 1 + u^e
  have hc1 : 1 ≤ c := by omega
  have hce : c - 1 + 1 = c := Nat.sub_add_cancel hc1
  have hgeom := geom_sum_mul_add (c - 1) z
  rw [hce, hs, hcm1] at hgeom
  have hsu : (z * y ^ e) * (z ^ (e - 1) * x ^ e) = u ^ e := by
    have hze : z * z ^ (e - 1) = z ^ e := by
      rw [Nat.mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ e)]
    have hxy' : x ^ e * y ^ e = (x * y) ^ e := (mul_pow x y e).symm
    calc (z * y ^ e) * (z ^ (e - 1) * x ^ e)
        = (z * z ^ (e - 1)) * (x ^ e * y ^ e) := by ring
      _ = z ^ e * (x * y) ^ e := by rw [hze, hxy']
      _ = (z * (x * y)) ^ e := (mul_pow z (x * y) e).symm
      _ = u ^ e := by rw [← mul_assoc, hzxy]
  have hcz : c ^ z = u ^ e + 1 := by
    rw [← hgeom, hsu]
  have hcz' : c ^ z = 1 + u ^ e := by omega
  -- (2) z = 3 by size
  have hz3 : z = 3 := by
    by_contra hne
    have hz5 : 5 ≤ z := by
      have h2z : 2 ≤ z := hzp.two_le
      obtain ⟨kz, hkz⟩ := hzodd
      omega
    have hxepos : 0 < x ^ e := Nat.pow_pos hx0
    have hceq : c = z ^ (e - 1) * x ^ e + 1 := by omega
    have hT_le : z ^ (e - 1) ≤ z ^ (e - 1) * x ^ e := by
      calc z ^ (e - 1) = z ^ (e - 1) * 1 := (Nat.mul_one _).symm
        _ ≤ z ^ (e - 1) * x ^ e := Nat.mul_le_mul_left _ hxepos
    have hlt : z ^ (e - 1) < c := by omega
    have hpow_lt : (z ^ (e - 1)) ^ z < c ^ z :=
      Nat.pow_lt_pow_left hlt (by omega)
    have heq1 : (z ^ (e - 1)) ^ z = z ^ ((e - 1) * z) := (pow_mul z (e - 1) z).symm
    have hge1 : z ^ (5 * (e - 1)) ≤ z ^ ((e - 1) * z) := by
      apply Nat.pow_le_pow_right (by omega)
      calc 5 * (e - 1) = 5 * (e - 1) := rfl
        _ ≤ z * (e - 1) := Nat.mul_le_mul_right _ hz5
        _ = (e - 1) * z := Nat.mul_comm _ _
    have hge2 : (5 : ℕ) ^ (5 * (e - 1)) ≤ z ^ (5 * (e - 1)) :=
      Nat.pow_le_pow_left hz5 _
    have heq2 : (5 : ℕ) ^ (5 * (e - 1)) = 3125 ^ (e - 1) := by
      rw [show (3125 : ℕ) = 5 ^ 5 by norm_num, pow_mul]
    have hA : 375 ^ e = 375 ^ 5 * 375 ^ (e - 5) := by
      rw [← pow_add, show 5 + (e - 5) = e by omega]
    have hB : 3125 ^ (e - 1) = 3125 ^ 4 * 3125 ^ (e - 5) := by
      rw [← pow_add, show 4 + (e - 5) = e - 1 by omega]
    have hbig : 375 ^ e + 1 < 3125 ^ (e - 1) := by
      have h3125 : (375 : ℕ) ^ 5 + 1 < 3125 ^ 4 := by norm_num
      have hX1 : 1 ≤ 375 ^ (e - 5) := by
        have hpp : 0 < 375 ^ (e - 5) := Nat.pow_pos (n := e - 5) (by norm_num : (0:ℕ) < 375)
        omega
      have hmono : 375 ^ (e - 5) ≤ 3125 ^ (e - 5) := Nat.pow_le_pow_left (by norm_num) _
      rw [hA, hB]
      calc 375 ^ 5 * 375 ^ (e - 5) + 1 ≤ (375 ^ 5 + 1) * 375 ^ (e - 5) := by
            have h2 : (375 ^ 5 + 1) * 375 ^ (e - 5)
                = 375 ^ 5 * 375 ^ (e - 5) + 375 ^ (e - 5) := by ring
            rw [h2]; omega
        _ ≤ (375 ^ 5 + 1) * 3125 ^ (e - 5) := Nat.mul_le_mul_left _ hmono
        _ < 3125 ^ 4 * 3125 ^ (e - 5) :=
            Nat.mul_lt_mul_of_pos_right h3125 (Nat.pow_pos (by norm_num))
    have hu375 : u ^ e ≤ 375 ^ e := Nat.pow_le_pow_left (by omega) e
    have hchain : (z ^ (e - 1)) ^ z < u ^ e + 1 := by
      rw [← hcz]
      exact hpow_lt
    have hge : u ^ e + 1 ≤ z ^ ((e - 1) * z) := by
      calc u ^ e + 1 ≤ 375 ^ e + 1 := by omega
        _ ≤ 3125 ^ (e - 1) := le_of_lt hbig
        _ = 5 ^ (5 * (e - 1)) := heq2.symm
        _ ≤ z ^ (5 * (e - 1)) := hge2
        _ ≤ z ^ ((e - 1) * z) := hge1
    rw [heq1] at hchain
    omega
  subst hz3
  -- (3) z = 3: define T and get 3 y^e = T^2 + 3T + 3
  set T := 3 ^ (e - 1) * x ^ e with hTdef
  have hT0 : 0 < T := by
    rw [hTdef]
    exact Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.pow_pos hx0)
  have hceq : c = T + 1 := by omega
  have hue : u ^ e = 3 * T * y ^ e := by
    rw [← hzxy]
    have h3e : (3 : ℕ) ^ e = 3 * 3 ^ (e - 1) := by
      rw [Nat.mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ e)]
    calc (3 * x * y) ^ e = 3 ^ e * x ^ e * y ^ e := by rw [mul_pow, mul_pow]
      _ = 3 * 3 ^ (e - 1) * x ^ e * y ^ e := by rw [h3e]
      _ = 3 * (3 ^ (e - 1) * x ^ e) * y ^ e := by ring
      _ = 3 * T * y ^ e := by rw [← hTdef]
  have hcube : (T + 1) ^ 3 = 1 + 3 * T * y ^ e := by
    rw [← hceq, hcz', hue]
  have hye : 3 * y ^ e = T ^ 2 + 3 * T + 3 := by
    have h1 : (T + 1) ^ 3 = T * (T ^ 2 + 3 * T + 3) + 1 := by ring
    rw [h1] at hcube
    have h3 : 3 * T * y ^ e = T * (3 * y ^ e) := by ring
    rw [h3] at hcube
    have h2 : T * (3 * y ^ e) = T * (T ^ 2 + 3 * T + 3) := by omega
    exact Nat.eq_of_mul_eq_mul_left hT0 h2
  -- (4) bounds
  have hT81 : 81 ≤ T := by
    rw [hTdef]
    have h1 : (3 : ℕ) ^ 4 ≤ 3 ^ (e - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 1 ≤ x ^ e := by
      have hpp : 0 < x ^ e := Nat.pow_pos (n := e) hx0
      omega
    calc (81 : ℕ) = 3 ^ 4 := by norm_num
      _ ≤ 3 ^ (e - 1) := h1
      _ = 3 ^ (e - 1) * 1 := (Nat.mul_one _).symm
      _ ≤ 3 ^ (e - 1) * x ^ e := Nat.mul_le_mul_left _ h2
  have hye_lt : y ^ e < T ^ 2 := by
    have hmul : 81 * T ≤ T ^ 2 := by
      calc 81 * T ≤ T * T := Nat.mul_le_mul_right T hT81
        _ = T ^ 2 := (pow_two T).symm
    omega
  have hT2 : T ^ 2 = 3 ^ (2 * e - 2) * x ^ (2 * e) := by
    rw [hTdef, mul_pow, ← pow_mul, ← pow_mul]
    rw [show (e - 1) * 2 = 2 * e - 2 by omega, show e * 2 = 2 * e by omega]
  have hy_lt : y < 9 * x ^ 2 := by
    by_contra h
    have hle : 9 * x ^ 2 ≤ y := Nat.le_of_not_lt h
    have hpowe : (9 * x ^ 2) ^ e ≤ y ^ e := Nat.pow_le_pow_left hle e
    have h99 : (9 * x ^ 2) ^ e = 3 ^ (2 * e) * x ^ (2 * e) := by
      rw [mul_pow, show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
    have hle2 : T ^ 2 ≤ (9 * x ^ 2) ^ e := by
      rw [h99, hT2]
      apply Nat.mul_le_mul_right
      apply Nat.pow_le_pow_right (by norm_num)
      omega
    omega
  have hT3lt : T ^ 3 < u ^ e := by
    have h1 : T ^ 2 < 3 * y ^ e := by omega
    have h2 : T ^ 2 * T < (3 * y ^ e) * T := Nat.mul_lt_mul_of_pos_right h1 hT0
    have h3 : T ^ 2 * T = T ^ 3 := by ring
    have h4 : (3 * y ^ e) * T = u ^ e := by rw [hue]; ring
    omega
  have hx3 : x ≤ 3 := by
    by_contra h
    have hx4 : 4 ≤ x := by omega
    have hu375 : u ^ e ≤ 375 ^ e := Nat.pow_le_pow_left (by omega) e
    have hlow : 4 * 12 ^ (e - 1) ≤ T := by
      rw [hTdef]
      have hxe : (4 : ℕ) ^ e ≤ x ^ e := Nat.pow_le_pow_left hx4 e
      have hid : 3 ^ (e - 1) * 4 ^ e = 4 * 12 ^ (e - 1) := by
        have h4e : (4 : ℕ) ^ e = 4 ^ (e - 1) * 4 := by
          rw [← pow_succ, show e - 1 + 1 = e by omega]
        have h12 : (12 : ℕ) = 3 * 4 := by norm_num
        rw [h4e, h12, mul_pow]
        ring
      rw [← hid]
      exact Nat.mul_le_mul_left _ hxe
    have hcube' : (4 * 12 ^ (e - 1)) ^ 3 ≤ T ^ 3 := Nat.pow_le_pow_left hlow 3
    have h64 : (4 * 12 ^ (e - 1)) ^ 3 = 64 * 12 ^ (3 * (e - 1)) := by
      rw [mul_pow, ← pow_mul]
      rw [show (4 : ℕ) ^ 3 = 64 by norm_num, show (e - 1) * 3 = 3 * (e - 1) by omega]
    have hge375 : 375 ^ e < 64 * 12 ^ (3 * (e - 1)) := by
      have h1728 : (12 : ℕ) ^ (3 * (e - 1)) = 1728 ^ (e - 1) := by
        rw [show (1728 : ℕ) = 12 ^ 3 by norm_num, pow_mul]
      rw [h1728]
      have h1 : (375 : ℕ) ^ 4 < 64 * 1728 ^ 3 := by norm_num
      have hA : 375 ^ e = 375 ^ 4 * 375 ^ (e - 4) := by
        rw [← pow_add, show 4 + (e - 4) = e by omega]
      have hB : 64 * 1728 ^ (e - 1) = 64 * 1728 ^ 3 * 1728 ^ (e - 4) := by
        rw [mul_assoc, ← pow_add, show 3 + (e - 4) = e - 1 by omega]
      have hmono : 375 ^ (e - 4) ≤ 1728 ^ (e - 4) := Nat.pow_le_pow_left (by norm_num) _
      have hpos : 0 < 375 ^ (e - 4) := Nat.pow_pos (by norm_num)
      rw [hA, hB]
      calc 375 ^ 4 * 375 ^ (e - 4) < (64 * 1728 ^ 3) * 375 ^ (e - 4) :=
            Nat.mul_lt_mul_of_pos_right h1 hpos
        _ ≤ (64 * 1728 ^ 3) * 1728 ^ (e - 4) := Nat.mul_le_mul_left _ hmono
    omega
  -- (5) x in {1,2,3}
  rcases (by omega : x = 1 ∨ x = 2 ∨ x = 3) with hx1 | hx2 | hx3eq
  · subst hx1
    norm_num at hy_lt hzxy
    omega
  · subst hx2
    norm_num at hy_lt hzxy
    omega
  · subst hx3eq
    norm_num at hzxy
    have hylo : 34 ≤ y := by omega
    have hyhi : y ≤ 41 := by omega
    have hodd_u : Odd u := by
      rcases hpar with ⟨h2u', _⟩ | ⟨hodd', _⟩
      · exfalso
        obtain ⟨m, hm⟩ := h2u'
        obtain ⟨k, hk⟩ := hyodd
        omega
      · exact hodd'
    have h2c' : 2 ∣ c := by
      rcases hpar with ⟨⟨m, hm⟩, hodd_c⟩ | ⟨_, h2c'⟩
      · obtain ⟨k, hk⟩ := hyodd
        omega
      · exact h2c'
    have hu8 : u % 8 = 7 := (h2c h2c').1
    have hy8 : y % 8 = 7 := by omega
    have hy39 : y = 39 := by omega
    have h3d : (3 : ℕ) % (2 * 3) = 1 := hqr 3 (by norm_num) (by rw [hy39]; norm_num)
    exact absurd h3d (by norm_num)
