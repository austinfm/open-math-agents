import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-!
Every set of values satisfying the hypotheses makes c^z = 1 + u^e, which
600 < u ≤ 900 contradicts: z ≥ 5 gives 3125^(e-1) ≤ z^((e-1)z) < c^z ≤ 900^e + 1,
so z = 3; then 3 y^e = T^2 + 3T + 3 for T = 3^(e-1) x^e, so y < 9x^2, x ≤ 4, and
u = 3xy in (600, 900] leaves only x = 3, y ∈ {71, 79} (killed mod 5) or x = 4,
e = 5 (3y^5 strictly between 3·74^5 and 3·75^5).
-/

namespace Aux

lemma pow3_mod5 {m : ℕ} (hm : m % 4 = 1) : (3 : ℕ) ^ m % 5 = 3 := by
  have hqeq : ((3 : ℕ) ^ 4) ^ (m / 4) % 5 = 1 := by
    have h4 : (3 : ℕ) ^ 4 ≡ 1 [MOD 5] := by
      rw [Nat.ModEq]; norm_num
    have hq := h4.pow (m / 4)
    rw [Nat.ModEq, one_pow, Nat.mod_eq_of_lt (by norm_num : 1 < 5)] at hq
    exact hq
  have hm' : m = 4 * (m / 4) + 1 := by
    have := Nat.div_add_mod m 4
    omega
  rw [hm', pow_add, pow_mul, Nat.mul_mod, hqeq]
  norm_num

end Aux

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro u c e z x y h600 h900 h3 hc82 hep heodd hzp hzodd hzel he5 hucop hzu hx0 hy21
    hyodd hzy hxy hzxy hzc hcm1 hs hqr hpar h2u h2c hgoal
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
  -- z = 3
  have hz3 : z = 3 := by
    by_contra hne
    have hz5 : 5 ≤ z := by
      have h2z : 2 ≤ z := hzp.two_le
      obtain ⟨kz, hkz⟩ := hzodd
      omega
    have he7 : 7 ≤ e := by
      by_contra h
      have h6 : e = 6 := by omega
      subst h6
      exact absurd hep (by decide)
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
      apply Nat.pow_le_pow_right (by omega : 1 ≤ z)
      calc 5 * (e - 1) = 5 * (e - 1) := rfl
        _ ≤ z * (e - 1) := Nat.mul_le_mul_right _ hz5
        _ = (e - 1) * z := Nat.mul_comm _ _
    have hge2 : (5 : ℕ) ^ (5 * (e - 1)) ≤ z ^ (5 * (e - 1)) :=
      Nat.pow_le_pow_left hz5 _
    have heq2 : (5 : ℕ) ^ (5 * (e - 1)) = 3125 ^ (e - 1) := by
      rw [show (3125 : ℕ) = 5 ^ 5 by norm_num, pow_mul]
    have hbig : 900 ^ e + 1 < 3125 ^ (e - 1) := by
      have h3125 : (900 : ℕ) ^ 7 + 1 < 3125 ^ 6 := by norm_num
      have hA : 900 ^ e = 900 ^ 7 * 900 ^ (e - 7) := by
        rw [← pow_add, show 7 + (e - 7) = e by omega]
      have hB : 3125 ^ (e - 1) = 3125 ^ 6 * 3125 ^ (e - 7) := by
        rw [← pow_add, show 6 + (e - 7) = e - 1 by omega]
      have hmono : 900 ^ (e - 7) ≤ 3125 ^ (e - 7) := Nat.pow_le_pow_left (by norm_num) _
      have hX1 : 1 ≤ 900 ^ (e - 7) := by
        have hpp : 0 < 900 ^ (e - 7) := Nat.pow_pos (n := e - 7) (by norm_num : (0:ℕ) < 900)
        omega
      rw [hA, hB]
      calc 900 ^ 7 * 900 ^ (e - 7) + 1 ≤ (900 ^ 7 + 1) * 900 ^ (e - 7) := by
            have h2 : (900 ^ 7 + 1) * 900 ^ (e - 7)
                = 900 ^ 7 * 900 ^ (e - 7) + 900 ^ (e - 7) := by ring
            rw [h2]; omega
        _ ≤ (900 ^ 7 + 1) * 3125 ^ (e - 7) := Nat.mul_le_mul_left _ hmono
        _ < 3125 ^ 6 * 3125 ^ (e - 7) :=
            Nat.mul_lt_mul_of_pos_right h3125 (Nat.pow_pos (by norm_num))
    have hu900 : u ^ e ≤ 900 ^ e := Nat.pow_le_pow_left (by omega) e
    have hchain : (z ^ (e - 1)) ^ z < u ^ e + 1 := by
      rw [← hcz]; exact hpow_lt
    have hge : u ^ e + 1 ≤ z ^ ((e - 1) * z) := by
      calc u ^ e + 1 ≤ 900 ^ e + 1 := by omega
        _ ≤ 3125 ^ (e - 1) := le_of_lt hbig
        _ = 5 ^ (5 * (e - 1)) := heq2.symm
        _ ≤ z ^ (5 * (e - 1)) := hge2
        _ ≤ z ^ ((e - 1) * z) := hge1
    rw [heq1] at hchain
    omega
  subst hz3
  -- T = 3^(e-1) x^e and 3 y^e = T^2 + 3T + 3
  set T := 3 ^ (e - 1) * x ^ e with hTdef
  have hT0 : 0 < T := by
    rw [hTdef]
    exact Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.pow_pos hx0)
  have hceq : c = T + 1 := by
    rw [hTdef]
    omega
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
    have h3' : 3 * T * y ^ e = T * (3 * y ^ e) := by ring
    rw [h3'] at hcube
    have h2' : T * (3 * y ^ e) = T * (T ^ 2 + 3 * T + 3) := by omega
    exact Nat.eq_of_mul_eq_mul_left hT0 h2'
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
    have h3' : T ^ 2 * T = T ^ 3 := by ring
    have h4 : (3 * y ^ e) * T = u ^ e := by rw [hue]; ring
    omega
  -- x ≤ 4 always
  have hxle4 : x ≤ 4 := by
    by_contra h
    have hx5 : 5 ≤ x := by omega
    have hu900 : u ^ e ≤ 900 ^ e := Nat.pow_le_pow_left (by omega) e
    have hlow : 125 * 3375 ^ (e - 1) ≤ T ^ 3 := by
      have h1 : (3 : ℕ) ^ (e - 1) * 5 ^ e ≤ T := by
        rw [hTdef]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx5 e)
      have h2 : ((3 : ℕ) ^ (e - 1) * 5 ^ e) ^ 3 = 125 * 3375 ^ (e - 1) := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
        have h3' : (3 : ℕ) ^ ((e - 1) * 3) * 5 ^ (e * 3) = 125 * 3375 ^ (e - 1) := by
          have h5 : (5 : ℕ) ^ (e * 3) = 5 ^ (3 * (e - 1) + 3) := by congr 1; omega
          have h3p : (3 : ℕ) ^ ((e - 1) * 3) = 3 ^ (3 * (e - 1)) := by congr 1; omega
          rw [h5, h3p, pow_add, show (3375 : ℕ) = 3 ^ 3 * 5 ^ 3 by norm_num, mul_pow,
            pow_mul, pow_mul]
          ring
        exact h3'
      calc 125 * 3375 ^ (e - 1) = ((3 : ℕ) ^ (e - 1) * 5 ^ e) ^ 3 := h2.symm
        _ ≤ T ^ 3 := Nat.pow_le_pow_left h1 3
    have hbig : 900 ^ e < 125 * 3375 ^ (e - 1) := by
      have hbase : (900 : ℕ) ^ 5 < 125 * 3375 ^ 4 := by norm_num
      have hA : 900 ^ e = 900 ^ 5 * 900 ^ (e - 5) := by
        rw [← pow_add, show 5 + (e - 5) = e by omega]
      have hB : 125 * 3375 ^ (e - 1) = 125 * 3375 ^ 4 * 3375 ^ (e - 5) := by
        rw [mul_assoc, ← pow_add, show 4 + (e - 5) = e - 1 by omega]
      have hmono : 900 ^ (e - 5) ≤ 3375 ^ (e - 5) := Nat.pow_le_pow_left (by norm_num) _
      have hpos : 0 < 900 ^ (e - 5) := Nat.pow_pos (by norm_num)
      rw [hA, hB]
      calc 900 ^ 5 * 900 ^ (e - 5) < (125 * 3375 ^ 4) * 900 ^ (e - 5) :=
            Nat.mul_lt_mul_of_pos_right hbase hpos
        _ ≤ (125 * 3375 ^ 4) * 3375 ^ (e - 5) := Nat.mul_le_mul_left _ hmono
    omega
  -- for e ≥ 7, x ≤ 3
  have hxle3_of : 7 ≤ e → x ≤ 3 := by
    intro he7
    by_contra h
    have hx4' : 4 ≤ x := by omega
    have hu900 : u ^ e ≤ 900 ^ e := Nat.pow_le_pow_left (by omega) e
    have hlow : 64 * 1728 ^ (e - 1) ≤ T ^ 3 := by
      have h1 : (3 : ℕ) ^ (e - 1) * 4 ^ e ≤ T := by
        rw [hTdef]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx4' e)
      have h2 : ((3 : ℕ) ^ (e - 1) * 4 ^ e) ^ 3 = 64 * 1728 ^ (e - 1) := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
        have h3' : (3 : ℕ) ^ ((e - 1) * 3) * 4 ^ (e * 3) = 64 * 1728 ^ (e - 1) := by
          have h4 : (4 : ℕ) ^ (e * 3) = 4 ^ (3 * (e - 1) + 3) := by congr 1; omega
          have h3p : (3 : ℕ) ^ ((e - 1) * 3) = 3 ^ (3 * (e - 1)) := by congr 1; omega
          rw [h4, h3p, pow_add, show (1728 : ℕ) = 3 ^ 3 * 4 ^ 3 by norm_num, mul_pow,
            pow_mul, pow_mul]
          ring
        exact h3'
      calc 64 * 1728 ^ (e - 1) = ((3 : ℕ) ^ (e - 1) * 4 ^ e) ^ 3 := h2.symm
        _ ≤ T ^ 3 := Nat.pow_le_pow_left h1 3
    have hbig : 900 ^ e < 64 * 1728 ^ (e - 1) := by
      have hbase : (900 : ℕ) ^ 7 < 64 * 1728 ^ 6 := by norm_num
      have hA : 900 ^ e = 900 ^ 7 * 900 ^ (e - 7) := by
        rw [← pow_add, show 7 + (e - 7) = e by omega]
      have hB : 64 * 1728 ^ (e - 1) = 64 * 1728 ^ 6 * 1728 ^ (e - 7) := by
        rw [mul_assoc, ← pow_add, show 6 + (e - 7) = e - 1 by omega]
      have hmono : 900 ^ (e - 7) ≤ 1728 ^ (e - 7) := Nat.pow_le_pow_left (by norm_num) _
      have hpos : 0 < 900 ^ (e - 7) := Nat.pow_pos (by norm_num)
      rw [hA, hB]
      calc 900 ^ 7 * 900 ^ (e - 7) < (64 * 1728 ^ 6) * 900 ^ (e - 7) :=
            Nat.mul_lt_mul_of_pos_right hbase hpos
        _ ≤ (64 * 1728 ^ 6) * 1728 ^ (e - 7) := Nat.mul_le_mul_left _ hmono
    omega
  -- the case x = 3
  have x3case : x = 3 → False := by
    intro hx3
    subst hx3
    have hu9 : u = 9 * y := by omega
    have hTval : T = 3 ^ (2 * e - 1) := by
      rw [hTdef, ← pow_add, show (e - 1) + e = 2 * e - 1 by omega]
    have hoddT : T % 2 = 1 := by
      rw [hTval, Nat.pow_mod]
      simp
    have h2cdvd : 2 ∣ c := by omega
    have hu8 : u % 8 = 7 := (h2c h2cdvd).1
    have hy8 : y % 8 = 7 := by omega
    have hylo : 67 ≤ y := by omega
    have hyhi : y ≤ 80 := by omega
    have hye3 : y ^ e = 3 ^ (4 * e - 3) + 3 ^ (2 * e - 1) + 1 := by
      have h1 : T ^ 2 = 3 ^ (4 * e - 2) := by
        rw [hTval, ← pow_mul, show (2 * e - 1) * 2 = 4 * e - 2 by omega]
      have h2 : 3 * T = 3 ^ (2 * e) := by
        rw [hTval, mul_comm 3 (3 ^ (2 * e - 1)), ← pow_succ]
        congr 1
        omega
      have hsum : 3 * y ^ e = 3 ^ (4 * e - 2) + 3 ^ (2 * e) + 3 := by
        rw [hye, h1, h2]
      have hr : 3 ^ (4 * e - 2) + 3 ^ (2 * e) + 3 =
          3 * (3 ^ (4 * e - 3) + 3 ^ (2 * e - 1) + 1) := by
        have a1 : 3 ^ (4 * e - 2) = 3 * 3 ^ (4 * e - 3) := by
          rw [mul_comm 3 (3 ^ (4 * e - 3)), ← pow_succ]
          congr 1
          omega
        have a2 : 3 ^ (2 * e) = 3 * 3 ^ (2 * e - 1) := by
          rw [mul_comm 3 (3 ^ (2 * e - 1)), ← pow_succ]
          congr 1
          omega
        rw [a1, a2]; ring
      rw [hr] at hsum
      exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 3) hsum
    have hmod5 : y ^ e % 5 = 2 := by
      rw [hye3]
      have hA : (3 : ℕ) ^ (4 * e - 3) % 5 = 3 := by
        apply Aux.pow3_mod5
        omega
      have hB : (3 : ℕ) ^ (2 * e - 1) % 5 = 3 := by
        apply Aux.pow3_mod5
        obtain ⟨j, hj⟩ := heodd
        omega
      have h1 : (3 ^ (4 * e - 3) + 3 ^ (2 * e - 1)) % 5 = 1 := by
        rw [Nat.add_mod, hA, hB]
      rw [Nat.add_mod, h1]
    obtain ⟨k, hk⟩ : ∃ k, y = 8 * k + 7 := ⟨y / 8, by omega⟩
    have hkval : k = 8 ∨ k = 9 := by omega
    rcases hkval with hk8 | hk9
    · have hy71 : y = 71 := by omega
      rw [hy71] at hmod5
      have h1 : (71 : ℕ) ^ e % 5 = 1 := by
        have h71 : (71 : ℕ) % 5 = 1 := by norm_num
        rw [Nat.pow_mod, h71]
        simp
      omega
    · have hy79 : y = 79 := by omega
      rw [hy79] at hmod5
      have h1 : (79 : ℕ) ^ e % 5 = 4 := by
        have h79 : (79 : ℕ) % 5 = 4 := by norm_num
        rw [Nat.pow_mod, h79]
        obtain ⟨j, rfl⟩ := heodd
        rw [pow_succ, pow_mul, show (4 : ℕ) ^ 2 = 16 by norm_num]
        have h16 : (16 : ℕ) ^ j % 5 = 1 := by
          have h : (16 : ℕ) % 5 = 1 := by norm_num
          rw [Nat.pow_mod, h]
          simp
        rw [Nat.mul_mod, h16]
      omega
  -- the case analysis
  have he6 : e ≠ 6 := by
    intro h
    rw [h] at hep
    exact absurd hep (by decide)
  rcases (by omega : e = 5 ∨ 7 ≤ e) with h5 | h7
  · subst h5
    rcases (by omega : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) with hx1 | hx2 | hx3 | hx4
    · subst hx1
      norm_num at hy_lt hzxy
      omega
    · subst hx2
      norm_num at hy_lt hzxy
      omega
    · exact x3case hx3
    · subst hx4
      have hTval : T = 82944 := by rw [hTdef]; norm_num
      have hC : 3 * y ^ 5 = 6879955971 := by
        have h := hye
        rw [hTval] at h
        norm_num at h
        exact h
      have h1 : 3 * 74 ^ 5 < 6879955971 := by norm_num
      have h2 : 6879955971 < 3 * 75 ^ 5 := by norm_num
      have hy74 : 74 < y := by
        by_contra hc
        have hle : y ≤ 74 := by omega
        have hp' : y ^ 5 ≤ 74 ^ 5 := Nat.pow_le_pow_left hle 5
        have hm := Nat.mul_le_mul_left 3 hp'
        omega
      have hy75 : y < 75 := by
        by_contra hc
        have hge : 75 ≤ y := by omega
        have hp' : (75 : ℕ) ^ 5 ≤ y ^ 5 := Nat.pow_le_pow_left hge 5
        have hm := Nat.mul_le_mul_left 3 hp'
        omega
      omega
  · have hxle3 := hxle3_of h7
    rcases (by omega : x = 1 ∨ x = 2 ∨ x = 3) with hx1 | hx2 | hx3
    · subst hx1
      norm_num at hy_lt hzxy
      omega
    · subst hx2
      norm_num at hy_lt hzxy
      omega
    · exact x3case hx3
