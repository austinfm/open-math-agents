import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1

/-!
Nothing meets all the conditions for 600 < u <= 1200.  The hypotheses give
c^z = 1 + u^e.  Bounds force z = 3 (the only remaining case z = 5, e = 7 is
handled by exact inequalities), then T = 3^(e-1) x^e satisfies
3 y^e = T^2 + 3T + 3 and y < 9x^2, forcing x = 3 or x = 4.  For x = 4 only
e = 5, 7 survive and both miss the exact e-th power; for x = 3 the parity and
prime-divisor conditions force y = 79, which fails modulo 9.
-/

namespace Aux

lemma pow3125_gt_1200 (e : ℕ) (he : 11 ≤ e) :
    1200 ^ e + 1 < 3125 ^ (e - 1) := by
  have hbase : 1200 ^ 11 + 1 < 3125 ^ 10 := by norm_num
  have hA : 1200 ^ e = 1200 ^ 11 * 1200 ^ (e - 11) := by
    rw [← pow_add, show 11 + (e - 11) = e by omega]
  have hB : 3125 ^ (e - 1) = 3125 ^ 10 * 3125 ^ (e - 11) := by
    rw [← pow_add, show 10 + (e - 11) = e - 1 by omega]
  have hdpos : 0 < 1200 ^ (e - 11) := Nat.pow_pos (by norm_num)
  have hmono : 1200 ^ (e - 11) ≤ 3125 ^ (e - 11) :=
    Nat.pow_le_pow_left (by norm_num) _
  rw [hA, hB]
  calc 1200 ^ 11 * 1200 ^ (e - 11) + 1
      ≤ (1200 ^ 11 + 1) * 1200 ^ (e - 11) := by
        have h2 : (1200 ^ 11 + 1) * 1200 ^ (e - 11)
            = 1200 ^ 11 * 1200 ^ (e - 11) + 1200 ^ (e - 11) := by ring
        rw [h2]; omega
    _ < 3125 ^ 10 * 1200 ^ (e - 11) :=
        Nat.mul_lt_mul_of_pos_right hbase hdpos
    _ ≤ 3125 ^ 10 * 3125 ^ (e - 11) := Nat.mul_le_mul_left _ hmono

lemma pow3375_gt_1200 (e : ℕ) (he : 5 ≤ e) :
    1200 ^ e < 125 * 3375 ^ (e - 1) := by
  have hbase : 1200 ^ 5 < 125 * 3375 ^ 4 := by norm_num
  have hA : 1200 ^ e = 1200 ^ 5 * 1200 ^ (e - 5) := by
    rw [← pow_add, show 5 + (e - 5) = e by omega]
  have hB : 125 * 3375 ^ (e - 1) = 125 * 3375 ^ 4 * 3375 ^ (e - 5) := by
    rw [Nat.mul_assoc, ← pow_add, show 4 + (e - 5) = e - 1 by omega]
  have hdpos : 0 < 1200 ^ (e - 5) := Nat.pow_pos (by norm_num)
  have hmono : 1200 ^ (e - 5) ≤ 3375 ^ (e - 5) :=
    Nat.pow_le_pow_left (by norm_num) _
  rw [hA, hB]
  calc 1200 ^ 5 * 1200 ^ (e - 5)
      < 125 * 3375 ^ 4 * 1200 ^ (e - 5) :=
        Nat.mul_lt_mul_of_pos_right hbase hdpos
    _ ≤ 125 * 3375 ^ 4 * 3375 ^ (e - 5) := Nat.mul_le_mul_left _ hmono

lemma pow1728_gt_1200 (e : ℕ) (he : 11 ≤ e) :
    1200 ^ e < 64 * 1728 ^ (e - 1) := by
  have hbase : 1200 ^ 11 < 64 * 1728 ^ 10 := by norm_num
  have hA : 1200 ^ e = 1200 ^ 11 * 1200 ^ (e - 11) := by
    rw [← pow_add, show 11 + (e - 11) = e by omega]
  have hB : 64 * 1728 ^ (e - 1) = 64 * 1728 ^ 10 * 1728 ^ (e - 11) := by
    rw [Nat.mul_assoc, ← pow_add, show 10 + (e - 11) = e - 1 by omega]
  have hdpos : 0 < 1200 ^ (e - 11) := Nat.pow_pos (by norm_num)
  have hmono : 1200 ^ (e - 11) ≤ 1728 ^ (e - 11) :=
    Nat.pow_le_pow_left (by norm_num) _
  rw [hA, hB]
  calc 1200 ^ 11 * 1200 ^ (e - 11)
      < 64 * 1728 ^ 10 * 1200 ^ (e - 11) :=
        Nat.mul_lt_mul_of_pos_right hbase hdpos
    _ ≤ 64 * 1728 ^ 10 * 1728 ^ (e - 11) := Nat.mul_le_mul_left _ hmono

end Aux

set_option maxHeartbeats 1000000 in
theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro u c e z x y h601 h1200 h3 hc82 hep heodd hzp hzodd hzel he5 hucop
    hzu hx0 hy21 hyodd hzy hxy hzxy hzc hcm1 hs hqr hpar h2u h2c hgoal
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
  have hz_cases : z = 3 ∨ 5 ≤ z := by
    have h2z := hzp.two_le
    obtain ⟨kz, hkz⟩ := hzodd
    omega
  rcases hz_cases with hz3 | hz5
  · -- (2) z = 3
    subst z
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
      have h3' : 3 * T * y ^ e = T * (3 * y ^ e) := by ring
      rw [h3'] at hcube
      have h2' : T * (3 * y ^ e) = T * (T ^ 2 + 3 * T + 3) := by omega
      exact Nat.eq_of_mul_eq_mul_left hT0 h2'
    -- (3) bounds
    have hT81 : 81 ≤ T := by
      rw [hTdef]
      have h1 : (3 : ℕ) ^ 4 ≤ 3 ^ (e - 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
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
    -- (4) 3 <= x <= 4
    have hx3 : 3 ≤ x := by
      by_contra h
      have hxle : x ≤ 2 := by omega
      interval_cases x <;> (norm_num at hy_lt hzxy; omega)
    have hxle4 : x ≤ 4 := by
      by_contra h
      have hx5 : 5 ≤ x := by omega
      have hlow : 5 * 15 ^ (e - 1) ≤ T := by
        rw [hTdef]
        have hxe : 5 ^ e ≤ x ^ e := Nat.pow_le_pow_left hx5 e
        have hid : 3 ^ (e - 1) * 5 ^ e = 5 * 15 ^ (e - 1) := by
          have h5e : (5 : ℕ) ^ e = 5 ^ (e - 1) * 5 := by
            rw [← pow_succ, show e - 1 + 1 = e by omega]
          have h15 : (15 : ℕ) = 3 * 5 := by norm_num
          rw [h5e, h15, mul_pow]
          ring
        rw [← hid]
        exact Nat.mul_le_mul_left _ hxe
      have hcube_low : (5 * 15 ^ (e - 1)) ^ 3 ≤ T ^ 3 :=
        Nat.pow_le_pow_left hlow 3
      have hcube_eq : (5 * 15 ^ (e - 1)) ^ 3 = 125 * 3375 ^ (e - 1) := by
        rw [mul_pow, show (5 : ℕ) ^ 3 = 125 by norm_num]
        congr 1
        rw [← pow_mul]
        rw [show (e - 1) * 3 = 3 * (e - 1) by omega]
        rw [pow_mul]
        norm_num
      have hgt := Aux.pow3375_gt_1200 e he5
      have hue_le : u ^ e ≤ 1200 ^ e := Nat.pow_le_pow_left h1200 e
      omega
    have hx34 : x = 3 ∨ x = 4 := by omega
    rcases hx34 with hxeq3 | hxeq4
    · -- (5) x = 3
      subst x
      have hzxy9 : 9 * y = u := by
        have := hzxy
        norm_num at this
        exact this
      have hu9 : u = 9 * y := hzxy9.symm
      have hy_lo : 66 < y := by omega
      have hy_hi : y < 81 := by
        have := hy_lt
        norm_num at this
        exact this
      have hodd_u : Odd u := by
        obtain ⟨ky, hky⟩ := hyodd
        exact ⟨9 * ky + 4, by omega⟩
      have h2c' : 2 ∣ c := by
        rcases hpar with ⟨h2u', _⟩ | ⟨_, h2c'⟩
        · exfalso
          obtain ⟨m, hm⟩ := h2u'
          obtain ⟨k, hk⟩ := hodd_u
          omega
        · exact h2c'
      have hu8 : u % 8 = 7 := (h2c h2c').1
      have hy8 : y % 8 = 7 := by omega
      obtain ⟨k, hk⟩ : ∃ k, y = 8 * k + 7 := ⟨y / 8, by omega⟩
      have hk89 : k = 8 ∨ k = 9 := by omega
      rcases hk89 with hk8 | hk9
      · have hy71 : y = 71 := by omega
        rw [hy71] at hqr
        exact absurd (hqr 71 (by norm_num) (by norm_num)) (by norm_num)
      · have hy79 : y = 79 := by omega
        have hu711 : u = 711 := by omega
        rw [hu711] at hcz'
        have hceq79 : c = 3 ^ (2 * e - 1) + 1 := by
          rw [hceq, hTdef]
          congr 1
          rw [← pow_add]
          congr 1
          omega
        have hA2 : (3 ^ (2 * e - 1)) ^ 2 = 3 ^ (4 * e - 2) := by
          rw [← pow_mul]; congr 1; omega
        have hA3 : (3 ^ (2 * e - 1)) ^ 3 = 3 ^ (6 * e - 3) := by
          rw [← pow_mul]; congr 1; omega
        have hA1 : 3 * 3 ^ (2 * e - 1) = 3 ^ (2 * e) := by
          rw [Nat.mul_comm, ← pow_succ, show 2 * e - 1 + 1 = 2 * e by omega]
        have hA2' : 3 * 3 ^ (4 * e - 2) = 3 ^ (4 * e - 1) := by
          rw [Nat.mul_comm, ← pow_succ, show 4 * e - 2 + 1 = 4 * e - 1 by omega]
        have hexp : (3 ^ (2 * e - 1) + 1) ^ 3 =
            1 + 3 ^ (2 * e) + 3 ^ (4 * e - 1) + 3 ^ (6 * e - 3) := by
          rw [show (3 ^ (2 * e - 1) + 1) ^ 3 =
              (3 ^ (2 * e - 1)) ^ 3 + 3 * (3 ^ (2 * e - 1)) ^ 2 +
                3 * 3 ^ (2 * e - 1) + 1 by ring]
          rw [hA3, hA2, hA1, hA2']
          ring
        have hfac : 3 ^ (2 * e) + 3 ^ (4 * e - 1) + 3 ^ (6 * e - 3) =
            3 ^ (2 * e) * (1 + 3 ^ (2 * e - 1) + 3 ^ (4 * e - 3)) := by
          have hf1 : 3 ^ (2 * e) * 3 ^ (2 * e - 1) = 3 ^ (4 * e - 1) := by
            rw [← pow_add]; congr 1; omega
          have hf2 : 3 ^ (2 * e) * 3 ^ (4 * e - 3) = 3 ^ (6 * e - 3) := by
            rw [← pow_add]; congr 1; omega
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, hf1, hf2]
        have h711 : 711 ^ e = 3 ^ (2 * e) * 79 ^ e := by
          rw [show 711 = 3 ^ 2 * 79 by norm_num, mul_pow, ← pow_mul]
        have hmult : 3 ^ (2 * e) * 79 ^ e =
            3 ^ (2 * e) * (1 + 3 ^ (2 * e - 1) + 3 ^ (4 * e - 3)) := by
          calc 3 ^ (2 * e) * 79 ^ e = 711 ^ e := h711.symm
            _ = c ^ 3 - 1 := by omega
            _ = (3 ^ (2 * e - 1) + 1) ^ 3 - 1 := by rw [hceq79]
            _ = 3 ^ (2 * e) + 3 ^ (4 * e - 1) + 3 ^ (6 * e - 3) := by
                rw [hexp]; omega
            _ = 3 ^ (2 * e) * (1 + 3 ^ (2 * e - 1) + 3 ^ (4 * e - 3)) := hfac
        have hpos : 0 < 3 ^ (2 * e) := Nat.pow_pos (by norm_num)
        have hdiv : 79 ^ e = 1 + 3 ^ (2 * e - 1) + 3 ^ (4 * e - 3) :=
          Nat.mul_left_cancel hpos hmult
        have hnot3 : ¬ 3 ∣ e := by
          intro hd
          have he3 : 3 = e := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hep).mp hd
          omega
        have he_mod3 : e % 3 = 1 ∨ e % 3 = 2 := by
          have hlt := Nat.mod_lt e (by norm_num : 0 < 3)
          have hne : e % 3 ≠ 0 := by
            intro h0
            exact hnot3 (Nat.dvd_of_mod_eq_zero h0)
          omega
        have h79ne : (79 : ZMod 9) ^ e ≠ 1 := by
          rw [show (79 : ZMod 9) = 7 by decide]
          have h7c : (7 : ZMod 9) ^ 3 = 1 := by decide
          rcases he_mod3 with hm | hm
          · obtain ⟨m, hm_eq⟩ : ∃ m, e = 3 * m + 1 := ⟨e / 3, by omega⟩
            rw [hm_eq, pow_add, pow_mul, h7c, one_pow, one_mul]
            decide
          · obtain ⟨m, hm_eq⟩ : ∃ m, e = 3 * m + 2 := ⟨e / 3, by omega⟩
            rw [hm_eq, pow_add, pow_mul, h7c, one_pow, one_mul]
            decide
        have hcast : (79 : ZMod 9) ^ e = 1 := by
          have h := congrArg (Nat.cast : ℕ → ZMod 9) hdiv
          push_cast at h
          have hz1 : (3 : ZMod 9) ^ (2 * e - 1) = 0 := by
            obtain ⟨m, hm_eq⟩ : ∃ m, 2 * e - 1 = 2 + m := ⟨2 * e - 3, by omega⟩
            rw [hm_eq, pow_add]
            have h32 : (3 : ZMod 9) ^ 2 = 0 := by decide
            rw [h32, zero_mul]
          have hz2 : (3 : ZMod 9) ^ (4 * e - 3) = 0 := by
            obtain ⟨m, hm_eq⟩ : ∃ m, 4 * e - 3 = 2 + m := ⟨4 * e - 5, by omega⟩
            rw [hm_eq, pow_add]
            have h32 : (3 : ZMod 9) ^ 2 = 0 := by decide
            rw [h32, zero_mul]
          rw [hz1, hz2] at h
          simpa using h
        exact h79ne hcast
    · -- (6) x = 4
      subst x
      have hTform : T = 4 * 12 ^ (e - 1) := by
        rw [hTdef]
        have h4e : (4 : ℕ) ^ e = 4 ^ (e - 1) * 4 := by
          rw [← pow_succ, show e - 1 + 1 = e by omega]
        have h12 : (12 : ℕ) = 3 * 4 := by norm_num
        rw [h4e, h12, mul_pow]
        ring
      have he_lt11 : e < 11 := by
        by_contra h
        have he11 : 11 ≤ e := by omega
        have hT3eq : T ^ 3 = 64 * 1728 ^ (e - 1) := by
          rw [hTform]
          have hcube : (4 * 12 ^ (e - 1)) ^ 3 = 64 * 12 ^ (3 * (e - 1)) := by
            rw [mul_pow, show (4 : ℕ) ^ 3 = 64 by norm_num, ← pow_mul,
              show (e - 1) * 3 = 3 * (e - 1) by omega]
          rw [hcube]
          have h1728 : 12 ^ (3 * (e - 1)) = 1728 ^ (e - 1) := by
            rw [pow_mul]
            norm_num
          rw [h1728]
        have hgt := Aux.pow1728_gt_1200 e he11
        have hue_le : u ^ e ≤ 1200 ^ e := Nat.pow_le_pow_left h1200 e
        omega
      have he57 : e = 5 ∨ e = 7 := by
        have he_ge5 := he5
        have he_lt := he_lt11
        interval_cases e <;>
          first | (left; rfl) | (right; rfl) | exact absurd hep (by norm_num)
      rcases he57 with he5eq | he7eq
      · subst e
        have hTval : T = 82944 := by rw [hTdef]; norm_num
        rw [hTval] at hye
        have hy5 : y ^ 5 = 2293318657 := by omega
        have h74 : 74 ^ 5 < 2293318657 := by norm_num
        have h75 : 2293318657 < 75 ^ 5 := by norm_num
        by_cases hy : y ≤ 74
        · have : y ^ 5 ≤ 74 ^ 5 := Nat.pow_le_pow_left hy 5
          omega
        · have hy75 : 75 ≤ y := by omega
          have : 75 ^ 5 ≤ y ^ 5 := Nat.pow_le_pow_left hy75 5
          omega
      · subst e
        have hTval : T = 11943936 := by rw [hTdef]; norm_num
        rw [hTval] at hye
        have hy7 : y ^ 7 = 47552547667969 := by omega
        have h89 : 89 ^ 7 < 47552547667969 := by norm_num
        have h90 : 47552547667969 < 90 ^ 7 := by norm_num
        by_cases hy : y ≤ 89
        · have : y ^ 7 ≤ 89 ^ 7 := Nat.pow_le_pow_left hy 7
          omega
        · have hy90 : 90 ≤ y := by omega
          have : 90 ^ 7 ≤ y ^ 7 := Nat.pow_le_pow_left hy90 7
          omega
  · -- (7) z >= 5
    have hxepos : 0 < x ^ e := Nat.pow_pos hx0
    have hceq : c = z ^ (e - 1) * x ^ e + 1 := by omega
    have hTle : z ^ (e - 1) ≤ z ^ (e - 1) * x ^ e := by
      calc z ^ (e - 1) = z ^ (e - 1) * 1 := (Nat.mul_one _).symm
        _ ≤ z ^ (e - 1) * x ^ e := Nat.mul_le_mul_left _ hxepos
    have hlt : z ^ (e - 1) < c := by omega
    have hpowlt : (z ^ (e - 1)) ^ z < c ^ z :=
      Nat.pow_lt_pow_left hlt (by omega)
    have heq1 : (z ^ (e - 1)) ^ z = z ^ ((e - 1) * z) :=
      (pow_mul z (e - 1) z).symm
    have hu_le : u ^ e ≤ 1200 ^ e := Nat.pow_le_pow_left h1200 e
    have hsmall : z ^ ((e - 1) * z) < 1200 ^ e + 1 := by
      rw [← heq1]
      have hcle : c ^ z ≤ 1200 ^ e + 1 := by
        rw [hcz']
        omega
      exact lt_of_lt_of_le hpowlt hcle
    have he_cases : e = 7 ∨ 11 ≤ e := by
      by_cases h7 : e = 7
      · exact Or.inl h7
      · right
        have hne5 : e ≠ 5 := by
          intro h5
          subst e
          omega
        by_contra hlt
        have he_le10 : e < 11 := by omega
        -- e is prime, odd, >= 5, not 5, not 7, and < 11
        interval_cases e <;>
          first | omega | exact absurd h7 rfl | exact absurd hep (by norm_num)
    rcases he_cases with he7eq | he11
    · -- z = 5, e = 7
      have hz5eq : z = 5 := by
        have hlt7 : z < 7 := by omega
        have h2z := hzp.two_le
        obtain ⟨kz, hkz⟩ := hzodd
        omega
      subst e
      subst z
      have hceq57 : c = 5 ^ 6 * x ^ 7 + 1 := by simpa using hceq
      have hcz57 : c ^ 5 = 1 + (5 * x * y) ^ 7 := by
        have := hcz'
        rw [← hzxy] at this
        simpa using this
      have hy240 : y ≤ 240 := by
        have hxy240 : x * y ≤ 240 := by nlinarith [hzxy, h1200]
        have hyx : y ≤ x * y := Nat.le_mul_of_pos_left y hx0
        exact le_trans hyx hxy240
      have hx1 : x = 1 := by
        by_contra hxne1
        have hx2 : 2 ≤ x := by omega
        have hbase : 5 ^ 6 * x ^ 7 < c := by omega
        have hpow : (5 ^ 6 * x ^ 7) ^ 5 < c ^ 5 :=
          Nat.pow_lt_pow_left hbase (by norm_num)
        have hA5 : (5 ^ 6 * x ^ 7) ^ 5 = 5 ^ 30 * x ^ 35 := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
        have hu7 : (5 * x * y) ^ 7 = c ^ 5 - 1 := by omega
        have hA_le : 5 ^ 30 * x ^ 35 ≤ (5 * x * y) ^ 7 := by
          rw [hA5] at hpow
          omega
        have hexp : (5 * x * y) ^ 7 = 5 ^ 7 * x ^ 7 * y ^ 7 := by
          rw [mul_pow, mul_pow]
        rw [hexp] at hA_le
        have hcancel : 5 ^ 23 * x ^ 28 ≤ y ^ 7 := by
          by_contra h
          have hlt : y ^ 7 < 5 ^ 23 * x ^ 28 := by omega
          have hpos : 0 < 5 ^ 7 * x ^ 7 :=
            Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.pow_pos hx0)
          have hprod : 5 ^ 7 * x ^ 7 * y ^ 7 <
              5 ^ 7 * x ^ 7 * (5 ^ 23 * x ^ 28) :=
            Nat.mul_lt_mul_of_pos_left hlt hpos
          have hEq : 5 ^ 7 * x ^ 7 * (5 ^ 23 * x ^ 28) = 5 ^ 30 * x ^ 35 := by
            have h5 : 5 ^ 7 * 5 ^ 23 = 5 ^ 30 := by rw [← pow_add]
            have hx' : x ^ 7 * x ^ 28 = x ^ 35 := by rw [← pow_add]
            calc 5 ^ 7 * x ^ 7 * (5 ^ 23 * x ^ 28)
                = (5 ^ 7 * 5 ^ 23) * (x ^ 7 * x ^ 28) := by ring
              _ = 5 ^ 30 * x ^ 35 := by rw [h5, hx']
          rw [hEq] at hprod
          omega
        have hxpow : 2 ^ 28 ≤ x ^ 28 := Nat.pow_le_pow_left hx2 28
        have hy7le : y ^ 7 ≤ 240 ^ 7 := Nat.pow_le_pow_left hy240 7
        have hbig : 240 ^ 7 < 5 ^ 23 * 2 ^ 28 := by norm_num
        have hle : 5 ^ 23 * 2 ^ 28 ≤ y ^ 7 := by
          calc 5 ^ 23 * 2 ^ 28 ≤ 5 ^ 23 * x ^ 28 := Nat.mul_le_mul_left _ hxpow
            _ ≤ y ^ 7 := hcancel
        omega
      have hy197 : (5 * 197 : ℕ) ^ 7 < 15626 ^ 5 - 1 := by norm_num
      have hy198 : 15626 ^ 5 - 1 < (5 * 198 : ℕ) ^ 7 := by norm_num
      have hbound : (5 * y) ^ 7 = 15626 ^ 5 - 1 := by
        have hcval : c = 15626 := by
          have h := hceq57
          rw [hx1] at h
          norm_num at h
          exact h
        have hcz57' : c ^ 5 = 1 + (5 * y) ^ 7 := by
          have h := hcz57
          rw [hx1] at h
          simpa using h
        rw [hcval] at hcz57'
        omega
      by_cases hy : y ≤ 197
      · have : (5 * y) ^ 7 ≤ (5 * 197 : ℕ) ^ 7 := by
          apply Nat.pow_le_pow_left
          omega
        omega
      · have hy198' : 198 ≤ y := by omega
        have : (5 * 198 : ℕ) ^ 7 ≤ (5 * y) ^ 7 := by
          apply Nat.pow_le_pow_left
          omega
        omega
    · -- e >= 11 and z >= 5
      have hz_le : 5 ≤ z := hz5
      have h3125_le : 3125 ^ (e - 1) ≤ z ^ ((e - 1) * z) := by
        have h1 : 5 ^ (5 * (e - 1)) ≤ z ^ (5 * (e - 1)) :=
          Nat.pow_le_pow_left hz_le _
        have h2 : 5 ^ (5 * (e - 1)) = 3125 ^ (e - 1) := by
          rw [show (3125 : ℕ) = 5 ^ 5 by norm_num, pow_mul]
        have h3 : z ^ (5 * (e - 1)) ≤ z ^ ((e - 1) * z) := by
          apply Nat.pow_le_pow_right (by omega)
          calc 5 * (e - 1) ≤ z * (e - 1) := Nat.mul_le_mul_right _ hz_le
            _ = (e - 1) * z := Nat.mul_comm _ _
        rw [← h2]
        exact le_trans h1 h3
      have hbig := Aux.pow3125_gt_1200 e he11
      omega
