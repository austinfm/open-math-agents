import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-!
For 900 < u <= 1200, the geometric sum and c - 1 identities imply c ^ z = u ^ e + 1.
Bounds eliminate z >= 7; z = 5 with e = 7 and x = 1 forces y = 195, divisible by 5.
For z = 3 one gets x = 4, y in {79, 91, 97}, e in {5, 7}, and the six cases fail numerically.
-/

namespace Aux

lemma pow_dom_step {A B C D n : ℕ} (hB : 1 ≤ B) (hAB : B < A)
    (h : C * B ^ n + D < A ^ n) :
    C * B ^ (n + 1) + D < A ^ (n + 1) := by
  have hBpos : 0 < B := by omega
  have hApos : 0 < A := by omega
  have hAn : 0 < A ^ n := pow_pos hApos n
  have hDle : D ≤ B * D := by
    have : D * 1 ≤ D * B := Nat.mul_le_mul_left D hB
    calc D = D * 1 := by rw [mul_one]
      _ ≤ D * B := Nat.mul_le_mul_left D hB
      _ = B * D := mul_comm D B
  calc
    C * B ^ (n + 1) + D = B * (C * B ^ n) + D := by
      rw [pow_succ]; ring
    _ ≤ B * (C * B ^ n + D) := by
      rw [mul_add]
      exact Nat.add_le_add_left hDle _
    _ < B * A ^ n := Nat.mul_lt_mul_of_pos_left h hBpos
    _ < A * A ^ n := Nat.mul_lt_mul_of_pos_right hAB hAn
    _ = A ^ (n + 1) := by rw [pow_succ]; ring

lemma big3375 (e : ℕ) (he : 5 ≤ e) : 27 * 1200 ^ e + 27 < 3375 ^ e := by
  induction e, he using Nat.le_induction with
  | base => norm_num
  | succ e he ih =>
      exact pow_dom_step (A := 3375) (B := 1200) (C := 27) (D := 27)
        (by norm_num) (by norm_num) ih

lemma big1728 (e : ℕ) (he : 11 ≤ e) : 27 * 1200 ^ e + 27 < 1728 ^ e := by
  induction e, he using Nat.le_induction with
  | base => norm_num
  | succ e he ih =>
      exact pow_dom_step (A := 1728) (B := 1200) (C := 27) (D := 27)
        (by norm_num) (by norm_num) ih

lemma big7 (k : ℕ) : 1200 ^ (k + 11) + 1 < (7 : ℕ) ^ (7 * (k + 10)) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      have hB : (1200 : ℕ) < 7 ^ 7 := by norm_num
      have hpos : 0 < (7 : ℕ) ^ (7 * (k + 10)) := pow_pos (by norm_num) _
      have h1 : 1200 ^ (k + 1 + 11) + 1 < 1200 * (1200 ^ (k + 11) + 1) := by
        rw [show k + 1 + 11 = (k + 11) + 1 by omega, pow_succ]
        have : 0 < 1200 ^ (k + 11) := pow_pos (by norm_num) _
        ring_nf
        omega
      have h2 : 1200 * (1200 ^ (k + 11) + 1) < 1200 * 7 ^ (7 * (k + 10)) :=
        Nat.mul_lt_mul_of_pos_left ih (by norm_num)
      have h3 : 1200 * 7 ^ (7 * (k + 10)) < 7 ^ 7 * 7 ^ (7 * (k + 10)) :=
        Nat.mul_lt_mul_of_pos_right hB hpos
      have h4 : (7 : ℕ) ^ 7 * 7 ^ (7 * (k + 10)) = 7 ^ (7 * (k + 1 + 10)) := by
        rw [← pow_add]
        congr 1
        omega
      calc
        1200 ^ (k + 1 + 11) + 1 < 1200 * (1200 ^ (k + 11) + 1) := h1
        _ < 1200 * 7 ^ (7 * (k + 10)) := h2
        _ < 7 ^ 7 * 7 ^ (7 * (k + 10)) := h3
        _ = 7 ^ (7 * (k + 1 + 10)) := h4

lemma big5 (k : ℕ) : 1200 ^ (k + 11) + 1 < (5 : ℕ) ^ (5 * (k + 10)) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      have hB : (1200 : ℕ) < 5 ^ 5 := by norm_num
      have hpos : 0 < (5 : ℕ) ^ (5 * (k + 10)) := pow_pos (by norm_num) _
      have h1 : 1200 ^ (k + 1 + 11) + 1 < 1200 * (1200 ^ (k + 11) + 1) := by
        rw [show k + 1 + 11 = (k + 11) + 1 by omega, pow_succ]
        have : 0 < 1200 ^ (k + 11) := pow_pos (by norm_num) _
        ring_nf
        omega
      have h2 : 1200 * (1200 ^ (k + 11) + 1) < 1200 * 5 ^ (5 * (k + 10)) :=
        Nat.mul_lt_mul_of_pos_left ih (by norm_num)
      have h3 : 1200 * 5 ^ (5 * (k + 10)) < 5 ^ 5 * 5 ^ (5 * (k + 10)) :=
        Nat.mul_lt_mul_of_pos_right hB hpos
      have h4 : (5 : ℕ) ^ 5 * 5 ^ (5 * (k + 10)) = 5 ^ (5 * (k + 1 + 10)) := by
        rw [← pow_add]
        congr 1
        omega
      calc
        1200 ^ (k + 1 + 11) + 1 < 1200 * (1200 ^ (k + 11) + 1) := h1
        _ < 1200 * 5 ^ (5 * (k + 10)) := h2
        _ < 5 ^ 5 * 5 ^ (5 * (k + 10)) := h3
        _ = 5 ^ (5 * (k + 1 + 10)) := h4

lemma pow3_ineq (e : ℕ) (he : 5 ≤ e) : 3 ^ (2 * e) + 1 < 3 ^ (3 * e - 3) := by
  have hpow : 3 ^ (3 * e - 3) = 3 ^ (2 * e) * 3 ^ (e - 3) := by
    rw [← pow_add]
    congr 1
    omega
  have hge : 9 ≤ 3 ^ (e - 3) := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ (e - 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpos : 0 < 3 ^ (2 * e) := pow_pos (by norm_num) _
  rw [hpow]
  nlinarith


lemma y_mod6 {y : ℕ} (h : ∀ r, r.Prime → r ∣ y → r % 6 = 1) : y % 6 = 1 := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    by_cases hy1 : y = 1
    · subst y; norm_num
    · by_cases hy0 : y = 0
      · exfalso
        have h2 := h 2 (by norm_num) (by rw [hy0]; exact dvd_zero 2)
        have hval : (2 : ℕ) % 6 = 2 := by norm_num
        rw [hval] at h2
        omega
      · set r := y.minFac
        have hrp : r.Prime := Nat.minFac_prime hy1
        have hrd : r ∣ y := Nat.minFac_dvd y
        have hr6 : r % 6 = 1 := h r hrp hrd
        obtain ⟨k, hk⟩ := hrd
        have hkpos : 0 < k := by
          by_contra hk0
          have hkz : k = 0 := by omega
          rw [hkz, mul_zero] at hk
          omega
        have hklt : k < y := by
          have hlt : k < r * k := lt_mul_of_one_lt_left hkpos hrp.one_lt
          rw [← hk] at hlt
          exact hlt
        have hkcond : ∀ r', r'.Prime → r' ∣ k → r' % 6 = 1 := by
          intro r' hp' hd'
          apply h r' hp'
          rw [hk]
          exact dvd_mul_of_dvd_right hd' r
        have hik : k % 6 = 1 := ih k hklt hkcond
        rw [hk, Nat.mul_mod, hr6, hik]

lemma three_mul_pow (e x : ℕ) (he : 1 ≤ e) :
    3 * (3 ^ (e - 1) * x ^ e) = 3 ^ e * x ^ e := by
  calc
    3 * (3 ^ (e - 1) * x ^ e) = (3 * 3 ^ (e - 1)) * x ^ e := by ring
    _ = 3 ^ e * x ^ e := by
      congr 2
      calc
        3 * 3 ^ (e - 1) = 3 ^ (e - 1) * 3 := by ring
        _ = 3 ^ ((e - 1) + 1) := (pow_succ 3 (e - 1)).symm
        _ = 3 ^ e := by rw [Nat.sub_add_cancel he]

lemma A27 (e x : ℕ) (he : 1 ≤ e) :
    27 * (3 ^ (e - 1) * x ^ e) ^ 3 = (27 * x ^ 3) ^ e := by
  have h1 : (3 ^ (e - 1) * x ^ e) ^ 3 = 3 ^ ((e - 1) * 3) * x ^ (e * 3) := by
    rw [mul_pow, pow_mul, pow_mul]
  have h2 : 3 + (e - 1) * 3 = 3 * e := by omega
  have h3 : e * 3 = 3 * e := by omega
  calc
    27 * (3 ^ (e - 1) * x ^ e) ^ 3 = 3 ^ 3 * (3 ^ ((e - 1) * 3) * x ^ (e * 3)) := by
      rw [h1]; norm_num
    _ = 3 ^ (3 + (e - 1) * 3) * x ^ (e * 3) := by
      rw [← mul_assoc, ← pow_add]
    _ = 3 ^ (3 * e) * x ^ (3 * e) := by rw [h2, h3]
    _ = (27 * x ^ 3) ^ e := by
      rw [mul_pow, show (27 : ℕ) = 3 ^ 3 by norm_num, pow_mul, pow_mul]

lemma B27 (e x : ℕ) :
    (3 ^ e * x ^ e) ^ 3 = (27 * x ^ 3) ^ e := by
  have h1 : (3 ^ e * x ^ e) ^ 3 = 3 ^ (e * 3) * x ^ (e * 3) := by
    rw [mul_pow, pow_mul, pow_mul]
  have h2 : e * 3 = 3 * e := by omega
  rw [h1, h2]
  rw [mul_pow, show (27 : ℕ) = 3 ^ 3 by norm_num, pow_mul, pow_mul]

end Aux

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro u c e z x y hlo hhi hu3 hc82 hpe hode hpz hodz hzlt hge5 hcop
    hzdiv hxpos hyge hody hndivy hcopxy huxyz hcle hceq hsum hprimey hpar hpar2 hpar3
  exfalso
  have he1 : 1 ≤ e := by omega
  have hx1 : 1 ≤ x := by omega
  have hc1 : 1 ≤ c := by omega
  have hgeom := geom_sum_mul_add (c - 1) z
  rw [Nat.sub_add_cancel hc1] at hgeom
  rw [hsum, hceq] at hgeom
  have hzpow : z * z ^ (e - 1) = z ^ e := by
    calc z * z ^ (e - 1) = z ^ (e - 1) * z := by ring
      _ = z ^ ((e - 1) + 1) := (pow_succ z (e - 1)).symm
      _ = z ^ e := by rw [Nat.sub_add_cancel he1]
  have hu_pow : u ^ e = z ^ e * x ^ e * y ^ e := by
    rw [← huxyz, mul_pow, mul_pow]
  have hprod : z * y ^ e * (z ^ (e - 1) * x ^ e) = u ^ e := by
    rw [hu_pow, ← hzpow]
    ac_rfl
  rw [hprod] at hgeom
  have hEq : c ^ z = u ^ e + 1 := hgeom.symm
  by_cases hz3 : z = 3
  · subst z
    have hApos : 0 < 3 ^ (e - 1) * x ^ e :=
      Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos hxpos _)
    have hc_eqA : c = 3 ^ (e - 1) * x ^ e + 1 := by omega
    have hA_lt : 3 ^ (e - 1) * x ^ e < c := by omega
    -- lower bound y > 3 x^2
    have hy_gt : 3 * x ^ 2 < y := by
      by_contra hnot
      have hy_le : y ≤ 3 * x ^ 2 := by omega
      have hmul := Nat.mul_le_mul_left (3 * x) hy_le
      have hu_le : u ≤ 9 * x ^ 3 := by
        calc u = 3 * x * y := huxyz.symm
          _ ≤ (3 * x) * (3 * x ^ 2) := hmul
          _ = 9 * x ^ 3 := by ring
      have hu_pow_le : u ^ e ≤ 3 ^ (2 * e) * x ^ (3 * e) := by
        calc u ^ e ≤ (9 * x ^ 3) ^ e := Nat.pow_le_pow_left hu_le e
          _ = 3 ^ (2 * e) * x ^ (3 * e) := by
            rw [show (9 : ℕ) = 3 ^ 2 by norm_num, mul_pow, pow_mul, pow_mul]
      have hcube_gt : (3 ^ (e - 1) * x ^ e) ^ 3 < c ^ 3 :=
        Nat.pow_lt_pow_left hA_lt (by norm_num : 3 ≠ 0)
      have hA3 : (3 ^ (e - 1) * x ^ e) ^ 3 = 3 ^ (3 * e - 3) * x ^ (3 * e) := by
        simp only [mul_pow, ← pow_mul]
        rw [show (e - 1) * 3 = 3 * e - 3 by omega, show e * 3 = 3 * e by omega]
      rw [hA3] at hcube_gt
      have hp3 := Aux.pow3_ineq e hge5
      have hxpow_pos : 0 < x ^ (3 * e) := pow_pos hxpos _
      have hmul3 := Nat.mul_lt_mul_of_pos_right hp3 hxpow_pos
      have hxp1 : 1 ≤ x ^ (3 * e) := by omega
      have hbig : 3 ^ (2 * e) * x ^ (3 * e) + 1 < 3 ^ (3 * e - 3) * x ^ (3 * e) := by
        calc 3 ^ (2 * e) * x ^ (3 * e) + 1 ≤ 3 ^ (2 * e) * x ^ (3 * e) + x ^ (3 * e) := by omega
          _ = (3 ^ (2 * e) + 1) * x ^ (3 * e) := by ring
          _ < 3 ^ (3 * e - 3) * x ^ (3 * e) := hmul3
      have hlt : u ^ e + 1 < c ^ 3 :=
        lt_of_le_of_lt (Nat.add_le_add_right hu_pow_le 1) (lt_trans hbig hcube_gt)
      rw [hEq] at hlt
      omega
    -- upper bound y < 9 x^2
    have hy_lt : y < 9 * x ^ 2 := by
      by_contra hnot
      have hy_ge : 9 * x ^ 2 ≤ y := by omega
      have hbase_ge : 27 * x ^ 3 ≤ u := by
        calc 27 * x ^ 3 = 3 * x * (9 * x ^ 2) := by ring
          _ ≤ 3 * x * y := Nat.mul_le_mul_left (3 * x) hy_ge
          _ = u := huxyz
      have hupow_ge : (27 * x ^ 3) ^ e ≤ u ^ e := Nat.pow_le_pow_left hbase_ge e
      have hA2 : 1 ≤ 3 ^ (e - 1) * x ^ e := by omega
      have hc_le2 : c ≤ 2 * (3 ^ (e - 1) * x ^ e) := by omega
      have h3A : 3 * (3 ^ (e - 1) * x ^ e) = 3 ^ e * x ^ e := Aux.three_mul_pow e x he1
      have hc_lt : c < 3 ^ e * x ^ e := by
        rw [← h3A]
        omega
      have hc3_lt : c ^ 3 < (3 ^ e * x ^ e) ^ 3 :=
        Nat.pow_lt_pow_left hc_lt (by norm_num : 3 ≠ 0)
      have heqB : (3 ^ e * x ^ e) ^ 3 = (27 * x ^ 3) ^ e := Aux.B27 e x
      rw [heqB] at hc3_lt
      have hlt : c ^ 3 < u ^ e := lt_of_lt_of_le hc3_lt hupow_ge
      rw [hEq] at hlt
      omega
    have hxy_le : x * y ≤ 400 := by
      nlinarith [huxyz, hhi]
    have hxy_gt : 300 < x * y := by
      nlinarith [huxyz, hlo]
    have h3x3_lt : 3 * x ^ 3 < x * y := by
      have hm := Nat.mul_lt_mul_of_pos_left hy_gt hxpos
      calc 3 * x ^ 3 = x * (3 * x ^ 2) := by ring
        _ < x * y := hm
    have hx_le5 : x ≤ 5 := by
      by_contra hnot
      have hx6 : 6 ≤ x := by omega
      have hx3 : 6 ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left hx6 3
      have h6 : (6 : ℕ) ^ 3 = 216 := by norm_num
      omega
    have hc3_le : c ^ 3 ≤ 1200 ^ e + 1 := by
      rw [hEq]
      exact Nat.add_le_add_right (Nat.pow_le_pow_left hhi e) 1
    have hx_le4 : x ≤ 4 := by
      by_contra hnot
      have hx5 : 5 ≤ x := by omega
      have hcube_gt : (3 ^ (e - 1) * x ^ e) ^ 3 < c ^ 3 :=
        Nat.pow_lt_pow_left hA_lt (by norm_num : 3 ≠ 0)
      have hxA : 27 * (3 ^ (e - 1) * x ^ e) ^ 3 = (27 * x ^ 3) ^ e := Aux.A27 e x he1
      have hx3ge : 5 ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left hx5 3
      have h27x3 : 3375 ≤ 27 * x ^ 3 := by
        calc 3375 = 27 * 5 ^ 3 := by norm_num
          _ ≤ 27 * x ^ 3 := Nat.mul_le_mul_left 27 hx3ge
      have h3375 : 3375 ^ e ≤ (27 * x ^ 3) ^ e := Nat.pow_le_pow_left h27x3 e
      have hgt : 3375 ^ e < 27 * c ^ 3 := by
        calc 3375 ^ e ≤ (27 * x ^ 3) ^ e := h3375
          _ = 27 * (3 ^ (e - 1) * x ^ e) ^ 3 := hxA.symm
          _ < 27 * c ^ 3 := Nat.mul_lt_mul_of_pos_left hcube_gt (by norm_num)
      have hcu : 27 * c ^ 3 ≤ 27 * 1200 ^ e + 27 := by
        calc 27 * c ^ 3 ≤ 27 * (1200 ^ e + 1) := Nat.mul_le_mul_left 27 hc3_le
          _ = 27 * 1200 ^ e + 27 := by ring
      have hbig := Aux.big3375 e hge5
      omega
    have hx_ge4 : 4 ≤ x := by
      by_contra hnot
      have hx_le3 : x ≤ 3 := by omega
      have hm := Nat.mul_lt_mul_of_pos_left hy_lt hxpos
      have hxy_lt : x * y < 9 * x ^ 3 := by
        calc x * y < x * (9 * x ^ 2) := hm
          _ = 9 * x ^ 3 := by ring
      have hx3le : x ^ 3 ≤ 27 := by
        calc x ^ 3 ≤ 3 ^ 3 := Nat.pow_le_pow_left hx_le3 3
          _ = 27 := by norm_num
      have h9le : 9 * x ^ 3 ≤ 9 * 27 := Nat.mul_le_mul_left 9 hx3le
      omega
    have hx4 : x = 4 := by omega
    subst x
    have huy : u = 12 * y := by
      simpa using huxyz.symm
    have hy_ge76 : 76 ≤ y := by
      have h : 900 < 12 * y := by rw [← huy]; exact hlo
      omega
    have hy_le100 : y ≤ 100 := by
      have h : 12 * y ≤ 1200 := by rw [← huy]; exact hhi
      omega
    have hy_mod6 : y % 6 = 1 := by
      apply Aux.y_mod6
      intro r hr hry
      have := hprimey r hr hry
      simpa using this
    have hy_cases : y = 79 ∨ y = 85 ∨ y = 91 ∨ y = 97 := by
      have h1 := hy_ge76
      have h2 := hy_le100
      have h3 := hy_mod6
      interval_cases y <;> first
        | (left; rfl)
        | (right; left; rfl)
        | (right; right; left; rfl)
        | (right; right; right; rfl)
        | (omega)
    have hy_cases3 : y = 79 ∨ y = 91 ∨ y = 97 := by
      rcases hy_cases with h | h | h | h
      · left; exact h
      · exfalso
        have h5 := hprimey 5 (by norm_num) (by rw [h]; norm_num)
        have hval : (5 : ℕ) % (2 * 3) = 5 := by norm_num
        rw [hval] at h5
        omega
      · right; left; exact h
      · right; right; exact h
    have he_lt11 : e < 11 := by
      by_contra hnot
      have he11 : 11 ≤ e := by omega
      have hcube_gt : (3 ^ (e - 1) * 4 ^ e) ^ 3 < c ^ 3 :=
        Nat.pow_lt_pow_left hA_lt (by norm_num : 3 ≠ 0)
      have hxA : 27 * (3 ^ (e - 1) * 4 ^ e) ^ 3 = (27 * 4 ^ 3) ^ e := Aux.A27 e 4 he1
      have h17 : (27 : ℕ) * 4 ^ 3 = 1728 := by norm_num
      have hgt : 1728 ^ e < 27 * c ^ 3 := by
        calc 1728 ^ e = (27 * 4 ^ 3) ^ e := by rw [h17]
          _ = 27 * (3 ^ (e - 1) * 4 ^ e) ^ 3 := hxA.symm
          _ < 27 * c ^ 3 := Nat.mul_lt_mul_of_pos_left hcube_gt (by norm_num)
      have hcu : 27 * c ^ 3 ≤ 27 * 1200 ^ e + 27 := by
        calc 27 * c ^ 3 ≤ 27 * (1200 ^ e + 1) := Nat.mul_le_mul_left 27 hc3_le
          _ = 27 * 1200 ^ e + 27 := by ring
      have hbig := Aux.big1728 e he11
      omega
    have he_cases : e = 5 ∨ e = 7 := by
      have h1 := hge5
      have h2 := he_lt11
      interval_cases e <;> first
        | (left; rfl)
        | (right; rfl)
        | (norm_num at hpe)
    rcases hy_cases3 with rfl | rfl | rfl <;> rcases he_cases with rfl | rfl
    all_goals
      norm_num at huxyz hceq
      subst u
      have hc : c = (c - 1) + 1 := by omega
      rw [hc, hceq] at hEq
      norm_num at hEq
  · have hz5 : 5 ≤ z := by
      rcases hodz with ⟨t, ht⟩
      have := hpz.two_le
      omega
    by_cases hz5eq : z = 5
    · subst z
      -- prove e < 11
      have he_lt11 : e < 11 := by
        by_contra hnot
        have he11 : 11 ≤ e := by omega
        have hc_gt : 5 ^ (e - 1) < c := by
          have h := hcle
          -- hcle: 5^(e-1)+1 ≤ c
          omega
        have hcube_gt : (5 ^ (e - 1)) ^ 5 < c ^ 5 :=
          Nat.pow_lt_pow_left hc_gt (by norm_num : 5 ≠ 0)
        have h5pow : (5 ^ (e - 1)) ^ 5 = 5 ^ (5 * (e - 1)) := by
          rw [show 5 * (e - 1) = (e - 1) * 5 by omega, ← pow_mul]
        rw [h5pow] at hcube_gt
        have hle : c ^ 5 ≤ 1200 ^ e + 1 := by
          rw [hEq]
          exact Nat.add_le_add_right (Nat.pow_le_pow_left hhi e) 1
        have hbig : 1200 ^ e + 1 < 5 ^ (5 * (e - 1)) := by
          have h := Aux.big5 (e - 11)
          have h1 : e - 11 + 11 = e := by omega
          have h2 : 5 * ((e - 11) + 10) = 5 * (e - 1) := by omega
          rw [h1, h2] at h
          exact h
        omega
      have he_ge7 : 7 ≤ e := by
        rcases hode with ⟨t, ht⟩
        omega
      have he7 : e = 7 := by
        have h1 := he_ge7
        have h2 := he_lt11
        interval_cases e <;> first
          | rfl
          | (norm_num at hpe)
      subst e
      -- now z = 5, e = 7
      have hc_eqA : c = 5 ^ 6 * x ^ 7 + 1 := by
        have h1 : 7 - 1 = 6 := by norm_num
        rw [h1] at hceq
        omega
      have hA_lt : 5 ^ 6 * x ^ 7 < c := by omega
      -- x <= 1
      have hx_le1 : x ≤ 1 := by
        by_contra hnot
        have hx2 : 2 ≤ x := by omega
        have hcube_gt : (5 ^ 6 * x ^ 7) ^ 5 < c ^ 5 :=
          Nat.pow_lt_pow_left hA_lt (by norm_num : 5 ≠ 0)
        have hx7 : 2 ^ 7 ≤ x ^ 7 := Nat.pow_le_pow_left hx2 7
        have hbase : 5 ^ 6 * 2 ^ 7 ≤ 5 ^ 6 * x ^ 7 := Nat.mul_le_mul_left _ hx7
        have hpow_ge : (5 ^ 6 * 2 ^ 7) ^ 5 ≤ (5 ^ 6 * x ^ 7) ^ 5 :=
          Nat.pow_le_pow_left hbase 5
        have hle : c ^ 5 ≤ 1200 ^ 7 + 1 := by
          rw [hEq]
          exact Nat.add_le_add_right (Nat.pow_le_pow_left hhi 7) 1
        have hbig : 1200 ^ 7 + 1 < (5 ^ 6 * 2 ^ 7) ^ 5 := by norm_num
        omega
      have hx_eq1 : x = 1 := by omega
      subst x
      have hcval : c = 15626 := by
        norm_num at hceq
        omega
      have huy5 : u = 5 * y := by
        simpa using huxyz.symm
      have hEq5 : (5 * y) ^ 7 + 1 = 15626 ^ 5 := by
        rw [hcval, huy5] at hEq
        exact hEq.symm
      -- y bounds
      have hy_ge181 : 181 ≤ y := by
        have h : 900 < 5 * y := by rw [← huy5]; exact hlo
        omega
      have hy_le197 : y ≤ 197 := by
        by_contra hnot
        have hy198 : 198 ≤ y := by omega
        have h5y : 990 ≤ 5 * y := by omega
        have h7 : 990 ^ 7 ≤ (5 * y) ^ 7 := Nat.pow_le_pow_left h5y 7
        have hbig : 15626 ^ 5 < 990 ^ 7 := by norm_num
        omega
      -- parity gives u % 16 = 15
      have hodd_u : Odd u := by
        rcases hody with ⟨t, ht⟩
        refine ⟨5 * t + 2, ?_⟩
        rw [huy5, ht]
        ring
      have h2u_not : ¬ 2 ∣ u := by
        intro h2u
        rcases hodd_u with ⟨t, ht⟩
        rcases h2u with ⟨s, hs⟩
        omega
      rcases hpar with ⟨h2u, _⟩ | ⟨_, h2c⟩
      · exact h2u_not h2u
      have hmod16 : u % 16 = 15 := by
        have h := (hpar3 h2c).2 (by omega : 5 ≤ 5)
        exact h
      rw [huy5] at hmod16
      have hy195 : y = 195 := by
        have h1 := hy_ge181
        have h2 := hy_le197
        have h3 := hmod16
        omega
      subst y
      exact hndivy (by norm_num : 5 ∣ 195)
    · have hz7 : 7 ≤ z := by
        rcases hodz with ⟨t, ht⟩
        omega
      have he11 : 11 ≤ e := by
        have h : 7 < e := by omega
        by_contra hnot
        have he10 : e ≤ 10 := by omega
        have hge8 : 8 ≤ e := by omega
        interval_cases e <;> norm_num at hpe
      have hc_gt : z ^ (e - 1) < c := by
        have h := hcle
        omega
      have hcube_gt : (z ^ (e - 1)) ^ z < c ^ z :=
        Nat.pow_lt_pow_left hc_gt (by omega : z ≠ 0)
      have hzpz : (z ^ (e - 1)) ^ z = (z ^ z) ^ (e - 1) := by
        conv_lhs => rw [← pow_mul]
        conv_rhs => rw [← pow_mul]
        congr 1
        ring
      rw [hzpz] at hcube_gt
      have hzpow_ge : (7 : ℕ) ^ 7 ≤ z ^ z := by
        calc (7 : ℕ) ^ 7 ≤ 7 ^ z := Nat.pow_le_pow_right (by norm_num) hz7
          _ ≤ z ^ z := Nat.pow_le_pow_left hz7 z
      have hzz_ge : (7 ^ 7) ^ (e - 1) ≤ (z ^ z) ^ (e - 1) :=
        Nat.pow_le_pow_left hzpow_ge (e - 1)
      have h7eq : (7 ^ 7) ^ (e - 1) = 7 ^ (7 * (e - 1)) := by
        rw [← pow_mul]
      rw [h7eq] at hzz_ge
      have hbig : 1200 ^ e + 1 < 7 ^ (7 * (e - 1)) := by
        have h := Aux.big7 (e - 11)
        have h1 : e - 11 + 11 = e := by omega
        have h2 : 7 * ((e - 11) + 10) = 7 * (e - 1) := by omega
        rw [h1, h2] at h
        exact h
      have hle : c ^ z ≤ 1200 ^ e + 1 := by
        rw [hEq]
        exact Nat.add_le_add_right (Nat.pow_le_pow_left hhi e) 1
      omega
