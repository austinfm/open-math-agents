import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! The bounds force z in {3,5} and x, y <= 25. Over that finite box the side
conditions leave only (z,x,y) = (3,1,13), (3,2,7), (3,3,7), i.e. u = 39, 42, 63.
The geometric-sum identity gives c^z = 1 + u^e; for each of the three cases a
simple power inequality contradicts it, so no tuple meets all conditions. -/

namespace Aux

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem classify :
    ∀ z : Fin 6, ∀ x : Fin 26, ∀ y : Fin 26,
    z.val.Prime → Odd z.val → 0 < x.val → 2 * z.val + 1 ≤ y.val →
    Odd y.val → ¬ z.val ∣ y.val → x.val.Coprime y.val →
    z.val * x.val * y.val ≤ 75 →
    (∀ r : Fin 26, r.val.Prime → r.val ∣ y.val → r.val % (2 * z.val) = 1) →
    (Odd x.val → z.val * x.val * y.val % 8 = 7 ∧
      (5 ≤ z.val → z.val * x.val * y.val % 16 = 15)) →
    (z.val = 3 ∧ x.val = 1 ∧ y.val = 13) ∨
    (z.val = 3 ∧ x.val = 2 ∧ y.val = 7) ∨
    (z.val = 3 ∧ x.val = 3 ∧ y.val = 7) := by
  decide +kernel

private lemma bound1 {c e : ℕ} (he5 : 5 ≤ e) (hcpos : 1 ≤ c)
    (hc : c - 1 = 3 ^ (e - 1)) :
    c ^ 3 < 39 ^ e := by
  have hApos : 0 < 3 ^ (e - 1) := pow_pos (by norm_num) _
  have hc_le : c ≤ 2 * 3 ^ (e - 1) := by omega
  have hc3 : c ^ 3 ≤ (2 * 3 ^ (e - 1)) ^ 3 := Nat.pow_le_pow_left hc_le 3
  have hbase : (2 * 3 ^ (e - 1)) ^ 3 = 8 * 27 ^ (e - 1) := by
    rw [mul_pow]
    have h : (3 ^ (e - 1)) ^ 3 = 27 ^ (e - 1) := by
      rw [← pow_mul]
      have hexp : (e - 1) * 3 = 3 * (e - 1) := by omega
      rw [hexp, pow_mul]
      norm_num
    rw [h]
    norm_num
  have h27 : 8 * 27 ^ (e - 1) ≤ 27 ^ e := by
    have hpow : 27 ^ e = 27 * 27 ^ (e - 1) := by
      calc 27 ^ e = 27 ^ ((e - 1) + 1) := by rw [show (e - 1) + 1 = e by omega]
        _ = 27 ^ (e - 1) * 27 := by rw [pow_succ]
        _ = 27 * 27 ^ (e - 1) := by rw [mul_comm]
    rw [hpow]
    exact Nat.mul_le_mul_right _ (by norm_num)
  have hlt : 27 ^ e < 39 ^ e := Nat.pow_lt_pow_left (by norm_num) (by omega)
  exact lt_of_le_of_lt (le_trans hc3 (by rw [hbase]; exact h27)) hlt

private lemma bound2 {c e : ℕ} (he5 : 5 ≤ e) (hcpos : 1 ≤ c)
    (hc : c - 1 = 3 ^ (e - 1) * 2 ^ e) :
    42 ^ e + 1 < c ^ 3 := by
  let A := 3 ^ (e - 1) * 2 ^ e
  have hA27 : 27 * A ^ 3 = 216 ^ e := by
    dsimp [A]
    have h23 : (3 ^ (e - 1) * 2 ^ e) ^ 3 =
        (3 ^ (e - 1)) ^ 3 * (2 ^ e) ^ 3 := mul_pow _ _ _
    have h31 : (3 ^ (e - 1)) ^ 3 = 3 ^ (3 * (e - 1)) := by
      rw [← pow_mul]
      congr 1
      omega
    have h23e : (2 ^ e) ^ 3 = 2 ^ (3 * e) := by
      rw [← pow_mul]
      congr 1
      omega
    rw [h23, h31, h23e]
    have h1 : 27 = 3 ^ 3 := by norm_num
    have he : 3 + 3 * (e - 1) = 3 * e := by omega
    calc 27 * (3 ^ (3 * (e - 1)) * 2 ^ (3 * e))
        = 3 ^ 3 * (3 ^ (3 * (e - 1)) * 2 ^ (3 * e)) := by rw [h1]
      _ = (3 ^ 3 * 3 ^ (3 * (e - 1))) * 2 ^ (3 * e) := by ring
      _ = 3 ^ (3 + 3 * (e - 1)) * 2 ^ (3 * e) := by rw [← pow_add]
      _ = 3 ^ (3 * e) * 2 ^ (3 * e) := by rw [he]
      _ = (3 * 2) ^ (3 * e) := by rw [mul_pow]
      _ = 6 ^ (3 * e) := by norm_num
      _ = (6 ^ 3) ^ e := by rw [pow_mul]
      _ = 216 ^ e := by norm_num
  have hX1 : 1 ≤ 42 ^ e := by
    have := pow_pos (by norm_num : 0 < 42) e
    omega
  have hstep1 : 27 * (42 ^ e + 1) ≤ 54 * 42 ^ e := by
    calc 27 * (42 ^ e + 1) ≤ 27 * (42 ^ e + 42 ^ e) := by
          apply Nat.mul_le_mul_left
          omega
      _ = 54 * 42 ^ e := by ring
  have h1024 : 1024 ≤ 4 ^ e := by
    have h := Nat.pow_le_pow_right (by norm_num : 0 < 4) he5
    norm_num at h
    exact h
  have hstep2 : 54 * 42 ^ e ≤ 4 ^ e * 42 ^ e := by
    exact Nat.mul_le_mul_right _ (by omega)
  have h168 : 4 ^ e * 42 ^ e = 168 ^ e := by
    rw [← mul_pow]
    norm_num
  have hlt216 : 168 ^ e < 216 ^ e :=
    Nat.pow_lt_pow_left (by norm_num) (by omega)
  have hsmall : 27 * (42 ^ e + 1) < 216 ^ e := by
    refine lt_of_le_of_lt (le_trans hstep1 (le_trans hstep2 ?_)) hlt216
    rw [h168]
  have hA3 : 42 ^ e + 1 < A ^ 3 := by
    rw [← hA27] at hsmall
    omega
  have hAc : A < c := by omega
  have hltc : A ^ 3 < c ^ 3 := Nat.pow_lt_pow_left hAc (by norm_num)
  exact lt_trans hA3 hltc

private lemma bound3 {c e : ℕ} (he5 : 5 ≤ e) (hcpos : 1 ≤ c)
    (hc : c - 1 = 3 ^ (e - 1) * 3 ^ e) :
    63 ^ e + 1 < c ^ 3 := by
  let A := 3 ^ (e - 1) * 3 ^ e
  have hA27 : 27 * A ^ 3 = 729 ^ e := by
    dsimp [A]
    have h23 : (3 ^ (e - 1) * 3 ^ e) ^ 3 =
        (3 ^ (e - 1)) ^ 3 * (3 ^ e) ^ 3 := mul_pow _ _ _
    have h31 : (3 ^ (e - 1)) ^ 3 = 3 ^ (3 * (e - 1)) := by
      rw [← pow_mul]
      congr 1
      omega
    have h3e : (3 ^ e) ^ 3 = 3 ^ (3 * e) := by
      rw [← pow_mul]
      congr 1
      omega
    rw [h23, h31, h3e]
    have h1 : 27 = 3 ^ 3 := by norm_num
    calc 27 * (3 ^ (3 * (e - 1)) * 3 ^ (3 * e))
        = 3 ^ 3 * (3 ^ (3 * (e - 1)) * 3 ^ (3 * e)) := by rw [h1]
      _ = (3 ^ 3 * 3 ^ (3 * (e - 1))) * 3 ^ (3 * e) := by ring
      _ = 3 ^ (3 + 3 * (e - 1)) * 3 ^ (3 * e) := by rw [← pow_add]
      _ = 3 ^ ((3 + 3 * (e - 1)) + 3 * e) := by rw [← pow_add]
      _ = 3 ^ (6 * e) := by congr 1; omega
      _ = (3 ^ 6) ^ e := by rw [pow_mul]
      _ = 729 ^ e := by norm_num
  have hX1 : 1 ≤ 63 ^ e := by
    have := pow_pos (by norm_num : 0 < 63) e
    omega
  have hstep1 : 27 * (63 ^ e + 1) ≤ 54 * 63 ^ e := by
    calc 27 * (63 ^ e + 1) ≤ 27 * (63 ^ e + 63 ^ e) := by
          apply Nat.mul_le_mul_left
          omega
      _ = 54 * 63 ^ e := by ring
  have h1024 : 1024 ≤ 4 ^ e := by
    have h := Nat.pow_le_pow_right (by norm_num : 0 < 4) he5
    norm_num at h
    exact h
  have hstep2 : 54 * 63 ^ e ≤ 4 ^ e * 63 ^ e := by
    exact Nat.mul_le_mul_right _ (by omega)
  have h252 : 4 ^ e * 63 ^ e = 252 ^ e := by
    rw [← mul_pow]
    norm_num
  have hlt729 : 252 ^ e < 729 ^ e :=
    Nat.pow_lt_pow_left (by norm_num) (by omega)
  have hsmall : 27 * (63 ^ e + 1) < 729 ^ e := by
    refine lt_of_le_of_lt (le_trans hstep1 (le_trans hstep2 ?_)) hlt729
    rw [h252]
  have hA3 : 63 ^ e + 1 < A ^ 3 := by
    rw [← hA27] at hsmall
    omega
  have hAc : A < c := by omega
  have hltc : A ^ 3 < c ^ 3 := Nat.pow_lt_pow_left hAc (by norm_num)
  exact lt_trans hA3 hltc

end Aux

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro u c e z x y hu h3u hc82 ep eodd zp zodd zlte he5 hcop
    hzu hx0 hyz hyodd hzndy hxcy hzxy hcge hc hsum hypr hpar h2c hmod
  exfalso
  have hcpos : 1 ≤ c := by omega
  have hz3 : 3 ≤ z := by
    have hz2 := zp.two_le
    have hz_ne2 : z ≠ 2 := by
      rintro rfl
      norm_num at zodd
    omega
  have hzy_le : z * y ≤ u := by
    have h := Nat.le_mul_of_pos_right (z * y) hx0
    calc z * y ≤ z * y * x := h
      _ = z * x * y := by ring
      _ = u := hzxy
  have hxy_le : z * x ≤ u := by
    have hypos : 0 < y := by omega
    have h := Nat.le_mul_of_pos_right (z * x) hypos
    calc z * x ≤ z * x * y := h
      _ = u := hzxy
  have hy25 : y ≤ 25 := by
    have h3y : 3 * y ≤ z * y := Nat.mul_le_mul_right y hz3
    omega
  have hx25 : x ≤ 25 := by
    have h3x : 3 * x ≤ z * x := Nat.mul_le_mul_right x hz3
    omega
  have hz5 : z ≤ 5 := by
    by_contra h
    push_neg at h
    have hz6 : 6 ≤ z := by omega
    have hzne6 : z ≠ 6 := by
      intro hz6'
      rw [hz6'] at zodd
      norm_num at zodd
    have hz7 : 7 ≤ z := by omega
    have h15 : 15 ≤ 2 * z + 1 := by omega
    have hbig : 7 * 15 ≤ z * (2 * z + 1) := Nat.mul_le_mul hz7 h15
    have hle75 : z * (2 * z + 1) ≤ 75 :=
      le_trans (Nat.mul_le_mul_left z hyz) (le_trans hzy_le hu)
    norm_num at hbig
    omega
  have hEq : c ^ z = 1 + u ^ e := by
    have hgeom := geom_sum_mul_add (c - 1) z
    rw [Nat.sub_add_cancel hcpos] at hgeom
    rw [hsum, hc] at hgeom
    have hpowz : z * z ^ (e - 1) = z ^ e := by
      calc z * z ^ (e - 1) = z ^ (e - 1) * z := by rw [mul_comm]
        _ = z ^ ((e - 1) + 1) := by rw [pow_succ]
        _ = z ^ e := by rw [show (e - 1) + 1 = e by omega]
    have hprod : (z * y ^ e) * (z ^ (e - 1) * x ^ e) = u ^ e := by
      calc (z * y ^ e) * (z ^ (e - 1) * x ^ e)
          = (z * z ^ (e - 1)) * (x ^ e * y ^ e) := by ring
        _ = z ^ e * (x * y) ^ e := by rw [hpowz, ← mul_pow]
        _ = (z * (x * y)) ^ e := by rw [← mul_pow]
        _ = (z * x * y) ^ e := by rw [mul_assoc]
        _ = u ^ e := by rw [hzxy]
    rw [hprod] at hgeom
    exact hgeom.symm.trans (Nat.add_comm _ _)
  have hmodx : Odd x → z * x * y % 8 = 7 ∧ (5 ≤ z → z * x * y % 16 = 15) := by
    intro hxo
    have hz_pow_odd : Odd (z ^ (e - 1)) := Odd.pow zodd
    have hx_pow_odd : Odd (x ^ e) := Odd.pow hxo
    have hmul_odd : Odd (z ^ (e - 1) * x ^ e) := Nat.odd_mul.mpr ⟨hz_pow_odd, hx_pow_odd⟩
    have hc_minus_odd : Odd (c - 1) := by
      rw [hc]
      exact hmul_odd
    have hc_even : Even c := by
      have hc_eq : c = (c - 1) + 1 := (Nat.sub_add_cancel hcpos).symm
      rw [hc_eq]
      exact hc_minus_odd.add_one
    have h2c' : 2 ∣ c := even_iff_two_dvd.mp hc_even
    have h := hmod h2c'
    rw [← hzxy] at h
    exact h
  have hclass := Aux.classify ⟨z, by omega⟩ ⟨x, by omega⟩ ⟨y, by omega⟩
    zp zodd hx0 hyz hyodd hzndy hxcy (by dsimp; omega)
    (fun r hr hd => hypr r.val hr hd) hmodx
  simp only [Fin.val_mk] at hclass
  rcases hclass with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have hu39 : u = 39 := by
      have h' : (3 * 1 * 13 : ℕ) = u := hzxy
      norm_num at h'
      omega
    have hc' : c - 1 = 3 ^ (e - 1) := by simpa using hc
    have hlt := Aux.bound1 he5 hcpos hc'
    rw [hu39] at hEq
    omega
  · have hu42 : u = 42 := by
      have h' : (3 * 2 * 7 : ℕ) = u := hzxy
      norm_num at h'
      omega
    have hc' : c - 1 = 3 ^ (e - 1) * 2 ^ e := by simpa using hc
    have hlt := Aux.bound2 he5 hcpos hc'
    rw [hu42] at hEq
    omega
  · have hu63 : u = 63 := by
      have h' : (3 * 3 * 7 : ℕ) = u := hzxy
      norm_num at h'
      omega
    have hc' : c - 1 = 3 ^ (e - 1) * 3 ^ e := by simpa using hc
    have hlt := Aux.bound3 he5 hcpos hc'
    rw [hu63] at hEq
    omega
