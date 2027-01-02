import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib
/-!
Assume the quotient equals t^k, so c=s*t satisfies c^k=a^k+b^k.  The lower
bound k*b^(k-1) <= a^k bounds b < 5000, and LTE applied to c^k-b^k=a^k or
c^k-a^k=b^k forces k^(k-1) to divide c-b <= a or c-a <= b, hence k=5.
Then s in {4,5,6}; s=5 or 6 contradicts the hypotheses, and s=4 gives
b <= 123 with a^5 < a^5+b^5 < (a+1)^5, impossible.
-/

namespace Aux

lemma sub_le_of_pow_eq {x y z p : ℕ} (hp : p ≠ 0) (hyz : y ≤ z)
    (heq : z ^ p = x ^ p + y ^ p) : z - y ≤ x := by
  have h := pow_add_pow_le (R := ℕ) (x := z - y) (y := y) (n := p)
    (Nat.zero_le _) (Nat.zero_le _) hp
  have h2 : (z - y + y) ^ p = z ^ p := by rw [Nat.sub_add_cancel hyz]
  rw [h2] at h
  have hsub : z ^ p - y ^ p = x ^ p := by omega
  by_contra hnot
  have hxlt : x < z - y := by omega
  have hpowlt : x ^ p < (z - y) ^ p := Nat.pow_lt_pow_left hxlt hp
  omega

lemma mul_pow_le_sub {b c k : ℕ} (hk1 : 1 ≤ k) (hbc : b < c) :
    k * b ^ (k - 1) ≤ c ^ k - b ^ k := by
  have hb_le : b ≤ c := le_of_lt hbc
  have h := pow_add_mul_le_add_pow (R := ℕ) (a := b) (b := c - b)
    (Nat.zero_le _) (by omega) k
  have h2 : (b + (c - b)) ^ k = c ^ k := by rw [Nat.add_sub_cancel' hb_le]
  rw [h2] at h
  have hcb : 1 ≤ c - b := by omega
  have h3 : k * b ^ (k - 1) ≤ k * b ^ (k - 1) * (c - b) := by
    calc k * b ^ (k - 1) = k * b ^ (k - 1) * 1 := by ring
      _ ≤ k * b ^ (k - 1) * (c - b) := Nat.mul_le_mul_left _ hcb
  calc k * b ^ (k - 1) ≤ k * b ^ (k - 1) * (c - b) := h3
    _ ≤ c ^ k - b ^ k := Nat.le_sub_of_add_le' h

lemma pow1200_lt {k : ℕ} (hk : 5 ≤ k) : 1200 ^ k < 5 * 5000 ^ (k - 1) := by
  have hk1 : 1 ≤ k := by omega
  have hkm4 : 4 ≤ k - 1 := by omega
  have h4pow : (4 : ℕ) ^ 4 ≤ 4 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) hkm4
  have h1280 : 1200 < 5 * 4 ^ (k - 1) := by
    have hconst : (5 : ℕ) * 4 ^ 4 = 1280 := by norm_num
    have hle := Nat.mul_le_mul_left 5 h4pow
    omega
  have hbase : 4 * 1200 ≤ 5000 := by norm_num
  have h5000 : (4 * 1200) ^ (k - 1) ≤ 5000 ^ (k - 1) := Nat.pow_le_pow_left hbase _
  have hpos : 0 < 1200 ^ (k - 1) := pow_pos (by norm_num) _
  have hsplit : 1200 ^ k = 1200 * 1200 ^ (k - 1) := by
    have hh := pow_succ' 1200 (k - 1)
    rwa [Nat.sub_add_cancel hk1] at hh
  calc
    1200 ^ k = 1200 * 1200 ^ (k - 1) := hsplit
    _ < (5 * 4 ^ (k - 1)) * 1200 ^ (k - 1) :=
        Nat.mul_lt_mul_of_pos_right h1280 hpos
    _ = 5 * (4 * 1200) ^ (k - 1) := by rw [mul_pow]; ring
    _ ≤ 5 * 5000 ^ (k - 1) := Nat.mul_le_mul_left 5 h5000

lemma lte_div_sub {p x y z : ℕ} (hp : p.Prime) (hpo : Odd p)
    (hx : 0 < x) (heq : z ^ p = x ^ p + y ^ p)
    (hpx : p ∣ x) (hpy : ¬ p ∣ y) :
    p ^ (p - 1) ∣ z - y := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  have hp0 : p ≠ 0 := hp.ne_zero
  have hxpow : 0 < x ^ p := pow_pos hx p
  have hzgt : y < z := by
    by_contra hle
    have hzy : z ≤ y := by omega
    have hpowle : z ^ p ≤ y ^ p := Nat.pow_le_pow_left hzy p
    omega
  have hsubeq : z ^ p - y ^ p = x ^ p := by omega
  have hnotpz : ¬ p ∣ z := by
    intro hpz
    have hx0 : (x : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff x p).mpr hpx
    have hz0 : (z : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff z p).mpr hpz
    have hcast := congrArg (fun n : ℕ => (n : ZMod p)) heq
    simp only [Nat.cast_add, Nat.cast_pow] at hcast
    rw [hx0, hz0] at hcast
    have hy0 : (y : ZMod p) = 0 := by simpa using hcast.symm
    exact hpy ((ZMod.natCast_eq_zero_iff y p).mp hy0)
  have hzmod : (z : ZMod p) = (y : ZMod p) := by
    have hpoweq : (z : ZMod p) ^ p = (y : ZMod p) ^ p := by
      have hcast := congrArg (fun n : ℕ => (n : ZMod p)) heq
      have hx0 : (x : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff x p).mpr hpx
      simp only [Nat.cast_add, Nat.cast_pow] at hcast
      rw [hcast, hx0]
      simp
    simpa using hpoweq
  have hzydvd : p ∣ z - y := by
    have hmod : z ≡ y [MOD p] := (ZMod.natCast_eq_natCast_iff z y p).mp hzmod
    exact hmod.symm.dvd'
  have hpval := padicValNat.pow_sub_pow (p := p) (hp1 := hpo) (x := z) (y := y)
    hzgt hzydvd hnotpz (n := p) (by omega)
  have hval2 : padicValNat p (z ^ p - y ^ p) = padicValNat p (z - y) + 1 := by
    rw [hpval, padicValNat_self]
  have hleft_ge : p ≤ padicValNat p (z ^ p - y ^ p) := by
    rw [hsubeq, padicValNat.pow]
    have hx1 : 1 ≤ padicValNat p x := by
      have hpowdvd : p ^ 1 ∣ x := by simpa using hpx
      exact (padicValNat_dvd_iff_le (p := p) (a := x) (n := 1) (ne_of_gt hx)).mp hpowdvd
    have := Nat.mul_le_mul_left p hx1
    simpa using this
  have hval_d : p - 1 ≤ padicValNat p (z - y) := by omega
  have hne : z - y ≠ 0 := by omega
  exact (padicValNat_dvd_iff_le (p := p) (a := z - y) (n := p - 1) hne).mpr hval_d

end Aux

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro a b k r s t h900 ha1200 ha hb hab hk hko hk7 hk3 hop hkn hs hrk ht2 hkab
  subst r
  intro heq
  have hk2 : 2 ≤ k := hk.two_le
  have hk5 : 5 ≤ k := by
    rcases hko with ⟨m, hm⟩
    omega
  have hk0 : k ≠ 0 := by omega
  have hsum_dvd : a + b ∣ a ^ k + b ^ k := hko.nat_add_dvd_pow_add_pow (x := a) (y := b)
  have hmul : (a + b) * t ^ k = a ^ k + b ^ k := by
    have h := Nat.mul_div_cancel' hsum_dvd
    rw [heq] at h
    exact h
  let c : ℕ := s * t
  have hck : c ^ k = a ^ k + b ^ k := by
    dsimp [c]
    rw [mul_pow, ← hs, hmul]
  have hac : a < c := by
    have hbpow : 0 < b ^ k := pow_pos hb k
    have hlt : a ^ k < c ^ k := by rw [hck]; omega
    by_contra hnot
    have hca : c ≤ a := by omega
    have hle := Nat.pow_le_pow_left hca k
    omega
  have hbc : b < c := by
    have hapow : 0 < a ^ k := pow_pos ha k
    have hlt : b ^ k < c ^ k := by rw [hck]; omega
    by_contra hnot
    have hcb : c ≤ b := by omega
    have hle := Nat.pow_le_pow_left hcb k
    omega
  have hcble_a : c - b ≤ a := Aux.sub_le_of_pow_eq hk0 (le_of_lt hbc) hck
  have hcale_b : c - a ≤ b := by
    have hcomm : c ^ k = b ^ k + a ^ k := by rw [hck, Nat.add_comm]
    exact Aux.sub_le_of_pow_eq hk0 (le_of_lt hac) hcomm
  have hkb : k * b ^ (k - 1) ≤ a ^ k := by
    have h := Aux.mul_pow_le_sub (b := b) (c := c) (k := k) (by omega) hbc
    have hdiff : c ^ k - b ^ k = a ^ k := by omega
    omega
  have hb_lt5000 : b < 5000 := by
    by_contra hnot
    have hbge : 5000 ≤ b := by omega
    have h2 : a ^ k ≤ 1200 ^ k := Nat.pow_le_pow_left ha1200 k
    have h3 : 1200 ^ k < 5 * 5000 ^ (k - 1) := Aux.pow1200_lt hk5
    have hpowb : 5000 ^ (k - 1) ≤ b ^ (k - 1) := Nat.pow_le_pow_left hbge _
    have h4 : 5 * 5000 ^ (k - 1) ≤ k * 5000 ^ (k - 1) :=
      Nat.mul_le_mul_right _ hk5
    have h5 : k * 5000 ^ (k - 1) ≤ k * b ^ (k - 1) := Nat.mul_le_mul_left k hpowb
    omega
  have hsum_lt : a + b < 6200 := by omega
  have hk9 : k ≠ 9 := by
    intro hk9eq
    subst k
    norm_num at hk
  have hk_eq5 : k = 5 := by
    rcases (Nat.Prime.dvd_mul hk).mp hkab with hka | hkbdiv
    · have hkbn : ¬ k ∣ b := by
        intro hkb'
        exact hkn (dvd_add hka hkb')
      have hdvd := Aux.lte_div_sub hk hko ha hck hka hkbn
      have hcbpos : 0 < c - b := by omega
      have hle1 : k ^ (k - 1) ≤ c - b := Nat.le_of_dvd hcbpos hdvd
      have hle2 : c - b ≤ 1200 := by omega
      by_contra hkne5
      have hk11 : 11 ≤ k := by
        rcases hko with ⟨m, hm⟩
        omega
      have hpowge : (11 : ℕ) ^ 10 ≤ k ^ (k - 1) := by
        calc (11 : ℕ) ^ 10 ≤ 11 ^ (k - 1) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
          _ ≤ k ^ (k - 1) := Nat.pow_le_pow_left hk11 _
      have hnum : (11 : ℕ) ^ 10 = 25937424601 := by norm_num
      omega
    · have hkan : ¬ k ∣ a := by
        intro hka'
        exact hkn (dvd_add hka' hkbdiv)
      have hckcomm : c ^ k = b ^ k + a ^ k := by rw [hck, Nat.add_comm]
      have hdvd := Aux.lte_div_sub hk hko hb hckcomm hkbdiv hkan
      have hcapos : 0 < c - a := by omega
      have hle1 : k ^ (k - 1) ≤ c - a := Nat.le_of_dvd hcapos hdvd
      have hle2 : c - a ≤ b := hcale_b
      by_contra hkne5
      have hk11 : 11 ≤ k := by
        rcases hko with ⟨m, hm⟩
        omega
      have hpowge : (11 : ℕ) ^ 10 ≤ k ^ (k - 1) := by
        calc (11 : ℕ) ^ 10 ≤ 11 ^ (k - 1) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
          _ ≤ k ^ (k - 1) := Nat.pow_le_pow_left hk11 _
      have hnum : (11 : ℕ) ^ 10 = 25937424601 := by norm_num
      omega
  subst k
  have hs_ge4 : 4 ≤ s := by
    by_contra hnot
    have hsle3 : s ≤ 3 := by omega
    have hpowle : s ^ 5 ≤ 3 ^ 5 := Nat.pow_le_pow_left hsle3 5
    norm_num at hpowle
    omega
  have hs_le6 : s ≤ 6 := by
    by_contra hnot
    have hsge7 : 7 ≤ s := by omega
    have hpowge : 7 ^ 5 ≤ s ^ 5 := Nat.pow_le_pow_left hsge7 5
    norm_num at hpowge
    omega
  interval_cases s
  · -- s = 4
    have hsum : a + b = 1024 := by norm_num at hs ⊢; omega
    have hble123 : b ≤ 123 := by omega
    have hb5_lt : b ^ 5 < (a + 1) ^ 5 - a ^ 5 := by
      have h1 : b ^ 5 ≤ 123 ^ 5 := Nat.pow_le_pow_left hble123 5
      have h2 : 123 ^ 5 < 901 ^ 4 := by norm_num
      have h3 : 901 ^ 4 ≤ a ^ 4 := Nat.pow_le_pow_left (by omega : 901 ≤ a) 4
      have h4 : a ^ 4 ≤ (a + 1) ^ 5 - a ^ 5 := by
        have hle : a ^ 5 ≤ (a + 1) ^ 5 := Nat.pow_le_pow_left (Nat.le_succ a) 5
        have hbin : (a + 1) ^ 5 = a ^ 5 + (5 * a ^ 4 + 10 * a ^ 3 + 10 * a ^ 2 + 5 * a + 1) := by
          ring
        omega
      omega
    have hc5_lt : c ^ 5 < (a + 1) ^ 5 := by
      rw [hck]
      omega
    have hc_lt : c < a + 1 := by
      by_contra hnot
      have hle : a + 1 ≤ c := by omega
      have hpowle := Nat.pow_le_pow_left hle 5
      omega
    omega
  · -- s = 5
    have h5dvd : 5 ∣ a + b := by
      rw [hs]
      exact dvd_pow_self 5 (by norm_num : 5 ≠ 0)
    exact hkn h5dvd
  · -- s = 6
    norm_num at hs
    omega
