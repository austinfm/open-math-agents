import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Tactic

/-!
If a^p + b^p = c^p with a <= 75 and p an odd prime >= 5, convexity gives c - b <= a.
In the branch p | a this contradicts c - b = p^(p-1) u^p >= 625 > 75. In the branch not p | a,
c - b = u^p <= 75 and u odd force u = 1, so c = b + 1 and v = a. Also a = 1 is excluded by
strict convexity, and reduction modulo p gives p | v - 1, hence p | a - 1 and p <= 74.
The sum identity gives a^p = 1 mod b and a^p = 1 mod b + 1 (the second since p - 1 is even),
so b and b + 1 divide a^p - 1. Convexity gives p * b^(p-1) <= a^p <= 75^p, forcing b <= 147.
A kernel check over odd a in [3, 75], p in [5, 74] and b in [5, 147] shows no remaining case.
-/

namespace Aux

lemma add_pow_ge (x y n : ℕ) (hn : 1 ≤ n) : x ^ n + y ^ n ≤ (x + y) ^ n := by
  rw [add_pow]
  have hsub : ({0, n} : Finset ℕ) ⊆ Finset.range (n + 1) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact Finset.mem_range.mpr (by omega)
    · exact Finset.mem_range.mpr (by omega)
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun m => x ^ m * y ^ (n - m) * Nat.choose n m)
    (fun t _ _ => Nat.zero_le _)
  rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ n)] at hle
  simp only [Nat.choose_zero_right, Nat.choose_self, pow_zero, one_mul, Nat.sub_zero,
    Nat.sub_self, mul_one] at hle
  exact le_trans (by omega : x ^ n + y ^ n ≤ y ^ n + x ^ n) hle

lemma linear_pow_le (b d n : ℕ) (hn : 1 ≤ n) :
    n * b ^ (n - 1) * d ≤ (b + d) ^ n - b ^ n := by
  have hle : b ^ n + n * b ^ (n - 1) * d ≤ (d + b) ^ n := by
    rw [add_pow]
    have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (n + 1) := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact Finset.mem_range.mpr (by omega)
      · exact Finset.mem_range.mpr (by omega)
    have hle2 := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun m => d ^ m * b ^ (n - m) * Nat.choose n m)
      (fun t _ _ => Nat.zero_le _)
    rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)] at hle2
    simp only [pow_zero, one_mul, mul_one, Nat.choose_zero_right, Nat.choose_one_right,
      Nat.sub_zero, pow_one] at hle2
    have hcomm : d * b ^ (n - 1) * n = n * b ^ (n - 1) * d := by ring
    rwa [hcomm] at hle2
  rw [add_comm d b] at hle
  omega

lemma add_pow_gt (b p : ℕ) (hb : 0 < b) (hp : 2 ≤ p) :
    b ^ p + 1 < (b + 1) ^ p := by
  have hlin := linear_pow_le b 1 p (by omega)
  simp only [mul_one] at hlin
  have hbpow : 1 ≤ b ^ (p - 1) := by
    have h := pow_pos hb (p - 1)
    omega
  have hcoef : 2 ≤ p * b ^ (p - 1) := by
    have h1 : p * 1 ≤ p * b ^ (p - 1) := Nat.mul_le_mul_left p hbpow
    omega
  have hle_pow : b ^ p ≤ (b + 1) ^ p := Nat.pow_le_pow_left (by omega) p
  have hge2 : 2 ≤ (b + 1) ^ p - b ^ p := le_trans hcoef hlin
  omega

lemma prime_dvd_pred (a b c p u v : ℕ) (hp : p.Prime) (hpnot : ¬ p ∣ a) (huv : u * v = a)
    (hcb : c - b = u ^ p) (hgoal : a ^ p + b ^ p = c ^ p) (hbc : b < c) (hv : 0 < v) :
    p ∣ v - 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hble : b ≤ c := by omega
  have h1 : ((c : ℕ) : ZMod p) = ((a : ℕ) : ZMod p) + ((b : ℕ) : ZMod p) := by
    have h := congrArg (fun z : ℕ => (z : ZMod p)) hgoal
    push_cast at h
    rw [ZMod.pow_card, ZMod.pow_card, ZMod.pow_card] at h
    exact h.symm
  have h2 : ((c - b : ℕ) : ZMod p) = ((a : ℕ) : ZMod p) := by
    rw [Nat.cast_sub hble]
    push_cast
    rw [h1]
    ring
  have h3 : ((u : ℕ) : ZMod p) = ((a : ℕ) : ZMod p) := by
    have h := h2
    rw [hcb] at h
    have h' := h.symm
    push_cast at h'
    rw [ZMod.pow_card] at h'
    exact h'.symm
  have h5 : ((u : ℕ) : ZMod p) * ((v : ℕ) : ZMod p) = ((u : ℕ) : ZMod p) := by
    have h : ((u * v : ℕ) : ZMod p) = ((u : ℕ) : ZMod p) * ((v : ℕ) : ZMod p) :=
      Nat.cast_mul u v
    rw [huv, ← h3] at h
    exact h.symm
  have h6 : ((u : ℕ) : ZMod p) * (((v : ℕ) : ZMod p) - 1) = 0 := by
    rw [mul_sub, mul_one, h5, sub_self]
  rcases mul_eq_zero.mp h6 with hu0 | hv0
  · rw [ZMod.natCast_eq_zero_iff] at hu0
    exact absurd (Dvd.dvd.mul_right hu0 v) (by rwa [← huv] at hpnot)
  · have hv1 : ((v - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub (by omega : 1 ≤ v)]
      simpa using hv0
    rwa [ZMod.natCast_eq_zero_iff] at hv1

lemma dvd_mod_b_one {b c p v : ℕ} (hp : 1 ≤ p) (hb : 0 < b) (hc : c = b + 1)
    (hsum : (∑ k ∈ Finset.range p, c ^ k * b ^ (p - 1 - k)) = v ^ p) :
    v ^ p % b = 1 % b := by
  have hbc : ((v ^ p : ℕ) : ZMod b) = ((1 : ℕ) : ZMod b) := by
    rw [← hsum]
    push_cast
    rw [Finset.sum_eq_single (p - 1)]
    · have hp1 : p - 1 - (p - 1) = 0 := by omega
      have hc1 : ((c : ℕ) : ZMod b) = 1 := by
        rw [hc]
        push_cast
        rw [ZMod.natCast_self, zero_add]
      rw [hp1]
      simp only [pow_zero, mul_one, hc1, one_pow]
    · intro k hk hne
      have hkp : k < p := Finset.mem_range.mp hk
      have hge : 0 < p - 1 - k := by omega
      have hb0 : ((b : ℕ) : ZMod b) = 0 := ZMod.natCast_self b
      rw [hb0, zero_pow (by omega : p - 1 - k ≠ 0), mul_zero]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega : p - 1 < p)) hmem
  exact (ZMod.natCast_eq_natCast_iff' (v ^ p) 1 b).mp hbc

lemma dvd_mod_c {b c p v : ℕ} (hp : 1 ≤ p) (hcpos : 0 < c) (hc : b + 1 = c)
    (hsum : (∑ k ∈ Finset.range p, c ^ k * b ^ (p - 1 - k)) = v ^ p)
    (heven : Even (p - 1)) :
    v ^ p % c = 1 % c := by
  have hbc : ((v ^ p : ℕ) : ZMod c) = ((1 : ℕ) : ZMod c) := by
    rw [← hsum]
    push_cast
    rw [Finset.sum_eq_single 0]
    · have hbeq : ((b : ℕ) : ZMod c) = -1 := by
        have h : ((b : ℕ) : ZMod c) + 1 = 0 := by
          rw [← Nat.cast_one, ← Nat.cast_add, hc]
          exact ZMod.natCast_self c
        exact eq_neg_of_add_eq_zero_left h
      obtain ⟨m, hm⟩ := heven
      have hm2 : p - 1 = 2 * m := by omega
      simp only [Nat.sub_zero, pow_zero, one_mul, hbeq]
      rw [hm2, pow_mul]
      have hsq : ((-1 : ZMod c) ^ 2) = 1 := by ring
      rw [hsq, one_pow]
    · intro k hk hne
      have hkn : k ≠ 0 := hne
      have hc0 : ((c : ℕ) : ZMod c) = 0 := ZMod.natCast_self c
      rw [hc0, zero_pow hkn, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega : 0 < p)) hmem
  exact (ZMod.natCast_eq_natCast_iff' (v ^ p) 1 c).mp hbc

def powMod (a : ℕ) : ℕ → ℕ → ℕ
  | 0, m => 1 % m
  | e + 1, m => (a * powMod a e m) % m

lemma powMod_eq (a e m : ℕ) : powMod a e m = a ^ e % m := by
  induction e with
  | zero => rfl
  | succ e ih =>
    have hstep : powMod a (e + 1) m = (a * powMod a e m) % m := rfl
    rw [hstep, ih, pow_succ, mul_comm (a ^ e) a]
    exact Nat.mul_mod_mod a (a ^ e) m

def primeList : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]

lemma mem_primeList {p : ℕ} (hp5 : 5 ≤ p) (hp74 : p ≤ 74) (hp : p.Prime) :
    p ∈ primeList := by
  interval_cases p <;> first | decide | exact absurd hp (by decide)

def checkB (a p : ℕ) : Bool :=
  if (a - 1) % p = 0 then
    (List.range 143).all fun t =>
      let b := 5 + t
      let m := b * (b + 1)
      if powMod a p m = 1 % m then
        ((b + 1) ^ p != a ^ p + b ^ p)
      else true
  else true

def checkAll : Bool :=
  (List.range 37).all fun i =>
    let a := 3 + 2 * i
    primeList.all fun p => checkB a p

end Aux

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro a b c p u v ha75 ha0 hb0 hbc hc6 haodd hab hac hbcop hp hpod hp5 hu0 hv0 huod hvod
    hnpv huvcop htwo hpar hevenb hevenc hbranch hgoal
  have hcle : c - b ≤ a := by
    have h1 : b ^ p + (c - b) ^ p ≤ b ^ p + a ^ p := by
      have h := Aux.add_pow_ge b (c - b) p (by omega)
      rw [show b + (c - b) = c by omega] at h
      rw [← hgoal, add_comm (a ^ p) (b ^ p)] at h
      exact h
    have hpow : (c - b) ^ p ≤ a ^ p := by omega
    exact (Nat.pow_le_pow_iff_left (n := p) (by omega : p ≠ 0)).mp hpow
  rcases hbranch with ⟨hnpa, huv, hcb, hsum⟩ | ⟨hpa, hpuv, hcb, hsum⟩
  · have hup_le : u ^ p ≤ 75 := by omega
    have hu1 : u = 1 := by
      obtain ⟨m, hm⟩ := huod
      by_contra hne
      have hu3 : 3 ≤ u := by omega
      have h3p : (3 : ℕ) ^ p ≤ u ^ p := Nat.pow_le_pow_left hu3 p
      have h35 : (3 : ℕ) ^ 5 ≤ 3 ^ p := Nat.pow_le_pow_right (by norm_num) hp5
      have h243 : (3 : ℕ) ^ 5 = 243 := by norm_num
      omega
    have hva : v = a := by
      have h := huv
      rw [hu1] at h
      simpa using h
    have hcb1 : c - b = 1 := by rw [hcb, hu1]; simp
    have hc_eq : c = b + 1 := by omega
    obtain ⟨am, ham⟩ := haodd
    have ha_ne1 : a ≠ 1 := by
      intro ha_eq1
      have hbad : (b + 1) ^ p = b ^ p + 1 := by
        calc (b + 1) ^ p = c ^ p := by rw [hc_eq]
          _ = a ^ p + b ^ p := hgoal.symm
          _ = 1 ^ p + b ^ p := by rw [ha_eq1]
          _ = b ^ p + 1 := by simp [add_comm]
      have hgt := Aux.add_pow_gt b p hb0 (by omega)
      omega
    have ha3 : 3 ≤ a := by omega
    have hpv1 : p ∣ v - 1 := Aux.prime_dvd_pred a b c p u v hp hnpa huv hcb hgoal hbc hv0
    have hpdiv : p ∣ a - 1 := by rwa [hva] at hpv1
    have hp74 : p ≤ 74 := by
      have h := Nat.le_of_dvd (by omega : 0 < a - 1) hpdiv
      omega
    have ha_ge : p * b ^ (p - 1) ≤ a ^ p := by
      have hlin := Aux.linear_pow_le b 1 p (by omega)
      simp only [mul_one] at hlin
      have hdiff : (b + 1) ^ p - b ^ p = a ^ p := by
        have hce : (b + 1) ^ p = a ^ p + b ^ p := by
          rw [← hc_eq]
          exact hgoal.symm
        rw [hce, Nat.add_sub_cancel_right]
      rw [hdiff] at hlin
      exact hlin
    have hble147 : b ≤ 147 := by
      by_contra h
      have hb148 : 148 ≤ b := by omega
      have hpow_b : 148 ^ (p - 1) ≤ b ^ (p - 1) := Nat.pow_le_pow_left hb148 _
      have hsplitB : 148 ^ (p - 1) = 148 ^ 4 * 148 ^ (p - 5) := by
        rw [← pow_add, show 4 + (p - 5) = p - 1 by omega]
      have hsplit75 : (75 : ℕ) ^ p = 75 ^ 5 * 75 ^ (p - 5) := by
        rw [← pow_add, show 5 + (p - 5) = p by omega]
      have hbase : (75 : ℕ) ^ 5 < 5 * 148 ^ 4 := by norm_num
      have hpowge : (75 : ℕ) ^ (p - 5) ≤ 148 ^ (p - 5) :=
        Nat.pow_le_pow_left (by norm_num) _
      have hbig : (75 : ℕ) ^ p < 5 * 148 ^ (p - 1) := by
        rw [hsplit75]
        have hpos : 0 < (75 : ℕ) ^ (p - 5) := pow_pos (by norm_num) _
        calc 75 ^ 5 * 75 ^ (p - 5) < (5 * 148 ^ 4) * 75 ^ (p - 5) :=
              Nat.mul_lt_mul_of_pos_right hbase hpos
          _ ≤ (5 * 148 ^ 4) * 148 ^ (p - 5) := Nat.mul_le_mul_left _ hpowge
          _ = 5 * (148 ^ 4 * 148 ^ (p - 5)) := by ring
          _ = 5 * 148 ^ (p - 1) := by rw [hsplitB]
      have hlow : 5 * 148 ^ (p - 1) ≤ p * b ^ (p - 1) := by
        have h1 : 5 * 148 ^ (p - 1) ≤ p * 148 ^ (p - 1) :=
          Nat.mul_le_mul_right _ hp5
        have h2 : p * 148 ^ (p - 1) ≤ p * b ^ (p - 1) :=
          Nat.mul_le_mul_left p hpow_b
        exact le_trans h1 h2
      have hle75 : a ^ p ≤ 75 ^ p := Nat.pow_le_pow_left ha75 p
      omega
    have hb5 : 5 ≤ b := by omega
    obtain ⟨i, ha_i⟩ : ∃ i, a = 3 + 2 * i := ⟨am - 1, by omega⟩
    have hi37 : i < 37 := by omega
    have hsum_a : (∑ k ∈ Finset.range p, c ^ k * b ^ (p - 1 - k)) = a ^ p := by
      rw [hsum, hva]
    have hmodb : a ^ p % b = 1 % b :=
      Aux.dvd_mod_b_one (by omega) hb0 hc_eq hsum_a
    have hp1_even : Even (p - 1) := by
      obtain ⟨m, hm⟩ := hpod
      exact ⟨m, by omega⟩
    have hmodc : a ^ p % c = 1 % c :=
      Aux.dvd_mod_c (by omega) (by omega : 0 < c) hc_eq.symm hsum_a hp1_even
    have hmodc' : a ^ p % (b + 1) = 1 % (b + 1) := by
      rwa [hc_eq] at hmodc
    have hcopbc : b.Coprime (b + 1) := by
      rw [Nat.coprime_self_add_right]
      simp
    have hmodbc : a ^ p ≡ 1 [MOD b * (b + 1)] :=
      (Nat.modEq_and_modEq_iff_modEq_mul (m := b) (n := b + 1) hcopbc).mp
        ⟨hmodb, hmodc'⟩
    have hcheckAll : Aux.checkAll = true := by decide +kernel
    have hcheckA : Aux.checkB (3 + 2 * i) p = true := by
      have h1 := List.all_eq_true.mp hcheckAll i (List.mem_range.mpr hi37)
      have hmem : p ∈ Aux.primeList := Aux.mem_primeList (by omega) hp74 hp
      exact List.all_eq_true.mp h1 p hmem
    have hguard : ((3 + 2 * i - 1) % p = 0) := by
      have hdiv : p ∣ (3 + 2 * i) - 1 := by
        rw [show 3 + 2 * i = a by omega]
        exact hpdiv
      exact Nat.mod_eq_zero_of_dvd hdiv
    simp only [Aux.checkB, if_pos hguard] at hcheckA
    have hbt : b - 5 < 143 := by omega
    have ht := List.all_eq_true.mp hcheckA (b - 5) (List.mem_range.mpr hbt)
    have hb_eq : 5 + (b - 5) = b := by omega
    have hpowmod : Aux.powMod (3 + 2 * i) p (b * (b + 1)) = 1 % (b * (b + 1)) := by
      rw [Aux.powMod_eq]
      rw [show 3 + 2 * i = a by omega]
      exact hmodbc
    simp only [hb_eq] at ht
    rw [if_pos hpowmod] at ht
    have hgoal' : (3 + 2 * i) ^ p + b ^ p = (b + 1) ^ p := by
      rw [show 3 + 2 * i = a by omega, ← hc_eq]
      exact hgoal
    rw [hgoal'] at ht
    simp at ht
  · have hp4 : (5 : ℕ) ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left hp5 4
    have hbase : p ^ 4 ≤ p ^ (p - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h625 : 625 ≤ p ^ (p - 1) := by
      have : (5 : ℕ) ^ 4 = 625 := by norm_num
      omega
    have hu1 : 1 ≤ u ^ p := by
      have h := pow_pos hu0 p
      omega
    have hbig : 625 ≤ p ^ (p - 1) * u ^ p := by
      calc 625 ≤ p ^ (p - 1) := h625
        _ = p ^ (p - 1) * 1 := (mul_one _).symm
        _ ≤ p ^ (p - 1) * u ^ p := Nat.mul_le_mul_left _ hu1
    omega
