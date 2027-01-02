import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
In the remaining range 75 < a <= 150 of the equal-prime-exponent Fermat
case, the two factorization alternatives force u = 1 and c - b = 1 in the
non-p-divisible branch, while the p-divisible branch gives a >= 625.
Then p | a - 1, c <= 600, and a finite check modulo 16384, split into 15
blocks of five values of a, rules out a^p + (c - 1)^p = c^p.
-/
namespace Aux

def M : ℕ := 16384

def powMod (b : ℕ) (e : ℕ) : ℕ :=
  Nat.rec 1 (fun _ r => ((b % M) * r) % M) e

def checkCFrom (powA p prev c : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
      let cur := powMod c p
      ((powA + prev) % M != cur) && checkCFrom powA p cur (c + 1) n

def guard (a p : ℕ) : Bool :=
  a % 2 == 1 && p % 2 == 1 && (a - 1) % p == 0 && decide p.Prime

def checkA (a : ℕ) : Bool :=
  (List.range 145).all fun p0 =>
    let p := 5 + p0
    if guard a p then checkCFrom (powMod a p) p (powMod a p) (a + 1) (600 - a) else true

def checkBlock (start : ℕ) : Bool :=
  (List.range 5).all fun i => checkA (start + i)

lemma block0 : checkBlock 76 = true := by decide +kernel
lemma block1 : checkBlock 81 = true := by decide +kernel
lemma block2 : checkBlock 86 = true := by decide +kernel
lemma block3 : checkBlock 91 = true := by decide +kernel
lemma block4 : checkBlock 96 = true := by decide +kernel
lemma block5 : checkBlock 101 = true := by decide +kernel
lemma block6 : checkBlock 106 = true := by decide +kernel
lemma block7 : checkBlock 111 = true := by decide +kernel
lemma block8 : checkBlock 116 = true := by decide +kernel
lemma block9 : checkBlock 121 = true := by decide +kernel
lemma block10 : checkBlock 126 = true := by decide +kernel
lemma block11 : checkBlock 131 = true := by decide +kernel
lemma block12 : checkBlock 136 = true := by decide +kernel
lemma block13 : checkBlock 141 = true := by decide +kernel
lemma block14 : checkBlock 146 = true := by decide +kernel



lemma powMod_spec (b e : ℕ) : powMod b e = b ^ e % M := by
  induction e with
  | zero => simp [powMod, M]
  | succ e ih =>
      change ((b % M) * powMod b e) % M = b ^ (e + 1) % M
      rw [ih, ← Nat.mul_mod, pow_succ']

lemma checkCFrom_sound (powA p c n prev : ℕ)
    (hprev : prev = powMod (c - 1) p)
    (h : checkCFrom powA p prev c n = true) :
    ∀ k < n, (powA + powMod (c + k - 1) p) % M ≠ powMod (c + k) p := by
  induction n generalizing c prev with
  | zero =>
      intro k hk
      omega
  | succ n ih =>
      intro k hk
      have hstep : ((powA + prev) % M != powMod c p) = true ∧
          checkCFrom powA p (powMod c p) (c + 1) n = true := by
        have h' := h
        change (((powA + prev) % M != powMod c p) &&
          checkCFrom powA p (powMod c p) (c + 1) n) = true at h'
        simpa only [Bool.and_eq_true] using h'
      obtain ⟨h1, h2⟩ := hstep
      rcases k with _ | k'
      · have hne : (powA + prev) % M ≠ powMod c p := bne_iff_ne.mp h1
        have hc0 : c + 0 - 1 = c - 1 := by omega
        have hz : c + 0 = c := by omega
        rw [hc0, hz, ← hprev]
        exact hne
      · have hk' : k' < n := by omega
        have hstep2 := ih (c + 1) (powMod c p)
          (by rw [show c + 1 - 1 = c by omega]) h2 k' hk'
        have e1 : c + (k' + 1) - 1 = (c + 1) + k' - 1 := by omega
        have e2 : c + (k' + 1) = (c + 1) + k' := by omega
        simpa only [e1, e2] using hstep2

lemma checkA_of_block {start a : ℕ} (h : checkBlock start = true)
    (hlo : start ≤ a) (hhi : a < start + 5) : checkA a = true := by
  have hi : a - start < 5 := by omega
  have heq : a = start + (a - start) := by omega
  unfold checkBlock at h
  have h' := List.all_eq_true.mp h (a - start) (List.mem_range.mpr hi)
  rw [heq]
  exact h'

lemma checkC_of_checkA {a p : ℕ} (hA : checkA a = true)
    (hp5 : 5 ≤ p) (hp150 : p < 150) (hg : guard a p = true) :
    checkCFrom (powMod a p) p (powMod a p) (a + 1) (600 - a) = true := by
  unfold checkA at hA
  have hp0 : p - 5 < 145 := by omega
  have h := List.all_eq_true.mp hA (p - 5) (List.mem_range.mpr hp0)
  have hp_eq : 5 + (p - 5) = p := by omega
  simp only [hp_eq] at h
  rw [hg] at h
  simpa using h

lemma res_ne_of_checkC {a p c : ℕ}
    (hC : checkCFrom (powMod a p) p (powMod a p) (a + 1) (600 - a) = true)
    (hac : a < c) (hc600 : c ≤ 600) :
    (powMod a p + powMod (c - 1) p) % M ≠ powMod c p := by
  have hk : c - (a + 1) < 600 - a := by omega
  have hprev : powMod a p = powMod ((a + 1) - 1) p := by
    have hae : a + 1 - 1 = a := by omega
    rw [hae]
  have h := checkCFrom_sound (powMod a p) p (a + 1) (600 - a) (powMod a p)
    hprev hC (c - (a + 1)) hk
  have e1 : (a + 1) + (c - (a + 1)) - 1 = c - 1 := by omega
  have e2 : (a + 1) + (c - (a + 1)) = c := by omega
  simpa only [e1, e2] using h

lemma sum_ge (b c p : ℕ) (hp : 1 ≤ p) :
    c ^ (p - 1) ≤ ∑ k ∈ Finset.range p, c ^ k * b ^ (p - 1 - k) := by
  have hmem : p - 1 ∈ Finset.range p := Finset.mem_range.mpr (by omega)
  have h := Finset.single_le_sum (s := Finset.range p)
    (f := fun k => c ^ k * b ^ (p - 1 - k)) (fun k _ => Nat.zero_le _) hmem
  simpa using h

lemma pow150_lt_pow600 (p : ℕ) (hp : 5 ≤ p) : 150 ^ p < 600 ^ (p - 1) := by
  have h45 : 4 ^ 5 ≤ 4 ^ p := pow_le_pow_right₀ (by norm_num) hp
  have h4 : 600 < 4 ^ p := by
    norm_num at h45 ⊢
    omega
  have hpos : 0 < 150 ^ p := pow_pos (by norm_num) p
  have hmul : 150 ^ p * 600 < 600 ^ (p - 1) * 600 := by
    calc 150 ^ p * 600 < 150 ^ p * 4 ^ p := Nat.mul_lt_mul_of_pos_left h4 hpos
      _ = (150 * 4) ^ p := by rw [← mul_pow]
      _ = 600 ^ p := by norm_num
      _ = 600 ^ (p - 1) * 600 := by
        have hp1 : p - 1 + 1 = p := by omega
        conv_lhs => rw [← hp1]
        rw [pow_succ]
  exact Nat.lt_of_mul_lt_mul_right hmul

lemma prime_dvd_pred {a c p : ℕ} (hpp : p.Prime) (ha1 : 1 ≤ a) (hc1 : 1 ≤ c)
    (heq : a ^ p + (c - 1) ^ p = c ^ p) : p ∣ a - 1 := by
  haveI : Fact p.Prime := ⟨hpp⟩
  have hz := congrArg (fun n : ℕ => (n : ZMod p)) heq
  simp only [Nat.cast_add, Nat.cast_pow] at hz
  rw [ZMod.pow_card, ZMod.pow_card, ZMod.pow_card] at hz
  have hcsub : ((c - 1 + 1 : ℕ) : ZMod p) = (c : ZMod p) := by
    rw [Nat.sub_add_cancel hc1]
  rw [Nat.cast_add, Nat.cast_one] at hcsub
  have ha1mod : (a : ZMod p) = 1 := by
    rw [← hcsub] at hz
    have hcom : (a : ZMod p) + ((c - 1 : ℕ) : ZMod p) =
        (1 : ZMod p) + ((c - 1 : ℕ) : ZMod p) := by
      rw [hz, add_comm]
    exact add_right_cancel hcom
  have hcast : ((a - 1 : ℕ) : ZMod p) = 0 := by
    have hsub := Nat.cast_sub (R := ZMod p) ha1
    -- hsub : ((a - 1 : ℕ) : ZMod p) = (a : ZMod p) - ((1 : ℕ) : ZMod p)
    rw [hsub, ha1mod, Nat.cast_one, sub_self]
  have hmod := (ZMod.natCast_eq_natCast_iff (a - 1) 0 p).mp (by simpa using hcast)
  have hmod0 : (a - 1) % p = 0 := by
    simpa [Nat.ModEq, Nat.zero_mod] using hmod
  exact Nat.dvd_iff_mod_eq_zero.mpr hmod0

end Aux

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  classical
  intro a b c p u v ha_lo ha_hi ha0 hb0 hbc hc6 haodd hab hac hbcop
    hpp hpodd hp5 hu0 hv0 huodd hvodd hpv hcop hcdivs hpar hb2 hc2 hrep hEq
  exfalso
  have hp_pos : 0 < p := hpp.pos
  have hbp : 0 < b ^ p := pow_pos hb0 p
  have hca : a < c := by
    by_contra h
    have hle : c ≤ a := by omega
    have hpow := pow_le_pow_left₀ (Nat.zero_le c) hle p
    omega
  have hS_ge := Aux.sum_ge b c p (by omega : 1 ≤ p)
  rcases hrep with ⟨hnpa, huv, hcb, hS⟩ | ⟨hpa, hpuv, hcb, hS⟩
  · -- non-p-divisible branch
    have hu_le_v : u ^ (p - 1) ≤ v := by
      have h1 : (u * v) ^ (p - 1) ≤ v ^ p := by
        calc (u * v) ^ (p - 1) = a ^ (p - 1) := by rw [huv]
          _ ≤ c ^ (p - 1) :=
            pow_le_pow_left₀ (Nat.zero_le a) (le_of_lt hca) (p - 1)
          _ ≤ ∑ k ∈ Finset.range p, c ^ k * b ^ (p - 1 - k) := hS_ge
          _ = v ^ p := hS
      rw [mul_pow] at h1
      have hvp : v ^ p = v * v ^ (p - 1) := by
        have hp1 : p - 1 + 1 = p := by omega
        conv_lhs => rw [← hp1]
        rw [pow_succ']
      rw [hvp] at h1
      have h1' : v ^ (p - 1) * u ^ (p - 1) ≤ v ^ (p - 1) * v := by
        calc v ^ (p - 1) * u ^ (p - 1) = u ^ (p - 1) * v ^ (p - 1) := by rw [mul_comm]
          _ ≤ v * v ^ (p - 1) := h1
          _ = v ^ (p - 1) * v := by rw [mul_comm]
      exact Nat.le_of_mul_le_mul_left h1' (pow_pos hv0 (p - 1))
    have hu1 : u = 1 := by
      by_contra hu_ne
      rcases huodd with ⟨ku, hku⟩
      have hu3 : 3 ≤ u := by omega
      have h81 : 81 ≤ u ^ (p - 1) := by
        calc 81 = 3 ^ 4 := by norm_num
          _ ≤ u ^ 4 := pow_le_pow_left₀ (Nat.zero_le 3) hu3 4
          _ ≤ u ^ (p - 1) :=
            pow_le_pow_right₀ (by omega : 1 ≤ u) (by omega : 4 ≤ p - 1)
      have hv81 : 81 ≤ v := le_trans h81 hu_le_v
      have hmul := Nat.mul_le_mul hu3 hv81
      have ha243 : 243 ≤ a := by
        calc 243 = 3 * 81 := by norm_num
          _ ≤ u * v := hmul
          _ = a := huv
      omega
    have hv_eq_a : v = a := by
      rw [hu1, one_mul] at huv
      exact huv
    have hcb1 : c - b = 1 := by
      rw [hu1, one_pow] at hcb
      exact hcb
    have hb_eq : b = c - 1 := by omega
    have hEq2 : a ^ p + (c - 1) ^ p = c ^ p := by
      rw [hb_eq] at hEq
      exact hEq
    have hS_a : (∑ k ∈ Finset.range p, c ^ k * b ^ (p - 1 - k)) = a ^ p := by
      rw [hS, hv_eq_a]
    have hc600 : c ≤ 600 := by
      by_contra hcgt
      have hcge : 600 ≤ c := by omega
      have h1 : 600 ^ (p - 1) ≤ c ^ (p - 1) :=
        pow_le_pow_left₀ (Nat.zero_le 600) hcge (p - 1)
      have h2 : c ^ (p - 1) ≤ a ^ p := by
        calc c ^ (p - 1) ≤
            ∑ k ∈ Finset.range p, c ^ k * b ^ (p - 1 - k) := hS_ge
          _ = a ^ p := hS_a
      have h3 : a ^ p ≤ 150 ^ p :=
        pow_le_pow_left₀ (Nat.zero_le a) ha_hi p
      have h4 : 150 ^ p < 600 ^ (p - 1) := Aux.pow150_lt_pow600 p hp5
      omega
    have ha1 : 1 ≤ a := by omega
    have hc1 : 1 ≤ c := by omega
    have hpd : p ∣ a - 1 := Aux.prime_dvd_pred hpp ha1 hc1 hEq2
    have hpd_pos : 0 < a - 1 := by omega
    have hple : p ≤ a - 1 := Nat.le_of_dvd hpd_pos hpd
    have hp_le : p ≤ 149 := by omega
    have hA : Aux.checkA a = true := by
      by_cases h0 : a < 81
      · exact Aux.checkA_of_block Aux.block0 (by omega) (by omega)
      by_cases h1 : a < 86
      · exact Aux.checkA_of_block Aux.block1 (by omega) (by omega)
      by_cases h2 : a < 91
      · exact Aux.checkA_of_block Aux.block2 (by omega) (by omega)
      by_cases h3 : a < 96
      · exact Aux.checkA_of_block Aux.block3 (by omega) (by omega)
      by_cases h4 : a < 101
      · exact Aux.checkA_of_block Aux.block4 (by omega) (by omega)
      by_cases h5 : a < 106
      · exact Aux.checkA_of_block Aux.block5 (by omega) (by omega)
      by_cases h6 : a < 111
      · exact Aux.checkA_of_block Aux.block6 (by omega) (by omega)
      by_cases h7 : a < 116
      · exact Aux.checkA_of_block Aux.block7 (by omega) (by omega)
      by_cases h8 : a < 121
      · exact Aux.checkA_of_block Aux.block8 (by omega) (by omega)
      by_cases h9 : a < 126
      · exact Aux.checkA_of_block Aux.block9 (by omega) (by omega)
      by_cases h10 : a < 131
      · exact Aux.checkA_of_block Aux.block10 (by omega) (by omega)
      by_cases h11 : a < 136
      · exact Aux.checkA_of_block Aux.block11 (by omega) (by omega)
      by_cases h12 : a < 141
      · exact Aux.checkA_of_block Aux.block12 (by omega) (by omega)
      by_cases h13 : a < 146
      · exact Aux.checkA_of_block Aux.block13 (by omega) (by omega)
      · exact Aux.checkA_of_block Aux.block14 (by omega) (by omega)
    have haodd_mod : a % 2 = 1 := Nat.odd_iff.mp haodd
    have hpodd_mod : p % 2 = 1 := Nat.odd_iff.mp hpodd
    have hmodzero : (a - 1) % p = 0 := Nat.mod_eq_zero_of_dvd hpd
    have hpp_dec : decide p.Prime = true := by
      rw [decide_eq_true_eq]
      exact hpp
    have hg : Aux.guard a p = true := by
      simp [Aux.guard, haodd_mod, hpodd_mod, hmodzero, hpp_dec]
    have hC : Aux.checkCFrom (Aux.powMod a p) p (Aux.powMod a p) (a + 1) (600 - a) = true :=
      Aux.checkC_of_checkA hA hp5 (by omega) hg
    have hineq := Aux.res_ne_of_checkC hC hca hc600
    have hres : (Aux.powMod a p + Aux.powMod (c - 1) p) % Aux.M = Aux.powMod c p := by
      rw [Aux.powMod_spec, Aux.powMod_spec, Aux.powMod_spec]
      rw [← Nat.add_mod, hEq2]
    exact hineq hres
  · -- p-divisible branch
    have h1 : (p * u * v) ^ (p - 1) ≤ p * v ^ p := by
      calc (p * u * v) ^ (p - 1) = a ^ (p - 1) := by rw [hpuv]
        _ ≤ c ^ (p - 1) :=
          pow_le_pow_left₀ (Nat.zero_le a) (le_of_lt hca) (p - 1)
        _ ≤ ∑ k ∈ Finset.range p, c ^ k * b ^ (p - 1 - k) := hS_ge
        _ = p * v ^ p := hS
    have h2 : p ^ (p - 1) * u ^ (p - 1) * v ^ (p - 1) ≤ p * v ^ p := by
      have hh := h1
      simp only [mul_pow] at hh
      simpa only [mul_assoc] using hh
    have hvp : v ^ p = v ^ (p - 1) * v := by
      have hp1 : p - 1 + 1 = p := by omega
      conv_lhs => rw [← hp1]
      rw [pow_succ]
    have hppow : p ^ (p - 1) = p * p ^ (p - 2) := by
      rw [show p - 1 = (p - 2) + 1 by omega, pow_succ, mul_comm]
    have h2' : (p * v ^ (p - 1)) * (p ^ (p - 2) * u ^ (p - 1)) ≤
        (p * v ^ (p - 1)) * v := by
      calc (p * v ^ (p - 1)) * (p ^ (p - 2) * u ^ (p - 1))
          = (p * p ^ (p - 2) * u ^ (p - 1)) * v ^ (p - 1) := by
            ring
        _ = p ^ (p - 1) * u ^ (p - 1) * v ^ (p - 1) := by
            rw [hppow]
        _ ≤ p * v ^ p := h2
        _ = p * (v ^ (p - 1) * v) := by rw [hvp]
        _ = (p * v ^ (p - 1)) * v := by ring
    have hfacpos : 0 < p * v ^ (p - 1) := mul_pos hp_pos (pow_pos hv0 (p - 1))
    have huv_le_v : p ^ (p - 2) * u ^ (p - 1) ≤ v :=
      Nat.le_of_mul_le_mul_left h2' hfacpos
    have h125 : 125 ≤ p ^ (p - 2) := by
      calc 125 = 5 ^ 3 := by norm_num
        _ ≤ p ^ 3 := pow_le_pow_left₀ (Nat.zero_le 5) hp5 3
        _ ≤ p ^ (p - 2) :=
          pow_le_pow_right₀ (by omega : 1 ≤ p) (by omega : 3 ≤ p - 2)
    have huPow1 : 1 ≤ u ^ (p - 1) := by
      have := pow_pos hu0 (p - 1)
      omega
    have h125le : 125 ≤ p ^ (p - 2) * u ^ (p - 1) := by
      calc 125 = 125 * 1 := by norm_num
        _ ≤ p ^ (p - 2) * u ^ (p - 1) := Nat.mul_le_mul h125 huPow1
    have hv125 : 125 ≤ v := le_trans h125le huv_le_v
    have hpu : 5 ≤ p * u := by
      calc 5 = 5 * 1 := by norm_num
        _ ≤ p * u := Nat.mul_le_mul hp5 (by omega : 1 ≤ u)
    have ha625 : 625 ≤ p * u * v := by
      calc 625 = 5 * 125 := by norm_num
        _ ≤ (p * u) * v := Nat.mul_le_mul hpu hv125
    rw [hpuv] at ha625
    omega
