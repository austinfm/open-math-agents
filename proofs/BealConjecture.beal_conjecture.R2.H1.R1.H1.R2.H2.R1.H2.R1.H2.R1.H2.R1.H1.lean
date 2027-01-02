import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

-- Parts of this file are adapted from proofs/BealConjecture.beal_conjecture.R2.H1.R1.H1.R2.H2.R1.H2.R1.H2.R1.H1.lean
-- by the same contributor as this file: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/BealConjecture.beal_conjecture.R2.H1.R1.H1.R2.H2.R1.H2.R1.H2.R1.H1.lean

/-!
Idea. Write S for the geometric sum, so (c-b)*S = c^p - b^p. In either disjunct
S = v^p or S = p*v^p, and S <= a^p <= 1200^p. Lower bound S >= c^(p-1) gives
c^(p-1) <= 1200^p; hence c <= 7062, and 2^p | a+b <= 1200 + c - 1 < 2^14
gives p <= 13. p = 13 is impossible since c <= 2166 makes a+b < 2^13 = 8192.
So p is 5, 7 or 11.

In case A (a = u*v, c-b = u^p, S = v^p), u^p < c yields
(u^p)^(p-1) < c^(p-1) <= v^p, and multiplying by u^p gives u^p < a <= 1200.
Since p = 5, 7, 11 this leaves u in {1,3} for p=5 and u=1 for p=7,11.
In case B (a = p*u*v, c-b = p^(p-1)*u^p, S = p*v^p), p >= 7 is too large,
and p = 5 forces u=1. Thus d = c-b is 1, 243 or 625 for p=5, and 1 for p=7,11.
The remaining finite checks over a in [601,1200], 2^p | a+b and b below 4724
are done by kernel evaluation.
-/

namespace Aux

/-- True when b < 3 or a cheap modular obstruction holds, otherwise tests equality. -/
def okb (p d a b : Nat) : Bool :=
  if b < 3 then true
  else if ((a % 7) ^ p + (b % 7) ^ p) % 7 ≠ ((b + d) % 7) ^ p % 7 then true
  else if ((a % 11) ^ p + (b % 11) ^ p) % 11 ≠ ((b + d) % 11) ^ p % 11 then true
  else decide (a ^ p + b ^ p ≠ (b + d) ^ p)

def b0 (step a : Nat) : Nat := (step - a % step) % step

def chk5a : Bool :=
  (List.range 600).all fun i =>
    (List.range 148).all fun j =>
      okb 5 1 (601 + i) (b0 32 (601 + i) + 32 * j)

def chk5b : Bool :=
  (List.range 600).all fun i =>
    (List.range 38).all fun j =>
      okb 5 243 (601 + i) (b0 32 (601 + i) + 32 * j)

def chk5c : Bool :=
  (List.range 600).all fun i =>
    (List.range 30).all fun j =>
      okb 5 625 (601 + i) (b0 32 (601 + i) + 32 * j)

def chk7 : Bool :=
  (List.range 600).all fun i =>
    (List.range 31).all fun j =>
      okb 7 1 (601 + i) (b0 128 (601 + i) + 128 * j)

def chk11 : Bool :=
  (List.range 600).all fun i =>
    (List.range 2).all fun j =>
      okb 11 1 (601 + i) (b0 2048 (601 + i) + 2048 * j)

theorem chk5_1 : chk5a = true := by decide +kernel
theorem chk5_243 : chk5b = true := by decide +kernel
theorem chk5_625 : chk5c = true := by decide +kernel
theorem chk7_1 : chk7 = true := by decide +kernel
theorem chk11_1 : chk11 = true := by decide +kernel

theorem all_true {p : Nat → Bool} {l : List Nat} (h : l.all p = true) :
    ∀ x ∈ l, p x = true := by
  induction l with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    intro x hx
    simp only [List.all_cons] at h
    rw [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h.1
    · exact ih h.2 x hmem

theorem range_all {p : Nat → Bool} {n : Nat} (h : (List.range n).all p = true) :
    ∀ i < n, p i = true := fun i hi => all_true h i (List.mem_range.mpr hi)

theorem pow_sum_mod_eq {m p a b d : Nat} (heq : a ^ p + b ^ p = (b + d) ^ p) :
    ((a % m) ^ p + (b % m) ^ p) % m = ((b + d) % m) ^ p % m := by
  have h : (a ^ p + b ^ p) % m = (b + d) ^ p % m := by rw [heq]
  have h' : (a ^ p + b ^ p) % m = ((a % m) ^ p + (b % m) ^ p) % m := by
    simp [Nat.pow_mod, Nat.add_mod, Nat.mod_add_mod, Nat.add_mod_mod]
  rw [h'] at h
  simpa [Nat.pow_mod] using h

theorem okb_ne {p d a b : Nat} (h : okb p d a b = true) (hb : 3 ≤ b) :
    a ^ p + b ^ p ≠ (b + d) ^ p := by
  intro heq
  have hm7 := pow_sum_mod_eq (m := 7) heq
  have hm11 := pow_sum_mod_eq (m := 11) heq
  unfold okb at h
  rw [if_neg (Nat.not_lt.mpr hb)] at h
  rw [if_neg (not_not.mpr hm7)] at h
  rw [if_neg (not_not.mpr hm11)] at h
  exact of_decide_eq_true h heq

theorem beq_b32 (a b : Nat) (h : 32 ∣ a + b) : b0 32 a + 32 * (b / 32) = b := by
  have hm : b % 32 = b0 32 a := by unfold b0; omega
  have hdm := Nat.div_add_mod b 32
  omega

theorem beq_b128 (a b : Nat) (h : 128 ∣ a + b) : b0 128 a + 128 * (b / 128) = b := by
  have hm : b % 128 = b0 128 a := by unfold b0; omega
  have hdm := Nat.div_add_mod b 128
  omega

theorem beq_b2048 (a b : Nat) (h : 2048 ∣ a + b) : b0 2048 a + 2048 * (b / 2048) = b := by
  have hm : b % 2048 = b0 2048 a := by unfold b0; omega
  have hdm := Nat.div_add_mod b 2048
  omega

theorem fifth_gap_ge (b d : Nat) : 5 * b ^ 4 * d ≤ (b + d) ^ 5 - b ^ 5 := by
  have h : (b + d) ^ 5 = b ^ 5 + (5 * b ^ 4 * d + 10 * b ^ 3 * d ^ 2 +
      10 * b ^ 2 * d ^ 3 + 5 * b * d ^ 4 + d ^ 5) := by ring
  rw [h, Nat.add_sub_cancel_left]
  calc
    5 * b ^ 4 * d ≤ 5 * b ^ 4 * d + 10 * b ^ 3 * d ^ 2 := Nat.le_add_right _ _
    _ ≤ (5 * b ^ 4 * d + 10 * b ^ 3 * d ^ 2) + 10 * b ^ 2 * d ^ 3 := Nat.le_add_right _ _
    _ ≤ ((5 * b ^ 4 * d + 10 * b ^ 3 * d ^ 2) + 10 * b ^ 2 * d ^ 3) + 5 * b * d ^ 4 := Nat.le_add_right _ _
    _ ≤ (((5 * b ^ 4 * d + 10 * b ^ 3 * d ^ 2) + 10 * b ^ 2 * d ^ 3) + 5 * b * d ^ 4) + d ^ 5 := Nat.le_add_right _ _

theorem b_le_of_fifth {a b d B : Nat} (heq : a ^ 5 = (b + d) ^ 5 - b ^ 5)
    (hd : 1 ≤ d) (ha : a ≤ 1200) (hB : (1200 : Nat) ^ 5 < 5 * (B + 1) ^ 4 * d) :
    b ≤ B := by
  by_contra h
  have hb1 : B + 1 ≤ b := by omega
  have h1 : 5 * b ^ 4 * d ≤ a ^ 5 := by
    rw [heq]
    exact fifth_gap_ge b d
  have h2 : (B + 1) ^ 4 ≤ b ^ 4 := Nat.pow_le_pow_left hb1 4
  have h3a : 5 * (B + 1) ^ 4 * d ≤ 5 * b ^ 4 * d :=
    Nat.mul_le_mul_right d (Nat.mul_le_mul_left 5 h2)
  have h4 : a ^ 5 ≤ 1200 ^ 5 := Nat.pow_le_pow_left ha 5
  have hN : 5 * (B + 1) ^ 4 * d ≤ 1200 ^ 5 := le_trans (le_trans h3a h1) h4
  exact absurd hN (not_le.mpr hB)

theorem okb5_1_true (a b : Nat) (ha1 : 601 ≤ a) (ha2 : a ≤ 1200)
    (hmod32 : 32 ∣ a + b) (hb : b ≤ 4723) : okb 5 1 a b = true := by
  have hi : a - 601 < 600 := by omega
  have haeq : 601 + (a - 601) = a := by omega
  have hcj : b / 32 < 148 := by omega
  have hbeq : b0 32 a + 32 * (b / 32) = b := beq_b32 a b hmod32
  have h1 : (List.range 148).all (fun j => okb 5 1 (601 + (a - 601)) (b0 32 (601 + (a - 601)) + 32 * j)) = true :=
    range_all chk5_1 (a - 601) hi
  have h2 := range_all h1 (b / 32) hcj
  rwa [haeq, hbeq] at h2

theorem okb5_243_true (a b : Nat) (ha1 : 601 ≤ a) (ha2 : a ≤ 1200)
    (hmod32 : 32 ∣ a + b) (hb : b ≤ 1196) : okb 5 243 a b = true := by
  have hi : a - 601 < 600 := by omega
  have haeq : 601 + (a - 601) = a := by omega
  have hcj : b / 32 < 38 := by omega
  have hbeq : b0 32 a + 32 * (b / 32) = b := beq_b32 a b hmod32
  have h1 : (List.range 38).all (fun j => okb 5 243 (601 + (a - 601)) (b0 32 (601 + (a - 601)) + 32 * j)) = true :=
    range_all chk5_243 (a - 601) hi
  have h2 := range_all h1 (b / 32) hcj
  rwa [haeq, hbeq] at h2

theorem okb5_625_true (a b : Nat) (ha1 : 601 ≤ a) (ha2 : a ≤ 1200)
    (hmod32 : 32 ∣ a + b) (hb : b ≤ 944) : okb 5 625 a b = true := by
  have hi : a - 601 < 600 := by omega
  have haeq : 601 + (a - 601) = a := by omega
  have hcj : b / 32 < 30 := by omega
  have hbeq : b0 32 a + 32 * (b / 32) = b := beq_b32 a b hmod32
  have h1 : (List.range 30).all (fun j => okb 5 625 (601 + (a - 601)) (b0 32 (601 + (a - 601)) + 32 * j)) = true :=
    range_all chk5_625 (a - 601) hi
  have h2 := range_all h1 (b / 32) hcj
  rwa [haeq, hbeq] at h2

theorem okb7_true (a b : Nat) (ha1 : 601 ≤ a) (ha2 : a ≤ 1200)
    (hmod128 : 128 ∣ a + b) (hb : b ≤ 3910) :
    okb 7 1 a b = true := by
  have hi : a - 601 < 600 := by omega
  have haeq : 601 + (a - 601) = a := by omega
  have hcj : b / 128 < 31 := by omega
  have hbeq : b0 128 a + 128 * (b / 128) = b := beq_b128 a b hmod128
  have h1 : (List.range 31).all (fun j => okb 7 1 (601 + (a - 601)) (b0 128 (601 + (a - 601)) + 128 * j)) = true :=
    range_all chk7_1 (a - 601) hi
  have h2 := range_all h1 (b / 128) hcj
  rwa [haeq, hbeq] at h2

theorem okb11_true (a b : Nat) (ha1 : 601 ≤ a) (ha2 : a ≤ 1200)
    (hmod2048 : 2048 ∣ a + b) (hb : b ≤ 2437) :
    okb 11 1 a b = true := by
  have hi : a - 601 < 600 := by omega
  have haeq : 601 + (a - 601) = a := by omega
  have hcj : b / 2048 < 2 := by omega
  have hbeq : b0 2048 a + 2048 * (b / 2048) = b := beq_b2048 a b hmod2048
  have h1 : (List.range 2).all (fun j => okb 11 1 (601 + (a - 601)) (b0 2048 (601 + (a - 601)) + 2048 * j)) = true :=
    range_all chk11_1 (a - 601) hi
  have h2 := range_all h1 (b / 2048) hcj
  rwa [haeq, hbeq] at h2

theorem caseA_lt {u v a c b p S : Nat} (hu0 : 0 < u) (hb : 0 < b) (hp2 : 2 ≤ p)
    (huv : u * v = a) (hcb : c - b = u ^ p) (hS : S = v ^ p)
    (hlc : c ^ (p - 1) ≤ S) : u ^ p < a := by
  have hcb_lt : c - b < c := by
    have hup : 0 < u ^ p := Nat.pow_pos hu0
    omega
  have hltc : u ^ p < c := by omega
  have hpow_lt : (u ^ p) ^ (p - 1) < c ^ (p - 1) :=
    Nat.pow_lt_pow_left hltc (by omega : p - 1 ≠ 0)
  have h1 : (u ^ p) ^ (p - 1) < v ^ p := by
    have h2 : c ^ (p - 1) ≤ v ^ p := by rw [← hS]; exact hlc
    exact lt_of_lt_of_le hpow_lt h2
  have hmul : (u ^ p) ^ (p - 1) * u ^ p < v ^ p * u ^ p :=
    Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos hu0)
  have hlhs : (u ^ p) ^ (p - 1) * u ^ p = (u ^ p) ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have hrhs : v ^ p * u ^ p = a ^ p := by
    calc
      v ^ p * u ^ p = u ^ p * v ^ p := by rw [mul_comm]
      _ = (u * v) ^ p := by rw [mul_pow]
      _ = a ^ p := by rw [huv]
  have h2 : (u ^ p) ^ p < a ^ p := by
    rw [hlhs, hrhs] at hmul
    exact hmul
  exact (Nat.pow_lt_pow_iff_left (by omega : p ≠ 0)).mp h2

end Aux

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a b c p u v r1 r2 hlo ha1200 ha3 hb3 hbc hc6 hcopab hcopac hcopbc
    hp hoddp hp5 hr1 hr2 hrne hr1c hr2c h2c haodd hbodd h2p h32 hu0 hv0 huodd hvodd hpv huv hdisj heq
  have ha601 : 601 ≤ a := by omega
  have hbpos : 0 < b := by omega
  set S : Nat := ∑ k ∈ Finset.range p, c ^ k * b ^ (p - 1 - k) with hSdef
  have hdisj' : (¬ p ∣ a ∧ u * v = a ∧ c - b = u ^ p ∧ S = v ^ p) ∨
      (p ∣ a ∧ p * u * v = a ∧ c - b = p ^ (p - 1) * u ^ p ∧ S = p * v ^ p) := by
    rcases hdisj with h | h
    · left; refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
      rw [hSdef]; exact h.2.2.2
    · right; refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
      rw [hSdef]; exact h.2.2.2
  have hmem : p - 1 ∈ Finset.range p := Finset.mem_range.mpr (by omega)
  have hlc : c ^ (p - 1) ≤ S := by
    have hterm : c ^ (p - 1) * b ^ (p - 1 - (p - 1)) = c ^ (p - 1) := by
      rw [Nat.sub_self, pow_zero, mul_one]
    rw [hSdef, ← hterm]
    exact Finset.single_le_sum (f := fun k => c ^ k * b ^ (p - 1 - k))
      (fun i hi => Nat.zero_le _) hmem
  have hSbm : S ≤ 1200 ^ p := by
    rcases hdisj' with ⟨-, huv_a, hcb, hS⟩ | ⟨-, huv_a, hcb, hS⟩
    · have hv1200 : v ≤ 1200 := by
        have h1 : v ≤ u * v := by
          have := Nat.le_mul_of_pos_left v hu0
          simpa [mul_comm] using this
        omega
      rw [hS]
      exact Nat.pow_le_pow_left hv1200 p
    · have hpv1200 : p * v ≤ 1200 := by
        have h1 : p * v ≤ p * u * v := by
          have h2 : p * v ≤ p * v * u := Nat.le_mul_of_pos_right (p * v) hu0
          nlinarith [h2]
        omega
      have hv1200 : v ≤ 1200 := by
        have h1 : v ≤ p * v := Nat.le_mul_of_pos_left v (by omega : 0 < p)
        omega
      rw [hS]
      calc p * v ^ p = p * (v * v ^ (p - 1)) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p)]
        _ = (p * v) * v ^ (p - 1) := by ring
        _ ≤ 1200 * 1200 ^ (p - 1) := Nat.mul_le_mul hpv1200 (Nat.pow_le_pow_left hv1200 (p - 1))
        _ = 1200 ^ p := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have hcP : c ^ (p - 1) ≤ 1200 ^ p := le_trans hlc hSbm
  have hc_le : c ≤ 7062 := by
    by_contra h
    have hcge : 7063 ≤ c := by omega
    have hp5' : p - 1 = 4 + (p - 5) := by omega
    have hgt : 7063 ^ (p - 1) > 1200 ^ p := by
      calc 7063 ^ (p - 1) = 7063 ^ 4 * 7063 ^ (p - 5) := by rw [hp5', pow_add]
        _ ≥ 7063 ^ 4 * 1200 ^ (p - 5) := by
            exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) (p - 5))
        _ > 1200 ^ 5 * 1200 ^ (p - 5) := by
            exact Nat.mul_lt_mul_of_pos_right (by norm_num) (pow_pos (by norm_num) (p - 5))
        _ = 1200 ^ p := by rw [← pow_add]; congr 1; omega
    have hle : 7063 ^ (p - 1) ≤ c ^ (p - 1) := Nat.pow_le_pow_left hcge (p - 1)
    omega
  have h2p_le : 2 ^ p ≤ a + b := Nat.le_of_dvd (by omega) h2p
  have hp_le13 : p ≤ 13 := by
    by_contra h
    have hge : 14 ≤ p := by omega
    have h16384 : (2 : Nat) ^ 14 = 16384 := by norm_num
    have h1 : 2 ^ 14 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hge
    have h2 : a + b ≤ 1200 + (c - 1) := by omega
    omega
  have hpcases : p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
    rcases hoddp with ⟨m, hm⟩
    have h : p = 5 ∨ p = 7 ∨ p = 9 ∨ p = 11 ∨ p = 13 := by omega
    rcases h with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · subst h; exact absurd hp (by decide)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  rcases hpcases with hp5' | hp7' | hp11' | hp13'
  · -- p = 5
    subst hp5'
    rcases hdisj' with ⟨hpa, huv_a, hcb, hS⟩ | ⟨hpa, huv_a, hcb, hS⟩
    · -- case A
      have hub := Aux.caseA_lt hu0 hbpos (by omega : 2 ≤ 5) huv_a hcb hS hlc
      have hu4 : u ≤ 4 := by
        by_contra h
        have hge5 : 5 ≤ u := by omega
        have h1 : 5 ^ 5 ≤ u ^ 5 := Nat.pow_le_pow_left hge5 5
        norm_num at h1
        omega
      have hucas : u = 1 ∨ u = 3 := by
        rcases huodd with ⟨mu, hmu⟩
        omega
      have hgeom : S * (c - b) = c ^ 5 - b ^ 5 := by
        have := geom_sum₂_mul_of_ge (R := Nat) (x := c) (y := b) hbc.le 5
        rw [hSdef]; simpa using this
      have hbase5 : a ^ 5 = c ^ 5 - b ^ 5 := by
        rw [← hgeom, hS, hcb]
        rw [← huv_a, mul_pow]
        ring
      rcases hucas with hu1 | hu3
      · -- u = 1, d = 1
        have hcb1 : c - b = 1 := by
          rw [hu1] at hcb; simpa using hcb
        have hva1 : v = a := by
          rw [hu1] at huv_a; simpa using huv_a
        have ha5 : a ^ 5 = c ^ 5 - b ^ 5 := by
          rw [← hgeom, hS, hcb1, hva1]
          simp
        have hceq : c = b + 1 := by omega
        have heq5 : a ^ 5 + b ^ 5 = (b + 1) ^ 5 := by
          have h1 : c ^ 5 = a ^ 5 + b ^ 5 := by
            have hb5le : b ^ 5 ≤ c ^ 5 := Nat.pow_le_pow_left hbc.le 5
            omega
          rw [hceq] at h1
          exact h1.symm
        have hb4723 : b ≤ 4723 := by
          have hgap : a ^ 5 = (b + 1) ^ 5 - b ^ 5 := by
            rw [← hceq]; exact hbase5
          exact Aux.b_le_of_fifth (B := 4723) hgap (by norm_num) ha1200 (by norm_num)
        have hok := Aux.okb5_1_true a b ha601 ha1200 h32 hb4723
        exact Aux.okb_ne hok hb3 heq5
      · -- u = 3, d = 243
        have hcb243 : c - b = 243 := by
          rw [hu3] at hcb; norm_num at hcb; exact hcb
        have ha5 : a ^ 5 = c ^ 5 - b ^ 5 := by
          rw [← hgeom, hS, hcb243]
          rw [← huv_a, hu3]
          rw [mul_pow]
          norm_num
          ring
        have hceq : c = b + 243 := by omega
        have heq5 : a ^ 5 + b ^ 5 = (b + 243) ^ 5 := by
          have h1 : c ^ 5 = a ^ 5 + b ^ 5 := by
            have hb5le : b ^ 5 ≤ c ^ 5 := Nat.pow_le_pow_left hbc.le 5
            omega
          rw [hceq] at h1
          exact h1.symm
        have hb1196 : b ≤ 1196 := by
          have hgap : a ^ 5 = (b + 243) ^ 5 - b ^ 5 := by
            rw [← hceq]; exact ha5
          exact Aux.b_le_of_fifth (B := 1196) hgap (by norm_num) ha1200 (by norm_num)
        have hok := Aux.okb5_243_true a b ha601 ha1200 h32 hb1196
        exact Aux.okb_ne hok hb3 heq5
    · -- case B
      have hu1 : u = 1 := by
        rcases huodd with ⟨mu, hmu⟩
        by_contra hne
        have hu3 : 3 ≤ u := by omega
        have h1 : 3 ^ 5 ≤ u ^ 5 := Nat.pow_le_pow_left hu3 5
        have h625 : (5 : Nat) ^ (5 - 1) = 625 := by norm_num
        rw [h625] at hcb
        have hle : 625 * 3 ^ 5 ≤ 625 * u ^ 5 := Nat.mul_le_mul_left 625 h1
        have hval : (625 : Nat) * 3 ^ 5 = 151875 := by norm_num
        omega
      have hcb625 : c - b = 625 := by
        have h625 : (5 : Nat) ^ (5 - 1) = 625 := by norm_num
        rw [h625] at hcb
        rw [hu1] at hcb
        simpa using hcb
      have ha5v : a = 5 * v := by
        rw [hu1] at huv_a; omega
      have hgeom : S * (c - b) = c ^ 5 - b ^ 5 := by
        have := geom_sum₂_mul_of_ge (R := Nat) (x := c) (y := b) hbc.le 5
        rw [hSdef]; simpa using this
      have ha5 : a ^ 5 = c ^ 5 - b ^ 5 := by
        rw [← hgeom, hS, hcb625]
        rw [ha5v]
        rw [mul_pow]
        norm_num
        ring
      have hceq : c = b + 625 := by omega
      have heq5 : a ^ 5 + b ^ 5 = (b + 625) ^ 5 := by
        have h1 : c ^ 5 = a ^ 5 + b ^ 5 := by
          have hb5le : b ^ 5 ≤ c ^ 5 := Nat.pow_le_pow_left hbc.le 5
          omega
        rw [hceq] at h1
        exact h1.symm
      have hb944 : b ≤ 944 := by
        have hgap : a ^ 5 = (b + 625) ^ 5 - b ^ 5 := by
          rw [← hceq]; exact ha5
        exact Aux.b_le_of_fifth (B := 944) hgap (by norm_num) ha1200 (by norm_num)
      have hok := Aux.okb5_625_true a b ha601 ha1200 h32 hb944
      exact Aux.okb_ne hok hb3 heq5
  · -- p = 7
    subst hp7'
    have hc1742 : c ≤ 3911 := by
      by_contra h
      have hcge : 3912 ≤ c := by omega
      have h1 : 3912 ^ 6 ≤ c ^ 6 := Nat.pow_le_pow_left hcge 6
      have h2 : (1200 : Nat) ^ 7 < 3912 ^ 6 := by norm_num
      have h3 : c ^ (7 - 1) ≤ 1200 ^ 7 := hcP
      norm_num at h3
      omega
    rcases hdisj' with ⟨hpa, huv_a, hcb, hS⟩ | ⟨hpa, huv_a, hcb, hS⟩
    · -- case A
      have hub := Aux.caseA_lt hu0 hbpos (by omega : 2 ≤ 7) huv_a hcb hS hlc
      have hu1 : u = 1 := by
        rcases huodd with ⟨mu, hmu⟩
        by_contra hne
        have hu3 : 3 ≤ u := by omega
        have h1 : 3 ^ 7 ≤ u ^ 7 := Nat.pow_le_pow_left hu3 7
        have h2 : (3 : Nat) ^ 7 = 2187 := by norm_num
        omega
      have hcb1 : c - b = 1 := by
        rw [hu1] at hcb; simpa using hcb
      have hva1 : v = a := by
        rw [hu1] at huv_a; simpa using huv_a
      have hgeom : S * (c - b) = c ^ 7 - b ^ 7 := by
        have := geom_sum₂_mul_of_ge (R := Nat) (x := c) (y := b) hbc.le 7
        rw [hSdef]; simpa using this
      have ha7 : a ^ 7 = c ^ 7 - b ^ 7 := by
        rw [← hgeom, hS, hcb1, hva1]
        simp
      have hceq : c = b + 1 := by omega
      have heq7 : a ^ 7 + b ^ 7 = (b + 1) ^ 7 := by
        have hb7le : b ^ 7 ≤ c ^ 7 := Nat.pow_le_pow_left hbc.le 7
        have h1 : c ^ 7 = a ^ 7 + b ^ 7 := by omega
        rw [hceq] at h1
        exact h1.symm
      have h128 : 128 ∣ a + b := by
        have h2p' : 2 ^ (7 : Nat) ∣ a + b := h2p
        norm_num at h2p'
        exact h2p'
      have hb3910 : b ≤ 3910 := by omega
      have hok := Aux.okb7_true a b ha601 ha1200 h128 hb3910
      exact Aux.okb_ne hok hb3 heq7
    · -- case B impossible for p = 7
      have h74 : (7 : Nat) ^ (7 - 1) = 117649 := by norm_num
      rw [h74] at hcb
      have h1 : 117649 * u ^ 7 ≥ 117649 := by
        have : 1 ≤ u ^ 7 := Nat.one_le_pow 7 u (by omega)
        calc (117649 : Nat) = 117649 * 1 := by rw [mul_one]
          _ ≤ 117649 * u ^ 7 := Nat.mul_le_mul_left 117649 this
      omega
  · -- p = 11
    subst hp11'
    have hc2438 : c ≤ 2438 := by
      by_contra h
      have hcge : 2439 ≤ c := by omega
      have h1 : 2439 ^ 10 ≤ c ^ 10 := Nat.pow_le_pow_left hcge 10
      have h2 : (1200 : Nat) ^ 11 < 2439 ^ 10 := by norm_num
      have h3 : c ^ (11 - 1) ≤ 1200 ^ 11 := hcP
      norm_num at h3
      omega
    rcases hdisj' with ⟨hpa, huv_a, hcb, hS⟩ | ⟨hpa, huv_a, hcb, hS⟩
    · -- case A
      have hub := Aux.caseA_lt hu0 hbpos (by omega : 2 ≤ 11) huv_a hcb hS hlc
      have hu1 : u = 1 := by
        rcases huodd with ⟨mu, hmu⟩
        by_contra hne
        have hu2 : 2 ≤ u := by omega
        have h1 : 2 ^ 11 ≤ u ^ 11 := Nat.pow_le_pow_left hu2 11
        norm_num at h1
        omega
      have hcb1 : c - b = 1 := by
        rw [hu1] at hcb; simpa using hcb
      have hva1 : v = a := by
        rw [hu1] at huv_a; simpa using huv_a
      have hgeom : S * (c - b) = c ^ 11 - b ^ 11 := by
        have := geom_sum₂_mul_of_ge (R := Nat) (x := c) (y := b) hbc.le 11
        rw [hSdef]; simpa using this
      have ha11 : a ^ 11 = c ^ 11 - b ^ 11 := by
        rw [← hgeom, hS, hcb1, hva1]
        simp
      have hceq : c = b + 1 := by omega
      have heq11 : a ^ 11 + b ^ 11 = (b + 1) ^ 11 := by
        have hb11le : b ^ 11 ≤ c ^ 11 := Nat.pow_le_pow_left hbc.le 11
        have h1 : c ^ 11 = a ^ 11 + b ^ 11 := by omega
        rw [hceq] at h1
        exact h1.symm
      have h2048 : 2048 ∣ a + b := by
        have h2p' : 2 ^ (11 : Nat) ∣ a + b := h2p
        norm_num at h2p'
        exact h2p'
      have hb2437 : b ≤ 2437 := by omega
      have hok := Aux.okb11_true a b ha601 ha1200 h2048 hb2437
      exact Aux.okb_ne hok hb3 heq11
    · -- case B impossible for p = 11
      have h1110 : (11 : Nat) ^ (11 - 1) = 25937424601 := by norm_num
      rw [h1110] at hcb
      have h1 : 25937424601 * u ^ 11 ≥ 25937424601 := by
        have : 1 ≤ u ^ 11 := Nat.one_le_pow 11 u (by omega)
        calc (25937424601 : Nat) = 25937424601 * 1 := by rw [mul_one]
          _ ≤ 25937424601 * u ^ 11 := Nat.mul_le_mul_left 25937424601 this
      omega
  · -- p = 13 impossible
    subst hp13'
    have hc2166 : c ≤ 2166 := by
      by_contra h
      have hcge : 2167 ≤ c := by omega
      have h1 : 2167 ^ 12 ≤ c ^ 12 := Nat.pow_le_pow_left hcge 12
      have h2 : (1200 : Nat) ^ 13 < 2167 ^ 12 := by norm_num
      have h3 : c ^ (13 - 1) ≤ 1200 ^ 13 := hcP
      norm_num at h3
      omega
    have h8192 : (2 : Nat) ^ 13 = 8192 := by norm_num
    have h2p' : 2 ^ (13 : Nat) ≤ a + b := h2p_le
    have hmax : a + b ≤ 1200 + (c - 1) := by omega
    omega
