import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H1_R2_H1_R1_H1_R1_H1_R1

/-! For a ≤ 75 with a odd and 3 ∣ a, the equation a^3 + b^5 = 4^m is impossible. With
r = m % 20, for each of the 13 possible a and each r < 20 one of the moduli 25, 11, 31, 41 makes
4^r - a^3 a non-fifth-power residue, while 4^20 ≡ 1 modulo all four. This table of 260 residue
cases is checked by kernel reduction, and the reduction of b^5 modulo q is carried by
Nat.pow_mod. -/

open OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H1_R2_H1_R1_H1_R1_H1_R1

namespace Aux

private def fifthOK (q a r : ℕ) : Bool :=
  (List.range q).any (fun x => decide ((x ^ 5 + a ^ 3) % q = 4 ^ r % q))

private def okA (a : ℕ) : Bool :=
  decide (1 < a ∧ a ≤ 75 ∧ a % 2 = 1 ∧ 3 ∣ a)

private def bad (a r : ℕ) : Bool :=
  !fifthOK 25 a r || !fifthOK 11 a r || !fifthOK 31 a r || !fifthOK 41 a r

private def allok : Bool :=
  (List.range 76).all (fun a => (List.range 20).all (fun r => !okA a || bad a r))

set_option maxHeartbeats 4000000 in
private theorem allok_true : allok = true := by decide +kernel

private theorem bad_of_okA {a r : ℕ} (ha : a < 76) (hr : r < 20)
    (h : okA a = true) : bad a r = true := by
  have h1 := List.all_eq_true.mp allok_true a (List.mem_range.mpr ha)
  have h2 := List.all_eq_true.mp h1 r (List.mem_range.mpr hr)
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at h2
  rcases h2 with h' | h'
  · rw [h] at h'
    exact absurd h' (by decide)
  · exact h'

private theorem pow20 (q : ℕ) (h : 4 ^ 20 % q = 1) :
    ∀ m : ℕ, 4 ^ m % q = 4 ^ (m % 20) % q := by
  have hq0 : 0 < q := by
    by_contra hc0
    have h0 : q = 0 := by omega
    rw [h0, Nat.mod_zero] at h
    exact absurd h (by decide)
  have hq : 1 < q := by
    by_contra hc
    have h1 : q = 1 := by omega
    rw [h1] at h
    exact absurd h (by decide)
  intro m
  have hm : 20 * (m / 20) + m % 20 = m := Nat.div_add_mod m 20
  conv_lhs => rw [← hm]
  rw [pow_add, Nat.mul_mod, pow_mul, Nat.pow_mod, h]
  simp [Nat.mod_eq_of_lt hq]

private theorem fifthOK_true {a b m r q : ℕ} (hq : 0 < q) (h420 : 4 ^ 20 % q = 1)
    (hr : r = m % 20) (hcon : a ^ 3 + b ^ 5 = 4 ^ m) : fifthOK q a r = true := by
  rw [fifthOK, List.any_eq_true]
  refine ⟨b % q, List.mem_range.mpr (Nat.mod_lt b hq), ?_⟩
  rw [decide_eq_true_eq]
  have hA : ((b % q) ^ 5 + a ^ 3) % q = (b ^ 5 + a ^ 3) % q := by
    rw [Nat.add_mod ((b % q) ^ 5) (a ^ 3) q, Nat.add_mod (b ^ 5) (a ^ 3) q, Nat.pow_mod b 5 q]
  rw [hA, Nat.add_comm (b ^ 5) (a ^ 3), hcon, pow20 q h420 m, ← hr]

private theorem core (a b m : ℕ) (hle : a ≤ 75) (ha : 1 < a) (ham : a % 2 = 1) (h3 : 3 ∣ a)
    (hcon : a ^ 3 + b ^ 5 = (2 ^ m) ^ 2) : False := by
  have h4 : (2 ^ m) ^ 2 = 4 ^ m := by
    rw [← Nat.pow_mul 2 m 2, show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.pow_mul 2 2 m,
      Nat.mul_comm m 2]
  rw [h4] at hcon
  have hlt : a < 76 := by omega
  have hok : okA a = true := by
    simp only [okA, decide_eq_true_eq]
    exact ⟨ha, by omega, ham, h3⟩
  have hr : m % 20 < 20 := Nat.mod_lt _ (by decide)
  have hbad := bad_of_okA hlt hr hok
  simp only [bad, Bool.or_eq_true, Bool.not_eq_true'] at hbad
  rcases hbad with ((h | h) | h) | h
  · have h1 := fifthOK_true (a := a) (b := b) (m := m) (r := m % 20) (q := 25)
      (by decide) (by decide) rfl hcon
    rw [h1] at h
    exact absurd h (by decide)
  · have h1 := fifthOK_true (a := a) (b := b) (m := m) (r := m % 20) (q := 11)
      (by decide) (by decide) rfl hcon
    rw [h1] at h
    exact absurd h (by decide)
  · have h1 := fifthOK_true (a := a) (b := b) (m := m) (r := m % 20) (q := 31)
      (by decide) (by decide) rfl hcon
    rw [h1] at h
    exact absurd h (by decide)
  · have h1 := fifthOK_true (a := a) (b := b) (m := m) (r := m % 20) (q := 41)
      (by decide) (by decide) rfl hcon
    rw [h1] at h
    exact absurd h (by decide)

end Aux

open Aux in
theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H1_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro a b m hle ha hb hao hbo hg hm ha8 hab h3a hb3 h27a hb9 h1024 h4194 h5 hcon
  exact core a b m hle ha hao h3a hcon
