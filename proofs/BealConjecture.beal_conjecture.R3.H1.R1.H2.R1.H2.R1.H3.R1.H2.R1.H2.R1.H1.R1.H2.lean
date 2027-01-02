import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib
-- Parts of this file are adapted from proofs/BealConjecture.beal_conjecture.R3.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2.lean
-- by the same contributor as this file: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/BealConjecture.beal_conjecture.R3.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2.lean

/-!
# H2 (900 < a ≤ 1200) of BealConjecture.beal_conjecture.R3.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1

No parameters meet all the conditions.  With `S = ∑ k < j, c^k * b^(j-1-k)` the two branch
hypotheses read `u*v = a, c - b = u^4, S = v^4` and `j*u*v = a, c - b = j^3*u^4, S = j*v^4`;
in both branches `(c-b)*S = a^4 = c^j - b^j`, and `S ≥ c^(j-1) ≥ c^4`.

Case `¬ j ∣ a`: `c^4 ≤ S = v^4` gives `c ≤ v ≤ 1200`, and `1 + u^4 ≤ c ≤ v` with `u*v ≤ 1200`
gives `u ≤ 4`.  The parity cases and the mod 16 conditions force `b % 16 ∈ {0, 15}` when
`u ∈ {1, 3}` and `b` odd when `u ∈ {2, 4}`.
* `u = 1`: `c = b + 1 ≥ 16`, so `16^(j-1) ≤ c^(j-1) ≤ v^4 = a^4 ≤ 1200^4` leaves `j ∈ {5, 7, 11}`,
  and `c^(j-1) ≤ v^4 ≤ 1200^4` gives `c ≤ 1200, 112, 17`, i.e. `b ≤ 1199, 111, 16`.
* `u = 2`: `c ≤ v ≤ 600` and `c ≥ 17`, so `17^(j-1) ≤ 600^4` leaves `j ∈ {5, 7}`, with
  `c ≤ 600, 71`, i.e. `b ≤ 584, 55`.
* `u = 3`: `c ≤ v ≤ 400` and `c ≥ 82`, so `82^(j-1) ≤ 400^4` leaves `j = 5`, `b ≤ 319`.
* `u = 4`: `c ≤ v ≤ 300` and `c ≥ 257`, so `257^(j-1) ≤ 300^4` leaves `j = 5`, `b ≤ 44`.

Case `j ∣ a`: `c ≥ j^3 * u^4` and `c^4 ≤ S = j * v^4` give `j^15 * u^20 ≤ (j*u*v)^4 = a^4 ≤ 1200^4`.
Now `7^15 > 1200^4`, so `j = 5`; then `5^15 * 2^20 > 1200^4`, so `u = 1`.  Hence `c = b + 125`,
`a = 5v` with `180 < v ≤ 240`, so `c^4 ≤ 5 * v^4 < (2v)^4` gives `c ≤ 2v ≤ 480`, `b ≤ 355`;
parity with the mod 16 conditions gives `b % 16 ∈ {4, 15}`.

For every row `(u, j, b)` left, `c^j - b^j` must be `u^4 * v^4 = a^4`; the kernel checks that
`c^j - b^j` is not `u^4 * v^4` for the allowed `v` (after filtering by the fourth-power
residues mod 13 and mod 17), which contradicts `a^4 = c^j - b^j`.
-/

namespace Aux

/-- `(c - b) * Σ k < j, c^k b^(j-1-k) = c^j - b^j` in `ℕ` when `b ≤ c`. -/
lemma S_mul (b c j : ℕ) (h : b ≤ c) :
    (∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k)) * (c - b) = c ^ j - b ^ j :=
  geom_sum₂_mul_of_ge h j

/-- The sum is at least its last term `c^(j-1)`. -/
lemma S_ge (b c j : ℕ) (hj : 1 ≤ j) :
    c ^ (j - 1) ≤ ∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k) := by
  have hmem : j - 1 ∈ Finset.range j := Finset.mem_range.mpr (by omega)
  have h := Finset.single_le_sum (f := fun k => c ^ k * b ^ (j - 1 - k))
    (fun k _ => Nat.zero_le _) hmem
  simpa using h

lemma le_of_pow_le (x y n : ℕ) (hn : 0 < n) (h : x ^ n ≤ y ^ n) : x ≤ y :=
  (Nat.pow_le_pow_iff_left (by omega : n ≠ 0)).mp h

/-- `hasScaledRange m d k hi = true` iff some `v` with `hi - k < v ≤ hi` has `m * v^4 = d`. -/
def hasScaledRange (m d : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, hi => (m * hi ^ 4 == d) || hasScaledRange m d k (hi - 1)

lemma hasScaledRange_true {m d : ℕ} : ∀ (k hi : ℕ) {v : ℕ}, 1 ≤ v → v ≤ hi → hi < k + v →
    m * v ^ 4 = d → hasScaledRange m d k hi = true := by
  intro k
  induction k with
  | zero => intro hi v h1 h2 h3 _; omega
  | succ k ih =>
    intro hi v h1 h2 h3 h4
    show ((m * hi ^ 4 == d) || hasScaledRange m d k (hi - 1)) = true
    rw [Bool.or_eq_true_iff]
    rcases Nat.lt_or_ge v hi with hlt | hge
    · exact Or.inr (ih (hi - 1) h1 (by omega) (by omega) h4)
    · refine Or.inl ?_
      have hv : v = hi := by omega
      rw [← hv, h4]
      simp

/-- Fourth-power residues modulo 13 and modulo 17. -/
def ok13 (r : ℕ) : Bool := r == 0 || r == 1 || r == 3 || r == 9

def ok17 (r : ℕ) : Bool := r == 0 || r == 1 || r == 4 || r == 13 || r == 16

lemma ok13_fourth (x : ℕ) : ok13 (x ^ 4 % 13) = true := by
  have hf : ∀ i : Fin 13, ok13 (i.val ^ 4 % 13) = true := by decide +kernel
  rw [Nat.pow_mod x 4 13]
  exact hf ⟨x % 13, Nat.mod_lt x (by norm_num)⟩

lemma ok17_fourth (x : ℕ) : ok17 (x ^ 4 % 17) = true := by
  have hf : ∀ i : Fin 17, ok17 (i.val ^ 4 % 17) = true := by decide +kernel
  rw [Nat.pow_mod x 4 17]
  exact hf ⟨x % 17, Nat.mod_lt x (by norm_num)⟩

def rowA1 (j b : ℕ) : Bool :=
  !(b % 16 == 0 || b % 16 == 15) ||
    !(ok13 (((b + 1) ^ j - b ^ j) % 13)) ||
    !(ok17 (((b + 1) ^ j - b ^ j) % 17)) ||
    !(hasScaledRange 1 ((b + 1) ^ j - b ^ j) (1200 - max (b + 1) 901 + 1) 1200)

def rowA2 (j b : ℕ) : Bool :=
  !(b % 2 == 1) ||
    !(ok13 (((b + 16) ^ j - b ^ j) % 13)) ||
    !(ok17 (((b + 16) ^ j - b ^ j) % 17)) ||
    !(hasScaledRange 16 ((b + 16) ^ j - b ^ j) (600 - max (b + 16) 451 + 1) 600)

def rowA3 (j b : ℕ) : Bool :=
  !(b % 16 == 0 || b % 16 == 15) ||
    !(ok13 (((b + 81) ^ j - b ^ j) % 13)) ||
    !(ok17 (((b + 81) ^ j - b ^ j) % 17)) ||
    !(hasScaledRange 81 ((b + 81) ^ j - b ^ j) (400 - max (b + 81) 301 + 1) 400)

def rowA4 (j b : ℕ) : Bool :=
  !(b % 2 == 1) ||
    !(ok13 (((b + 256) ^ j - b ^ j) % 13)) ||
    !(ok17 (((b + 256) ^ j - b ^ j) % 17)) ||
    !(hasScaledRange 256 ((b + 256) ^ j - b ^ j) (300 - max (b + 256) 226 + 1) 300)

def rowB (b : ℕ) : Bool :=
  !(b % 16 == 4 || b % 16 == 15) ||
    !(hasScaledRange 625 ((b + 125) ^ 5 - b ^ 5) 60 240)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
lemma rowsA1_5 : ∀ i : Fin 1199, rowA1 5 (i.val + 1) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
lemma rowsA1_7 : ∀ i : Fin 111, rowA1 7 (i.val + 1) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
lemma rowsA1_11 : ∀ i : Fin 16, rowA1 11 (i.val + 1) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
lemma rowsA2_5 : ∀ i : Fin 584, rowA2 5 (i.val + 1) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
lemma rowsA2_7 : ∀ i : Fin 55, rowA2 7 (i.val + 1) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
lemma rowsA3_5 : ∀ i : Fin 319, rowA3 5 (i.val + 1) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
lemma rowsA4_5 : ∀ i : Fin 44, rowA4 5 (i.val + 1) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
lemma rowsB : ∀ i : Fin 355, rowB (i.val + 1) = true := by decide +kernel

lemma A1_false {j b v : ℕ} (hrow : rowA1 j b = true)
    (hside : b % 16 = 0 ∨ b % 16 = 15)
    (hv1 : 1 ≤ v) (hvhi : v ≤ 1200) (hvlo : max (b + 1) 901 ≤ v)
    (hv4 : 1 * v ^ 4 = (b + 1) ^ j - b ^ j) : False := by
  have hbeq : (b % 16 == 0 || b % 16 == 15) = true := by rcases hside with h | h <;> simp [h]
  have hd : (b + 1) ^ j - b ^ j = (1 * v) ^ 4 := by rw [← hv4]; ring
  have h13 : ok13 (((b + 1) ^ j - b ^ j) % 13) = true := by rw [hd]; exact ok13_fourth (1 * v)
  have h17 : ok17 (((b + 1) ^ j - b ^ j) % 17) = true := by rw [hd]; exact ok17_fourth (1 * v)
  have hft : hasScaledRange 1 ((b + 1) ^ j - b ^ j) (1200 - max (b + 1) 901 + 1) 1200 = true := by
    refine hasScaledRange_true (1200 - max (b + 1) 901 + 1) 1200 hv1 hvhi ?_ hv4
    omega
  simp only [rowA1, hbeq, Bool.not_true, Bool.false_or] at hrow
  rw [h13, h17] at hrow
  simp only [Bool.not_true, Bool.false_or] at hrow
  rw [hft] at hrow
  exact absurd hrow (by decide)

lemma A2_false {j b v : ℕ} (hrow : rowA2 j b = true)
    (hside : b % 2 = 1)
    (hv1 : 1 ≤ v) (hvhi : v ≤ 600) (hvlo : max (b + 16) 451 ≤ v)
    (hv4 : 16 * v ^ 4 = (b + 16) ^ j - b ^ j) : False := by
  have hbeq : (b % 2 == 1) = true := by simp [hside]
  have hd : (b + 16) ^ j - b ^ j = (2 * v) ^ 4 := by rw [← hv4]; ring
  have h13 : ok13 (((b + 16) ^ j - b ^ j) % 13) = true := by rw [hd]; exact ok13_fourth (2 * v)
  have h17 : ok17 (((b + 16) ^ j - b ^ j) % 17) = true := by rw [hd]; exact ok17_fourth (2 * v)
  have hft : hasScaledRange 16 ((b + 16) ^ j - b ^ j) (600 - max (b + 16) 451 + 1) 600 = true := by
    refine hasScaledRange_true (600 - max (b + 16) 451 + 1) 600 hv1 hvhi ?_ hv4
    omega
  simp only [rowA2, hbeq, Bool.not_true, Bool.false_or] at hrow
  rw [h13, h17] at hrow
  simp only [Bool.not_true, Bool.false_or] at hrow
  rw [hft] at hrow
  exact absurd hrow (by decide)

lemma A3_false {j b v : ℕ} (hrow : rowA3 j b = true)
    (hside : b % 16 = 0 ∨ b % 16 = 15)
    (hv1 : 1 ≤ v) (hvhi : v ≤ 400) (hvlo : max (b + 81) 301 ≤ v)
    (hv4 : 81 * v ^ 4 = (b + 81) ^ j - b ^ j) : False := by
  have hbeq : (b % 16 == 0 || b % 16 == 15) = true := by rcases hside with h | h <;> simp [h]
  have hd : (b + 81) ^ j - b ^ j = (3 * v) ^ 4 := by rw [← hv4]; ring
  have h13 : ok13 (((b + 81) ^ j - b ^ j) % 13) = true := by rw [hd]; exact ok13_fourth (3 * v)
  have h17 : ok17 (((b + 81) ^ j - b ^ j) % 17) = true := by rw [hd]; exact ok17_fourth (3 * v)
  have hft : hasScaledRange 81 ((b + 81) ^ j - b ^ j) (400 - max (b + 81) 301 + 1) 400 = true := by
    refine hasScaledRange_true (400 - max (b + 81) 301 + 1) 400 hv1 hvhi ?_ hv4
    omega
  simp only [rowA3, hbeq, Bool.not_true, Bool.false_or] at hrow
  rw [h13, h17] at hrow
  simp only [Bool.not_true, Bool.false_or] at hrow
  rw [hft] at hrow
  exact absurd hrow (by decide)

lemma A4_false {j b v : ℕ} (hrow : rowA4 j b = true)
    (hside : b % 2 = 1)
    (hv1 : 1 ≤ v) (hvhi : v ≤ 300) (hvlo : max (b + 256) 226 ≤ v)
    (hv4 : 256 * v ^ 4 = (b + 256) ^ j - b ^ j) : False := by
  have hbeq : (b % 2 == 1) = true := by simp [hside]
  have hd : (b + 256) ^ j - b ^ j = (4 * v) ^ 4 := by rw [← hv4]; ring
  have h13 : ok13 (((b + 256) ^ j - b ^ j) % 13) = true := by rw [hd]; exact ok13_fourth (4 * v)
  have h17 : ok17 (((b + 256) ^ j - b ^ j) % 17) = true := by rw [hd]; exact ok17_fourth (4 * v)
  have hft : hasScaledRange 256 ((b + 256) ^ j - b ^ j) (300 - max (b + 256) 226 + 1) 300 = true := by
    refine hasScaledRange_true (300 - max (b + 256) 226 + 1) 300 hv1 hvhi ?_ hv4
    omega
  simp only [rowA4, hbeq, Bool.not_true, Bool.false_or] at hrow
  rw [h13, h17] at hrow
  simp only [Bool.not_true, Bool.false_or] at hrow
  rw [hft] at hrow
  exact absurd hrow (by decide)

lemma B_false {b v : ℕ} (hrow : rowB b = true)
    (hside : b % 16 = 4 ∨ b % 16 = 15)
    (hv1 : 1 ≤ v) (hvhi : v ≤ 240) (hvlo : 181 ≤ v)
    (hv4 : 625 * v ^ 4 = (b + 125) ^ 5 - b ^ 5) : False := by
  have hbeq : (b % 16 == 4 || b % 16 == 15) = true := by
    rcases hside with h | h <;> simp [h]
  have hft : hasScaledRange 625 ((b + 125) ^ 5 - b ^ 5) 60 240 = true := by
    refine hasScaledRange_true 60 240 hv1 hvhi ?_ hv4
    omega
  simp only [rowB, hbeq, Bool.not_true, Bool.false_or] at hrow
  rw [hft] at hrow
  exact absurd hrow (by decide)

end Aux

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro a b c j u v h900 ha1200 ha hb hbc hab hac hbcop hjp hjodd hj5 hu hv hvod hnjv huv
    hpar hevena hevenb hevenc hbranch
  have hbcl : b ≤ c := le_of_lt hbc
  have hSge : c ^ (j - 1) ≤ ∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k) :=
    Aux.S_ge b c j (by omega)
  have hcpow4 : c ^ 4 ≤ c ^ (j - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hA4 : a ^ 4 = c ^ j - b ^ j := by
    have h := hbranch
    rcases h with ⟨_, huv, hcb, hS⟩ | ⟨_, hjuv, hcb, hS⟩
    · rw [← Aux.S_mul b c j hbcl]
      rw [hS, hcb, ← huv]
      ring
    · rw [← Aux.S_mul b c j hbcl]
      rw [hS, hcb, ← hjuv]
      ring
  have ha4le : a ^ 4 ≤ 1200 ^ 4 := Nat.pow_le_pow_left ha1200 4
  rcases hbranch with ⟨hnj, huv_eq, hcb, hS⟩ | ⟨hjdiv, hjuv_eq, hcb, hS⟩
  · -- ===== Case A: ¬ j ∣ a =====
    have hvc : c ≤ v := by
      apply Aux.le_of_pow_le c v 4 (by norm_num)
      rw [← hS]
      exact le_trans hcpow4 hSge
    have hva : v ≤ 1200 := by
      have h1 : v ≤ u * v := by
        have hu1 : 1 ≤ u := by omega
        simpa using Nat.mul_le_mul_right v hu1
      omega
    have hu4le : u ≤ 4 := by
      by_contra hcon
      push_neg at hcon
      have hu5 : 5 ≤ u := by omega
      have h1 : u ^ 4 + 1 ≤ v := by omega
      have h2 : u * (u ^ 4 + 1) ≤ u * v := Nat.mul_le_mul_left u h1
      have h3 : u * (u ^ 4 + 1) = u ^ 5 + u := by ring
      have h4 : 3125 ≤ u ^ 5 := by
        have := Nat.pow_le_pow_left hu5 5
        norm_num at this
        exact this
      omega
    interval_cases u
    · -- u = 1
      have hav : a = v := by omega
      have hc1 : c = b + 1 := by omega
      have haodd : Odd a := by rw [hav]; exact hvod
      have hmod : b % 16 = 0 ∨ b % 16 = 15 := by
        rcases hpar with ⟨haE, _⟩ | ⟨_, hbE, _⟩ | ⟨_, _, hcE⟩
        · rcases haodd with ⟨s, hs⟩
          rcases haE with ⟨t, ht⟩
          omega
        · left
          have := hevenb hbE
          omega
        · exact Or.inr (hevenc hcE)
      have hc16 : 16 ≤ c := by omega
      have h16 : 16 ^ (j - 1) ≤ 1200 ^ 4 := by
        calc 16 ^ (j - 1) ≤ c ^ (j - 1) := Nat.pow_le_pow_left hc16 _
          _ ≤ ∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k) := hSge
          _ = v ^ 4 := hS
          _ = a ^ 4 := by rw [hav]
          _ ≤ 1200 ^ 4 := ha4le
      have hj11 : j ≤ 11 := by
        by_contra hcon
        have h12 : 11 ≤ j - 1 := by omega
        have h' : 16 ^ 11 ≤ 16 ^ (j - 1) := Nat.pow_le_pow_right (by norm_num) h12
        norm_num at h' h16
        omega
      have hvlo : max (b + 1) 901 ≤ v := max_le (by omega) (by omega)
      interval_cases j
      · -- j = 5
        have hb1199 : b ≤ 1199 := by
          have h1 : c ^ 4 ≤ 1200 ^ 4 := by
            calc c ^ 4 ≤ ∑ k ∈ Finset.range 5, c ^ k * b ^ (5 - 1 - k) := by simpa using hSge
              _ = v ^ 4 := hS
              _ = a ^ 4 := by rw [hav]
              _ ≤ 1200 ^ 4 := ha4le
          have hc1200 : c ≤ 1200 := Aux.le_of_pow_le c 1200 4 (by norm_num) h1
          omega
        have hrow : Aux.rowA1 5 b = true := by
          have h := Aux.rowsA1_5 ⟨b - 1, by omega⟩
          rwa [show b - 1 + 1 = b from by omega] at h
        have hv4 : 1 * v ^ 4 = (b + 1) ^ 5 - b ^ 5 := by rw [← hc1, ← hA4, ← huv_eq]; ring
        exact False.elim (Aux.A1_false hrow hmod (by omega) hva hvlo hv4)
      · norm_num at hjp
      · -- j = 7
        have hb111 : b ≤ 111 := by
          have h1 : c ^ 6 ≤ 1200 ^ 4 := by
            calc c ^ 6 ≤ ∑ k ∈ Finset.range 7, c ^ k * b ^ (7 - 1 - k) := by simpa using hSge
              _ = v ^ 4 := hS
              _ = a ^ 4 := by rw [hav]
              _ ≤ 1200 ^ 4 := ha4le
          have hc112 : c ≤ 112 := by
            by_contra hcon
            push_neg at hcon
            have h' : 113 ^ 6 ≤ c ^ 6 := Nat.pow_le_pow_left hcon 6
            norm_num at h'
            omega
          omega
        have hrow : Aux.rowA1 7 b = true := by
          have h := Aux.rowsA1_7 ⟨b - 1, by omega⟩
          rwa [show b - 1 + 1 = b from by omega] at h
        have hv4 : 1 * v ^ 4 = (b + 1) ^ 7 - b ^ 7 := by rw [← hc1, ← hA4, ← huv_eq]; ring
        exact False.elim (Aux.A1_false hrow hmod (by omega) hva hvlo hv4)
      · norm_num at hjp
      · norm_num at hjp
      · norm_num at hjp
      · -- j = 11
        have hb16 : b ≤ 16 := by
          have h1 : c ^ 10 ≤ 1200 ^ 4 := by
            calc c ^ 10 ≤ ∑ k ∈ Finset.range 11, c ^ k * b ^ (11 - 1 - k) := by simpa using hSge
              _ = v ^ 4 := hS
              _ = a ^ 4 := by rw [hav]
              _ ≤ 1200 ^ 4 := ha4le
          have hc17 : c ≤ 17 := by
            by_contra hcon
            push_neg at hcon
            have h' : 18 ^ 10 ≤ c ^ 10 := Nat.pow_le_pow_left hcon 10
            norm_num at h'
            omega
          omega
        have hrow : Aux.rowA1 11 b = true := by
          have h := Aux.rowsA1_11 ⟨b - 1, by omega⟩
          rwa [show b - 1 + 1 = b from by omega] at h
        have hv4 : 1 * v ^ 4 = (b + 1) ^ 11 - b ^ 11 := by rw [← hc1, ← hA4, ← huv_eq]; ring
        exact False.elim (Aux.A1_false hrow hmod (by omega) hva hvlo hv4)
    · -- u = 2
      have hc16' : c = b + 16 := by omega
      have haeven : Even a := ⟨v, by omega⟩
      have hbod : b % 2 = 1 := by
        rcases hpar with ⟨_, hbO, _⟩ | ⟨haO, _⟩ | ⟨haO, _⟩
        · rcases hbO with ⟨s, hs⟩
          omega
        · rcases haeven with ⟨s, hs⟩
          rcases haO with ⟨t, ht⟩
          omega
        · rcases haeven with ⟨s, hs⟩
          rcases haO with ⟨t, ht⟩
          omega
      have hv600 : v ≤ 600 := by omega
      have hc17 : 17 ≤ c := by omega
      have h17 : 17 ^ (j - 1) ≤ 600 ^ 4 := by
        calc 17 ^ (j - 1) ≤ c ^ (j - 1) := Nat.pow_le_pow_left hc17 _
          _ ≤ ∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k) := hSge
          _ = v ^ 4 := hS
          _ ≤ 600 ^ 4 := Nat.pow_le_pow_left hv600 4
      have hj10 : j ≤ 10 := by
        by_contra hcon
        have h10 : 10 ≤ j - 1 := by omega
        have h' : 17 ^ 10 ≤ 17 ^ (j - 1) := Nat.pow_le_pow_right (by norm_num) h10
        norm_num at h' h17
        omega
      have hvlo : max (b + 16) 451 ≤ v := max_le (by omega) (by omega)
      interval_cases j
      · -- j = 5
        have hb584 : b ≤ 584 := by
          have h1 : c ^ 4 ≤ 600 ^ 4 := by
            calc c ^ 4 ≤ ∑ k ∈ Finset.range 5, c ^ k * b ^ (5 - 1 - k) := by simpa using hSge
              _ = v ^ 4 := hS
              _ ≤ 600 ^ 4 := Nat.pow_le_pow_left hv600 4
          have hc600 : c ≤ 600 := Aux.le_of_pow_le c 600 4 (by norm_num) h1
          omega
        have hrow : Aux.rowA2 5 b = true := by
          have h := Aux.rowsA2_5 ⟨b - 1, by omega⟩
          rwa [show b - 1 + 1 = b from by omega] at h
        have hv4 : 16 * v ^ 4 = (b + 16) ^ 5 - b ^ 5 := by rw [← hc16', ← hA4, ← huv_eq]; ring
        exact False.elim (Aux.A2_false hrow hbod (by omega) hv600 hvlo hv4)
      · norm_num at hjp
      · -- j = 7
        have hb55 : b ≤ 55 := by
          have h1 : c ^ 6 ≤ 600 ^ 4 := by
            calc c ^ 6 ≤ ∑ k ∈ Finset.range 7, c ^ k * b ^ (7 - 1 - k) := by simpa using hSge
              _ = v ^ 4 := hS
              _ ≤ 600 ^ 4 := Nat.pow_le_pow_left hv600 4
          have hc71 : c ≤ 71 := by
            by_contra hcon
            push_neg at hcon
            have h' : 72 ^ 6 ≤ c ^ 6 := Nat.pow_le_pow_left hcon 6
            norm_num at h'
            omega
          omega
        have hrow : Aux.rowA2 7 b = true := by
          have h := Aux.rowsA2_7 ⟨b - 1, by omega⟩
          rwa [show b - 1 + 1 = b from by omega] at h
        have hv4 : 16 * v ^ 4 = (b + 16) ^ 7 - b ^ 7 := by rw [← hc16', ← hA4, ← huv_eq]; ring
        exact False.elim (Aux.A2_false hrow hbod (by omega) hv600 hvlo hv4)
      · norm_num at hjp
      · norm_num at hjp
      · norm_num at hjp
    · -- u = 3
      have hc81 : c = b + 81 := by omega
      have haodd : Odd a := by
        obtain ⟨s, hs⟩ := hvod
        refine ⟨3 * s + 1, ?_⟩
        omega
      have hmod : b % 16 = 0 ∨ b % 16 = 15 := by
        rcases hpar with ⟨haE, _⟩ | ⟨_, hbE, _⟩ | ⟨_, _, hcE⟩
        · rcases haodd with ⟨s, hs⟩
          rcases haE with ⟨t, ht⟩
          omega
        · left
          have := hevenb hbE
          omega
        · exact Or.inr (hevenc hcE)
      have hv400 : v ≤ 400 := by omega
      have hc82 : 82 ≤ c := by omega
      have h82 : 82 ^ (j - 1) ≤ 400 ^ 4 := by
        calc 82 ^ (j - 1) ≤ c ^ (j - 1) := Nat.pow_le_pow_left hc82 _
          _ ≤ ∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k) := hSge
          _ = v ^ 4 := hS
          _ ≤ 400 ^ 4 := Nat.pow_le_pow_left hv400 4
      have hj6 : j ≤ 6 := by
        by_contra hcon
        have h6 : 6 ≤ j - 1 := by omega
        have h' : 82 ^ 6 ≤ 82 ^ (j - 1) := Nat.pow_le_pow_right (by norm_num) h6
        norm_num at h' h82
        omega
      have hvlo : max (b + 81) 301 ≤ v := max_le (by omega) (by omega)
      interval_cases j
      · -- j = 5
        have hb319 : b ≤ 319 := by
          have h1 : c ^ 4 ≤ 400 ^ 4 := by
            calc c ^ 4 ≤ ∑ k ∈ Finset.range 5, c ^ k * b ^ (5 - 1 - k) := by simpa using hSge
              _ = v ^ 4 := hS
              _ ≤ 400 ^ 4 := Nat.pow_le_pow_left hv400 4
          have hc400 : c ≤ 400 := Aux.le_of_pow_le c 400 4 (by norm_num) h1
          omega
        have hrow : Aux.rowA3 5 b = true := by
          have h := Aux.rowsA3_5 ⟨b - 1, by omega⟩
          rwa [show b - 1 + 1 = b from by omega] at h
        have hv4 : 81 * v ^ 4 = (b + 81) ^ 5 - b ^ 5 := by rw [← hc81, ← hA4, ← huv_eq]; ring
        exact False.elim (Aux.A3_false hrow hmod (by omega) hv400 hvlo hv4)
      · norm_num at hjp
    · -- u = 4
      have hc256 : c = b + 256 := by omega
      have haeven : Even a := ⟨2 * v, by omega⟩
      have hbod : b % 2 = 1 := by
        rcases hpar with ⟨_, hbO, _⟩ | ⟨haO, _⟩ | ⟨haO, _⟩
        · rcases hbO with ⟨s, hs⟩
          omega
        · rcases haeven with ⟨s, hs⟩
          rcases haO with ⟨t, ht⟩
          omega
        · rcases haeven with ⟨s, hs⟩
          rcases haO with ⟨t, ht⟩
          omega
      have hv300 : v ≤ 300 := by omega
      have hc257 : 257 ≤ c := by omega
      have h257 : 257 ^ (j - 1) ≤ 300 ^ 4 := by
        calc 257 ^ (j - 1) ≤ c ^ (j - 1) := Nat.pow_le_pow_left hc257 _
          _ ≤ ∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k) := hSge
          _ = v ^ 4 := hS
          _ ≤ 300 ^ 4 := Nat.pow_le_pow_left hv300 4
      have hj5' : j ≤ 5 := by
        by_contra hcon
        have h5 : 5 ≤ j - 1 := by omega
        have h' : 257 ^ 5 ≤ 257 ^ (j - 1) := Nat.pow_le_pow_right (by norm_num) h5
        norm_num at h' h257
        omega
      have hj5eq : j = 5 := by omega
      subst hj5eq
      have hb44 : b ≤ 44 := by
        have h1 : c ^ 4 ≤ 300 ^ 4 := by
          calc c ^ 4 ≤ ∑ k ∈ Finset.range 5, c ^ k * b ^ (5 - 1 - k) := by simpa using hSge
            _ = v ^ 4 := hS
            _ ≤ 300 ^ 4 := Nat.pow_le_pow_left hv300 4
        have hc300 : c ≤ 300 := Aux.le_of_pow_le c 300 4 (by norm_num) h1
        omega
      have hrow : Aux.rowA4 5 b = true := by
        have h := Aux.rowsA4_5 ⟨b - 1, by omega⟩
        rwa [show b - 1 + 1 = b from by omega] at h
      have hv4 : 256 * v ^ 4 = (b + 256) ^ 5 - b ^ 5 := by rw [← hc256, ← hA4, ← huv_eq]; ring
      exact False.elim (Aux.A4_false hrow hbod (by omega) hv300 (by omega) hv4)
  · -- ===== Case B: j ∣ a =====
    have hcB : c = b + j ^ 3 * u ^ 4 := by omega
    have h1 : c ^ 4 ≤ j * v ^ 4 := by
      calc c ^ 4 ≤ c ^ (j - 1) := hcpow4
        _ ≤ ∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k) := hSge
        _ = j * v ^ 4 := hS
    have hcge : j ^ 3 * u ^ 4 ≤ c := by omega
    have hju : j * u * v ≤ 1200 := by omega
    have hj15 : j ^ 15 * u ^ 20 ≤ 1200 ^ 4 := by
      have hA : (j ^ 3 * u ^ 4) ^ 4 ≤ c ^ 4 := Nat.pow_le_pow_left hcge 4
      have hB : (j ^ 3 * u ^ 4) ^ 4 ≤ j * v ^ 4 := le_trans hA h1
      have hC : j ^ 3 * u ^ 4 * (j ^ 3 * u ^ 4) ^ 4 ≤ j ^ 3 * u ^ 4 * (j * v ^ 4) :=
        Nat.mul_le_mul_left _ hB
      have hD : j ^ 3 * u ^ 4 * (j ^ 3 * u ^ 4) ^ 4 = j ^ 15 * u ^ 20 := by ring
      have hE : j ^ 3 * u ^ 4 * (j * v ^ 4) = (j * u * v) ^ 4 := by ring
      have hF : (j * u * v) ^ 4 ≤ 1200 ^ 4 := Nat.pow_le_pow_left hju 4
      omega
    have hj5eq : j = 5 := by
      by_contra hne
      have hj7 : 7 ≤ j := by
        by_contra hcon
        have hle6 : j ≤ 6 := by omega
        interval_cases j
        · exact hne rfl
        · norm_num at hjp
      have h1 : 7 ^ 15 ≤ j ^ 15 := Nat.pow_le_pow_left hj7 15
      have h2 : 1 ≤ u ^ 20 := Nat.one_le_pow 20 u hu
      have h3 : j ^ 15 ≤ j ^ 15 * u ^ 20 := by
        simpa using Nat.mul_le_mul_left (j ^ 15) h2
      have e1 : (7 : ℕ) ^ 15 = 4747561509943 := by norm_num
      have e2 : (1200 : ℕ) ^ 4 = 2073600000000 := by norm_num
      omega
    subst hj5eq
    have hu1eq : u = 1 := by
      by_contra hne
      have hu2 : 2 ≤ u := by omega
      have h1 : 2 ^ 20 ≤ u ^ 20 := Nat.pow_le_pow_left hu2 20
      have h2 : 5 ^ 15 * 2 ^ 20 ≤ 5 ^ 15 * u ^ 20 := Nat.mul_le_mul_left (5 ^ 15) h1
      have e1 : (5 : ℕ) ^ 15 * 2 ^ 20 = 32000000000000000 := by norm_num
      have e2 : (1200 : ℕ) ^ 4 = 2073600000000 := by norm_num
      omega
    subst hu1eq
    have hc125 : c = b + 125 := by
      have h5 : (5 : ℕ) ^ 3 = 125 := by norm_num
      have := hcB
      rw [h5] at this
      simpa using this
    have hav5 : a = 5 * v := by
      have := hjuv_eq
      norm_num at this
      omega
    have hv240 : v ≤ 240 := by omega
    have hc2v : c ≤ 2 * v := by
      by_contra hcon
      have hlt : 2 * v < c := by omega
      have h' : (2 * v) ^ 4 ≤ c ^ 4 := Nat.pow_le_pow_left (by omega) 4
      have h16 : (2 * v) ^ 4 = 16 * v ^ 4 := by ring
      have hpos : 0 < v ^ 4 := pow_pos hv 4
      have h5 : 5 * v ^ 4 < (2 * v) ^ 4 := by rw [h16]; omega
      omega
    have hb355 : b ≤ 355 := by omega
    have h181 : 181 ≤ v := by omega
    have haodd : Odd a := by
      obtain ⟨s, hs⟩ := hvod
      rw [hav5]
      exact ⟨5 * s + 2, by omega⟩
    have hmod : b % 16 = 4 ∨ b % 16 = 15 := by
      rcases hpar with ⟨haE, _⟩ | ⟨_, hbE, _⟩ | ⟨_, _, hcE⟩
      · rcases haodd with ⟨s, hs⟩
        rcases haE with ⟨t, ht⟩
        omega
      · left
        have := hevenb hbE
        omega
      · exact Or.inr (hevenc hcE)
    have hrow : Aux.rowB b = true := by
      have h := Aux.rowsB ⟨b - 1, by omega⟩
      rwa [show b - 1 + 1 = b from by omega] at h
    have hv4 : 625 * v ^ 4 = (b + 125) ^ 5 - b ^ 5 := by rw [← hc125, ← hA4, hav5]; ring
    exact False.elim (Aux.B_false hrow hmod (by omega) hv240 h181 hv4)
