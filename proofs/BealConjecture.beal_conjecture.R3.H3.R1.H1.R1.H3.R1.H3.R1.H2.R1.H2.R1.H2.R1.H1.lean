import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-!
Write n = s^r = a + b and p = a*b. The hypotheses give
t^r + 5 p n^2 = n^4 + 5 p^2, i.e. n^4 - t^r = 5 p (n^2 - p).
Because a <= 40 and b < n we have p < 40 n, so 5 p (n^2 - p) < 200 n^3.
On the other hand t < s^4 gives t^r <= (s^4 - 1)^r, so
n^4 - t^r >= (s^4)^r - (s^4 - 1)^r, and this deficit is at least 200 n^3
whenever s >= 4, or s = 3 and r >= 8 (key inequality
r 15^(r-1) s^(r-4) >= 200 16^(r-1)). Contradiction.
The remaining cases: s = 2 forces t = 11 by t < 16, t = 1 mod 10, 11 <= t,
against t = 5 mod 8; s = 3, r = 7 gives t <= 71 but t^7 > n^4 - 200 n^3 > 71^7.
-/

namespace Aux

open scoped BigOperators

theorem binom_lower (b k : ℕ) (hk : 1 ≤ k) : b ^ k + k * b ^ (k - 1) ≤ (b + 1) ^ k := by
  rw [add_pow b 1 k]
  simp only [one_pow, mul_one]
  have hkm : k - 1 + 1 = k := by omega
  have h1 : k - 1 < k + 1 := by omega
  have h2 : k < k + 1 := by omega
  have hsub : ({k - 1, k} : Finset ℕ) ⊆ Finset.range (k + 1) := by
    intro x hx
    simp at hx
    rcases hx with rfl | rfl <;> simp [Finset.mem_range, h1, h2]
  have hne : (k - 1) ≠ k := by omega
  calc b ^ k + k * b ^ (k - 1)
      = ∑ m ∈ ({k - 1, k} : Finset ℕ), b ^ m * Nat.choose k m := by
        rw [Finset.sum_pair hne]
        have hc : Nat.choose k (k - 1) = k := by
          rw [← hkm]
          exact Nat.choose_succ_self_right (k - 1)
        rw [hc, Nat.choose_self, mul_one, mul_comm]
        omega
    _ ≤ ∑ m ∈ Finset.range (k + 1), b ^ m * Nat.choose k m :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro i _ _; positivity)

theorem pow_sub_lower (b c k : ℕ) (hb : b < c) (hk : 1 ≤ k) :
    k * b ^ (k - 1) ≤ c ^ k - b ^ k := by
  have h1 : b + 1 ≤ c := hb
  have h2 : (b + 1) ^ k ≤ c ^ k := Nat.pow_le_pow_left h1 k
  have h3 := binom_lower b k hk
  omega

/-- Key inequality for s >= 4. -/
theorem key1 (r : ℕ) (hr : 7 ≤ r) :
    200 * 2 ^ (2 * r + 4) ≤ r * 15 ^ (r - 1) := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
      have h15 : 15 ^ r = 15 * 15 ^ (r - 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega]
        rw [pow_succ', mul_comm]
      rw [Nat.add_sub_cancel, show 2 * (r + 1) + 4 = (2 * r + 4) + 2 by omega, pow_add, h15]
      calc 200 * (2 ^ (2 * r + 4) * 2 ^ 2)
          = 4 * (200 * 2 ^ (2 * r + 4)) := by ring
        _ ≤ 4 * (r * 15 ^ (r - 1)) := Nat.mul_le_mul_left 4 ih
        _ = (4 * r) * 15 ^ (r - 1) := by ring
        _ ≤ (15 * (r + 1)) * 15 ^ (r - 1) := Nat.mul_le_mul_right _ (by omega)
        _ = (r + 1) * (15 * 15 ^ (r - 1)) := by ring

/-- Key inequality for s = 3, r >= 8. -/
theorem key2 (r : ℕ) (hr : 8 ≤ r) :
    200 * 16 ^ (r - 1) ≤ r * 15 ^ (r - 1) * 3 ^ (r - 4) := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
      have h16 : 16 ^ r = 16 * 16 ^ (r - 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega]
        rw [pow_succ', mul_comm]
      have h15 : 15 ^ r = 15 * 15 ^ (r - 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega]
        rw [pow_succ', mul_comm]
      have h3 : 3 ^ (r - 3) = 3 * 3 ^ (r - 4) := by
        conv_lhs => rw [show r - 3 = (r - 4) + 1 by omega]
        rw [pow_succ', mul_comm]
      have e4 : r + 1 - 4 = r - 3 := by omega
      rw [Nat.add_sub_cancel, e4, h16, h15, h3]
      calc 200 * (16 * 16 ^ (r - 1))
          = 16 * (200 * 16 ^ (r - 1)) := by ring
        _ ≤ 16 * (r * 15 ^ (r - 1) * 3 ^ (r - 4)) := Nat.mul_le_mul_left 16 ih
        _ = (16 * r) * (15 ^ (r - 1) * 3 ^ (r - 4)) := by ring
        _ ≤ (45 * (r + 1)) * (15 ^ (r - 1) * 3 ^ (r - 4)) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = (r + 1) * (15 * 15 ^ (r - 1)) * (3 * 3 ^ (r - 4)) := by ring

/-- The combined key inequality. -/
theorem key_all (s r : ℕ) (hs : 3 ≤ s) (hr : 7 ≤ r) (hcase : 4 ≤ s ∨ 8 ≤ r) :
    200 * 16 ^ (r - 1) ≤ r * 15 ^ (r - 1) * s ^ (r - 4) := by
  rcases hcase with hs4 | hr8
  · have hpow : 2 ^ (2 * r - 8) ≤ s ^ (r - 4) := by
      have h1 : (2 ^ 2) ^ (r - 4) ≤ s ^ (r - 4) :=
        Nat.pow_le_pow_left (by omega : (4:ℕ) ≤ s) (r - 4)
      have e : (2 ^ 2) ^ (r - 4) = 2 ^ (2 * r - 8) := by
        rw [← pow_mul]
        congr 1
        omega
      rwa [e] at h1
    have hk := key1 r hr
    have h2 : 2 ^ (2 * r + 4) * 2 ^ (2 * r - 8) = 16 ^ (r - 1) := by
      have e16 : (16 : ℕ) = 2 ^ 4 := by norm_num
      rw [e16, ← pow_mul, ← pow_add]
      congr 1
      omega
    calc 200 * 16 ^ (r - 1)
        = 200 * (2 ^ (2 * r + 4) * 2 ^ (2 * r - 8)) := by rw [h2]
      _ = (200 * 2 ^ (2 * r + 4)) * 2 ^ (2 * r - 8) := by ring
      _ ≤ (200 * 2 ^ (2 * r + 4)) * s ^ (r - 4) := Nat.mul_le_mul_left _ hpow
      _ ≤ (r * 15 ^ (r - 1)) * s ^ (r - 4) := Nat.mul_le_mul_right _ hk
      _ = r * 15 ^ (r - 1) * s ^ (r - 4) := by ring
  · have hpow : 3 ^ (r - 4) ≤ s ^ (r - 4) := Nat.pow_le_pow_left hs (r - 4)
    have hk := key2 r hr8
    calc 200 * 16 ^ (r - 1) ≤ r * 15 ^ (r - 1) * 3 ^ (r - 4) := hk
      _ ≤ r * 15 ^ (r - 1) * s ^ (r - 4) := Nat.mul_le_mul_left _ hpow

/-- The deficit of the top power exceeds 200 s^(3r). -/
theorem deficit_ge200 (s r : ℕ) (hs : 3 ≤ s) (hr : 7 ≤ r) (hcase : 4 ≤ s ∨ 8 ≤ r) :
    200 * s ^ (3 * r) ≤ (s ^ 4) ^ r - (s ^ 4 - 1) ^ r := by
  have hs4 : 16 ≤ s ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ s ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have hlt : s ^ 4 - 1 < s ^ 4 := by omega
  have h2 := pow_sub_lower (s ^ 4 - 1) (s ^ 4) r hlt (by omega)
  refine le_trans ?_ h2
  have hmul16 : 15 * s ^ 4 ≤ 16 * (s ^ 4 - 1) := by omega
  have h4 : (15 * s ^ 4) ^ (r - 1) ≤ (16 * (s ^ 4 - 1)) ^ (r - 1) :=
    Nat.pow_le_pow_left hmul16 (r - 1)
  rw [mul_pow, mul_pow] at h4
  have es : (s ^ 4) ^ (r - 1) = s ^ (r - 4) * s ^ (3 * r) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hk := key_all s r hs hr hcase
  have hstep : 200 * 16 ^ (r - 1) * s ^ (3 * r) ≤ r * 15 ^ (r - 1) * (s ^ 4) ^ (r - 1) := by
    rw [es]
    calc 200 * 16 ^ (r - 1) * s ^ (3 * r)
        ≤ (r * 15 ^ (r - 1) * s ^ (r - 4)) * s ^ (3 * r) := Nat.mul_le_mul_right _ hk
      _ = r * 15 ^ (r - 1) * (s ^ (r - 4) * s ^ (3 * r)) := by ring
  have hstep2 : r * 15 ^ (r - 1) * (s ^ 4) ^ (r - 1) ≤ r * (16 ^ (r - 1) * (s ^ 4 - 1) ^ (r - 1)) := by
    have h := Nat.mul_le_mul_left r h4
    calc r * 15 ^ (r - 1) * (s ^ 4) ^ (r - 1)
        = r * (15 ^ (r - 1) * (s ^ 4) ^ (r - 1)) := by ring
      _ ≤ r * (16 ^ (r - 1) * (s ^ 4 - 1) ^ (r - 1)) := h
  have hmain : 200 * 16 ^ (r - 1) * s ^ (3 * r) ≤
      r * (s ^ 4 - 1) ^ (r - 1) * 16 ^ (r - 1) := by
    calc 200 * 16 ^ (r - 1) * s ^ (3 * r) ≤ r * 15 ^ (r - 1) * (s ^ 4) ^ (r - 1) := hstep
      _ ≤ r * (16 ^ (r - 1) * (s ^ 4 - 1) ^ (r - 1)) := hstep2
      _ = r * (s ^ 4 - 1) ^ (r - 1) * 16 ^ (r - 1) := by ring
  have hmain' : 200 * s ^ (3 * r) * 16 ^ (r - 1) ≤
      r * (s ^ 4 - 1) ^ (r - 1) * 16 ^ (r - 1) := by
    calc 200 * s ^ (3 * r) * 16 ^ (r - 1) = 200 * 16 ^ (r - 1) * s ^ (3 * r) := by ring
      _ ≤ r * (s ^ 4 - 1) ^ (r - 1) * 16 ^ (r - 1) := hmain
  have hpos16 : 0 < 16 ^ (r - 1) := by positivity
  exact Nat.le_of_mul_le_mul_right hmain' hpos16

end Aux

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a b r s t h0a ha40 h0b hcop hrp hr7 hndvd hab hs2 ht11 ht10 ht2 hac hbs hbst hq htlt hle
    hpar hmod1 hz hmod8 heq hmod2 hquot
  have htlt4 : t < s ^ 4 := by simpa using htlt
  have hle4 : (s ^ 4) ^ r ≤ 2 ^ 4 * t ^ r := by simpa using hle
  set p := a * b with hp
  set n := s ^ r with hn
  have hnab : a + b = n := by rw [hn]; exact hab
  have hb_lt_n : b < n := by omega
  have hp_lt : p < 40 * n := by
    calc p = a * b := hp
      _ ≤ 40 * b := Nat.mul_le_mul_right b ha40
      _ < 40 * n := Nat.mul_lt_mul_of_pos_left hb_lt_n (by norm_num)
  have hn_ge : 128 ≤ n := by
    rw [hn]
    calc 128 = 2 ^ 7 := by norm_num
      _ ≤ s ^ 7 := Nat.pow_le_pow_left hs2 7
      _ ≤ s ^ r := Nat.pow_le_pow_right (by omega) hr7
  have hn4 : (s ^ r) ^ 4 = (s ^ 4) ^ r := by
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  have htpow_lt : t ^ r < n ^ 4 := by
    have h1 : t ^ r < (s ^ 4) ^ r := Nat.pow_lt_pow_left htlt4 (by omega)
    have h2 : n ^ 4 = (s ^ 4) ^ r := by rw [hn]; exact hn4
    omega
  have hp_le_n2 : p ≤ n ^ 2 := by
    have h1 : a ≤ n := by omega
    have h2 : b ≤ n := by omega
    calc p = a * b := hp
      _ ≤ n * n := Nat.mul_le_mul h1 h2
      _ = n ^ 2 := by ring
  have hp_pos : 0 < p := by
    rw [hp]
    exact Nat.mul_pos (by omega : 0 < a) h0b
  have heq_n : t ^ r + 5 * p * n ^ 2 = n ^ 4 + 5 * p ^ 2 := by
    rw [hp, hn]
    exact heq
  have hp2 : 5 * p ^ 2 ≤ 5 * p * n ^ 2 := by
    have h1 : p ^ 2 ≤ p * n ^ 2 := by
      have h2 : p * p ≤ p * n ^ 2 := Nat.mul_le_mul_left p hp_le_n2
      rw [pow_two]
      exact h2
    calc 5 * p ^ 2 ≤ 5 * (p * n ^ 2) := Nat.mul_le_mul_left 5 h1
      _ = 5 * p * n ^ 2 := by ring
  have hdef : n ^ 4 - t ^ r = 5 * p * (n ^ 2 - p) := by
    have h3 : n ^ 4 - t ^ r = 5 * p * n ^ 2 - 5 * p ^ 2 := by omega
    have h5 : 5 * p ^ 2 = 5 * p * p := by ring
    rw [h3, h5, ← Nat.mul_sub_left_distrib (5 * p) (n ^ 2) p]
  have hupper : 5 * p * (n ^ 2 - p) < 200 * n ^ 3 := by
    have h1 : 5 * p < 200 * n := by omega
    have h2 : n ^ 2 - p ≤ n ^ 2 := Nat.sub_le _ _
    have h3 : 0 < n ^ 2 - p := by
      have h40 : 40 < n := by omega
      have hlt2 : p < n ^ 2 := by
        calc p < 40 * n := hp_lt
          _ < n * n := Nat.mul_lt_mul_of_pos_right h40 (by omega)
          _ = n ^ 2 := by ring
      omega
    calc 5 * p * (n ^ 2 - p) < 200 * n * (n ^ 2 - p) := Nat.mul_lt_mul_of_pos_right h1 h3
      _ ≤ 200 * n * n ^ 2 := Nat.mul_le_mul_left _ h2
      _ = 200 * n ^ 3 := by ring
  have hs_cases : s = 2 ∨ s = 3 ∨ 4 ≤ s := by omega
  rcases hs_cases with hs2' | hs3' | hs4
  · -- s = 2
    have ht16 : t < 16 := by rw [hs2'] at htlt4; norm_num at htlt4; exact htlt4
    have ht_eq : t = 11 := by omega
    have h8 := hmod8 (by simp [hs2'])
    omega
  · -- s = 3
    have hr_cases : r = 7 ∨ 8 ≤ r := by omega
    rcases hr_cases with hr_eq | hr8
    · -- s = 3, r = 7
      subst hs3'
      subst hr_eq
      have hn27 : n = 2187 := by rw [hn]; norm_num
      have ht81 : t < 81 := by norm_num at htlt4; exact htlt4
      have ht71 : t ≤ 71 := by omega
      have hpow_le : t ^ 7 ≤ 9095120158391 := by
        have h := Nat.pow_le_pow_left ht71 7
        have h71 : (71 : ℕ) ^ 7 = 9095120158391 := by norm_num
        rwa [h71] at h
      have hlt : n ^ 4 - t ^ 7 < 200 * n ^ 3 := by
        rw [hdef]
        exact hupper
      rw [hn27] at hlt
      norm_num at hlt
      omega
    · -- s = 3, r >= 8: deficit argument
      have hD := Aux.deficit_ge200 s r (by omega) hr7 (Or.inr hr8)
      have e1 : (s ^ 4) ^ r = n ^ 4 := by rw [hn]; exact hn4.symm
      have e2 : s ^ (3 * r) = n ^ 3 := by
        rw [hn, ← pow_mul]
        congr 1
        ring
      rw [e1, e2] at hD
      have htr : t ^ r ≤ (s ^ 4 - 1) ^ r :=
        Nat.pow_le_pow_left (by omega : t ≤ s ^ 4 - 1) r
      have hlower : 200 * n ^ 3 ≤ n ^ 4 - t ^ r := by
        calc 200 * n ^ 3 ≤ n ^ 4 - (s ^ 4 - 1) ^ r := hD
          _ ≤ n ^ 4 - t ^ r := by omega
      omega
  · -- s >= 4
    have hD := Aux.deficit_ge200 s r (by omega) hr7 (Or.inl hs4)
    have e1 : (s ^ 4) ^ r = n ^ 4 := by rw [hn]; exact hn4.symm
    have e2 : s ^ (3 * r) = n ^ 3 := by
      rw [hn, ← pow_mul]
      congr 1
      ring
    rw [e1, e2] at hD
    have htr : t ^ r ≤ (s ^ 4 - 1) ^ r :=
      Nat.pow_le_pow_left (by omega : t ≤ s ^ 4 - 1) r
    have hlower : 200 * n ^ 3 ≤ n ^ 4 - t ^ r := by
      calc 200 * n ^ 3 ≤ n ^ 4 - (s ^ 4 - 1) ^ r := hD
        _ ≤ n ^ 4 - t ^ r := by omega
    omega
