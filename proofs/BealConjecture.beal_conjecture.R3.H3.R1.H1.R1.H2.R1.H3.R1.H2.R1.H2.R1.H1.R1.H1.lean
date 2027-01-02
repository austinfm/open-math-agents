import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1

-- Credit: the argument and the finite-check layout are adapted from the proof of the
-- sibling step BealConjecture.beal_conjecture.R3.H3.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2
-- (the band 75 < a ≤ 150), as far as the source says.

/-!
Assume (a^k + b^k)/(a + b) = t^r with r = k. Since k is odd, a + b divides a^k + b^k,
so a^k + b^k = (a + b) t^k = (s t)^k. With c = s t we have b < c, so
b^(k-1) ≤ (b+1)^k - b^k ≤ a^k. If k ≥ 11 then b ≤ 1799 and a + b ≤ 2699 < 4096,
so k = 11, s = 2, a + b = 2048; if k = 5 then b ≤ 3299, s = 4 and a + b = 1024
(s = 5 is excluded since 5 divides a + b). In both cases the kernel checks, for the
a with k ∣ a*b, that a^k + (a+b-a)^k is not of the form (s t)^k.
-/

namespace Aux

/-- No `t = lo + 1, ..., lo + n` has `(4*t)^5 = N`. -/
def goT5 (N lo : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => decide (N ≠ (4 * (lo + n + 1)) ^ 5) && goT5 N lo n

/-- For `a = 601 + m`, `b = 423 - m`: when `5 ∣ a*b`, `goT5` holds for `t > a/4`, `t ≤ 226`. -/
def goA5 : Nat → Bool
  | 0 => true
  | m + 1 =>
    ((!decide (5 ∣ (601 + m) * (423 - m))) ||
      goT5 ((601 + m) ^ 5 + (423 - m) ^ 5) ((601 + m) / 4) (226 - (601 + m) / 4)) &&
      goA5 m

theorem check5 : goA5 300 = true := by decide +kernel

/-- No `t = lo + 1, ..., lo + n` has `(2*t)^11 = N`. -/
def goT11 (N lo : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => decide (N ≠ (2 * (lo + n + 1)) ^ 11) && goT11 N lo n

/-- For `a = 601 + m`, `b = 1447 - m`: when `11 ∣ a*b`, `goT11` holds for `t > b/2`, `t ≤ 723`. -/
def goA11 : Nat → Bool
  | 0 => true
  | m + 1 =>
    ((!decide (11 ∣ (601 + m) * (1447 - m))) ||
      goT11 ((601 + m) ^ 11 + (1447 - m) ^ 11) ((1447 - m) / 2) (723 - (1447 - m) / 2)) &&
      goA11 m

theorem check11 : goA11 300 = true := by decide +kernel

theorem goT5_spec (N lo : Nat) : ∀ n, goT5 N lo n = true →
    ∀ j, 0 < j → j ≤ n → N ≠ (4 * (lo + j)) ^ 5 := by
  intro n
  induction n with
  | zero => intro h j hj1 hj2; omega
  | succ n ih =>
    intro h j hj1 hj2
    simp only [goT5] at h
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true ..).mp h
    rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : j < (n + 1) + 1) with hlt | heq
    · exact ih h2 j hj1 (by omega)
    · rw [heq]
      have h3 : N ≠ (4 * (lo + n + 1)) ^ 5 := of_decide_eq_true h1
      have hidx : lo + (n + 1) = lo + n + 1 := by omega
      rw [hidx]
      exact h3

theorem goT11_spec (N lo : Nat) : ∀ n, goT11 N lo n = true →
    ∀ j, 0 < j → j ≤ n → N ≠ (2 * (lo + j)) ^ 11 := by
  intro n
  induction n with
  | zero => intro h j hj1 hj2; omega
  | succ n ih =>
    intro h j hj1 hj2
    simp only [goT11] at h
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true ..).mp h
    rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : j < (n + 1) + 1) with hlt | heq
    · exact ih h2 j hj1 (by omega)
    · rw [heq]
      have h3 : N ≠ (2 * (lo + n + 1)) ^ 11 := of_decide_eq_true h1
      have hidx : lo + (n + 1) = lo + n + 1 := by omega
      rw [hidx]
      exact h3

theorem goA5_spec : ∀ m, m ≤ 300 → goA5 m = true → ∀ i, i < m → 5 ∣ (601 + i) * (423 - i) →
    ∀ t, 2 ≤ t → t ≤ 226 → (601 + i) ^ 5 + (423 - i) ^ 5 ≠ (4 * t) ^ 5 := by
  intro m
  induction m with
  | zero => intro hm h i hi; omega
  | succ m ih =>
    intro hm h i hi hdvd t ht2 ht226
    have hm' : m ≤ 300 := by omega
    simp only [goA5] at h
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true ..).mp h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact ih hm' h2 i hlt hdvd t ht2 ht226
    · rw [heq] at hdvd ⊢
      intro hEq
      rcases (Bool.or_eq_true ..).mp h1 with hnot | hgt
      · simp at hnot
        exact absurd hdvd hnot
      · have hspec := goT5_spec ((601 + m) ^ 5 + (423 - m) ^ 5) ((601 + m) / 4)
          (226 - (601 + m) / 4) hgt
        have hbpos : 0 < (423 - m) ^ 5 := Nat.pow_pos (by omega)
        have hlt : (601 + m) ^ 5 < (4 * t) ^ 5 := by omega
        have ha_lt : 601 + m < 4 * t :=
          (Nat.pow_lt_pow_iff_left (by decide : (5 : ℕ) ≠ 0)).mp hlt
        have hdiv : 4 * ((601 + m) / 4) ≤ 601 + m := by
          have h0 := Nat.div_mul_le_self (601 + m) 4
          omega
        have hj1 : 0 < t - (601 + m) / 4 := by omega
        have hj2 : t - (601 + m) / 4 ≤ 226 - (601 + m) / 4 := by omega
        have hne := hspec (t - (601 + m) / 4) hj1 hj2
        have hidx : (601 + m) / 4 + (t - (601 + m) / 4) = t := by omega
        rw [hidx] at hne
        exact hne hEq

theorem goA11_spec : ∀ m, m ≤ 300 → goA11 m = true → ∀ i, i < m → 11 ∣ (601 + i) * (1447 - i) →
    ∀ t, 2 ≤ t → t ≤ 723 → (601 + i) ^ 11 + (1447 - i) ^ 11 ≠ (2 * t) ^ 11 := by
  intro m
  induction m with
  | zero => intro hm h i hi; omega
  | succ m ih =>
    intro hm h i hi hdvd t ht2 ht723
    have hm' : m ≤ 300 := by omega
    simp only [goA11] at h
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true ..).mp h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact ih hm' h2 i hlt hdvd t ht2 ht723
    · rw [heq] at hdvd ⊢
      intro hEq
      rcases (Bool.or_eq_true ..).mp h1 with hnot | hgt
      · simp at hnot
        exact absurd hdvd hnot
      · have hspec := goT11_spec ((601 + m) ^ 11 + (1447 - m) ^ 11) ((1447 - m) / 2)
          (723 - (1447 - m) / 2) hgt
        have hbpos : 0 < (1447 - m) ^ 11 := Nat.pow_pos (by omega)
        have hapos : 0 < (601 + m) ^ 11 := Nat.pow_pos (by omega)
        have hlt : (1447 - m) ^ 11 < (2 * t) ^ 11 := by omega
        have hb_lt : 1447 - m < 2 * t :=
          (Nat.pow_lt_pow_iff_left (by decide : (11 : ℕ) ≠ 0)).mp hlt
        have hdiv : 2 * ((1447 - m) / 2) ≤ 1447 - m := by
          have h0 := Nat.div_mul_le_self (1447 - m) 2
          omega
        have hj1 : 0 < t - (1447 - m) / 2 := by omega
        have hj2 : t - (1447 - m) / 2 ≤ 723 - (1447 - m) / 2 := by omega
        have hne := hspec (t - (1447 - m) / 2) hj1 hj2
        have hidx : (1447 - m) / 2 + (t - (1447 - m) / 2) = t := by omega
        rw [hidx] at hne
        exact hne hEq

lemma step_ge {b k : Nat} (hk : 1 ≤ k) : b ^ k + b ^ (k - 1) ≤ (b + 1) ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hmono : b ^ j ≤ (b + 1) ^ j := Nat.pow_le_pow_left (Nat.le_succ b) j
  calc b ^ (j + 1) + b ^ j = b ^ j * (b + 1) := by rw [pow_succ]; ring
    _ ≤ (b + 1) ^ j * (b + 1) := Nat.mul_le_mul_right _ hmono
    _ = (b + 1) ^ (j + 1) := by rw [pow_succ]

lemma key_900_1800 {k : Nat} (hk : 11 ≤ k) : 900 ^ k < 1800 ^ (k - 1) := by
  have h1 : k - 1 = 10 + (k - 11) := by omega
  have h2 : k = 11 + (k - 11) := by omega
  have h3 : 1800 ^ (k - 1) = 1800 ^ 10 * 1800 ^ (k - 11) := by
    conv_lhs => rw [h1]
    rw [pow_add]
  have h4 : 900 ^ (k - 11) ≤ 1800 ^ (k - 11) := Nat.pow_le_pow_left (by decide) _
  have h5 : 900 ^ k = 900 ^ 11 * 900 ^ (k - 11) := by
    conv_lhs => rw [h2]
    rw [pow_add]
  have h6 : 900 ^ 11 < 1800 ^ 10 := by norm_num
  have hpos : 0 < 900 ^ (k - 11) := Nat.pow_pos (by decide)
  rw [h3, h5]
  calc 900 ^ 11 * 900 ^ (k - 11) < 1800 ^ 10 * 900 ^ (k - 11) :=
        Nat.mul_lt_mul_of_pos_right h6 hpos
    _ ≤ 1800 ^ 10 * 1800 ^ (k - 11) := Nat.mul_le_mul_left _ h4

end Aux

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro a b k r s t ha600 ha900 ha hb hcop hk hodd hk7 hk3 hr hnotdiv hsum hrk ht hkab
  intro heq
  rw [hrk] at heq hsum
  have hk5 : 5 ≤ k := by
    have h2 := hk.two_le
    rcases hodd with ⟨m, hm⟩
    omega
  have hs2 : 2 ≤ s := by
    by_contra h
    have hs1 : s = 0 ∨ s = 1 := by omega
    rcases hs1 with h0 | h1
    · rw [h0, Nat.zero_pow (by omega : 0 < k)] at hsum; omega
    · rw [h1, Nat.one_pow] at hsum; omega
  have hdiv : a + b ∣ a ^ k + b ^ k := hodd.nat_add_dvd_pow_add_pow (x := a) (y := b)
  have hck : a ^ k + b ^ k = (s * t) ^ k := by
    have hc := Nat.mul_div_cancel' hdiv
    rw [← hc, heq, hsum, Nat.mul_pow]
  have hcb : b < s * t := by
    by_contra hle
    have h1 : (s * t) ^ k ≤ b ^ k := Nat.pow_le_pow_left (by omega) k
    have h2 : 1 ≤ a ^ k := Nat.one_le_pow k a (by omega)
    omega
  have hbpow : b ^ (k - 1) ≤ a ^ k := by
    have h1 := Aux.step_ge (b := b) (k := k) (by omega)
    have h2 : (b + 1) ^ k ≤ (s * t) ^ k := Nat.pow_le_pow_left (by omega) k
    omega
  have hkcase : k = 5 ∨ 11 ≤ k := by
    by_cases h5 : k = 5
    · exact Or.inl h5
    · right
      have hk9 : k ≠ 9 := by
        intro h
        rw [h] at hk
        exact absurd hk (by decide)
      rcases hodd with ⟨m, hm⟩
      omega
  rcases hkcase with hk5eq | hk11
  · -- k = 5
    subst hk5eq
    have hb3300 : b ≤ 3299 := by
      by_contra hb1
      have hb3300 : 3300 ≤ b := by omega
      have hbd : 5 * b ^ 4 ≤ a ^ 5 := by
        have h1 : (b + 1) ^ 5 ≤ (s * t) ^ 5 := Nat.pow_le_pow_left (by omega) 5
        have h2 : (b + 1) ^ 5 = b ^ 5 + 5 * b ^ 4 + 10 * b ^ 3 + 10 * b ^ 2 + 5 * b + 1 := by
          ring
        omega
      have h4 : 3300 ^ 4 ≤ b ^ 4 := Nat.pow_le_pow_left hb3300 4
      have h5 : a ^ 5 ≤ 900 ^ 5 := Nat.pow_le_pow_left ha900 5
      have h6 : 900 ^ 5 < 5 * 3300 ^ 4 := by norm_num
      have h7 : 5 * 3300 ^ 4 ≤ 5 * b ^ 4 := Nat.mul_le_mul_left 5 h4
      omega
    have hs_le : s ≤ 5 := by
      by_contra h5
      have hs6 : 6 ≤ s := by omega
      have h1 : 6 ^ 5 ≤ s ^ 5 := Nat.pow_le_pow_left hs6 5
      have h2 : 6 ^ 5 = 7776 := by norm_num
      omega
    have hs_ge : 4 ≤ s := by
      by_contra h4
      have hs3 : s ≤ 3 := by omega
      have h1 : s ^ 5 ≤ 3 ^ 5 := Nat.pow_le_pow_left hs3 5
      have h2 : 3 ^ 5 = 243 := by norm_num
      omega
    have hs_eq : s = 4 := by
      rcases (show s = 4 ∨ s = 5 by omega) with h | h
      · exact h
      · exfalso
        rw [h] at hsum
        have h5 : (5 : ℕ) ∣ a + b := by rw [hsum]; exact ⟨5 ^ 4, by norm_num⟩
        exact hnotdiv h5
    subst hs_eq
    norm_num at hsum
    have hb423 : b ≤ 423 := by omega
    have ht226 : t ≤ 226 := by
      have h1 : a ^ 5 ≤ 900 ^ 5 := Nat.pow_le_pow_left ha900 5
      have h2 : b ^ 5 ≤ 423 ^ 5 := Nat.pow_le_pow_left hb423 5
      have h5 : 900 ^ 5 + 423 ^ 5 < 905 ^ 5 := by norm_num
      have h6 : (4 * t) ^ 5 < 905 ^ 5 := by omega
      have h7 : 4 * t < 905 := (Nat.pow_lt_pow_iff_left (by decide : (5 : ℕ) ≠ 0)).mp h6
      omega
    have hdvd5 : 5 ∣ (601 + (a - 601)) * (423 - (a - 601)) := by
      have h1 : 601 + (a - 601) = a := by omega
      have h2 : 423 - (a - 601) = b := by omega
      rw [h1, h2]
      exact hkab
    have hscan := Aux.goA5_spec 300 le_rfl Aux.check5 (a - 601) (by omega) hdvd5 t ht ht226
    have hr1 : 601 + (a - 601) = a := by omega
    have hr2 : 423 - (a - 601) = b := by omega
    rw [hr1, hr2] at hscan
    exact hscan hck
  · -- k ≥ 11
    have hb1800 : b ≤ 1799 := by
      by_contra hb1
      have hb1800 : 1800 ≤ b := by omega
      have h1 : 1800 ^ (k - 1) ≤ b ^ (k - 1) := Nat.pow_le_pow_left hb1800 (k - 1)
      have h2 := Aux.key_900_1800 hk11
      have h3 : a ^ k ≤ 900 ^ k := Nat.pow_le_pow_left ha900 k
      omega
    have hle2699 : a + b ≤ 2699 := by omega
    have h2048 : 2048 ≤ s ^ k := by
      have h1 : 2 ^ k ≤ s ^ k := Nat.pow_le_pow_left hs2 k
      have h2 : 2 ^ 11 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk11
      have h2' : 2048 ≤ 2 ^ k := by
        rw [show (2 : Nat) ^ 11 = 2048 by norm_num] at h2
        exact h2
      omega
    have hk11eq : k = 11 := by
      by_contra hne
      have h12 : 12 ≤ k := by omega
      have h1 : 2 ^ 12 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) h12
      have h2 : 2 ^ 12 = 4096 := by norm_num
      have h3 : 2 ^ k ≤ s ^ k := Nat.pow_le_pow_left hs2 k
      omega
    subst hk11eq
    have hs_eq2 : s = 2 := by
      by_contra hne
      have h3 : 3 ≤ s := by omega
      have h1 : 3 ^ 11 ≤ s ^ 11 := Nat.pow_le_pow_left h3 11
      have h2 : 3 ^ 11 = 177147 := by norm_num
      omega
    subst hs_eq2
    norm_num at hsum
    have hb1447 : b ≤ 1447 := by omega
    have ht723 : t ≤ 723 := by
      have h1 : a ^ 11 ≤ 900 ^ 11 := Nat.pow_le_pow_left ha900 11
      have h2 : b ^ 11 ≤ 1447 ^ 11 := Nat.pow_le_pow_left hb1447 11
      have h5 : 900 ^ 11 + 1447 ^ 11 < 1448 ^ 11 := by norm_num
      have h6 : (2 * t) ^ 11 < 1448 ^ 11 := by omega
      have h7 : 2 * t < 1448 := (Nat.pow_lt_pow_iff_left (by decide : (11 : ℕ) ≠ 0)).mp h6
      omega
    have hdvd11 : 11 ∣ (601 + (a - 601)) * (1447 - (a - 601)) := by
      have h1 : 601 + (a - 601) = a := by omega
      have h2 : 1447 - (a - 601) = b := by omega
      rw [h1, h2]
      exact hkab
    have hscan := Aux.goA11_spec 300 le_rfl Aux.check11 (a - 601) (by omega) hdvd11 t ht ht723
    have hr1 : 601 + (a - 601) = a := by omega
    have hr2 : 1447 - (a - 601) = b := by omega
    rw [hr1, hr2] at hscan
    exact hscan hck
