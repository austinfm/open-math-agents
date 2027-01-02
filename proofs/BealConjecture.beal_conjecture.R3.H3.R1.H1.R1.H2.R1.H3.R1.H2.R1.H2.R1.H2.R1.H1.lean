import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-!
With r = k, odd k gives (a + b) | a^k + b^k, so a^k + b^k = (a + b) t^k = (s t)^k.
The gap between consecutive k-th powers at b forces k b^(k-1) ≤ a^k ≤ 2400^k, which rules
out k ≥ 13 and leaves k = 5 or 11.  Then s^k = a + b forces s = 6 for k = 5 and s = 2 for
k = 11, and t < 1300; a binary search checked by the kernel in work/../ready file covers all
remaining a ≤ 2400 with no t^k equal to (a^k + b^k)/(a + b).
-/

namespace Aux

lemma pow_add_pow_le (a b n : ℕ) (hn : 1 ≤ n) : a ^ n + b ^ n ≤ (a + b) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  induction m with
  | zero => simp
  | succ m ih =>
    have e1 : a ^ (m + 1 + 1) = a ^ (m + 1) * a := pow_succ a (m + 1)
    have e2 : b ^ (m + 1 + 1) = b ^ (m + 1) * b := pow_succ b (m + 1)
    have e3 : (a + b) ^ (m + 1 + 1) = (a + b) ^ (m + 1) * (a + b) := pow_succ (a + b) (m + 1)
    rw [e1, e2, e3]
    calc a ^ (m + 1) * a + b ^ (m + 1) * b
        ≤ a ^ (m + 1) * (a + b) + b ^ (m + 1) * (a + b) := by
          refine add_le_add (Nat.mul_le_mul_left _ (Nat.le_add_right a b))
            (Nat.mul_le_mul_left _ (Nat.le_add_left b a))
      _ = (a ^ (m + 1) + b ^ (m + 1)) * (a + b) := by ring
      _ ≤ (a + b) ^ (m + 1) * (a + b) := Nat.mul_le_mul_right _ (ih (by omega))

lemma add_one_pow_ge (b k : ℕ) (hk : 1 ≤ k) :
    b ^ k + k * b ^ (k - 1) ≤ (b + 1) ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · subst hk0
      simp
    · have ihk : b ^ k + k * b ^ (k - 1) ≤ (b + 1) ^ k := ih (by omega)
      have hk1 : k + 1 - 1 = k := by omega
      rw [hk1]
      have h1 : b ^ k * b = b ^ (k + 1) := (pow_succ b k).symm
      have h2 : b ^ (k - 1) * b = b ^ k := by
        rw [← pow_succ b (k - 1)]
        congr 1
        omega
      have hmul : (b ^ k + k * b ^ (k - 1)) * (b + 1) =
          b ^ (k + 1) + b ^ k + k * b ^ k + k * b ^ (k - 1) := by
        have h3 : (b ^ k + k * b ^ (k - 1)) * (b + 1) =
            b ^ k * b + b ^ k + k * (b ^ (k - 1) * b) + k * b ^ (k - 1) := by ring
        rw [h3, h1, h2]
      calc b ^ (k + 1) + (k + 1) * b ^ k
          = b ^ (k + 1) + b ^ k + k * b ^ k := by ring
        _ ≤ b ^ (k + 1) + b ^ k + k * b ^ k + k * b ^ (k - 1) := Nat.le_add_right _ _
        _ = (b ^ k + k * b ^ (k - 1)) * (b + 1) := hmul.symm
        _ ≤ (b + 1) ^ k * (b + 1) := Nat.mul_le_mul_right _ ihk
        _ = (b + 1) ^ (k + 1) := pow_succ (b + 1) k

lemma pow2400_lt_4096 (n : ℕ) (hn : 16 ≤ n) : 2400 ^ n < 4096 ^ (n - 1) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_or_ge m 16 with hlt | hge
    · have hm : m = 15 := by omega
      subst hm
      norm_num
    · have ihm := ih hge
      have hm1 : m + 1 - 1 = m := by omega
      rw [hm1]
      calc 2400 ^ (m + 1) = 2400 ^ m * 2400 := pow_succ 2400 m
        _ < 4096 ^ (m - 1) * 2400 := Nat.mul_lt_mul_of_pos_right ihm (by norm_num)
        _ ≤ 4096 ^ (m - 1) * 4096 := Nat.mul_le_mul_left _ (by norm_num)
        _ = 4096 ^ m := by rw [← pow_succ, show m - 1 + 1 = m by omega]

private def noRoot (k q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, lo, hi => decide (hi ≤ lo)
  | fuel + 1, lo, hi =>
      if hi ≤ lo then true
      else
        if ((lo + hi) / 2) ^ k = q then false
        else if ((lo + hi) / 2) ^ k < q then noRoot k q fuel ((lo + hi) / 2 + 1) hi
        else noRoot k q fuel lo ((lo + hi) / 2)

private def pairOk (k s a : ℕ) : Bool :=
  let b := s ^ k - a
  let q := (a ^ k + b ^ k) / (a + b)
  noRoot k q 12 0 1300

private def scanA (k s : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, lo => pairOk k s lo && scanA k s n (lo + 1)

private lemma noRoot_spec {k q : ℕ} (hk : 1 ≤ k) :
    ∀ (fuel lo hi : ℕ), noRoot k q fuel lo hi = true → hi ≤ lo + 2 ^ fuel →
      ∀ t : ℕ, lo ≤ t → t < hi → t ^ k ≠ q := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi h hb t h1 h2
    simp only [noRoot, decide_eq_true_eq] at h
    omega
  | succ fuel ih =>
    intro lo hi h hb t h1 h2
    simp only [noRoot] at h
    by_cases hle : hi ≤ lo
    · simp only [if_pos hle] at h
      omega
    · simp only [if_neg hle] at h
      by_cases heq : ((lo + hi) / 2) ^ k = q
      · simp only [if_pos heq] at h
        simp at h
      · simp only [if_neg heq] at h
        by_cases hlt : ((lo + hi) / 2) ^ k < q
        · simp only [if_pos hlt] at h
          have hp2 : 2 ^ (fuel + 1) = 2 ^ fuel * 2 := pow_succ 2 fuel
          have hb2 : hi ≤ ((lo + hi) / 2 + 1) + 2 ^ fuel := by omega
          by_cases htm : t ≤ (lo + hi) / 2
          · have h3 : t ^ k ≤ ((lo + hi) / 2) ^ k := Nat.pow_le_pow_left htm k
            omega
          · exact ih ((lo + hi) / 2 + 1) hi h hb2 t (by omega) h2
        · simp only [if_neg hlt] at h
          have hp2 : 2 ^ (fuel + 1) = 2 ^ fuel * 2 := pow_succ 2 fuel
          have hb2 : (lo + hi) / 2 ≤ lo + 2 ^ fuel := by omega
          by_cases htm : t < (lo + hi) / 2
          · exact ih lo ((lo + hi) / 2) h hb2 t h1 htm
          · have h3 : ((lo + hi) / 2) ^ k ≤ t ^ k := Nat.pow_le_pow_left (by omega) k
            omega

private lemma scanA_spec (k s : ℕ) :
    ∀ (n lo : ℕ), scanA k s n lo = true →
      ∀ a : ℕ, lo ≤ a → a < lo + n → pairOk k s a = true := by
  intro n
  induction n with
  | zero =>
    intro lo h a ha1 ha2
    omega
  | succ n ih =>
    intro lo h a ha1 ha2
    simp only [scanA, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le ha1 with he | hlt
    · rw [← he]
      exact h.1
    · have := ih (lo + 1) h.2 a (by omega) (by omega)
      exact this

private lemma ck5 : scanA 5 6 1200 1201 = true := by decide +kernel

private lemma ck11 : scanA 11 2 847 1201 = true := by decide +kernel

private lemma pairOk_spec {k s a : ℕ} (hk : 1 ≤ k) (h : pairOk k s a = true) :
    ∀ t : ℕ, t < 1300 → t ^ k ≠ (a ^ k + (s ^ k - a) ^ k) / (a + (s ^ k - a)) := by
  intro t ht
  have hnr : noRoot k ((a ^ k + (s ^ k - a) ^ k) / (a + (s ^ k - a))) 12 0 1300 = true := h
  have hb : (1300 : ℕ) ≤ 0 + 2 ^ 12 := by norm_num
  exact noRoot_spec hk 12 0 1300 hnr hb t (by norm_num) ht

lemma beal_case
    (a b k r s t : ℕ) (ha1 : 1200 < a) (ha2 : a ≤ 2400) (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) (hk : k.Prime) (hko : Odd k) (hk7 : k ≠ 7) (hk3 : k ≠ 3)
    (hr : r = 4 ∨ (r.Prime ∧ Odd r)) (hkn : ¬ k ∣ a + b) (hs : a + b = s ^ r) (hrk : r = k)
    (ht : 2 ≤ t) (hkab : k ∣ a * b) :
    (a ^ k + b ^ k) / (a + b) ≠ t ^ r := by
  intro heq
  subst r
  have hk1 : 1 ≤ k := hk.one_lt.le
  have hdiv : a + b ∣ a ^ k + b ^ k := hko.nat_add_dvd_pow_add_pow (x := a) (y := b)
  have hsum : a ^ k + b ^ k = (a + b) * t ^ k := by
    have := Nat.div_mul_cancel hdiv
    rw [heq] at this
    rw [← this, mul_comm]
  have hck : a ^ k + b ^ k = (s * t) ^ k := by
    rw [hsum, hs, ← mul_pow]
  have hcc : b < s * t := by
    have h1 : b ^ k < (s * t) ^ k := by
      rw [← hck]
      have h2 : 0 < a ^ k := pow_pos ha k
      omega
    exact (Nat.pow_lt_pow_iff_left (by omega : k ≠ 0)).mp h1
  have hgap : (b + 1) ^ k ≤ (s * t) ^ k :=
    Nat.pow_le_pow_left (by omega : b + 1 ≤ s * t) k
  have hak : k * b ^ (k - 1) ≤ a ^ k := by
    have h1 := add_one_pow_ge b k hk1
    have h2 : b ^ k + k * b ^ (k - 1) ≤ a ^ k + b ^ k := by
      rw [hck]
      exact le_trans h1 hgap
    omega
  have hak2 : a ^ k ≤ 2400 ^ k := Nat.pow_le_pow_left (by omega : a ≤ 2400) k
  have hbbound : k * b ^ (k - 1) ≤ 2400 ^ k := le_trans hak hak2
  have hk511 : k = 5 ∨ k = 11 := by
    have hk12 : k ≤ 12 := by
      by_contra hgt
      have hk13 : 13 ≤ k := by omega
      have hs2 : 2 ≤ s := by
        by_contra h
        have h0 : s = 0 ∨ s = 1 := by omega
        have hk0 : k ≠ 0 := hk.ne_zero
        rcases h0 with h0 | h0
        · rw [h0, zero_pow hk0] at hs
          omega
        · rw [h0, one_pow] at hs
          omega
      have h1 : 2 ^ k ≤ a + b := by
        rw [hs]
        exact Nat.pow_le_pow_left hs2 k
      have hpow2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
        have := pow_succ 2 (k - 1)
        rw [show k - 1 + 1 = k by omega] at this
        omega
      have h2k1 : a ≤ 2 ^ (k - 1) := by
        have h3 : 2 ^ 12 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h4 : (4096 : ℕ) = 2 ^ 12 := by norm_num
        omega
      have hbge : 2 ^ (k - 1) ≤ b := by omega
      have h1' : (2 ^ (k - 1)) ^ (k - 1) ≤ b ^ (k - 1) :=
        Nat.pow_le_pow_left hbge (k - 1)
      have h2' : k * (2 ^ (k - 1)) ^ (k - 1) ≤ 2400 ^ k :=
        le_trans (Nat.mul_le_mul_left k h1') hbbound
      rw [← pow_mul] at h2'
      rcases Nat.lt_or_ge k 16 with hlt | hge
      · have hk' : k = 13 ∨ k = 14 ∨ k = 15 := by omega
        rcases hk' with h13 | h14 | h15
        · rw [h13] at h2'; norm_num at h2'
        · rw [h14] at h2'; norm_num at h2'
        · rw [h15] at h2'; norm_num at h2'
      · have hA : 2 ^ (12 * (k - 1)) ≤ 2 ^ ((k - 1) * (k - 1)) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right (k - 1) (by omega))
        have hB : 2400 ^ k < 4096 ^ (k - 1) := pow2400_lt_4096 k hge
        have hC : 4096 ^ (k - 1) = 2 ^ (12 * (k - 1)) := by
          rw [show (4096 : ℕ) = 2 ^ 12 by norm_num, ← pow_mul]
        have hD : 2 ^ ((k - 1) * (k - 1)) ≤ k * 2 ^ ((k - 1) * (k - 1)) :=
          Nat.le_mul_of_pos_left _ (by omega)
        have hE : 2400 ^ k < k * 2 ^ ((k - 1) * (k - 1)) := by
          calc 2400 ^ k < 4096 ^ (k - 1) := hB
            _ = 2 ^ (12 * (k - 1)) := hC
            _ ≤ 2 ^ ((k - 1) * (k - 1)) := hA
            _ ≤ k * 2 ^ ((k - 1) * (k - 1)) := hD
        omega
    have hk5 : 5 ≤ k := by
      have hk2 : 2 ≤ k := hk.two_le
      by_contra h
      have hc' : k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases hc' with h2 | h3 | h4
      · subst h2
        exact absurd hko (by rintro ⟨j, hj⟩; omega)
      · exact hk3 h3
      · subst h4
        exact absurd hk (by norm_num)
    interval_cases k
    · left; rfl
    · exact absurd hk (by norm_num)
    · exact absurd rfl hk7
    · exact absurd hk (by norm_num)
    · exact absurd hk (by norm_num)
    · exact absurd hk (by norm_num)
    · right; rfl
    · exact absurd hk (by norm_num)
  rcases hk511 with hk5 | hk11
  · subst hk5
    have hbb : 5 * b ^ 4 ≤ 2400 ^ 5 := by simpa using hbbound
    have hb5 : b ≤ 11240 := by
      by_contra hgt
      have h1 : 11241 ^ 4 ≤ b ^ 4 := Nat.pow_le_pow_left (by omega) 4
      have h2 : (2400 : ℕ) ^ 5 < 5 * 11241 ^ 4 := by norm_num
      have h3 : 5 * 11241 ^ 4 ≤ 5 * b ^ 4 := Nat.mul_le_mul_left 5 h1
      omega
    have hs5 : s ^ 5 = a + b := by rw [← hs]
    have hsge : 5 ≤ s := by
      by_contra h
      have h1 : s ≤ 4 := by omega
      have h2 : s ^ 5 ≤ 4 ^ 5 := Nat.pow_le_pow_left h1 5
      have h3 : (4 : ℕ) ^ 5 = 1024 := by norm_num
      omega
    have hsle : s ≤ 6 := by
      by_contra h
      have h1 : 7 ≤ s := by omega
      have h2 : 7 ^ 5 ≤ s ^ 5 := Nat.pow_le_pow_left h1 5
      have h3 : (7 : ℕ) ^ 5 = 16807 := by norm_num
      omega
    have hs6 : s = 6 := by
      have h1 : s = 5 ∨ s = 6 := by omega
      rcases h1 with h5 | h6
      · exfalso
        apply hkn
        rw [hs, h5]
        norm_num
      · exact h6
    subst hs6
    have hbase : a + b = 7776 := by rw [hs]; norm_num
    have hdle : (a ^ 5 + b ^ 5) / (a + b) ≤ 7776 ^ 4 := by
      have h1 : a ^ 5 + b ^ 5 ≤ (a + b) ^ 5 := pow_add_pow_le a b 5 (by norm_num)
      have h2 : (a + b) ^ 5 / (a + b) = (a + b) ^ 4 := by
        rw [pow_succ (a + b) 4]
        exact Nat.mul_div_cancel _ (by omega)
      have h3 := Nat.div_le_div_right (c := a + b) h1
      rw [h2] at h3
      have h4 : (a + b) ^ 4 = 7776 ^ 4 := by rw [hbase]
      rw [h4] at h3
      exact h3
    have ht_le : t < 1300 := by
      have h1 : t ^ 5 ≤ 7776 ^ 4 := by rw [← heq]; exact hdle
      have h2 : 7776 ^ 4 < 1300 ^ 5 := by norm_num
      exact (Nat.pow_lt_pow_iff_left (by omega : 5 ≠ 0)).mp (lt_of_le_of_lt h1 h2)
    have hck' : pairOk 5 6 a = true := by
      have := scanA_spec 5 6 1200 1201 ck5 a (by omega) (by omega)
      exact this
    have hq := pairOk_spec (k := 5) (s := 6) (a := a) (by omega) hck' t ht_le
    have hb' : 6 ^ 5 - a = b := by omega
    rw [hb'] at hq
    exact hq heq.symm
  · subst hk11
    have hbb : 11 * b ^ 10 ≤ 2400 ^ 11 := by simpa using hbbound
    have hb11 : b ≤ 4125 := by
      by_contra hgt
      have h1 : 4126 ^ 10 ≤ b ^ 10 := Nat.pow_le_pow_left (by omega) 10
      have h2 : (2400 : ℕ) ^ 11 < 11 * 4126 ^ 10 := by norm_num
      have h3 : 11 * 4126 ^ 10 ≤ 11 * b ^ 10 := Nat.mul_le_mul_left 11 h1
      omega
    have hs11 : s ^ 11 = a + b := by rw [← hs]
    have hsge : 2 ≤ s := by
      by_contra h
      have h0 : s = 0 ∨ s = 1 := by omega
      rcases h0 with h0 | h0
      · rw [h0] at hs; simp at hs; omega
      · rw [h0] at hs; simp at hs; omega
    have hsle : s ≤ 2 := by
      by_contra h
      have h1 : 3 ≤ s := by omega
      have h2 : 3 ^ 11 ≤ s ^ 11 := Nat.pow_le_pow_left h1 11
      have h3 : (3 : ℕ) ^ 11 = 177147 := by norm_num
      omega
    have hs2 : s = 2 := by omega
    subst hs2
    have hbase : a + b = 2048 := by rw [hs]; norm_num
    have hdle : (a ^ 11 + b ^ 11) / (a + b) ≤ 2048 ^ 10 := by
      have h1 : a ^ 11 + b ^ 11 ≤ (a + b) ^ 11 := pow_add_pow_le a b 11 (by norm_num)
      have h2 : (a + b) ^ 11 / (a + b) = (a + b) ^ 10 := by
        rw [pow_succ (a + b) 10]
        exact Nat.mul_div_cancel _ (by omega)
      have h3 := Nat.div_le_div_right (c := a + b) h1
      rw [h2] at h3
      have h4 : (a + b) ^ 10 = 2048 ^ 10 := by rw [hbase]
      rw [h4] at h3
      exact h3
    have ht_le : t < 1300 := by
      have h1 : t ^ 11 ≤ 2048 ^ 10 := by rw [← heq]; exact hdle
      have h2 : 2048 ^ 10 < 1300 ^ 11 := by norm_num
      exact (Nat.pow_lt_pow_iff_left (by omega : 11 ≠ 0)).mp (lt_of_le_of_lt h1 h2)
    have hck' : pairOk 11 2 a = true := by
      have := scanA_spec 11 2 847 1201 ck11 a (by omega) (by omega)
      exact this
    have hq := pairOk_spec (k := 11) (s := 2) (a := a) (by omega) hck' t ht_le
    have hb' : 2 ^ 11 - a = b := by omega
    rw [hb'] at hq
    exact hq heq.symm

end Aux


theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a b k r s t ha1 ha2 ha hb hc hk hko hk7 hk3 hr hkn hs hrk ht hkab
  exact Aux.beal_case a b k r s t ha1 ha2 ha hb hc hk hko hk7 hk3 hr hkn hs hrk ht hkab
