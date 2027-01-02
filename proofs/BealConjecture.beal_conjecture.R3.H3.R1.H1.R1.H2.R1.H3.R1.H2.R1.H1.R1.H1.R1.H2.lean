import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finite.Basic

/-!
With S = s^k = a + b and c = s * t we have a^k + b^k = c^k, and u = c - b ≥ 1 gives
a^k = (b+u)^k - b^k ≥ k b^(k-1); with a^k ≤ 450^k and b ≥ s^k - 450 this forces
k (s^k - 450)^(k-1) ≤ 450^k, hence k = 5 and s = 4.  Then a + b = 1024 and
a^5 + (1024 - a)^5 would be the fifth power (4t)^5, which for 376 ≤ a ≤ 450 fails
modulo 541 (n ↦ n^108 mod 541) and modulo 71 (n ↦ n^14 mod 71): kernel check.
-/

namespace Aux

lemma binom_lower (b u : ℕ) : ∀ k : ℕ, 1 ≤ k → b ^ k + k * b ^ (k - 1) * u ≤ (b + u) ^ k
  | 0, hk => by omega
  | 1, _ => by simp
  | k + 2, _ => by
      have ih := binom_lower b u (k + 1) (by omega)
      have hstep : (b ^ (k + 1) + (k + 1) * b ^ k * u) * (b + u) ≤ (b + u) ^ (k + 2) := by
        have hh := Nat.mul_le_mul_right (b + u) ih
        have h2 : (b + u) ^ (k + 1) * (b + u) = (b + u) ^ (k + 2) := by rw [← pow_succ]
        rw [← h2]
        exact hh
      have hexp : (b ^ (k + 1) + (k + 1) * b ^ k * u) * (b + u)
          = b ^ (k + 2) + (k + 2) * b ^ (k + 1) * u + (k + 1) * b ^ k * u ^ 2 := by
        rw [show k + 2 = (k + 1) + 1 by omega, pow_succ, pow_succ]
        ring
      calc b ^ (k + 2) + (k + 2) * b ^ (k + 1) * u
          ≤ b ^ (k + 2) + (k + 2) * b ^ (k + 1) * u + (k + 1) * b ^ k * u ^ 2 :=
            Nat.le_add_right _ _
        _ = (b ^ (k + 1) + (k + 1) * b ^ k * u) * (b + u) := hexp.symm
        _ ≤ (b + u) ^ (k + 2) := hstep

lemma aux_450 (j : ℕ) : 450 ^ (j + 11) < 11 * 1598 ^ (j + 10) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
      have h1 : 450 ^ (j + 1 + 11) = 450 ^ (j + 11) * 450 := by
        rw [show j + 1 + 11 = (j + 11) + 1 by omega, pow_succ]
      rw [h1]
      have h2 : 450 ^ (j + 11) * 450 < 11 * 1598 ^ (j + 10) * 450 :=
        Nat.mul_lt_mul_of_pos_right ih (by norm_num)
      have h3 : 11 * 1598 ^ (j + 10) * 450 < 11 * 1598 ^ (j + 10) * 1598 :=
        Nat.mul_lt_mul_of_pos_left (by norm_num) (by positivity)
      have h4 : 11 * 1598 ^ (j + 10) * 1598 = 11 * 1598 ^ (j + 1 + 10) := by
        rw [show j + 1 + 10 = (j + 10) + 1 by omega, pow_succ]
        ring
      rw [h4] at h3
      exact lt_trans h2 h3

def TT (p e a : ℕ) : ℕ := ((a ^ 5 + (1024 - a) ^ 5) % p) ^ e % p

lemma check_mod : ∀ i : Fin 75,
    (TT 541 108 (376 + i.1) ≠ 0 ∧ TT 541 108 (376 + i.1) ≠ 1) ∨
    (TT 71 14 (376 + i.1) ≠ 0 ∧ TT 71 14 (376 + i.1) ≠ 1) := by
  decide +kernel

lemma TT_mem {p e a c : ℕ} (hp : p.Prime) (he : 5 * e = p - 1)
    (h : a ^ 5 + (1024 - a) ^ 5 = c ^ 5) : TT p e a = 0 ∨ TT p e a = 1 := by
  have hval : TT p e a = c ^ (p - 1) % p := by
    unfold TT
    rw [h, ← Nat.pow_mod, ← pow_mul, he]
  rw [hval]
  by_cases hpc : p ∣ c
  · left
    exact Nat.mod_eq_zero_of_dvd (dvd_pow hpc (by have := hp.two_le; omega))
  · right
    have hcop : c.Coprime p := by
      rw [Nat.coprime_comm]
      exact (hp.coprime_iff_not_dvd).mpr hpc
    have hmod : c ^ (p - 1) % p = 1 := by
      have h1 := Nat.ModEq.pow_card_sub_one_eq_one hp hcop
      have h2 : c ^ (p - 1) % p = 1 % p := h1
      rwa [Nat.mod_eq_of_lt hp.one_lt] at h2
    exact hmod

end Aux

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro a b k r s t ha1 ha0 hpa hpb hcop hk hkodd hk7 hk3 hop hkn hs hrk ht2 hkab
  intro hEq
  have hs' : a + b = s ^ k := by rw [← hrk]; exact hs
  rw [hrk] at hEq
  -- k ≥ 5
  have hk5 : 5 ≤ k := by
    have hk2 : 2 ≤ k := hk.two_le
    obtain ⟨m, hm⟩ := hkodd
    omega
  -- s ≥ 2
  have hs2 : 2 ≤ s := by
    by_contra h
    have hs01 : s = 0 ∨ s = 1 := by omega
    rcases hs01 with h0 | h1
    · rw [h0, zero_pow (by omega : k ≠ 0)] at hs'
      omega
    · rw [h1, one_pow] at hs'
      omega
  -- b = s^k - a
  have hb_eq : b = s ^ k - a := by omega
  -- the equation a^k + b^k = (s*t)^k
  have hdvd : a + b ∣ a ^ k + b ^ k := Odd.nat_add_dvd_pow_add_pow a b hkodd
  have hsplit : (a + b) * ((a ^ k + b ^ k) / (a + b)) = a ^ k + b ^ k :=
    Nat.mul_div_cancel' hdvd
  rw [hEq] at hsplit
  have hc : (s * t) ^ k = a ^ k + b ^ k := by
    rw [mul_pow, ← hs']
    exact hsplit
  -- b < s * t
  have hb_lt_c : b < s * t := by
    by_contra hle
    have hcle : s * t ≤ b := by omega
    have h1 : (s * t) ^ k ≤ b ^ k := Nat.pow_le_pow_left hcle k
    have h2 : 0 < a ^ k := Nat.pow_pos hpa
    omega
  -- binomial bound
  set u := s * t - b with hu_def
  have hu : s * t = b + u := by omega
  have hu1 : 1 ≤ u := by omega
  have hbin := Aux.binom_lower b u k (by omega : 1 ≤ k)
  have hck : (b + u) ^ k = a ^ k + b ^ k := by
    rw [← hu]
    exact hc
  have hak : k * b ^ (k - 1) ≤ a ^ k := by
    have h1 : k * b ^ (k - 1) * u ≤ a ^ k := by omega
    have h2 : k * b ^ (k - 1) ≤ k * b ^ (k - 1) * u := by
      simpa using Nat.mul_le_mul_left (k * b ^ (k - 1)) hu1
    omega
  have hale : a ^ k ≤ 450 ^ k := Nat.pow_le_pow_left ha0 k
  have hkey : k * (s ^ k - 450) ^ (k - 1) ≤ 450 ^ k := by
    have hSa : s ^ k - 450 ≤ b := by omega
    have h1 : (s ^ k - 450) ^ (k - 1) ≤ b ^ (k - 1) := Nat.pow_le_pow_left hSa (k - 1)
    have h2 : k * (s ^ k - 450) ^ (k - 1) ≤ k * b ^ (k - 1) := Nat.mul_le_mul_left k h1
    omega
  -- k = 5
  have hk_eq : k = 5 := by
    by_contra hne
    have hk11 : 11 ≤ k := by
      obtain ⟨m, hm⟩ := hkodd
      -- k = 2*m+1, 5 ≤ k ≤ 10 -> k ∈ {5,7,9}
      by_contra hlt
      have hle : k ≤ 10 := by omega
      have hm2 : m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases hm2 with rfl | rfl | rfl
      · exact hne (by omega)
      · exact hk7 (by omega)
      · have hk9 : k = 9 := by omega
        subst hk9
        exact absurd hk (by decide)
    have h1 : 2 ^ k ≤ s ^ k := Nat.pow_le_pow_left hs2 k
    have h2 : 2 ^ 11 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk11
    have h3 : 2048 ≤ s ^ k := by norm_num at h2; omega
    have hSa : 1598 ≤ s ^ k - 450 := by omega
    have h4 : 1598 ^ (k - 1) ≤ (s ^ k - 450) ^ (k - 1) := Nat.pow_le_pow_left hSa (k - 1)
    have h5 : 11 * 1598 ^ (k - 1) ≤ k * (s ^ k - 450) ^ (k - 1) := by
      have : 11 * 1598 ^ (k - 1) ≤ k * 1598 ^ (k - 1) := Nat.mul_le_mul_right _ hk11
      have : k * 1598 ^ (k - 1) ≤ k * (s ^ k - 450) ^ (k - 1) := Nat.mul_le_mul_left k h4
      omega
    have h6 : 450 ^ k < 11 * 1598 ^ (k - 1) := by
      have h7 := Aux.aux_450 (k - 11)
      rw [show k - 11 + 11 = k by omega, show k - 11 + 10 = k - 1 by omega] at h7
      exact h7
    omega
  subst hk_eq
  -- s = 4
  have hs_eq : s = 4 := by
    have hs4 : 4 ≤ s := by
      by_contra h3
      have hs3 : s ≤ 3 := by omega
      have h1 : s ^ 5 ≤ 3 ^ 5 := Nat.pow_le_pow_left hs3 5
      omega
    have hs_le : s ≤ 4 := by
      by_contra h5
      have h5s : 5 ≤ s := by omega
      have h1 : 5 ^ 5 ≤ s ^ 5 := Nat.pow_le_pow_left h5s 5
      have h2 : 2675 ≤ s ^ 5 - 450 := by norm_num at h1; omega
      have h3 : 2675 ^ 4 ≤ (s ^ 5 - 450) ^ 4 := Nat.pow_le_pow_left h2 4
      have h4 : 5 * 2675 ^ 4 ≤ 5 * (s ^ 5 - 450) ^ 4 := Nat.mul_le_mul_left 5 h3
      have hnum : 450 ^ 5 < 5 * 2675 ^ 4 := by norm_num
      have hkey5 : 5 * (s ^ 5 - 450) ^ 4 ≤ 450 ^ 5 := by simpa using hkey
      omega
    omega
  subst hs_eq
  -- now a + b = 1024
  have hb1024 : b = 1024 - a := by
    rw [hb_eq]
    norm_num
  have hN : a ^ 5 + (1024 - a) ^ 5 = (4 * t) ^ 5 := by
    rw [← hb1024, ← hc]
  have h541 := Aux.TT_mem (p := 541) (e := 108) (a := a) (c := 4 * t) (by norm_num) (by norm_num) hN
  have h71 := Aux.TT_mem (p := 71) (e := 14) (a := a) (c := 4 * t) (by norm_num) (by norm_num) hN
  have hcheck := Aux.check_mod ⟨a - 376, by omega⟩
  have haeq : 376 + (a - 376) = a := by omega
  rw [haeq] at hcheck
  rcases hcheck with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases h541 with h | h
    · exact h1 h
    · exact h2 h
  · rcases h71 with h | h
    · exact h1 h
    · exact h2 h
