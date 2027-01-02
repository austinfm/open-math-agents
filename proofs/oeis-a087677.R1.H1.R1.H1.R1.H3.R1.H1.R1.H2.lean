import OMAReductions.R_oeis_a087677_R1_H1_R1_H1_R1_H3_R1_H1_R1

/-!
Suppose n * E j = c + 3 * E (j+1) for every j >= i, with n >= 6,
gcd(3, n) = 1 and E j >= 1. Put Y j = (n - 3) * E j - c, which is
positive. Then 3 * Y (j+1) = n * Y j, so induction gives
3^t * Y (i+t) = n^t * Y i. Coprimality forces 3^t to divide Y i for
every t, impossible since 0 < Y i < 3^(Y i + 1).
-/

namespace Aux

lemma pow3_gt : ∀ k : ℕ, k < 3 ^ (k + 1) := by
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
    calc k + 1 < 3 ^ (k + 1) + 1 := by omega
      _ ≤ 3 * 3 ^ (k + 1) := by omega
      _ = 3 ^ (k + 1 + 1) := by
          rw [show k + 1 + 1 = (k + 1) + 1 by omega, pow_succ]; ring

end Aux

theorem OMA.solution : OMA.R_oeis_a087677_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro n hn hcop E hE i c hc1 hc2
  by_contra h
  push_neg at h
  let Y : ℕ → ℤ := fun j => ((n : ℤ) - 3) * (E j : ℤ) - (c : ℤ)
  have hstep : ∀ j, i ≤ j → ((3 : ℕ) : ℤ) * Y (j + 1) = (n : ℤ) * Y j := by
    intro j hj
    have hh : n * E j = c + 3 * E (j + 1) := h j hj
    have hc : (n : ℤ) * (E j : ℤ) = (c : ℤ) + 3 * (E (j + 1) : ℤ) := by
      exact_mod_cast hh
    unfold Y
    linear_combination -((n : ℤ) - 3) * hc
  have hpow : ∀ t : ℕ, ((3 : ℕ) : ℤ) ^ t * Y (i + t) = (n : ℤ) ^ t * Y i := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hidx : i + (t + 1) = i + t + 1 := by omega
      rw [hidx, pow_succ, mul_assoc, hstep (i + t) (by omega),
        ← mul_assoc, mul_comm (((3 : ℕ) : ℤ) ^ t) (n : ℤ), mul_assoc, ih, ← mul_assoc, ← pow_succ']
  let Yn : ℕ → ℕ := fun j => (n - 3) * E j - c
  have hleY : ∀ j, c ≤ (n - 3) * E j := by
    intro j
    have hmul : (n - 3) * 1 ≤ (n - 3) * E j := Nat.mul_le_mul_left _ (hE j)
    rw [Nat.mul_one] at hmul
    omega
  have hcastY : ∀ j, (Yn j : ℤ) = Y j := by
    intro j
    unfold Yn Y
    rw [Nat.cast_sub (hleY j), Nat.cast_mul, Nat.cast_sub (by omega : 3 ≤ n)]
    push_cast
    ring
  have hpowN : ∀ t : ℕ, 3 ^ t * Yn (i + t) = n ^ t * Yn i := by
    intro t
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, hcastY, hcastY, hpow t]
  have hdvdN : ∀ t : ℕ, 3 ^ t ∣ Yn i := by
    intro t
    have h1 : 3 ^ t ∣ n ^ t * Yn i := ⟨Yn (i + t), by rw [← hpowN t]⟩
    exact (Nat.Coprime.pow t t hcop).dvd_of_dvd_mul_left h1
  have hYposN : 0 < Yn i := by
    have hmul : (n - 3) * 1 ≤ (n - 3) * E i := Nat.mul_le_mul_left _ (hE i)
    rw [Nat.mul_one] at hmul
    unfold Yn
    omega
  have hle := Nat.le_of_dvd hYposN (hdvdN (Yn i + 1))
  have hgt := Aux.pow3_gt (Yn i)
  omega
