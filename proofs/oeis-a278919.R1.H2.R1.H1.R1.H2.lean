import OMAReductions.R_oeis_a278919_R1_H2_R1_H1_R1

/-!
For N = 2^e * u^2 with e and u odd, coprime multiplicativity gives
sigma N = sigma(2^e) * sigma(u^2), and sigma(2^e) = 2^(e+1) - 1 is divisible
by 3 because e + 1 is even. So 3 does not divide sigma N + 1. The step assumes that
(N-1).totient divides sigma N + 1, hence 3 does not divide (N-1).totient either.
A prime l | N-1 with l % 3 = 1 would give 3 | l - 1 = phi(l) | phi(N-1), impossible.
-/

open OMA.S_oeis_a278919

namespace Aux

private theorem sigma_two_pow_eq (e : ℕ) : sigma (2 ^ e) = 2 ^ (e + 1) - 1 := by
  have hstep : sigma (2 ^ e) = ∑ k ∈ Finset.range (e + 1), 2 ^ k := by
    rw [show sigma (2 ^ e) = ArithmeticFunction.sigma 1 (2 ^ e) from
      (ArithmeticFunction.sigma_one_apply (2 ^ e)).symm]
    exact ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two
  rw [hstep, Nat.geomSum_eq (m := 2) (by norm_num : 2 ≤ 2)]
  simp

private theorem three_dvd_sigma_two_pow {e : ℕ} (he : Odd e) : 3 ∣ sigma (2 ^ e) := by
  obtain ⟨j, hj⟩ : ∃ j, e = 2 * j + 1 := by
    rcases he with ⟨k, hk⟩
    exact ⟨k, by omega⟩
  have hp : 2 ^ (e + 1) = 4 ^ (j + 1) := by
    rw [hj, show 2 * j + 1 + 1 = 2 * (j + 1) by omega, pow_mul]
    norm_num
  rw [sigma_two_pow_eq, hp]
  simpa using Nat.sub_one_dvd_pow_sub_one (x := 4) (n := j + 1)

private theorem coprime_two_pow_sq {e u : ℕ} (hu : Odd u) :
    (2 ^ e).Coprime (u ^ 2) :=
  (Nat.coprime_two_left.mpr hu).pow_left e |>.pow_right 2

end Aux

theorem OMA.solution : OMA.R_oeis_a278919_R1_H2_R1_H1_R1.H2 := by
  intro e u he hu hdiv l hl
  have hcop : (2 ^ e).Coprime (u ^ 2) := Aux.coprime_two_pow_sq hu
  have hmul : sigma (2 ^ e * u ^ 2) = sigma (2 ^ e) * sigma (u ^ 2) :=
    Nat.Coprime.sum_divisors_mul hcop
  have h3N : 3 ∣ sigma (2 ^ e * u ^ 2) := by
    rw [hmul]
    exact dvd_mul_of_dvd_left (Aux.three_dvd_sigma_two_pow he) _
  have hnd : ¬ (3 ∣ sigma (2 ^ e * u ^ 2) + 1) := by
    intro h
    obtain ⟨k, hk⟩ := h3N
    obtain ⟨t, ht⟩ := h
    omega
  have hndphi : ¬ (3 ∣ (2 ^ e * u ^ 2 - 1).totient) := fun h =>
    hnd (dvd_trans h hdiv)
  have hlprime : l.Prime := Nat.prime_of_mem_primeFactors hl
  have hldvd : l ∣ 2 ^ e * u ^ 2 - 1 := Nat.dvd_of_mem_primeFactors hl
  have hlphi : l - 1 ∣ (2 ^ e * u ^ 2 - 1).totient := by
    have h1 : l.totient ∣ (2 ^ e * u ^ 2 - 1).totient := Nat.totient_dvd_of_dvd hldvd
    rwa [Nat.totient_prime hlprime] at h1
  intro hl3
  have h3l : 3 ∣ l - 1 := by
    have hdm := Nat.div_add_mod l 3
    rw [hl3] at hdm
    exact ⟨l / 3, by omega⟩
  exact hndphi (dvd_trans h3l hlphi)
