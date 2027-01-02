import OMAReductions.R_oeis_a278919_R1_H2_R1_H1_R1
import Mathlib

/-!
Write n = 2^e * m with m odd. Multiplicativity of sigma gives that
sigma m is odd, because sigma(2^e) = 2^(e+1) - 1 is odd. For odd m,
strong induction on m using sigma(p^a * r) = sigma(p^a) * sigma(r)
shows that odd sigma forces every prime exponent even: sigma(p^a) is
odd exactly when a is even. Thus m is an odd square.
-/

namespace Aux

open OMA.S_oeis_a278919

lemma sigma_mul {a b : ℕ} (h : Nat.Coprime a b) :
    sigma (a * b) = sigma a * sigma b := by
  unfold sigma
  simp only [← ArithmeticFunction.sigma_one_apply]
  exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h

lemma sigma_eq_sum_range_prime_pow (p a : ℕ) (hp : p.Prime) :
    sigma (p ^ a) = ∑ j ∈ Finset.range (a + 1), p ^ j := by
  unfold sigma
  rw [← ArithmeticFunction.sigma_one_apply]
  exact ArithmeticFunction.sigma_one_apply_prime_pow hp

lemma sigma_prime_pow_succ (p a : ℕ) (hp : p.Prime) :
    sigma (p ^ (a + 1)) = sigma (p ^ a) + p ^ (a + 1) := by
  rw [sigma_eq_sum_range_prime_pow p (a + 1) hp, sigma_eq_sum_range_prime_pow p a hp]
  rw [Finset.sum_range_succ]

lemma odd_sigma_prime_pow_iff (p a : ℕ) (hp : p.Prime) (hpodd : Odd p) :
    Odd (sigma (p ^ a)) ↔ Even a := by
  induction a with
  | zero =>
    rw [sigma_eq_sum_range_prime_pow p 0 hp]
    simp
  | succ a ih =>
    rw [sigma_prime_pow_succ p a hp, Nat.odd_add, ih]
    have hpEv : ¬ Even (p ^ (a + 1)) := by
      rw [Nat.not_even_iff_odd]
      exact hpodd.pow
    simp only [hpEv, iff_false, Nat.even_add_one, Nat.not_even_iff_odd]

lemma exists_odd_square_of_odd_sigma : ∀ m : ℕ, Odd m → Odd (sigma m) →
    ∃ u : ℕ, Odd u ∧ m = u ^ 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm hs
    by_cases hm1 : m = 1
    · exact ⟨1, by decide, by rw [hm1]; norm_num⟩
    · have hm0 : m ≠ 0 := by
        intro h0
        rw [h0] at hm
        exact Nat.not_odd_zero hm
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hm1
      have hpodd : Odd p := Odd.of_dvd_nat hm hpdvd
      let a := m.factorization p
      let r := ordCompl[p] m
      have ha1 : 1 ≤ a := (hp.dvd_iff_one_le_factorization hm0).mp hpdvd
      have hm_eq : p ^ a * r = m := Nat.ordProj_mul_ordCompl_eq_self m p
      have hcopr : Nat.Coprime p r := Nat.coprime_ordCompl hp hm0
      have hcop : Nat.Coprime (p ^ a) r := hcopr.pow_left a
      have hrpos : 0 < r := Nat.ordCompl_pos p hm0
      have hrodd : Odd r := Odd.of_dvd_nat hm (Nat.ordCompl_dvd m p)
      have hrlt : r < m := by
        have hpgt : 1 < p ^ a := by
          calc 1 < p := hp.one_lt
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha1
        calc r = 1 * r := (one_mul r).symm
          _ < p ^ a * r := Nat.mul_lt_mul_of_pos_right hpgt hrpos
          _ = m := hm_eq
      have hsm : sigma m = sigma (p ^ a) * sigma r := by
        rw [← hm_eq]
        exact sigma_mul hcop
      have hprod : Odd (sigma (p ^ a) * sigma r) := hsm ▸ hs
      have hpa_odd : Odd (sigma (p ^ a)) := (Nat.odd_mul.mp hprod).1
      have hr_sigma_odd : Odd (sigma r) := (Nat.odd_mul.mp hprod).2
      have heven : Even a := (odd_sigma_prime_pow_iff p a hp hpodd).mp hpa_odd
      obtain ⟨v, hvodd, hv_sq⟩ := ih r hrlt hrodd hr_sigma_odd
      obtain ⟨b, hb⟩ := heven
      refine ⟨p ^ b * v, (hpodd.pow (n := b)).mul hvodd, ?_⟩
      have hpowsq : p ^ a = (p ^ b) ^ 2 := by
        rw [show a = b + b by omega, pow_add, sq]
      calc m = p ^ a * r := hm_eq.symm
        _ = (p ^ b) ^ 2 * v ^ 2 := by rw [hpowsq, hv_sq]
        _ = (p ^ b * v) ^ 2 := by rw [mul_pow]

end Aux

theorem OMA.solution : OMA.R_oeis_a278919_R1_H2_R1_H1_R1.H1 := by
  intro n hodd
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp [OMA.S_oeis_a278919.sigma] at hodd
  obtain ⟨e, m, hmodd, hn_eq⟩ := Nat.exists_eq_two_pow_mul_odd hn0
  have hcm : Nat.Coprime 2 m :=
    Nat.prime_two.coprime_iff_not_dvd.mpr hmodd.not_two_dvd_nat
  have hc : Nat.Coprime (2 ^ e) m := hcm.pow_left e
  have hsm : OMA.S_oeis_a278919.sigma n =
      OMA.S_oeis_a278919.sigma (2 ^ e) * OMA.S_oeis_a278919.sigma m := by
    rw [hn_eq]
    exact Aux.sigma_mul hc
  have hprod : Odd (OMA.S_oeis_a278919.sigma (2 ^ e) *
      OMA.S_oeis_a278919.sigma m) := hsm ▸ hodd
  have hsm_odd : Odd (OMA.S_oeis_a278919.sigma m) := (Nat.odd_mul.mp hprod).2
  obtain ⟨u, huodd, hmsq⟩ := Aux.exists_odd_square_of_odd_sigma m hmodd hsm_odd
  exact ⟨e, u, huodd, by rw [hn_eq, hmsq]⟩
