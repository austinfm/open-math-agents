import OMAReductions.R_oeis_a247821_R1_H2_R1_H1_R1_H2_R1_H2_R1

open Finset

/-!
Write q = m + 1 and M = m^2 + m + 1. Since b = 6k + 5, a block of six consecutive
powers of q sums to M (m+2)(m^2+3m+3), and the first five powers sum to
M (m^2+4m+5) + m; induction on k gives r = ∑_{i<b} q^i ≡ m modulo M. Hence
r^2 + r + 1 ≡ m^2 + m + 1 = M ≡ 0 mod M. As 1 < M < r^2 + r + 1, r^2 + r + 1
is not prime.
-/

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_oeis_a247821_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro p q a b hp hq hpq hp6 hq6 ha hb hb11 hba ha6 hb6
  dsimp only
  intro hrprime hsum
  rw [← hsum]
  obtain ⟨m, hm⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  subst hm
  have hm6 : 6 ≤ m := by
    have h1 : (m + 1) % 6 = 1 := hq6
    have h2 : 2 ≤ m + 1 := hq.two_le
    omega
  set M := m^2 + m + 1 with hMdef
  have hb_eq : b = 6 * (b / 6) + 5 := by omega
  have hblock : (∑ t ∈ range 6, (m+1)^t) ≡ 0 [MOD M] := by
    rw [Nat.modEq_zero_iff_dvd]
    have h : ∑ t ∈ range 6, (m+1)^t = M * ((m+2)*(m^2+3*m+3)) := by
      rw [hMdef]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one]
      ring
    exact ⟨_, h⟩
  have key : ∀ k, ∑ i ∈ range (6*k+5), (m+1)^i ≡ m [MOD M] := by
    intro k
    induction k with
    | zero =>
      have h : ∑ i ∈ range 5, (m+1)^i = M * (m^2+4*m+5) + m := by
        rw [hMdef]
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one]
        ring
      rw [Nat.ModEq, h, Nat.mul_add_mod_self_left]
    | succ k ih =>
      have hsplit : ∑ i ∈ range (6*(k+1)+5), (m+1)^i
          = (∑ i ∈ range (6*k+5), (m+1)^i) + (m+1)^(6*k+5) * (∑ t ∈ range 6, (m+1)^t) := by
        rw [show 6*(k+1)+5 = (6*k+5) + 6 by omega, Finset.sum_range_add, Finset.mul_sum]
        exact congrArg (fun z => (∑ i ∈ range (6*k+5), (m+1)^i) + z)
          (Finset.sum_congr rfl fun t _ => by rw [pow_add])
      rw [hsplit]
      have h2 : (m+1)^(6*k+5) * (∑ t ∈ range 6, (m+1)^t) ≡ 0 [MOD M] := by
        have := Nat.ModEq.mul_left ((m+1)^(6*k+5)) hblock
        simpa using this
      simpa using ih.add h2
  have hbmod : ∑ i ∈ range b, (m+1)^i ≡ m [MOD M] := by
    rw [hb_eq]
    exact key (b / 6)
  have hsq : (∑ i ∈ range b, (m+1)^i)^2 ≡ m^2 [MOD M] := by
    simpa using Nat.ModEq.pow 2 hbmod
  have h3 : (∑ i ∈ range b, (m+1)^i)^2 + (∑ i ∈ range b, (m+1)^i) + 1 ≡ M [MOD M] := by
    have h1 : (∑ i ∈ range b, (m+1)^i)^2 + (∑ i ∈ range b, (m+1)^i) + 1 ≡ m^2 + m + 1 [MOD M] := by
      have := (hsq.add hbmod).add (Nat.ModEq.refl (1 : ℕ) : (1 : ℕ) ≡ 1 [MOD M])
      simpa [add_assoc] using this
    rwa [hMdef] at h1
  have hzero : (∑ i ∈ range b, (m+1)^i)^2 + (∑ i ∈ range b, (m+1)^i) + 1 ≡ 0 [MOD M] := by
    refine h3.trans ?_
    rw [Nat.modEq_zero_iff_dvd]
  have hdvd : M ∣ (∑ i ∈ range b, (m+1)^i)^2 + (∑ i ∈ range b, (m+1)^i) + 1 :=
    Nat.modEq_zero_iff_dvd.mp hzero
  have hM1 : 1 < M := by rw [hMdef]; nlinarith
  have hterm : (m+1)^2 ≤ ∑ i ∈ range b, (m+1)^i := by
    refine Finset.single_le_sum (f := fun i => (m+1)^i) (fun i _ => Nat.zero_le _) ?_
    exact Finset.mem_range.mpr (by omega)
  have hMq : M ≤ (m+1)^2 := by rw [hMdef]; nlinarith
  have hMlt : M < (∑ i ∈ range b, (m+1)^i)^2 + (∑ i ∈ range b, (m+1)^i) + 1 := by
    have h1 : 1 ≤ (m+1)^2 := by nlinarith
    nlinarith [hterm, hMq, h1]
  exact Nat.not_prime_of_dvd_of_lt hdvd hM1 hMlt
