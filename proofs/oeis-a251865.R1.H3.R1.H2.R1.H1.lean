import OMAReductions.R_oeis_a251865_R1_H3_R1_H2_R1

/-!
For 300 < m <= 600 that is not a square and not 3 or 5 mod 8, an odd prime p from the list
3, 5, ..., 47 is found such that m is a primitive root modulo p^2: m ^ (p * (p - 1)) = 1 and
m ^ (p * (p - 1) / q) != 1 in ZMod (p ^ 2) for every prime q dividing p * (p - 1). Then the
order of m modulo p^2 is p * (p - 1). One kernel computation over m in 301..600 tries the
primes in turn; the squares are listed separately.
-/

namespace Aux251865

private def witPs : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

private def allPs : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

private def okP (m p : ℕ) : Bool :=
  decide ((m : ZMod (p ^ 2)) ^ (p * (p - 1)) = 1) &&
    allPs.all (fun q => !(decide (q ∣ p * (p - 1))) ||
      !(decide ((m : ZMod (p ^ 2)) ^ (p * (p - 1) / q) = 1)))

private def sqList : List ℕ := [324, 361, 400, 441, 484, 529, 576]

private def stepCheck (m : ℕ) : Bool :=
  decide (m % 8 = 3) || decide (m % 8 = 5) || sqList.contains m ||
    witPs.any (fun p => okP m p)

private theorem check_all : (List.range' 301 300).all stepCheck = true := by decide +kernel

private theorem witPs_spec : ∀ p ∈ witPs, p.Prime ∧ p ≠ 2 := by decide

private theorem witPs_le : ∀ p ∈ witPs, p ≤ 47 := by decide

private theorem witPs_ge : ∀ p ∈ witPs, 3 ≤ p := by decide

private theorem prime_le_47_mem_allPs (q : ℕ) (hq : q.Prime) (hle : q ≤ 47) : q ∈ allPs := by
  have hall : (List.range 48).all (fun r => !(decide r.Prime) || decide (r ∈ allPs)) = true := by
    decide
  have h := List.all_eq_true.mp hall q (List.mem_range.mpr (by omega))
  simpa [hq] using h

private lemma orderOf_eq_of_pow {G : Type*} [Monoid G] {x : G} {N : ℕ} (hN : 0 < N)
    (hpow : x ^ N = 1)
    (hne : ∀ q : ℕ, q.Prime → q ∣ N → x ^ (N / q) ≠ 1) : orderOf x = N := by
  have hdvd : orderOf x ∣ N := orderOf_dvd_iff_pow_eq_one.mpr hpow
  by_contra hcontra
  obtain ⟨s, hs⟩ := hdvd
  have hs0 : s ≠ 1 := by
    intro h1
    rw [h1, mul_one] at hs
    exact hcontra hs.symm
  have hs1 : s ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hs
    omega
  obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hs0
  obtain ⟨t, ht⟩ := hqdvd
  have hN : N = orderOf x * t * q := by rw [hs, ht]; ring
  have hNq : N / q = orderOf x * t := by rw [hN, Nat.mul_div_cancel _ hq.pos]
  have hqN : q ∣ N := ⟨orderOf x * t, by rw [hN]; ring⟩
  refine hne q hq hqN ?_
  rw [hNq, pow_mul, pow_orderOf_eq_one, one_pow]

end Aux251865

open Aux251865 in
theorem OMA.solution : OMA.R_oeis_a251865_R1_H3_R1_H2_R1.H1 := by
  intro m hlo hhi hnsq h3 h5
  have hm : m ∈ List.range' 301 300 :=
    List.mem_range'.mpr ⟨m - 301, by omega, by omega⟩
  have hc := List.all_eq_true.mp check_all m hm
  simp only [stepCheck, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.contains_iff_mem] at hc
  rcases hc with ((h3' | h5') | hsq) | ⟨p, hp, hok⟩
  · omega
  · omega
  · simp only [sqList, List.mem_cons, List.not_mem_nil, or_false] at hsq
    rcases hsq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd ⟨18, by norm_num⟩ hnsq
    · exact absurd ⟨19, by norm_num⟩ hnsq
    · exact absurd ⟨20, by norm_num⟩ hnsq
    · exact absurd ⟨21, by norm_num⟩ hnsq
    · exact absurd ⟨22, by norm_num⟩ hnsq
    · exact absurd ⟨23, by norm_num⟩ hnsq
    · exact absurd ⟨24, by norm_num⟩ hnsq
  · simp only [okP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.not_eq_true'] at hok
    obtain ⟨hpow, hne⟩ := hok
    obtain ⟨hpp, hp2⟩ := witPs_spec p hp
    refine ⟨p, hpp, hp2, ?_⟩
    have hN : 0 < p * (p - 1) :=
      Nat.mul_pos (by have := witPs_ge p hp; omega) (by have := witPs_ge p hp; omega)
    refine orderOf_eq_of_pow hN hpow (fun q hq hqdvd => ?_)
    have hqle47 : q ≤ 47 := by
      rcases hq.dvd_mul.mp hqdvd with h | h
      · have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hpp).mp h
        rw [hqp]
        exact witPs_le p hp
      · have h1 : q ≤ p - 1 := Nat.le_of_dvd (by have := witPs_ge p hp; omega) h
        have h2 := witPs_le p hp
        omega
    have hmemAll : q ∈ allPs := prime_le_47_mem_allPs q hq hqle47
    have hbit := hne q hmemAll
    simp only [hqdvd, decide_true, Bool.not_true, Bool.false_or] at hbit
    exact fun hc => by rw [hc] at hbit; simp at hbit
