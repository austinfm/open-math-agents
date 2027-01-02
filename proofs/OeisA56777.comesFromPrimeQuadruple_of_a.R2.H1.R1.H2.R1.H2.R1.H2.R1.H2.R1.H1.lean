import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
No odd u with 1200 < u ≤ 2400 satisfies σ 1 (u + 6) = σ 1 u + 4, so the
conjunction of that equation with the remaining hypotheses is contradictory.
Since u + 6 ≤ 2406 < 50 * 50, σ 1 n is computed by pairing each divisor
d < 50 with its cofactor n / d, adding n / d exactly when it is at least 50;
a kernel check over the 600 odd values u = 1201, 1203, ..., 2399 gives
σ 1 (u + 6) ≠ σ 1 u + 4 in every case.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace Aux

/-- The cofactor is kept only when it is not already a small divisor. -/
private def bigPart (b d : ℕ) : ℕ := if d < b then 0 else d

private def dsum (n b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    dsum n b k + if (k + 1) ∣ n then (k + 1) + bigPart b (n / (k + 1)) else 0

private theorem dsum_spec (n b k : ℕ) :
    dsum n b k = ∑ d ∈ Finset.Icc 1 k, if d ∣ n then d + bigPart b (n / d) else 0 := by
  induction k with
  | zero => simp [dsum]
  | succ k ih =>
    rw [dsum, ih, Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le k))]

private theorem sigma_spec (n b : ℕ) (hn : n ≠ 0) (hb0 : 0 < b) (hb : n < b * b) :
    σ 1 n = dsum n b (b - 1) := by
  have htrans :
      (∑ d ∈ Finset.Icc 1 (b - 1), if d ∣ n then d + bigPart b (n / d) else 0)
        = ∑ d ∈ n.divisors.filter (· < b), (d + bigPart b (n / d)) := by
    rw [← Finset.sum_filter]
    have hfilter : (Finset.Icc 1 (b - 1)).filter (· ∣ n) = n.divisors.filter (· < b) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨h1, h2⟩, hd⟩
        exact ⟨⟨hd, hn⟩, by omega⟩
      · rintro ⟨⟨hd, _⟩, hlt⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn), by omega⟩, hd⟩
    rw [hfilter]
  have hlow : ∑ d ∈ n.divisors, bigPart b d
      = ∑ d ∈ n.divisors.filter (fun x => ¬ x < b), d := by
    rw [← Finset.sum_filter_add_sum_filter_not n.divisors (· < b) (bigPart b)]
    have h1 : ∑ d ∈ n.divisors.filter (fun x => ¬ x < b), bigPart b d
        = ∑ d ∈ n.divisors.filter (fun x => ¬ x < b), d :=
      Finset.sum_congr rfl fun d hd => by
        have hbd : ¬ d < b := (Finset.mem_filter.mp hd).2
        simp [bigPart, hbd]
    have h2 : ∑ d ∈ n.divisors.filter (· < b), bigPart b d = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      have hlt : d < b := (Finset.mem_filter.mp hd).2
      simp [bigPart, hlt]
    rw [h1, h2, zero_add]
  have hhigh : ∑ d ∈ n.divisors, bigPart b (n / d)
      = ∑ d ∈ n.divisors.filter (· < b), bigPart b (n / d) := by
    rw [← Finset.sum_filter_add_sum_filter_not n.divisors (· < b)
      (fun d => bigPart b (n / d))]
    have h2 : ∑ d ∈ n.divisors.filter (fun x => ¬ x < b), bigPart b (n / d) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      have hdb : b ≤ d := not_lt.mp (Finset.mem_filter.mp hd).2
      have hdvd : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn)
      have hq : n / d < b := by
        rw [Nat.div_lt_iff_lt_mul hdpos]
        calc n < b * b := hb
          _ ≤ b * d := Nat.mul_le_mul_left b hdb
      simp [bigPart, hq]
    rw [h2, add_zero]
  have hCB : ∑ d ∈ n.divisors.filter (· < b), bigPart b (n / d)
      = ∑ d ∈ n.divisors.filter (fun x => ¬ x < b), d := by
    rw [← hhigh, Nat.sum_div_divisors, hlow]
  have hAB : ∑ d ∈ n.divisors.filter (· < b), d
      + ∑ d ∈ n.divisors.filter (fun x => ¬ x < b), d = ∑ d ∈ n.divisors, d := by
    simpa using Finset.sum_filter_add_sum_filter_not n.divisors (· < b) id
  rw [dsum_spec, sigma_one_apply, htrans, Finset.sum_add_distrib, hCB, ← hAB]

private theorem check_all :
    ∀ i : Fin 600,
      let u := 1201 + 2 * i.val
      dsum (u + 6) 50 49 ≠ dsum u 50 49 + 4 := by
  decide +kernel

end Aux

theorem OMA.solution :
    OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro u hlo hhi hodd _ _ hsig
  intros
  obtain ⟨m, rfl⟩ := hodd
  let i : Fin 600 := ⟨m - 600, by omega⟩
  have hu : 1201 + 2 * i.val = 2 * m + 1 := by
    dsimp [i]
    omega
  have h := Aux.check_all i
  dsimp only at h
  rw [hu] at h
  rw [Aux.sigma_spec (2 * m + 1 + 6) 50 (by omega) (by omega) (by omega),
      Aux.sigma_spec (2 * m + 1) 50 (by omega) (by omega) (by omega)] at hsig
  exact absurd hsig h
