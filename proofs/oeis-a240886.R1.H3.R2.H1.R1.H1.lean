import OMAReductions.R_oeis_a240886_R1_H3_R2_H1_R1
import Mathlib

/-!
# The single endpoint n = 442414

The hypothesis `number = 442414` leaves one number. `442414 = 2 * 221207` is
not prime, so pi(442414) = pi(442413), and the already proved finite range up
to 442413 applies. The logarithm grows by at most 1/442413 between the two
points, and pi(442413) ≤ 442413, so the product grows by less than one.
-/

theorem OMA.solution : OMA.R_oeis_a240886_R1_H3_R2_H1_R1.H1 := by
  intro number hlo hhi heq
  subst heq
  have hnot : ¬ (442414 : ℕ).Prime := by
    intro hp
    have h2 : (2 : ℕ) ∣ 442414 := ⟨221207, by norm_num⟩
    rcases (Nat.dvd_prime hp).mp h2 with h | h <;> omega
  have hpc : Nat.primeCounting 442414 = Nat.primeCounting 442413 := by
    have h := Nat.primesLE_succ 442413
    rw [if_neg hnot] at h
    have hc := congrArg Finset.card h
    simpa using hc
  have hfin := A240886H3.finite_H3_upto 442413 (by norm_num) (by norm_num)
  have hpi : (442413 : ℕ).primeCounting ≤ 442413 := by
    have h := Nat.primeCounting_add_le (a := 1) (k := 1) (n := 442412)
      (by norm_num) (by norm_num)
    rw [Nat.primeCounting_one, Nat.totient_one, one_mul] at h
    norm_num at h
    exact h
  have hpiR : ((442413 : ℕ).primeCounting : ℝ) ≤ 442413 := by exact_mod_cast hpi
  have hlog : Real.log ((442414 : ℕ) : ℝ) - 11 / 10 ≤
      Real.log ((442413 : ℕ) : ℝ) - 11 / 10 + 1 / 442413 := by
    have hpos : (0 : ℝ) < (442414 : ℝ) / 442413 := by norm_num
    have h := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_div (by norm_num) (by norm_num)] at h
    have hx : (442414 : ℝ) / 442413 - 1 = 1 / 442413 := by norm_num
    linarith
  have hnn : (0 : ℝ) ≤ Real.log ((442413 : ℕ) : ℝ) - 11 / 10 := by
    have h2 : (2 : ℝ) ^ 15 ≤ 442413 := by norm_num
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ 15) h2
    rw [Real.log_pow] at h
    have hgt := Real.log_two_gt_d9
    norm_num at h
    linarith
  have hnonneg : (0 : ℝ) ≤ ((442413 : ℕ).primeCounting : ℝ) := Nat.cast_nonneg _
  have h1 : ((442413 : ℕ).primeCounting : ℝ) * (1 / 442413) ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_right hpiR (by norm_num : (0 : ℝ) ≤ 1 / 442413)
    have he : (442413 : ℝ) * (1 / 442413) = 1 := by norm_num
    linarith
  have hexp : ((442413 : ℕ).primeCounting : ℝ) *
      (Real.log ((442413 : ℕ) : ℝ) - 11 / 10 + 1 / 442413) =
      ((442413 : ℕ).primeCounting : ℝ) * (Real.log ((442413 : ℕ) : ℝ) - 11 / 10) +
      ((442413 : ℕ).primeCounting : ℝ) * (1 / 442413) := by ring
  calc ((442414 : ℕ).primeCounting : ℝ) * (Real.log ((442414 : ℕ) : ℝ) - 11 / 10)
      = ((442413 : ℕ).primeCounting : ℝ) * (Real.log ((442414 : ℕ) : ℝ) - 11 / 10) := by
        rw [hpc]
    _ ≤ ((442413 : ℕ).primeCounting : ℝ) *
          (Real.log ((442413 : ℕ) : ℝ) - 11 / 10 + 1 / 442413) :=
        mul_le_mul_of_nonneg_left hlog hnonneg
    _ = ((442413 : ℕ).primeCounting : ℝ) * (Real.log ((442413 : ℕ) : ℝ) - 11 / 10) +
          ((442413 : ℕ).primeCounting : ℝ) * (1 / 442413) := hexp
    _ ≤ 442414 := by linarith
