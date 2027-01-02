import OMAReductions.R_oeis_a087677_R1_H1_R1_H1_R1_H3_R1_H2_R1

/-!
Expand the product over subsets of s.  For a primitive M-th root of unity z and any
exponent n, the sum over j < M of (z^n)^j equals M if M divides n and 0 otherwise,
by the geometric sum identity and the order of z.  Summing these indicator values
over the powerset gives M times the cardinality of the filtered subset family.
When M = 0 both sides vanish.
-/

namespace Aux

private lemma geom_sum_primitive {M : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z M) (n : ℕ) :
    ∑ j ∈ Finset.range M, (z ^ n) ^ j = if M ∣ n then (M : ℂ) else 0 := by
  by_cases h : M ∣ n
  · rw [if_pos h]
    have hzn : z ^ n = 1 := (hz.pow_eq_one_iff_dvd n).mpr h
    simp [hzn]
  · rw [if_neg h]
    have hne : z ^ n - 1 ≠ 0 := sub_ne_zero.mpr (mt (hz.pow_eq_one_iff_dvd n).mp h)
    have hmul := geom_sum_mul (z ^ n) M
    have hpow : (z ^ n) ^ M = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
    rw [hpow, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right hne

end Aux

theorem OMA.solution : OMA.R_oeis_a087677_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro M a z hz s w
  have hprod : ∀ j : ℕ,
      (z^j)^a * ∏ i ∈ s, (1+(z^j)^(w i)) =
      ∑ S ∈ s.powerset, (z ^ (a + ∑ i ∈ S, w i)) ^ j := by
    intro j
    rw [Finset.prod_one_add, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    rw [Finset.prod_pow_eq_pow_sum]
    rw [← pow_add, ← pow_mul, ← pow_mul, mul_comm]
  calc
    ∑ j ∈ Finset.range M, (z^j)^a * ∏ i ∈ s, (1+(z^j)^(w i))
        = ∑ j ∈ Finset.range M, ∑ S ∈ s.powerset, (z ^ (a + ∑ i ∈ S, w i)) ^ j :=
          Finset.sum_congr rfl (fun j _ => hprod j)
    _ = ∑ S ∈ s.powerset, ∑ j ∈ Finset.range M, (z ^ (a + ∑ i ∈ S, w i)) ^ j :=
          Finset.sum_comm
    _ = ∑ S ∈ s.powerset, if M ∣ a + ∑ i ∈ S, w i then (M : ℂ) else 0 := by
          apply Finset.sum_congr rfl
          intro S _
          exact Aux.geom_sum_primitive hz _
    _ = (M : ℂ) * ((s.powerset.filter (fun S => M ∣ a + ∑ i ∈ S, w i)).card : ℂ) := by
          rw [← Finset.sum_filter]
          simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
