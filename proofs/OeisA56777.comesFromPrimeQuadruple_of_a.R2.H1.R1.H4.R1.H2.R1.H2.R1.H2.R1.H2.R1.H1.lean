import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! The bounds 1200 < n ≤ 2400 and n + 12 = p^a * q force p = 3, 3 ≤ a ≤ 5
and q < 90. A finite check over those a and q leaves only nine values of n,
each with at most three prime factors, contradicting 4 ≤ n.primeFactorsList.length. -/

namespace Aux

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem finite_check : ∀ i : Fin 3, ∀ j : Fin 90,
    3 < j.val → 1212 < 3 ^ (i.val + 3) * j.val → 3 ^ (i.val + 3) * j.val ≤ 2412 →
    j.val % 4 = 3 → j.val.Prime →
    4 ≤ (3 ^ (i.val + 3) * j.val - 12).primeFactorsList.length → False := by
  decide +kernel

end Aux

theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n p q a hlo hhi odd hA hcard hlen h5 h8 h12 hf pp qp hpq hp4 hq4 ha3 heq
  have hle : p ^ a * q ≤ 2412 := by omega
  have hgt : 1212 < p ^ a * q := by omega
  have hp2 : 2 ≤ p := pp.two_le
  have hq2 : 2 ≤ q := qp.two_le
  have hpa : p ^ 3 ≤ p ^ a := Nat.pow_le_pow_right (by omega) ha3
  have hp3 : p ^ 3 * 2 ≤ 2412 :=
    le_trans (Nat.mul_le_mul hpa hq2) hle
  have hp10 : p ≤ 10 := by
    by_contra h
    push_neg at h
    have hpow : 11 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left h 3
    norm_num at hpow
    omega
  have hp_ne7 : p ≠ 7 := by
    intro h
    subst h
    have hq8 : 8 ≤ q := by omega
    have hpow : 7 ^ 3 ≤ 7 ^ a := Nat.pow_le_pow_right (by norm_num) ha3
    have hbig : 7 ^ 3 * 8 ≤ 7 ^ a * q := Nat.mul_le_mul hpow hq8
    norm_num at hbig
    omega
  have hp3eq : p = 3 := by omega
  subst hp3eq
  have hq7 : 7 ≤ q := by omega
  have ha5 : a ≤ 5 := by
    by_contra h
    push_neg at h
    have hpow : 3 ^ 6 ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hbig : 3 ^ 6 * 7 ≤ 3 ^ a * q := Nat.mul_le_mul hpow hq7
    norm_num at hbig
    omega
  have hq89 : q ≤ 89 := by
    have hpow : 3 ^ 3 ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) ha3
    have hbig : 3 ^ 3 * q ≤ 3 ^ a * q := Nat.mul_le_mul_right q hpow
    norm_num at hbig
    omega
  have hn : n = 3 ^ a * q - 12 := by omega
  have hpow_eq : 3 ^ ((a - 3) + 3) = 3 ^ a := by
    congr 1
    omega
  exact Aux.finite_check ⟨a - 3, by omega⟩ ⟨q, by omega⟩ (by omega)
    (by rw [hpow_eq]; exact hgt) (by rw [hpow_eq]; exact hle)
    hq4 qp (by dsimp; rw [hpow_eq, ← hn]; exact hlen)
