import OMAReductions.R_oeis_a224241_R2_H4_R1_H2_R1_H2_R1

-- Credit: @mikkolaaks0
-- Source: https://oeis.org/A224241 (value 130456).
-- The value 130456 appears in the displayed sequence; 889^2 and 726^2 are
-- the two XOR-square values for it.

/-!
For every N with 600 < N <= 1200, take k = 130456, x = 889 and y = 726.
The two XOR-square identities hold by kernel computation and k > N.
Since 130456 is not divisible by 64, no B = 2^s with 64 <= B can divide k,
so the quantified B-clause is vacuous.
-/

theorem OMA.solution :
    OMA.R_oeis_a224241_R2_H4_R1_H2_R1_H2_R1.H1 := by
  intro N hlo hi
  refine ⟨130456, by omega, 889, 726, by decide +kernel, by decide +kernel, ?_⟩
  rintro B q ⟨s, rfl⟩ hB _ e
  have large : 6 ≤ s := by
    by_contra! h
    interval_cases s <;> norm_num at hB
  have bad : 2^6 ∣ (130456 : ℕ) :=
    e.symm ▸ dvd_trans (pow_dvd_pow 2 large) (dvd_mul_right _ q)
  exact (by decide : ¬ 2^6 ∣ (130456 : ℕ)) bad |>.elim
