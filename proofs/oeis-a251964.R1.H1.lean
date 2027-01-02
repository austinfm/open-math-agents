import OMAReductions.R_oeis_a251964_R1

/-!
An even prime p must equal 2.  For p = 2 the choice k = 5 works:
2 ^ 5 = 32 has decimal digit sum 2 + 3 = 5, whose odd part is 5 itself
(2 does not divide 5, so the 2-adic valuation of 5 is 0), and 5 is
divisible by 5.
-/

namespace Aux

theorem digits_sum_32 : (Nat.digits 10 (32 : ℕ)).sum = 5 := by
  simp [show (32 : ℕ) / 10 = 3 from by norm_num]

theorem factorization_five_two : (5 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (2 : ℕ) ∣ 5)

end Aux

theorem OMA.solution : OMA.R_oeis_a251964_R1.H1 := by
  intro p hp2 hp
  have hpe : p = 2 := by
    rcases hp.eq_two_or_odd with h | h
    · exact h
    · omega
  subst hpe
  refine ⟨5, by norm_num, ?_⟩
  have hval : OMA.S_oeis_a251964.s 2 5 = 5 := by
    unfold OMA.S_oeis_a251964.s OMA.S_oeis_a251964.oddPart
    rw [show (2 : ℕ) ^ 5 = 32 from by norm_num, Aux.digits_sum_32, Aux.factorization_five_two]
    norm_num
  rw [hval]
