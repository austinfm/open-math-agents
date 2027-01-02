import OMAReductions.R_oeis_a164338_R2_H2_R1_H1_R1_H3_R1_H2_R1

-- Credit: @teamwong111 for the decimal identities in R2.H2.R1.
-- Credit: @Cameron-Lyons for the creeper lemmas creeper_even, creeper_odd, creeper_term.
-- Credit: @hafidh561 for the finite orbit classification in R2.
-- The rewrite of rats through insertionSort is taken from the proof of
-- oeis-a164338.R2.H2.R1.H1.R1.H2.R1.H1 by @AIandLabor.
-- Source: https://oeis.org/A164338

/-!
The only n in (10, 20] with n % 9 = 1 is n = 19. The RATS orbit of 19 is
computed for twenty steps by the kernel and reaches (rats^[4]) 12334444, a
creeper term. The creeper identities then give, for every i, that the term
(rats^[20 + 2i]) 19 has digits 1, 2, (i+4) threes and four fours (length i+10)
and that its successor has digits two fives, (i+4) sixes and four sevens.
So with s = 20 and k = 8 both median tests hold, and 4^14 * 108 < 4^18.
-/

namespace Aux

open OMA.S_oeis_a164338
open OMA.R_oeis_a164338_R2_H2_R1

private lemma rats_eq (n : ℕ) :
    rats n = Nat.ofDigits 10
      ((Nat.digits 10 (n + Nat.ofDigits 10 (Nat.digits 10 n).reverse)).insertionSort
        (fun a b => b ≤ a)) := by
  unfold rats
  dsimp
  rw [List.mergeSort_eq_insertionSort]

private lemma rats_insertion :
    rats = fun n => Nat.ofDigits 10
      ((Nat.digits 10 (n + Nat.ofDigits 10 (Nat.digits 10 n).reverse)).insertionSort
        (fun a b => b ≤ a)) :=
  funext rats_eq

private lemma orbit20 : (rats^[20]) 19 = 1233334444 := by
  rw [rats_insertion]
  decide +kernel

private lemma fourstep : (rats^[2 * 2]) 12334444 = 1233334444 := by
  rw [creeper_term 2]
  decide

private lemma term_even (i : ℕ) :
    (rats^[20 + 2 * i]) 19 =
      Nat.ofDigits 10 ([4, 4, 4, 4] ++ List.replicate (i + 4) 3 ++ [2, 1]) := by
  rw [show 20 + 2 * i = 2 * i + 20 by omega, Function.iterate_add_apply, orbit20,
    ← fourstep, ← Function.iterate_add_apply,
    show 2 * i + 2 * 2 = 2 * (i + 2) by omega]
  exact creeper_term (i + 2)

private lemma digits_even (i : ℕ) :
    Nat.digits 10 ((rats^[20 + 2 * i]) 19) =
      [4, 4, 4, 4] ++ List.replicate (i + 4) 3 ++ [2, 1] := by
  rw [term_even]
  exact digits_middle _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma term_odd (i : ℕ) :
    rats ((rats^[20 + 2 * i]) 19) =
      Nat.ofDigits 10 ([7, 7, 7, 7] ++ List.replicate (i + 4) 6 ++ [5, 5]) := by
  rw [term_even]
  exact creeper_even (i + 2)

private lemma digits_odd (i : ℕ) :
    Nat.digits 10 (rats ((rats^[20 + 2 * i]) 19)) =
      [7, 7, 7, 7] ++ List.replicate (i + 4) 6 ++ [5, 5] := by
  rw [term_odd]
  exact digits_middle _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)

end Aux

theorem OMA.solution : OMA.R_oeis_a164338_R2_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro n hlo hhi hpair hpos hmod hgrowth
  have hn : n = 19 := by
    interval_cases n <;> first | rfl | exact absurd hmod (by decide)
  subst n
  refine ⟨20, 8, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro i _
    rw [Aux.digits_even i]
    simp only [List.length_append, List.length_replicate, List.countP_append,
      List.countP_replicate]
    norm_num [List.countP_cons]
    omega
  · intro i _
    rw [Aux.digits_odd i]
    simp only [List.length_append, List.length_replicate, List.countP_append,
      List.countP_replicate]
    norm_num [List.countP_cons]
    omega
  · rw [Aux.digits_even 0, Aux.digits_even 8]
    simp only [List.length_append, List.length_replicate]
    norm_num
