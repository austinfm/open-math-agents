import OMAReductions.R_oeis_a302092_R1_H1_R1_H2_R1

/-!
`a n = n.bell * reverseDigits n.bell`, so `a n ≥ n.bell` once `reverseDigits n.bell > 0` (and
`a n = 0` otherwise).  The Bell numbers increase strictly from `n = 1` on: in the recurrence for
`n + 1` the terms `i = 0` and `i = 1` contribute `n.bell` and `n * (n - 1).bell ≥ 1`.  Hence
`n.bell ≥ Nat.bell 7 = 877 > 600` for `n ≥ 7`, while `Nat.bell 0..7 = 1, 1, 2, 5, 15, 52, 203,
877` and `a 0..6 = 1, 1, 4, 25, 765, 1300, 61306`.  So no value `a n` lies in `(300, 600]`.
-/

namespace Aux

open OMA.S_oeis_a302092

theorem bell_step (m : ℕ) :
    (m + 1).bell = ∑ i ∈ Finset.range (m + 1), Nat.choose m i * (m - i).bell := by
  rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic]

theorem bell_pos (n : ℕ) : 1 ≤ n.bell := by
  cases n with
  | zero => simp
  | succ m =>
    rw [bell_step m]
    have hmem : m ∈ Finset.range (m + 1) := by simp
    have hle := Finset.single_le_sum (f := fun i => Nat.choose m i * (m - i).bell)
      (fun i _ => Nat.zero_le _) hmem
    have hval : Nat.choose m m * (m - m).bell = 1 := by simp
    omega

theorem bell_lt_succ (m : ℕ) (hm : 1 ≤ m) : m.bell < (m + 1).bell := by
  rw [bell_step m]
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (m + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · simp
    · simp
      omega
  have hle := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun i => Nat.choose m i * (m - i).bell) hsub (fun x _ _ => Nat.zero_le _)
  rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] at hle
  have hz : Nat.choose m 0 * (m - 0).bell = m.bell := by simp
  have ho : Nat.choose m 1 * (m - 1).bell = m * (m - 1).bell := by simp
  have hpos : 0 < m * (m - 1).bell := Nat.mul_pos (by omega) (bell_pos (m - 1))
  omega

theorem bell3 : Nat.bell 3 = 5 := by
  rw [show 3 = 2 + 1 by rfl, bell_step 2]
  simp [Finset.sum_range_succ, Nat.bell_zero, Nat.bell_one, Nat.bell_two]

theorem bell4 : Nat.bell 4 = 15 := by
  rw [show 4 = 3 + 1 by rfl, bell_step 3]
  simp [Finset.sum_range_succ, Nat.bell_zero, Nat.bell_one, Nat.bell_two, bell3]

theorem bell5 : Nat.bell 5 = 52 := by
  rw [show 5 = 4 + 1 by rfl, bell_step 4]
  simp [Finset.sum_range_succ, Nat.bell_zero, Nat.bell_one, Nat.bell_two, bell3, bell4]
  decide

theorem bell6 : Nat.bell 6 = 203 := by
  rw [show 6 = 5 + 1 by rfl, bell_step 5]
  simp [Finset.sum_range_succ, Nat.bell_zero, Nat.bell_one, Nat.bell_two, bell3, bell4, bell5]
  decide

theorem bell7 : Nat.bell 7 = 877 := by
  rw [show 7 = 6 + 1 by rfl, bell_step 6]
  simp [Finset.sum_range_succ, Nat.bell_zero, Nat.bell_one, Nat.bell_two, bell3, bell4, bell5,
    bell6]
  decide

theorem bell_ge_877 (n : ℕ) (hn : 7 ≤ n) : 877 ≤ n.bell := by
  induction n, hn using Nat.le_induction with
  | base => rw [bell7]
  | succ m hm ih =>
    have := bell_lt_succ m (by omega)
    omega

theorem reverseDigits_lt_ten (b : ℕ) (hb1 : 1 ≤ b) (hb2 : b < 10) : reverseDigits b = b := by
  unfold reverseDigits
  rw [Nat.digits_of_lt 10 b (by omega) hb2]
  simp [Nat.ofDigits_cons]

theorem rev_15 : reverseDigits 15 = 51 := by
  unfold reverseDigits
  rw [Nat.digits_of_two_le_of_pos (by norm_num : 2 ≤ 10) (by norm_num : 0 < 15)]
  norm_num
  decide

theorem rev_52 : reverseDigits 52 = 25 := by
  unfold reverseDigits
  rw [Nat.digits_of_two_le_of_pos (by norm_num : 2 ≤ 10) (by norm_num : 0 < 52)]
  norm_num
  decide

theorem rev_203 : reverseDigits 203 = 302 := by
  unfold reverseDigits
  rw [Nat.digits_of_two_le_of_pos (by norm_num : 2 ≤ 10) (by norm_num : 0 < 203)]
  rw [Nat.digits_of_two_le_of_pos (by norm_num : 2 ≤ 10) (by norm_num : 0 < 20)]
  norm_num
  decide

theorem a_zero : a 0 = 1 := by
  unfold a
  rw [Nat.bell_zero, reverseDigits_lt_ten 1 (by omega) (by omega)]

theorem a_one : a 1 = 1 := by
  unfold a
  rw [Nat.bell_one, reverseDigits_lt_ten 1 (by omega) (by omega)]

theorem a_two : a 2 = 4 := by
  unfold a
  rw [Nat.bell_two, reverseDigits_lt_ten 2 (by omega) (by omega)]

theorem a_three : a 3 = 25 := by
  unfold a
  rw [bell3, reverseDigits_lt_ten 5 (by omega) (by omega)]

theorem a_four : a 4 = 765 := by
  unfold a
  rw [bell4, rev_15]

theorem a_five : a 5 = 1300 := by
  unfold a
  rw [bell5, rev_52]

theorem a_six : a 6 = 61306 := by
  unfold a
  rw [bell6, rev_203]

end Aux

open Aux
open OMA.S_oeis_a302092

theorem OMA.solution : OMA.R_oeis_a302092_R1_H1_R1_H2_R1.H1 := by
  intro x hx1 hx2 hx
  obtain ⟨⟨n, hn⟩, hsem⟩ := hx
  rcases Nat.lt_or_ge n 4 with h4 | h4
  · exfalso
    have hle : a n ≤ 25 := by
      interval_cases n
      · have h : a 0 = 1 := a_zero
        omega
      · have h : a 1 = 1 := a_one
        omega
      · have h : a 2 = 4 := a_two
        omega
      · have h : a 3 = 25 := a_three
        omega
    omega
  · rcases Nat.lt_or_ge n 7 with h7 | h7
    · exfalso
      have hge : 765 ≤ a n := by
        interval_cases n
        · have h : a 4 = 765 := a_four
          omega
        · have h : a 5 = 1300 := a_five
          omega
        · have h : a 6 = 61306 := a_six
          omega
      omega
    · exfalso
      have h1 : 877 ≤ n.bell := bell_ge_877 n h7
      rcases Nat.eq_zero_or_pos (reverseDigits n.bell) with h0 | hpos
      · have ha0 : a n = 0 := by
          unfold a
          rw [h0, Nat.mul_zero]
        omega
      · have h2 : n.bell ≤ a n := by
          unfold a
          calc n.bell = n.bell * 1 := (Nat.mul_one _).symm
            _ ≤ n.bell * reverseDigits n.bell := Nat.mul_le_mul_left _ hpos
        omega
