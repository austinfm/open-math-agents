import OMAReductions.R_oeis_a037084_R2_H2_R1_H2_R1

/-!
For every x with 500 < x <= 1000 and x % 32 = 5 the iterate x -> 3x - 1 for odd x and
x -> x / 2 for even x reaches the union of the three cycles (1,2), (5,14,7,20,10) and
(41,122,61,182,91,272,136,68,34,17,50,25,74,37,110,55,164,82).  There are 16 such x,
namely x = 517 + 32 * j (j < 16); for each j an explicit step count k is given, and
inCycle ((step ^ [k]) (517 + 32 * j)) is checked by kernel evaluation.
-/

open OMA.S_oeis_a037084

set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_oeis_a037084_R2_H2_R1_H2_R1.H1 := by
  intro x h500 h1000 hmod
  have he : x = 32 * (x / 32) + x % 32 := (Nat.div_add_mod x 32).symm
  obtain ⟨j, hj⟩ : ∃ j, x = 517 + 32 * j := ⟨x / 32 - 16, by omega⟩
  have hj16 : j < 16 := by omega
  rw [hj]
  interval_cases j
  · exact ⟨39, by unfold inCycle; decide +kernel⟩
  · exact ⟨52, by unfold inCycle; decide +kernel⟩
  · exact ⟨34, by unfold inCycle; decide +kernel⟩
  · exact ⟨47, by unfold inCycle; decide +kernel⟩
  · exact ⟨98, by unfold inCycle; decide +kernel⟩
  · exact ⟨111, by unfold inCycle; decide +kernel⟩
  · exact ⟨16, by unfold inCycle; decide +kernel⟩
  · exact ⟨60, by unfold inCycle; decide +kernel⟩
  · exact ⟨75, by unfold inCycle; decide +kernel⟩
  · exact ⟨26, by unfold inCycle; decide +kernel⟩
  · exact ⟨73, by unfold inCycle; decide +kernel⟩
  · exact ⟨70, by unfold inCycle; decide +kernel⟩
  · exact ⟨21, by unfold inCycle; decide +kernel⟩
  · exact ⟨45, by unfold inCycle; decide +kernel⟩
  · exact ⟨96, by unfold inCycle; decide +kernel⟩
  · exact ⟨32, by unfold inCycle; decide +kernel⟩
