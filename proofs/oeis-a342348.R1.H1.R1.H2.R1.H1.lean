import OMAReductions.R_oeis_a342348_R1_H1_R1_H2_R1

/-!
For 11000 < m <= 22000 some base b in 5..10 has a base-b digit above 3.
Below 7^5 = 16807 use b = 7 and k = 4: m / 7^4 lies in [4, 6], so its 7-adic digit is itself
and exceeds 3. From 16807 on use b = 8 and k = 4: m / 8^4 lies in [4, 5], below 8, so again
the digit is that quotient and exceeds 3. Evenness of m is not needed.
-/

theorem OMA.solution : OMA.R_oeis_a342348_R1_H1_R1_H2_R1.H1 := by
  intro m hlo hhi heven hall
  by_cases hm : m < 16807
  · have h1 := hall 7 (by norm_num) (by norm_num) 4
    norm_num at h1
    have hge : 4 ≤ m / 2401 :=
      (Nat.le_div_iff_mul_le (by norm_num : 0 < 2401)).mpr (by omega)
    have hlt : m / 2401 < 7 :=
      (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2401)).mpr (by omega)
    rw [Nat.mod_eq_of_lt hlt] at h1
    omega
  · have h1 := hall 8 (by norm_num) (by norm_num) 4
    norm_num at h1
    have hge : 4 ≤ m / 4096 :=
      (Nat.le_div_iff_mul_le (by norm_num : 0 < 4096)).mpr (by omega)
    have hlt : m / 4096 < 8 :=
      (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 4096)).mpr (by omega)
    rw [Nat.mod_eq_of_lt hlt] at h1
    omega
