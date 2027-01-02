import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H3_R2_H1_R1_H2_R1_H2_R1_H2_R1

/-!
Set S = 2^t = d + a^2. Since a > 0 we get d <= S - 1, so p >= 1 gives
d^p <= (S - 1)^p = (S - 1)^(p - 1) * (S - 1) <= S^(p - 1) * (S - 1),
and adding S^(p - 1) yields d^p + S^(p - 1) <= S^p. From u^2 + d^p = S^p this forces
S^(p - 1) <= u^2. But S^(p - 1) = 2^(t * (p - 1)) with t * (p - 1) >= 3 * 36 = 108, so
S^(p - 1) >= 2^108 > 2400^2 >= u^2, a contradiction.
-/

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H3_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro u d p t a hu1 hu2 hou hd8 hd7 hcop hp hp37 ht3 htodd ha0 haodd hacop
    hsum htbound h3 h5 h11 h13 h19 h29 hsqrt hmod24 hmod16 hEq
  set S := 2 ^ t with hSdef
  have hSpos : 0 < S := by rw [hSdef]; positivity
  have hS1 : 1 ≤ S := hSpos
  have ha2 : 0 < a ^ 2 := by positivity
  have hdlt : d < S := by
    rw [hSdef] at hsum ⊢
    omega
  have hdS : d ≤ S - 1 := Nat.le_sub_one_of_lt hdlt
  have hp1 : 1 ≤ p := by omega
  -- d^p <= S^(p-1) * (S-1)
  have hstep1 : d ^ p ≤ (S - 1) ^ p := Nat.pow_le_pow_left hdS p
  have hstep2 : (S - 1) ^ p = (S - 1) ^ (p - 1) * (S - 1) := by
    rw [← pow_succ, Nat.sub_add_cancel hp1]
  have hstep3 : (S - 1) ^ (p - 1) ≤ S ^ (p - 1) :=
    Nat.pow_le_pow_left (Nat.sub_le S 1) (p - 1)
  have hstep4 : (S - 1) ^ (p - 1) * (S - 1) ≤ S ^ (p - 1) * (S - 1) :=
    Nat.mul_le_mul_right _ hstep3
  have hdple : d ^ p ≤ S ^ (p - 1) * (S - 1) := by
    rw [hstep2] at hstep1
    exact le_trans hstep1 hstep4
  -- S^(p-1) * (S-1) + S^(p-1) = S^p
  have hadd : S ^ (p - 1) * (S - 1) + S ^ (p - 1) = S ^ p := by
    have h1 : S ^ (p - 1) * (S - 1) + S ^ (p - 1) = S ^ (p - 1) * ((S - 1) + 1) := by
      rw [Nat.mul_add, mul_one]
    rw [h1, Nat.sub_add_cancel hS1, ← pow_succ, Nat.sub_add_cancel hp1]
  -- d^p + S^(p-1) <= S^p
  have hdplus : d ^ p + S ^ (p - 1) ≤ S ^ p := by omega
  -- rewrite the equality with S
  have hEqS : u ^ 2 + d ^ p = S ^ p := by
    rw [hSdef, hEq, mul_comm p t, pow_mul]
  have hle : S ^ (p - 1) ≤ u ^ 2 := by omega
  -- bound S^(p-1) from below
  have hpm1 : 36 ≤ p - 1 := by omega
  have hmul : 108 ≤ t * (p - 1) := by
    have h := Nat.mul_le_mul ht3 hpm1
    simpa using h
  have hpow_eq : S ^ (p - 1) = 2 ^ (t * (p - 1)) := by
    rw [hSdef, ← pow_mul]
  have hge : (2 : ℕ) ^ 108 ≤ S ^ (p - 1) := by
    rw [hpow_eq]
    exact Nat.pow_le_pow_right (by norm_num) hmul
  have hbig : (2400 : ℕ) ^ 2 < (2 : ℕ) ^ 108 := by norm_num
  have husq : u ^ 2 ≤ (2400 : ℕ) ^ 2 := Nat.pow_le_pow_left hu2 2
  exact absurd (le_trans hge (le_trans hle husq)) (not_le.mpr hbig)

