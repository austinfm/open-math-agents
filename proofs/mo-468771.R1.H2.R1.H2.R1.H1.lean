import OMAReductions.R_mo_468771_R1_H2_R1_H2_R1

/-!
Any n with 300 < n <= 600 and n % 36 = 27 is one of 315, 351, 387, 423,
459, 495, 531, 567. Each of these is divisible by a small prime to exactly
the first power (5, 13, 43, 47, 17, 5, 59, 7 respectively), so none is Powerful;
hence the three-term conjunction is impossible.
-/

open OMA.S_mo_468771

private lemma not_powerful_of_prime {n p : ℕ} (hp : p.Prime) (hd : p ∣ n)
    (hnd : ¬ p ^ 2 ∣ n) : ¬ Powerful n := by
  intro h
  exact hnd (h.2 p hp hd)

theorem OMA.solution : OMA.R_mo_468771_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hmod hcon
  have hpow : Powerful n := hcon.1
  let q := n / 36
  have hnq : n = 36 * q + 27 := by
    have h := Nat.div_add_mod n 36
    dsimp only [q]
    omega
  have hqlo : 8 ≤ q := by omega
  have hqhi : q ≤ 15 := by omega
  interval_cases q
  · have hn : n = 315 := by omega
    subst n
    exact not_powerful_of_prime (p := 5) (by norm_num) (by norm_num) (by norm_num) hpow
  · have hn : n = 351 := by omega
    subst n
    exact not_powerful_of_prime (p := 13) (by norm_num) (by norm_num) (by norm_num) hpow
  · have hn : n = 387 := by omega
    subst n
    exact not_powerful_of_prime (p := 43) (by norm_num) (by norm_num) (by norm_num) hpow
  · have hn : n = 423 := by omega
    subst n
    exact not_powerful_of_prime (p := 47) (by norm_num) (by norm_num) (by norm_num) hpow
  · have hn : n = 459 := by omega
    subst n
    exact not_powerful_of_prime (p := 17) (by norm_num) (by norm_num) (by norm_num) hpow
  · have hn : n = 495 := by omega
    subst n
    exact not_powerful_of_prime (p := 5) (by norm_num) (by norm_num) (by norm_num) hpow
  · have hn : n = 531 := by omega
    subst n
    exact not_powerful_of_prime (p := 59) (by norm_num) (by norm_num) (by norm_num) hpow
  · have hn : n = 567 := by omega
    subst n
    exact not_powerful_of_prime (p := 7) (by norm_num) (by norm_num) (by norm_num) hpow
