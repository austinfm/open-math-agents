import OMAReductions.R_oeis_a243957_R2_H2_R1_H2_R1_H1_R1_H1_R1

/-!
For 336 < n <= 420 with n % 6 = 3, n is one of the fourteen numbers 339, 345, ..., 417.
For thirteen of them f n has an explicit divisor d with 1 < d < f n, listed in the proof,
so the hypothesis (f n).Prime fails. For n = 357 one has f 357 = 278491 and 2784911 divides
2 ^ 278491 - 1, which is larger than 2784911, so 2 ^ (f 357) - 1 is not prime.
-/

namespace Aux

lemma not_prime_of_dvd {m d : ℕ} (h1 : 1 < d) (h2 : d < m) (hd : d ∣ m) : ¬ m.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d hd with h | h <;> omega

end Aux

open OMA.S_oeis_a243957

theorem OMA.solution : OMA.R_oeis_a243957_R2_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro n h1 h2 h3 h4
  have hn : n = 339 ∨ n = 345 ∨ n = 351 ∨ n = 357 ∨ n = 363 ∨ n = 369 ∨ n = 375 ∨
      n = 381 ∨ n = 387 ∨ n = 393 ∨ n = 399 ∨ n = 405 ∨ n = 411 ∨ n = 417 := by omega
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd h4 (Aux.not_prime_of_dvd (m := f 339) (d := 31) (by norm_num)
      (by norm_num [f]) (by norm_num [f]))
  · exact absurd h4 (Aux.not_prime_of_dvd (m := f 345) (d := 19) (by norm_num)
      (by norm_num [f]) (by norm_num [f]))
  · exact absurd h4 (Aux.not_prime_of_dvd (m := f 351) (d := 11) (by norm_num)
      (by norm_num [f]) (by norm_num [f]))
  · have hf : f 357 = 278491 := by norm_num [f]
    rw [hf]
    have hmod : 2 ^ 278491 % 2784911 = 1 := by decide +kernel
    have hdvd : 2784911 ∣ 2 ^ 278491 - 1 := by
      have h := Nat.div_add_mod (2 ^ 278491) 2784911
      rw [hmod] at h
      exact ⟨2 ^ 278491 / 2784911, by rw [mul_comm]; omega⟩
    have hbig : 2784911 < 2 ^ 278491 - 1 := by
      have h1 : (2 : ℕ) ^ 22 ≤ 2 ^ 278491 :=
        Nat.pow_le_pow_right (by norm_num) (by norm_num)
      have h2 : (2 : ℕ) ^ 22 = 4194304 := by norm_num
      omega
    exact Aux.not_prime_of_dvd (by norm_num) hbig hdvd
  · exact absurd h4 (Aux.not_prime_of_dvd (m := f 363) (d := 19) (by norm_num)
      (by norm_num [f]) (by norm_num [f]))
  · exact absurd h4 (Aux.not_prime_of_dvd (m := f 369) (d := 269) (by norm_num)
      (by norm_num [f]) (by norm_num [f]))
  · exact absurd h4 (Aux.not_prime_of_dvd (m := f 375) (d := 11) (by norm_num)
      (by norm_num [f]) (by norm_num [f]))
  · exact absurd h4 (Aux.not_prime_of_dvd (m := f 381) (d := 37) (by norm_num)
      (by norm_num [f]) (by norm_num [f]))
  · exact absurd h4 (Aux.not_prime_of_dvd (m := f 387) (d := 83) (by norm_num)
      (by norm_num [f]) (by norm_num [f]))
  · exact absurd h4 (Aux.not_prime_of_dvd (m := f 393) (d := 13) (by norm_num)
      (by norm_num [f]) (by norm_num [f]))
  · exact absurd h4 (Aux.not_prime_of_dvd (m := f 399) (d := 109) (by norm_num)
      (by norm_num [f]) (by norm_num [f]))
  · exact absurd h4 (Aux.not_prime_of_dvd (m := f 405) (d := 269) (by norm_num)
      (by norm_num [f]) (by norm_num [f]))
  · exact absurd h4 (Aux.not_prime_of_dvd (m := f 411) (d := 383) (by norm_num)
      (by norm_num [f]) (by norm_num [f]))
  · exact absurd h4 (Aux.not_prime_of_dvd (m := f 417) (d := 11) (by norm_num)
      (by norm_num [f]) (by norm_num [f]))
