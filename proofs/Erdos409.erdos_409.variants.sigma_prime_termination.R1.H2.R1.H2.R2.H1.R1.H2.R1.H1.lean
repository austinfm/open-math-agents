import OMAReductions.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H2_R2_H1_R1_H2_R1

/-!
For a square n = m^2 in (812, 1624] we have 29 <= m <= 40, and Even (m^2)
forces m even, leaving m = 30, 32, 34, 36, 38, 40. Explicit iteration counts
3, 6, 2, 2, 10, 3 reach the primes 8807, 8783, 5039, 9371, 11423, 11159.
Each sigma value is reduced using the prime-factor formula, then kernel-checked.
-/

namespace Aux

set_option maxRecDepth 10000 in
theorem key (m : ℕ) (hl : 812 < m^2) (hu : m^2 ≤ 1624) (heven : Even (m^2)) :
    ∃ i, ((fun m => ArithmeticFunction.sigma 1 m - 1)^[i] (m^2)).Prime := by
  have hm29 : 29 ≤ m := by
    by_contra h
    have hm28 : m ≤ 28 := by omega
    have hp : m^2 ≤ 28^2 := Nat.pow_le_pow_left hm28 2
    norm_num at hp
    omega
  have hm40 : m ≤ 40 := by
    by_contra h
    have hm41 : 41 ≤ m := by omega
    have hp : 41^2 ≤ m^2 := Nat.pow_le_pow_left hm41 2
    norm_num at hp
    omega
  interval_cases m
  · exact absurd heven (by decide)
  · refine ⟨3, ?_⟩
    change ((fun m => ArithmeticFunction.sigma 1 m - 1)^[3] (900:ℕ)).Prime
    have e_900 : (fun m => ArithmeticFunction.sigma 1 m - 1) 900 = 2820 := by
      change ArithmeticFunction.sigma 1 900 - 1 = 2820
      rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) (by norm_num)]
      decide +kernel
    have e_2820 : (fun m => ArithmeticFunction.sigma 1 m - 1) 2820 = 8063 := by
      change ArithmeticFunction.sigma 1 2820 - 1 = 8063
      rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) (by norm_num)]
      decide +kernel
    have e_8063 : (fun m => ArithmeticFunction.sigma 1 m - 1) 8063 = 8807 := by
      change ArithmeticFunction.sigma 1 8063 - 1 = 8807
      rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) (by norm_num)]
      decide +kernel
    rw [show ((fun m => ArithmeticFunction.sigma 1 m - 1)^[3] (900:ℕ)) = 8807 by
      change (fun m => ArithmeticFunction.sigma 1 m - 1) ((fun m => ArithmeticFunction.sigma 1 m - 1) ((fun m => ArithmeticFunction.sigma 1 m - 1) (900))) = 8807
      rw [e_900, e_2820, e_8063]]
    norm_num
  · exact absurd heven (by decide)
  · refine ⟨6, ?_⟩
    change ((fun m => ArithmeticFunction.sigma 1 m - 1)^[6] (1024:ℕ)).Prime
    have e_1024 : (fun m => ArithmeticFunction.sigma 1 m - 1) 1024 = 2046 := by
      change ArithmeticFunction.sigma 1 1024 - 1 = 2046
      rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) (by norm_num)]
      decide +kernel
    have e_2046 : (fun m => ArithmeticFunction.sigma 1 m - 1) 2046 = 4607 := by
      change ArithmeticFunction.sigma 1 2046 - 1 = 4607
      rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) (by norm_num)]
      decide +kernel
    have e_4607 : (fun m => ArithmeticFunction.sigma 1 m - 1) 4607 = 4895 := by
      change ArithmeticFunction.sigma 1 4607 - 1 = 4895
      rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) (by norm_num)]
      decide +kernel
    have e_4895 : (fun m => ArithmeticFunction.sigma 1 m - 1) 4895 = 6479 := by
      change ArithmeticFunction.sigma 1 4895 - 1 = 6479
      rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) (by norm_num)]
      decide +kernel
    have e_6479 : (fun m => ArithmeticFunction.sigma 1 m - 1) 6479 = 7679 := by
      change ArithmeticFunction.sigma 1 6479 - 1 = 7679
      rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) (by norm_num)]
      decide +kernel
    have e_7679 : (fun m => ArithmeticFunction.sigma 1 m - 1) 7679 = 8783 := by
      change ArithmeticFunction.sigma 1 7679 - 1 = 8783
      rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) (by norm_num)]
      decide +kernel
    rw [show ((fun m => ArithmeticFunction.sigma 1 m - 1)^[6] (1024:ℕ)) = 8783 by
      change (fun m => ArithmeticFunction.sigma 1 m - 1) ((fun m => ArithmeticFunction.sigma 1 m - 1) ((fun m => ArithmeticFunction.sigma 1 m - 1) ((fun m => ArithmeticFunction.sigma 1 m - 1) ((fun m => ArithmeticFunction.sigma 1 m - 1) ((fun m => ArithmeticFunction.sigma 1 m - 1) (1024)))))) = 8783
      rw [e_1024, e_2046, e_4607, e_4895, e_6479, e_7679]]
    norm_num
  · exact absurd heven (by decide)
  · refine ⟨2, ?_⟩
    change ((fun m => ArithmeticFunction.sigma 1 m - 1)^[2] (1156:ℕ)).Prime
    have e_1156 : (fun m => ArithmeticFunction.sigma 1 m - 1) 1156 = 2148 := by
      change ArithmeticFunction.sigma 1 1156 - 1 = 2148
      rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) (by norm_num)]
      decide +kernel
    have e_2148 : (fun m => ArithmeticFunction.sigma 1 m - 1) 2148 = 5039 := by
      change ArithmeticFunction.sigma 1 2148 - 1 = 5039
      rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) (by norm_num)]
      decide +kernel
    rw [show ((fun m => ArithmeticFunction.sigma 1 m - 1)^[2] (1156:ℕ)) = 5039 by
      change (fun m => ArithmeticFunction.sigma 1 m - 1) ((fun m => ArithmeticFunction.sigma 1 m - 1) (1156)) = 5039
      rw [e_1156, e_2148]]
    norm_num
  · exact absurd heven (by decide)
  · refine ⟨2, ?_⟩
    change ((fun m => ArithmeticFunction.sigma 1 m - 1)^[2] (1296:ℕ)).Prime
    have e_1296 : (fun m => ArithmeticFunction.sigma 1 m - 1) 1296 = 3750 := by
      change ArithmeticFunction.sigma 1 1296 - 1 = 3750
      rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) (by norm_num)]
      decide +kernel
    have e_3750 : (fun m => ArithmeticFunction.sigma 1 m - 1) 3750 = 9371 := by
      change ArithmeticFunction.sigma 1 3750 - 1 = 9371
      rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) (by norm_num)]
      decide +kernel
    rw [show ((fun m => ArithmeticFunction.sigma 1 m - 1)^[2] (1296:ℕ)) = 9371 by
      change (fun m => ArithmeticFunction.sigma 1 m - 1) ((fun m => ArithmeticFunction.sigma 1 m - 1) (1296)) = 9371
      rw [e_1296, e_3750]]
    norm_num
  · exact absurd heven (by decide)
  · refine ⟨10, ?_⟩
    change ((fun m => ArithmeticFunction.sigma 1 m - 1)^[10] (1444:ℕ)).Prime
    have e_1444 : (fun m => ArithmeticFunction.sigma 1 m - 1) 1444 = 2666 := by
      change ArithmeticFunction.sigma 1 1444 - 1 = 2666
      rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) (by norm_num)]
      decide +kernel
    have e_2666 : (fun m => ArithmeticFunction.sigma 1 m - 1) 2666 = 4223 := by
      change ArithmeticFunction.sigma 1 2666 - 1 = 4223
      rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) (by norm_num)]
      decide +kernel
    have e_4223 : (fun m => ArithmeticFunction.sigma 1 m - 1) 4223 = 4367 := by
      change ArithmeticFunction.sigma 1 4223 - 1 = 4367
      rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) (by norm_num)]
      decide +kernel
    have e_4367 : (fun m => ArithmeticFunction.sigma 1 m - 1) 4367 = 4775 := by
      change ArithmeticFunction.sigma 1 4367 - 1 = 4775
      rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) (by norm_num)]
      decide +kernel
    have e_4775 : (fun m => ArithmeticFunction.sigma 1 m - 1) 4775 = 5951 := by
      change ArithmeticFunction.sigma 1 4775 - 1 = 5951
      rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) (by norm_num)]
      decide +kernel
    have e_5951 : (fun m => ArithmeticFunction.sigma 1 m - 1) 5951 = 6503 := by
      change ArithmeticFunction.sigma 1 5951 - 1 = 6503
      rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) (by norm_num)]
      decide +kernel
    have e_6503 : (fun m => ArithmeticFunction.sigma 1 m - 1) 6503 = 7439 := by
      change ArithmeticFunction.sigma 1 6503 - 1 = 7439
      rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) (by norm_num)]
      decide +kernel
    have e_7439 : (fun m => ArithmeticFunction.sigma 1 m - 1) 7439 = 7655 := by
      change ArithmeticFunction.sigma 1 7439 - 1 = 7655
      rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) (by norm_num)]
      decide +kernel
    have e_7655 : (fun m => ArithmeticFunction.sigma 1 m - 1) 7655 = 9191 := by
      change ArithmeticFunction.sigma 1 7655 - 1 = 9191
      rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) (by norm_num)]
      decide +kernel
    have e_9191 : (fun m => ArithmeticFunction.sigma 1 m - 1) 9191 = 11423 := by
      change ArithmeticFunction.sigma 1 9191 - 1 = 11423
      rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) (by norm_num)]
      decide +kernel
    rw [show ((fun m => ArithmeticFunction.sigma 1 m - 1)^[10] (1444:ℕ)) = 11423 by
      change (fun m => ArithmeticFunction.sigma 1 m - 1) ((fun m => ArithmeticFunction.sigma 1 m - 1) ((fun m => ArithmeticFunction.sigma 1 m - 1) ((fun m => ArithmeticFunction.sigma 1 m - 1) ((fun m => ArithmeticFunction.sigma 1 m - 1) ((fun m => ArithmeticFunction.sigma 1 m - 1) ((fun m => ArithmeticFunction.sigma 1 m - 1) ((fun m => ArithmeticFunction.sigma 1 m - 1) ((fun m => ArithmeticFunction.sigma 1 m - 1) ((fun m => ArithmeticFunction.sigma 1 m - 1) (1444)))))))))) = 11423
      rw [e_1444, e_2666, e_4223, e_4367, e_4775, e_5951, e_6503, e_7439, e_7655, e_9191]]
    norm_num
  · exact absurd heven (by decide)
  · refine ⟨3, ?_⟩
    change ((fun m => ArithmeticFunction.sigma 1 m - 1)^[3] (1600:ℕ)).Prime
    have e_1600 : (fun m => ArithmeticFunction.sigma 1 m - 1) 1600 = 3936 := by
      change ArithmeticFunction.sigma 1 1600 - 1 = 3936
      rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) (by norm_num)]
      decide +kernel
    have e_3936 : (fun m => ArithmeticFunction.sigma 1 m - 1) 3936 = 10583 := by
      change ArithmeticFunction.sigma 1 3936 - 1 = 10583
      rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) (by norm_num)]
      decide +kernel
    have e_10583 : (fun m => ArithmeticFunction.sigma 1 m - 1) 10583 = 11159 := by
      change ArithmeticFunction.sigma 1 10583 - 1 = 11159
      rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) (by norm_num)]
      decide +kernel
    rw [show ((fun m => ArithmeticFunction.sigma 1 m - 1)^[3] (1600:ℕ)) = 11159 by
      change (fun m => ArithmeticFunction.sigma 1 m - 1) ((fun m => ArithmeticFunction.sigma 1 m - 1) ((fun m => ArithmeticFunction.sigma 1 m - 1) (1600))) = 11159
      rw [e_1600, e_3936, e_10583]]
    norm_num

end Aux

theorem OMA.solution :
    OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro n hlo hhi heven hpow hsq
  rcases hsq with ⟨m, rfl⟩
  exact Aux.key m hlo hhi heven
