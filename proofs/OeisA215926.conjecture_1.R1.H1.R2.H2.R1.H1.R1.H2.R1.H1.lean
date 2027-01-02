import OMAReductions.R_OeisA215926_conjecture_1_R1_H1_R2_H2_R1_H1_R1_H2_R1
-- Parts of this file are adapted from proofs/OeisA215926.conjecture_1.R1.H1.R2.H2.R1.H1.R1.H1.lean
-- by @SultanovIlnur: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA215926.conjecture_1.R1.H1.R2.H2.R1.H1.R1.H1.lean

/-!
No odd b with 300 < b ≤ 600, 3 ∣ b and b not a prime power satisfies
1 + sigma 1 (b^2) = 2 b^2. There are 50 admissible b; for each, sigma 1 (b^2)
is computed from the prime factorization of b by multiplicativity, and the
equation is contradicted by norm_num.
-/

private theorem s303 : ArithmeticFunction.sigma 1 (303 ^ 2) = 133939 := by
  rw [show (303 : ℕ) ^ 2 = (3 ^ 2) * ((101 ^ 2)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (101 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 101 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s309 : ArithmeticFunction.sigma 1 (309 ^ 2) = 139269 := by
  rw [show (309 : ℕ) ^ 2 = (3 ^ 2) * ((103 ^ 2)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (103 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 103 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s315 : ArithmeticFunction.sigma 1 (315 ^ 2) = 213807 := by
  rw [show (315 : ℕ) ^ 2 = (3 ^ 4) * ((5 ^ 2) * (7 ^ 2)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 4) ((5 ^ 2) * (7 ^ 2)) by norm_num),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (5 ^ 2) (7 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 5 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s321 : ArithmeticFunction.sigma 1 (321 ^ 2) = 150241 := by
  rw [show (321 : ℕ) ^ 2 = (3 ^ 2) * ((107 ^ 2)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (107 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 107 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s327 : ArithmeticFunction.sigma 1 (327 ^ 2) = 155883 := by
  rw [show (327 : ℕ) ^ 2 = (3 ^ 2) * ((109 ^ 2)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (109 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 109 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s333 : ArithmeticFunction.sigma 1 (333 ^ 2) = 170247 := by
  rw [show (333 : ℕ) ^ 2 = (3 ^ 4) * ((37 ^ 2)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 4) (37 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 37 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s339 : ArithmeticFunction.sigma 1 (339 ^ 2) = 167479 := by
  rw [show (339 : ℕ) ^ 2 = (3 ^ 2) * ((113 ^ 2)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (113 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 113 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s345 : ArithmeticFunction.sigma 1 (345 ^ 2) = 222859 := by
  rw [show (345 : ℕ) ^ 2 = (3 ^ 2) * ((5 ^ 2) * (23 ^ 2)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) ((5 ^ 2) * (23 ^ 2)) by norm_num),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (5 ^ 2) (23 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 5 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 23 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s351 : ArithmeticFunction.sigma 1 (351 ^ 2) = 200019 := by
  rw [show (351 : ℕ) ^ 2 = (3 ^ 6) * ((13 ^ 2)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 6) (13 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s357 : ArithmeticFunction.sigma 1 (357 ^ 2) = 227487 := by
  rw [show (357 : ℕ) ^ 2 = (3 ^ 2) * ((7 ^ 2) * (17 ^ 2)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) ((7 ^ 2) * (17 ^ 2)) by norm_num),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (7 ^ 2) (17 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 7 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s363 : ArithmeticFunction.sigma 1 (363 ^ 2) = 209365 := by
  rw [show (363 : ℕ) ^ 2 = (3 ^ 2) * ((11 ^ 4)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (11 ^ 4) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s369 : ArithmeticFunction.sigma 1 (369 ^ 2) = 208483 := by
  rw [show (369 : ℕ) ^ 2 = (3 ^ 4) * ((41 ^ 2)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 4) (41 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 41 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s375 : ArithmeticFunction.sigma 1 (375 ^ 2) = 253903 := by
  rw [show (375 : ℕ) ^ 2 = (3 ^ 2) * ((5 ^ 6)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (5 ^ 6) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 5 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s381 : ArithmeticFunction.sigma 1 (381 ^ 2) = 211341 := by
  rw [show (381 : ℕ) ^ 2 = (3 ^ 2) * ((127 ^ 2)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (127 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 127 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s387 : ArithmeticFunction.sigma 1 (387 ^ 2) = 229053 := by
  rw [show (387 : ℕ) ^ 2 = (3 ^ 4) * ((43 ^ 2)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 4) (43 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 43 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s393 : ArithmeticFunction.sigma 1 (393 ^ 2) = 224809 := by
  rw [show (393 : ℕ) ^ 2 = (3 ^ 2) * ((131 ^ 2)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (131 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 131 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s399 : ArithmeticFunction.sigma 1 (399 ^ 2) = 282321 := by
  rw [show (399 : ℕ) ^ 2 = (3 ^ 2) * ((7 ^ 2) * (19 ^ 2)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) ((7 ^ 2) * (19 ^ 2)) by norm_num),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (7 ^ 2) (19 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 7 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 19 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s405 : ArithmeticFunction.sigma 1 (405 ^ 2) = 305071 := by
  rw [show (405 : ℕ) ^ 2 = (3 ^ 8) * ((5 ^ 2)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 8) (5 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 5 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s411 : ArithmeticFunction.sigma 1 (411 ^ 2) = 245791 := by
  rw [show (411 : ℕ) ^ 2 = (3 ^ 2) * ((137 ^ 2)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (137 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 137 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s417 : ArithmeticFunction.sigma 1 (417 ^ 2) = 252993 := by
  rw [show (417 : ℕ) ^ 2 = (3 ^ 2) * ((139 ^ 2)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (139 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 139 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s423 : ArithmeticFunction.sigma 1 (423 ^ 2) = 273097 := by
  rw [show (423 : ℕ) ^ 2 = (3 ^ 4) * ((47 ^ 2)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 4) (47 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 47 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s429 : ArithmeticFunction.sigma 1 (429 ^ 2) = 316407 := by
  rw [show (429 : ℕ) ^ 2 = (3 ^ 2) * ((11 ^ 2) * (13 ^ 2)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) ((11 ^ 2) * (13 ^ 2)) by norm_num),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (11 ^ 2) (13 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 11 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s435 : ArithmeticFunction.sigma 1 (435 ^ 2) = 351013 := by
  rw [show (435 : ℕ) ^ 2 = (3 ^ 2) * ((5 ^ 2) * (29 ^ 2)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) ((5 ^ 2) * (29 ^ 2)) by norm_num),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (5 ^ 2) (29 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 5 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 29 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s441 : ArithmeticFunction.sigma 1 (441 ^ 2) = 338921 := by
  rw [show (441 : ℕ) ^ 2 = (3 ^ 4) * ((7 ^ 4)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 4) (7 ^ 4) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s447 : ArithmeticFunction.sigma 1 (447 ^ 2) = 290563 := by
  rw [show (447 : ℕ) ^ 2 = (3 ^ 2) * ((149 ^ 2)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (149 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 149 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s453 : ArithmeticFunction.sigma 1 (453 ^ 2) = 298389 := by
  rw [show (453 : ℕ) ^ 2 = (3 ^ 2) * ((151 ^ 2)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (151 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 151 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s459 : ArithmeticFunction.sigma 1 (459 ^ 2) = 335551 := by
  rw [show (459 : ℕ) ^ 2 = (3 ^ 6) * ((17 ^ 2)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 6) (17 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s465 : ArithmeticFunction.sigma 1 (465 ^ 2) = 400179 := by
  rw [show (465 : ℕ) ^ 2 = (3 ^ 2) * ((5 ^ 2) * (31 ^ 2)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) ((5 ^ 2) * (31 ^ 2)) by norm_num),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (5 ^ 2) (31 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 5 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 31 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s471 : ArithmeticFunction.sigma 1 (471 ^ 2) = 322491 := by
  rw [show (471 : ℕ) ^ 2 = (3 ^ 2) * ((157 ^ 2)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (157 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 157 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s477 : ArithmeticFunction.sigma 1 (477 ^ 2) = 346423 := by
  rw [show (477 : ℕ) ^ 2 = (3 ^ 4) * ((53 ^ 2)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 4) (53 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 53 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s483 : ArithmeticFunction.sigma 1 (483 ^ 2) = 409773 := by
  rw [show (483 : ℕ) ^ 2 = (3 ^ 2) * ((7 ^ 2) * (23 ^ 2)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) ((7 ^ 2) * (23 ^ 2)) by norm_num),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (7 ^ 2) (23 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 7 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 23 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s489 : ArithmeticFunction.sigma 1 (489 ^ 2) = 347529 := by
  rw [show (489 : ℕ) ^ 2 = (3 ^ 2) * ((163 ^ 2)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (163 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 163 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s495 : ArithmeticFunction.sigma 1 (495 ^ 2) = 498883 := by
  rw [show (495 : ℕ) ^ 2 = (3 ^ 4) * ((5 ^ 2) * (11 ^ 2)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 4) ((5 ^ 2) * (11 ^ 2)) by norm_num),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (5 ^ 2) (11 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 5 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s501 : ArithmeticFunction.sigma 1 (501 ^ 2) = 364741 := by
  rw [show (501 : ℕ) ^ 2 = (3 ^ 2) * ((167 ^ 2)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (167 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 167 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s507 : ArithmeticFunction.sigma 1 (507 ^ 2) = 402233 := by
  rw [show (507 : ℕ) ^ 2 = (3 ^ 2) * ((13 ^ 4)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (13 ^ 4) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s513 : ArithmeticFunction.sigma 1 (513 ^ 2) = 416433 := by
  rw [show (513 : ℕ) ^ 2 = (3 ^ 6) * ((19 ^ 2)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 6) (19 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 19 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s519 : ArithmeticFunction.sigma 1 (519 ^ 2) = 391339 := by
  rw [show (519 : ℕ) ^ 2 = (3 ^ 2) * ((173 ^ 2)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (173 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 173 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s525 : ArithmeticFunction.sigma 1 (525 ^ 2) = 578721 := by
  rw [show (525 : ℕ) ^ 2 = (3 ^ 2) * ((5 ^ 4) * (7 ^ 2)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) ((5 ^ 4) * (7 ^ 2)) by norm_num),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (5 ^ 4) (7 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 5 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s531 : ArithmeticFunction.sigma 1 (531 ^ 2) = 428461 := by
  rw [show (531 : ℕ) ^ 2 = (3 ^ 4) * ((59 ^ 2)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 4) (59 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 59 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s537 : ArithmeticFunction.sigma 1 (537 ^ 2) = 418873 := by
  rw [show (537 : ℕ) ^ 2 = (3 ^ 2) * ((179 ^ 2)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (179 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 179 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s543 : ArithmeticFunction.sigma 1 (543 ^ 2) = 428259 := by
  rw [show (543 : ℕ) ^ 2 = (3 ^ 2) * ((181 ^ 2)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (181 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 181 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s549 : ArithmeticFunction.sigma 1 (549 ^ 2) = 457743 := by
  rw [show (549 : ℕ) ^ 2 = (3 ^ 4) * ((61 ^ 2)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 4) (61 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 61 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s555 : ArithmeticFunction.sigma 1 (555 ^ 2) = 567021 := by
  rw [show (555 : ℕ) ^ 2 = (3 ^ 2) * ((5 ^ 2) * (37 ^ 2)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) ((5 ^ 2) * (37 ^ 2)) by norm_num),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (5 ^ 2) (37 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 5 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 37 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s561 : ArithmeticFunction.sigma 1 (561 ^ 2) = 530803 := by
  rw [show (561 : ℕ) ^ 2 = (3 ^ 2) * ((11 ^ 2) * (17 ^ 2)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) ((11 ^ 2) * (17 ^ 2)) by norm_num),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (11 ^ 2) (17 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 11 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s567 : ArithmeticFunction.sigma 1 (567 ^ 2) = 560937 := by
  rw [show (567 : ℕ) ^ 2 = (3 ^ 8) * ((7 ^ 2)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 8) (7 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s573 : ArithmeticFunction.sigma 1 (573 ^ 2) = 476749 := by
  rw [show (573 : ℕ) ^ 2 = (3 ^ 2) * ((191 ^ 2)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (191 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 191 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s579 : ArithmeticFunction.sigma 1 (579 ^ 2) = 486759 := by
  rw [show (579 : ℕ) ^ 2 = (3 ^ 2) * ((193 ^ 2)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (193 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 193 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s585 : ArithmeticFunction.sigma 1 (585 ^ 2) = 686433 := by
  rw [show (585 : ℕ) ^ 2 = (3 ^ 4) * ((5 ^ 2) * (13 ^ 2)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 4) ((5 ^ 2) * (13 ^ 2)) by norm_num),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (5 ^ 2) (13 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 5 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s591 : ArithmeticFunction.sigma 1 (591 ^ 2) = 507091 := by
  rw [show (591 : ℕ) ^ 2 = (3 ^ 2) * ((197 ^ 2)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (197 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 197 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s597 : ArithmeticFunction.sigma 1 (597 ^ 2) = 517413 := by
  rw [show (597 : ℕ) ^ 2 = (3 ^ 2) * ((199 ^ 2)) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (199 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 199 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

theorem OMA.solution : OMA.R_OeisA215926_conjecture_1_R1_H1_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro b h1 h2 h3 h4 h5 h6 h7 _
  interval_cases b
  · omega
  · exact absurd h3 (by decide)
  · rw [s303] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s309] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s315] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s321] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s327] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s333] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s339] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s345] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s351] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s357] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s363] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s369] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s375] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s381] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s387] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s393] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s399] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s405] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s411] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s417] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s423] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s429] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s435] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s441] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s447] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s453] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s459] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s465] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s471] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s477] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s483] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s489] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s495] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s501] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s507] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s513] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s519] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s525] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s531] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s537] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s543] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s549] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s555] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s561] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s567] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s573] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s579] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s585] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s591] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
  · rw [s597] at h7
    norm_num at h7
  · exact absurd h3 (by decide)
  · omega
  · exact absurd h3 (by decide)
