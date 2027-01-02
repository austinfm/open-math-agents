import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R3_H2_R1_H1_R1_H2_R1
import Mathlib.Data.Nat.Factorization.Basic

/-!
For every odd `c` with `300 < c ≤ 600` whose prime exponents are all at
least two there are only four candidates: 343, 361, 441 and 529. For each
of them no pair `(a, S)` satisfies the balance
`(2^a+1) A(c) ∏ (1+p) = (2*(2^a*c)) ∏ p` with `S` a set of at least four
primes not dividing `2^a c`, where `A(c) = ∏_{q | c} (1+q^e)`; so the step
holds with `K = 0`.

Write `Q = ∏_{p∈S} (1+p)`, `P = ∏_{p∈S} p`. An odd prime `r | A` or
`r | 1+p` (`p ∈ S`) has `r | c` or `r ∈ S`, and for `r ∈ S` the right side
contains `r` exactly once, so `r^2` does not divide the right side.

* `c = 441`: `A = 500` gives `5 ∈ S`, but `5^3 | A` forces `5^2 | RHS`.
* `c = 529`: `A = 530` gives `5, 53 ∈ S`; `3 | 1+5` gives `3 ∈ S`, and
  `3^4 | (1+5)(1+53)` forces `3^2 | RHS`.
* `c = 361`: `A = 362` gives `181 ∈ S`; `7, 13 | 182 = 1+181` give
  `7, 13 ∈ S`, and `7^2 | (1+13)(1+181)` forces `7^2 | RHS`.
* `c = 343`: `A = 344` gives `43 ∈ S`, `11 | 1+43` gives `11 ∈ S`, and
  `3 | 1+11` gives `3 ∈ S`. Since `3^2` does not divide the right side,
  `3^2` does not divide the left side; dividing the factor `1+11 = 12` by
  `3` leaves a product not divisible by `3`, so `3` does not divide
  `2^a+1` and `3` does not divide `1+p` for `p ∈ S`, `p ≠ 11`. Hence `a`
  is even and `2^a+1 ≡ 2 (mod 3)`. Also `7` never divides `2^a+1`
  (`2^a mod 7 ∈ {1,2,4}`), and `11`, `43` do not divide `2^a+1` because
  `11^2` and `43^2` do not divide the right side while `11 | 1+43` and
  `43 | 344`. Every prime `r | 2^a+1` therefore lies in `S` and is not
  `3` or `11`, so `3 ∤ 1+r`; `r` is a prime different from `3`, so
  `r ≡ 1 (mod 3)`. A product of primes `≡ 1 (mod 3)` is `≡ 1 (mod 3)`,
  so `2^a+1 ≡ 1 (mod 3)`, a contradiction.
-/

namespace Aux

/-! ### Enumeration of the odd powerful c in (300, 600] -/

def powfB (c : ℕ) : Bool :=
  (c % 2 == 1) && (c.primeFactorsList.all fun p => c % (p * p) == 0)

def okB (c : ℕ) : Bool :=
  !(powfB c) || (c == 343 || c == 361 || c == 441 || c == 529)

def chunkB (i : ℕ) : Bool :=
  (List.range 25).all fun j => okB (301 + 25 * i + j)

set_option maxRecDepth 20000 in
lemma chunkB_ok (i : ℕ) (hi : i < 12) : chunkB i = true := by
  interval_cases i <;> decide +kernel

lemma enum_four {c : ℕ} (h300 : 300 < c) (h600 : c ≤ 600) (hodd : Odd c)
    (hpw : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) :
    c = 343 ∨ c = 361 ∨ c = 441 ∨ c = 529 := by
  have hi : (c - 301) / 25 < 12 := by omega
  have hj : (c - 301) % 25 < 25 := Nat.mod_lt _ (by decide)
  have hc : 301 + 25 * ((c - 301) / 25) + (c - 301) % 25 = c := by omega
  have h := List.all_eq_true.mp (chunkB_ok ((c - 301) / 25) hi) ((c - 301) % 25)
    (List.mem_range.mpr hj)
  rw [hc] at h
  have hc0 : c ≠ 0 := by omega
  have hodd' : c % 2 = 1 := Nat.odd_iff.mp hodd
  have hlist : (c.primeFactorsList.all fun p => c % (p * p) == 0) = true := by
    rw [List.all_eq_true]
    intro p hp
    rw [beq_iff_eq]
    apply Nat.mod_eq_zero_of_dvd
    have hpp : p.Prime := Nat.prime_of_mem_primeFactorsList hp
    have hpd : p ∣ c := Nat.dvd_of_mem_primeFactorsList hp
    have hmem : p ∈ c.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpd, hc0⟩
    have h2 := hpw p hmem
    have hsq : p ^ 2 ∣ c := (hpp.pow_dvd_iff_le_factorization hc0).mpr h2
    simpa [pow_two] using hsq
  have hb : powfB c = true := by
    simp only [powfB, hodd', hlist, Bool.and_true]
    rfl
  simp only [okB, hb, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at h
  simp only [or_assoc] at h ⊢
  exact h

/-! ### General divisibility consequences of the balance -/

lemma odd_prime_mem_or_dvd_c {a c A r : ℕ} {S : Finset ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a * c)
    (hbal : (2^a+1) * A * (∏ p ∈ S, (1+p)) = (2*(2^a*c)) * (∏ p ∈ S, p))
    (hd : r ∣ (2^a+1) * A * (∏ p ∈ S, (1+p))) :
    r ∣ c ∨ r ∈ S := by
  have hd' : r ∣ (2 * (2^a * c)) * (∏ p ∈ S, p) := by rw [← hbal]; exact hd
  rcases hr.dvd_mul.mp hd' with h1 | h2
  · rcases hr.dvd_mul.mp h1 with h2 | h3
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2) hr2
    · rcases hr.dvd_mul.mp h3 with h4 | h5
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h4)) hr2
      · exact Or.inl h5
  · obtain ⟨p, hp, hrp⟩ := (hr.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp h2
    have hpp := (hS p hp).1
    have heq := (Nat.prime_dvd_prime_iff_eq hr hpp).mp hrp
    exact Or.inr (heq ▸ hp)

lemma sq_not_dvd_rhs {a c r : ℕ} {S : Finset ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hnc : ¬ r ∣ 2^a * c) (hrS : r ∈ S)
    (hprim : ∀ p ∈ S, p.Prime) :
    ¬ r ^ 2 ∣ (2 * (2^a * c)) * (∏ p ∈ S, p) := by
  intro hd
  have hX : ¬ r ∣ 2 * (2^a * c) := by
    intro h
    rcases hr.dvd_mul.mp h with h1 | h2
    · exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h1)
    · exact hnc h2
  have hsplit : (∏ p ∈ S, p) = r * (∏ p ∈ S.erase r, p) :=
    (Finset.mul_prod_erase S (fun p : ℕ => p) hrS).symm
  have hM : ¬ r ∣ (∏ p ∈ S.erase r, p) := by
    intro h
    obtain ⟨q, hq, hrq⟩ := (hr.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp h
    have hqS : q ∈ S := Finset.mem_of_mem_erase hq
    have hqp := hprim q hqS
    have hqeq := (Nat.prime_dvd_prime_iff_eq hr hqp).mp hrq
    exact (by simp : r ∉ S.erase r) (hqeq ▸ hq)
  have hform : (2 * (2^a * c)) * (∏ p ∈ S, p) =
      r * ((2 * (2^a * c)) * (∏ p ∈ S.erase r, p)) := by
    rw [hsplit]; ring
  rw [hform] at hd
  have h2' : r * r ∣ r * ((2 * (2^a * c)) * (∏ p ∈ S.erase r, p)) := by
    simpa [pow_two] using hd
  have h3 : r ∣ (2 * (2^a * c)) * (∏ p ∈ S.erase r, p) :=
    Nat.dvd_of_mul_dvd_mul_left hr.pos h2'
  rcases hr.dvd_mul.mp h3 with h4 | h5
  · exact hX h4
  · exact hM h5

lemma dvd_of_dvd_prod_shift {S : Finset ℕ} {r : ℕ} (hrS : r ∈ S)
    (hd : r ∣ 1 + r) : r ∣ ∏ p ∈ S, (1+p) := by
  have hsplit : (∏ p ∈ S, (1+p)) = (1+r) * (∏ p ∈ S.erase r, (1+p)) :=
    (Finset.mul_prod_erase S (fun p => (1+p)) hrS).symm
  rw [hsplit]
  exact dvd_mul_of_dvd_left hd _

lemma three_dvd_one_add_of_mod {r : ℕ} (h : r % 3 = 2) : (3:ℕ) ∣ 1 + r := by
  rw [Nat.dvd_iff_mod_eq_zero]
  omega

lemma mod_three_cases (r : ℕ) : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by
  have := Nat.mod_lt r (by decide : 0 < 3)
  omega

lemma prime_mod_three {r : ℕ} (hr : r.Prime) (h3 : r ≠ 3) : r % 3 = 1 ∨ r % 3 = 2 := by
  rcases mod_three_cases r with h | h | h
  · exfalso
    have hd : 3 ∣ r := Nat.dvd_iff_mod_eq_zero.mpr h
    exact h3 ((Nat.prime_dvd_prime_iff_eq (by norm_num : (3:ℕ).Prime) hr).mp hd).symm
  · exact Or.inl h
  · exact Or.inr h

/-! ### The four arithmetic tables -/

lemma pf_343 : (343:ℕ).primeFactors = {7} := by
  ext p
  rw [Finset.mem_singleton, Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hd, _⟩
    rw [show (343:ℕ) = 7^3 by norm_num] at hd
    exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num : (7:ℕ).Prime)).mp (hp.dvd_of_dvd_pow hd)
  · rintro rfl
    exact ⟨by norm_num, by norm_num, by norm_num⟩

lemma pf_361 : (361:ℕ).primeFactors = {19} := by
  ext p
  rw [Finset.mem_singleton, Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hd, _⟩
    rw [show (361:ℕ) = 19^2 by norm_num] at hd
    exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num : (19:ℕ).Prime)).mp (hp.dvd_of_dvd_pow hd)
  · rintro rfl
    exact ⟨by norm_num, by norm_num, by norm_num⟩

lemma pf_529 : (529:ℕ).primeFactors = {23} := by
  ext p
  rw [Finset.mem_singleton, Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hd, _⟩
    rw [show (529:ℕ) = 23^2 by norm_num] at hd
    exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num : (23:ℕ).Prime)).mp (hp.dvd_of_dvd_pow hd)
  · rintro rfl
    exact ⟨by norm_num, by norm_num, by norm_num⟩

lemma pf_441 : (441:ℕ).primeFactors = {3, 7} := by
  ext p
  rw [Finset.mem_insert, Finset.mem_singleton, Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hd, _⟩
    rw [show (441:ℕ) = 3^2 * 7^2 by norm_num] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · left
      exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num : (3:ℕ).Prime)).mp (hp.dvd_of_dvd_pow h)
    · right
      exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num : (7:ℕ).Prime)).mp (hp.dvd_of_dvd_pow h)
  · rintro (rfl | rfl)
    · exact ⟨by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, by norm_num, by norm_num⟩

lemma fac_343 : (343:ℕ).factorization 7 = 3 := by
  rw [show (343:ℕ) = 7^3 by norm_num]
  exact Nat.factorization_pow_self (by norm_num : (7:ℕ).Prime)

lemma fac_361 : (361:ℕ).factorization 19 = 2 := by
  rw [show (361:ℕ) = 19^2 by norm_num]
  exact Nat.factorization_pow_self (by norm_num : (19:ℕ).Prime)

lemma fac_529 : (529:ℕ).factorization 23 = 2 := by
  rw [show (529:ℕ) = 23^2 by norm_num]
  exact Nat.factorization_pow_self (by norm_num : (23:ℕ).Prime)

lemma fac_441_3 : (441:ℕ).factorization 3 = 2 := by
  rw [show (441:ℕ) = 3^2 * 7^2 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
    Finsupp.add_apply, Nat.factorization_pow_self (by norm_num : (3:ℕ).Prime),
    Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ (3:ℕ) ∣ 7^2)]

lemma fac_441_7 : (441:ℕ).factorization 7 = 2 := by
  rw [show (441:ℕ) = 3^2 * 7^2 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
    Finsupp.add_apply, Nat.factorization_pow_self (by norm_num : (7:ℕ).Prime),
    Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ (7:ℕ) ∣ 3^2)]

lemma A_343 : ∏ q ∈ (343:ℕ).primeFactors, (1 + q ^ (343:ℕ).factorization q) = 344 := by
  rw [pf_343, Finset.prod_singleton, fac_343]
  norm_num

lemma A_361 : ∏ q ∈ (361:ℕ).primeFactors, (1 + q ^ (361:ℕ).factorization q) = 362 := by
  rw [pf_361, Finset.prod_singleton, fac_361]
  norm_num

lemma A_529 : ∏ q ∈ (529:ℕ).primeFactors, (1 + q ^ (529:ℕ).factorization q) = 530 := by
  rw [pf_529, Finset.prod_singleton, fac_529]
  norm_num

lemma A_441 : ∏ q ∈ (441:ℕ).primeFactors, (1 + q ^ (441:ℕ).factorization q) = 500 := by
  rw [pf_441, Finset.prod_insert (by decide), Finset.prod_singleton, fac_441_3, fac_441_7]
  norm_num

/-! ### Number-theoretic helpers for c = 343 -/

lemma pow_two_mod_three : ∀ a : ℕ, 2^a % 3 = if a % 2 = 0 then 1 else 2
  | 0 => by norm_num
  | a + 1 => by
    have hlt := Nat.mod_lt a (by decide : 0 < 2)
    rw [pow_succ, Nat.mul_mod, pow_two_mod_three a]
    by_cases h : a % 2 = 0
    · have h' : (a+1) % 2 ≠ 0 := by omega
      rw [if_pos h, if_neg h']
    · have h' : (a+1) % 2 = 0 := by omega
      rw [if_neg h, if_pos h']

lemma pow_two_mod_seven (a : ℕ) : 2^a % 7 = 2^(a % 3) % 7 := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    rcases lt_or_ge a 3 with ha | ha
    · rw [Nat.mod_eq_of_lt ha]
    · have hstep : 2^a % 7 = 2^(a - 3) % 7 := by
        conv_lhs => rw [show a = (a - 3) + 3 by omega]
        rw [pow_add, Nat.mul_mod, show (2:ℕ)^3 % 7 = 1 by norm_num, mul_one, Nat.mod_mod]
      have hmod : (a - 3) % 3 = a % 3 := by omega
      calc 2^a % 7 = 2^(a - 3) % 7 := hstep
        _ = 2^((a - 3) % 3) % 7 := ih (a - 3) (by omega)
        _ = 2^(a % 3) % 7 := by rw [hmod]

lemma seven_not_dvd_two_pow_add_one (a : ℕ) : ¬ (7:ℕ) ∣ 2^a + 1 := by
  intro h
  have h0 : (2^a + 1) % 7 = 0 := Nat.dvd_iff_mod_eq_zero.mp h
  rw [Nat.add_mod, pow_two_mod_seven] at h0
  rcases mod_three_cases a with h3 | h3 | h3
  · rw [h3] at h0; norm_num at h0
  · rw [h3] at h0; norm_num at h0
  · rw [h3] at h0; norm_num at h0

lemma mod_three_one_of_prime_factors {m : ℕ} (hm : 1 ≤ m)
    (h : ∀ r, r.Prime → r ∣ m → r % 3 = 1) : m % 3 = 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases eq_or_lt_of_le hm with h1 | h2
    · have hm1 : m = 1 := h1.symm
      subst hm1
      norm_num
    · obtain ⟨r, hrp, hrd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
      have hr3 := h r hrp hrd
      have hmpos : 0 < m := by omega
      have hlt : m / r < m := Nat.div_lt_self hmpos hrp.one_lt
      have hdiv : m = r * (m / r) := (Nat.mul_div_cancel' hrd).symm
      have hq1 : 1 ≤ m / r := by
        have := Nat.div_pos (Nat.le_of_dvd hmpos hrd) hrp.pos
        omega
      rcases eq_or_lt_of_le hq1 with hq | hq
      · have hq1' : m / r = 1 := hq.symm
        rw [hdiv, hq1', mul_one]
        exact hr3
      · have ihmod : (m / r) % 3 = 1 :=
          ih (m / r) hlt (by omega) (fun q hqp hqd => h q hqp (by
            rw [hdiv]; exact dvd_mul_of_dvd_right hqd r))
        rw [hdiv, Nat.mul_mod, hr3, ihmod]


/-! ### Passing from the tables to contradiction -/

lemma dvd_prod_one_add_of_mem {S : Finset ℕ} {p r : ℕ} (hpS : p ∈ S) (hd : r ∣ 1 + p) :
    r ∣ ∏ q ∈ S, (1+q) := by
  have hsplit : (∏ q ∈ S, (1+q)) = (1+p) * (∏ q ∈ S.erase p, (1+q)) :=
    (Finset.mul_prod_erase S (fun q => (1+q)) hpS).symm
  rw [hsplit]
  exact dvd_mul_of_dvd_left hd _

lemma mem_S_of_dvd_lhs {a c A r : ℕ} {S : Finset ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a * c)
    (hbal : (2^a+1) * A * (∏ p ∈ S, (1+p)) = (2*(2^a*c)) * (∏ p ∈ S, p))
    (hL : r ∣ (2^a+1) * A * (∏ p ∈ S, (1+p))) (hndc : ¬ r ∣ c) : r ∈ S := by
  rcases odd_prime_mem_or_dvd_c hr hr2 hS hbal hL with h | h
  · exact absurd h hndc
  · exact h

lemma mem_S_of_dvd_A {a c A r : ℕ} {S : Finset ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a * c)
    (hbal : (2^a+1) * A * (∏ p ∈ S, (1+p)) = (2*(2^a*c)) * (∏ p ∈ S, p))
    (hd : r ∣ A) (hndc : ¬ r ∣ c) : r ∈ S := by
  refine mem_S_of_dvd_lhs hr hr2 hS hbal ?_ hndc
  have h1 : r ∣ (2^a+1) * A := dvd_mul_of_dvd_right hd _
  exact dvd_mul_of_dvd_left h1 _

lemma mem_S_of_dvd_one_add {a c A r p : ℕ} {S : Finset ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hS : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2^a * c)
    (hbal : (2^a+1) * A * (∏ q ∈ S, (1+q)) = (2*(2^a*c)) * (∏ q ∈ S, q))
    (hpS : p ∈ S) (hd : r ∣ 1 + p) (hndc : ¬ r ∣ c) : r ∈ S := by
  refine mem_S_of_dvd_lhs hr hr2 hS hbal ?_ hndc
  have hQ : r ∣ (∏ q ∈ S, (1+q)) := dvd_prod_one_add_of_mem hpS hd
  exact dvd_mul_of_dvd_right hQ _

lemma bad_of_sq_LHS {a c A r : ℕ} {S : Finset ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a * c)
    (hbal : (2^a+1) * A * (∏ p ∈ S, (1+p)) = (2*(2^a*c)) * (∏ p ∈ S, p))
    (hrS : r ∈ S) (hL : r ^ 2 ∣ (2^a+1) * A * (∏ p ∈ S, (1+p))) : False := by
  have hR : r ^ 2 ∣ (2 * (2^a * c)) * (∏ p ∈ S, p) := by rw [← hbal]; exact hL
  exact absurd hR (sq_not_dvd_rhs hr hr2 (hS r hrS).2 hrS (fun p hp => (hS p hp).1))

lemma sq_dvd_prod_one_add {S : Finset ℕ} {p q r : ℕ} (hpS : p ∈ S) (hqS : q ∈ S)
    (hpq : p ≠ q) (hd : r ^ 2 ∣ (1+p) * (1+q)) :
    r ^ 2 ∣ ∏ x ∈ S, (1+x) := by
  have hq' : q ∈ S.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hqS⟩
  have hsplit : (∏ x ∈ S, (1+x)) =
      (1+p) * ((1+q) * (∏ x ∈ (S.erase p).erase q, (1+x))) := by
    rw [(Finset.mul_prod_erase S (fun x => (1+x)) hpS).symm,
      (Finset.mul_prod_erase (S.erase p) (fun x => (1+x)) hq').symm]
  rw [hsplit, ← mul_assoc]
  exact dvd_mul_of_dvd_left hd _

end Aux

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R3_H2_R1_H1_R1_H2_R1.H1 := by
  intro c h300 h600 hodd hpw hne
  refine ⟨0, ?_⟩
  intro a S ha hcard hS hbal
  have hprim : ∀ p ∈ S, p.Prime := fun p hp => (hS p hp).1
  rcases Aux.enum_four h300 h600 hodd hpw with rfl | rfl | rfl | rfl
  · -- c = 343
    rw [Aux.A_343] at hbal
    have h43S : 43 ∈ S :=
      Aux.mem_S_of_dvd_A (r := 43) (A := 344) (by norm_num) (by norm_num) hS hbal (by norm_num) (by norm_num)
    have h11S : 11 ∈ S :=
      Aux.mem_S_of_dvd_one_add (r := 11) (p := 43) (A := 344) (by norm_num) (by norm_num) hS hbal h43S (by norm_num) (by norm_num)
    have h3S : 3 ∈ S :=
      Aux.mem_S_of_dvd_one_add (r := 3) (p := 11) (A := 344) (by norm_num) (by norm_num) hS hbal h11S (by norm_num) (by norm_num)
    have hnot9 : ¬ (3:ℕ)^2 ∣ (2*(2^a*343)) * (∏ p ∈ S, p) :=
      Aux.sq_not_dvd_rhs (r := 3) (by norm_num) (by norm_num) (hS 3 h3S).2 h3S hprim
    have hQ11 : (∏ p ∈ S, (1+p)) = (1+11) * (∏ p ∈ S.erase 11, (1+p)) :=
      (Finset.mul_prod_erase S (fun p => (1+p)) h11S).symm
    have hL3 : (2^a+1) * 344 * (∏ p ∈ S, (1+p)) =
        3 * ((2^a+1) * 344 * 4 * (∏ p ∈ S.erase 11, (1+p))) := by
      rw [hQ11]; ring
    have hnot9L : ¬ (3:ℕ)^2 ∣ (2^a+1) * 344 * (∏ p ∈ S, (1+p)) := by
      intro h
      apply hnot9
      rw [← hbal]
      simpa [pow_two] using h
    have hW3 : ¬ (3:ℕ) ∣ (2^a+1) * 344 * 4 * (∏ p ∈ S.erase 11, (1+p)) := by
      intro h
      apply hnot9L
      rw [hL3]
      obtain ⟨k, hk⟩ := h
      exact ⟨k, by rw [hk]; ring⟩
    have h3N : ¬ (3:ℕ) ∣ (2^a+1) := by
      intro h
      apply hW3
      obtain ⟨k, hk⟩ := h
      exact ⟨k * 344 * 4 * (∏ p ∈ S.erase 11, (1+p)), by rw [hk]; ring⟩
    have h3p : ∀ p ∈ S, p ≠ 11 → ¬ (3:ℕ) ∣ (1+p) := by
      intro p hpS hne11 h
      apply hW3
      have hp' : p ∈ S.erase 11 := Finset.mem_erase.mpr ⟨hne11, hpS⟩
      have hsplit : (∏ q ∈ S.erase 11, (1+q)) = (1+p) * (∏ q ∈ (S.erase 11).erase p, (1+q)) :=
        (Finset.mul_prod_erase (S.erase 11) (fun q => (1+q)) hp').symm
      have hQ1 : (3:ℕ) ∣ (∏ q ∈ S.erase 11, (1+q)) := by
        rw [hsplit]; exact dvd_mul_of_dvd_left h _
      obtain ⟨k, hk⟩ := hQ1
      exact ⟨(2^a+1) * 344 * 4 * k, by rw [hk]; ring⟩
    have h11N : ¬ (11:ℕ) ∣ (2^a+1) := by
      intro h
      have h44 : (11:ℕ) ∣ (∏ p ∈ S, (1+p)) :=
        Aux.dvd_prod_one_add_of_mem (r := 11) (p := 43) h43S (by norm_num)
      obtain ⟨k, hk⟩ := h
      obtain ⟨m, hm⟩ := h44
      have hbad : (11:ℕ) ^ 2 ∣ (2*(2^a*343)) * (∏ p ∈ S, p) := by
        rw [← hbal]
        exact ⟨k * 344 * m, by rw [hk, hm]; ring⟩
      exact absurd hbad
        (Aux.sq_not_dvd_rhs (r := 11) (by norm_num) (by norm_num) (hS 11 h11S).2 h11S hprim)
    have h43N : ¬ (43:ℕ) ∣ (2^a+1) := by
      intro h
      obtain ⟨k, hk⟩ := h
      obtain ⟨m, hm⟩ := show (43:ℕ) ∣ 344 by norm_num
      have hbad : (43:ℕ) ^ 2 ∣ (2*(2^a*343)) * (∏ p ∈ S, p) := by
        rw [← hbal]
        exact ⟨k * m * (∏ x ∈ S, (1+x)), by rw [hk, hm]; ring⟩
      exact absurd hbad
        (Aux.sq_not_dvd_rhs (r := 43) (by norm_num) (by norm_num) (hS 43 h43S).2 h43S hprim)
    have haeven : Even a := by
      by_contra hev
      have hmod1 : a % 2 = 1 := by
        have hlt := Nat.mod_lt a (by decide : 0 < 2)
        have hne0 : a % 2 ≠ 0 := by
          intro h0
          exact hev ⟨a / 2, by omega⟩
        omega
      have h2 := Aux.pow_two_mod_three a
      rw [if_neg (by omega : ¬ a % 2 = 0)] at h2
      apply h3N
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h2]
    have hN2 : (2^a + 1) % 3 = 2 := by
      obtain ⟨k, hk⟩ := haeven
      have h0 : a % 2 = 0 := by omega
      have h2 := Aux.pow_two_mod_three a
      rw [if_pos h0] at h2
      rw [Nat.add_mod, h2]
    have hNprime : ∀ r, r.Prime → r ∣ 2^a+1 → r % 3 = 1 := by
      intro r hrp hrd
      have hr2 : r ≠ 2 := by
        rintro rfl
        obtain ⟨k, hk⟩ := hrd
        have h2a : (2:ℕ) ∣ 2^a := by
          obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
          rw [pow_succ]
          exact ⟨2^b, by ring⟩
        obtain ⟨m, hm⟩ := h2a
        omega
      have hdL : r ∣ (2^a+1) * 344 * (∏ p ∈ S, (1+p)) := by
        obtain ⟨k, hk⟩ := hrd
        exact ⟨k * 344 * (∏ p ∈ S, (1+p)), by rw [hk]; ring⟩
      rcases Aux.odd_prime_mem_or_dvd_c (A := 344) hrp hr2 hS hbal hdL with hrc | hrS
      · have hd7 : r ∣ 7^3 := by
          rwa [show (343:ℕ) = 7^3 by norm_num] at hrc
        have h7 : r = 7 :=
          (Nat.prime_dvd_prime_iff_eq hrp (by norm_num : (7:ℕ).Prime)).mp (hrp.dvd_of_dvd_pow hd7)
        subst h7
        exact absurd hrd (Aux.seven_not_dvd_two_pow_add_one a)
      · by_cases hr3 : r = 3
        · rw [hr3] at hrd; exact absurd hrd h3N
        · by_cases hr11 : r = 11
          · rw [hr11] at hrd; exact absurd hrd h11N
          · by_cases hr43 : r = 43
            · rw [hr43] at hrd; exact absurd hrd h43N
            · have hnd : ¬ (3:ℕ) ∣ 1 + r := h3p r hrS hr11
              rcases Aux.prime_mod_three hrp hr3 with h | h
              · exact h
              · exact absurd (Aux.three_dvd_one_add_of_mod h) hnd
    have hN1 : (2^a + 1) % 3 = 1 :=
      Aux.mod_three_one_of_prime_factors (m := 2^a+1) (Nat.le_add_left 1 (2^a)) hNprime
    omega
  · -- c = 361
    rw [Aux.A_361] at hbal
    have h181S : 181 ∈ S :=
      Aux.mem_S_of_dvd_A (r := 181) (A := 362) (by norm_num) (by norm_num) hS hbal (by norm_num) (by norm_num)
    have h7S : 7 ∈ S :=
      Aux.mem_S_of_dvd_one_add (r := 7) (p := 181) (A := 362) (by norm_num) (by norm_num) hS hbal h181S (by norm_num) (by norm_num)
    have h13S : 13 ∈ S :=
      Aux.mem_S_of_dvd_one_add (r := 13) (p := 181) (A := 362) (by norm_num) (by norm_num) hS hbal h181S (by norm_num) (by norm_num)
    have h49Q : (7:ℕ)^2 ∣ (∏ p ∈ S, (1+p)) :=
      Aux.sq_dvd_prod_one_add (p := 13) (q := 181) h13S h181S (by norm_num) (by norm_num)
    exact False.elim (Aux.bad_of_sq_LHS (r := 7) (A := 362) (by norm_num) (by norm_num) hS hbal h7S
      (dvd_mul_of_dvd_right h49Q ((2^a+1) * 362)))
  · -- c = 441
    rw [Aux.A_441] at hbal
    have h5S : 5 ∈ S :=
      Aux.mem_S_of_dvd_A (r := 5) (A := 500) (by norm_num) (by norm_num) hS hbal (by norm_num) (by norm_num)
    have h25 : (5:ℕ)^2 ∣ 500 := by norm_num
    exact False.elim (Aux.bad_of_sq_LHS (r := 5) (A := 500) (by norm_num) (by norm_num) hS hbal h5S
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h25 (2^a+1)) (∏ p ∈ S, (1+p))))
  · -- c = 529
    rw [Aux.A_529] at hbal
    have h5S : 5 ∈ S :=
      Aux.mem_S_of_dvd_A (r := 5) (A := 530) (by norm_num) (by norm_num) hS hbal (by norm_num) (by norm_num)
    have h53S : 53 ∈ S :=
      Aux.mem_S_of_dvd_A (r := 53) (A := 530) (by norm_num) (by norm_num) hS hbal (by norm_num) (by norm_num)
    have h3S : 3 ∈ S :=
      Aux.mem_S_of_dvd_one_add (r := 3) (p := 5) (A := 530) (by norm_num) (by norm_num) hS hbal h5S (by norm_num) (by norm_num)
    have h9Q : (3:ℕ)^2 ∣ (∏ p ∈ S, (1+p)) := by
      have h81 : (3:ℕ)^2 ∣ (1+5) * (1+53) := by norm_num
      exact Aux.sq_dvd_prod_one_add (p := 5) (q := 53) h5S h53S (by norm_num) h81
    exact False.elim (Aux.bad_of_sq_LHS (r := 3) (A := 530) (by norm_num) (by norm_num) hS hbal h3S
      (dvd_mul_of_dvd_right h9Q ((2^a+1) * 530)))
