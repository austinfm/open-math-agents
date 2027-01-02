import OMAReductions.R_oeis_a103513_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality

-- Parts of this file are adapted from proofs/Erdos1052.erdos_1052.R2.H1.R1.H1.R4.H1.R1.H2.R1.H1.lean
-- by @julianibarz: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1052.erdos_1052.R2.H1.R1.H1.R4.H1.R1.H2.R1.H1.lean

/-!
For each `k` with `12 <= k <= 22` we give `n >= 1` with `2^n + 2 <= primorial p / 2` such that
`N = primorial p / 2 - 2^n` is prime, where `p` is the `k`-th prime (so the disjunction holds
through its second branch: a prime `N` has no divisor `q` with `q^2 <= N` other than `N` itself).
The eleven primes `N` (42 to 101 bits) are proved prime by Pratt certificates: a generator `a` with
`a^(N-1) = 1` and `a^((N-1)/q) != 1` for all prime `q | N-1`, checked by the kernel with the
binary modular exponentiation `powMod`, and every prime factor of `N-1` is certified in turn
down to primes below 1000, which are proved by `norm_num`.
-/

namespace Aux

/-- `pmAux k b e m = b^e % m` whenever `e < 2^k`. -/
def pmAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m => 1 % m
  | k + 1, b, e, m =>
      if e = 0 then 1 % m else
      if e % 2 = 1 then pmAux k (b * b % m) (e / 2) m * b % m else pmAux k (b * b % m) (e / 2) m

/-- binary modular exponentiation, kernel friendly. -/
def powMod (b e m : Nat) : Nat := pmAux (Nat.log2 e + 1) b e m

theorem pmAux_eq : ∀ (k b e m : Nat), e < 2 ^ k → pmAux k b e m = b ^ e % m := by
  intro k
  induction k with
  | zero =>
    intro b e m he
    have h0 : e = 0 := by simp at he; omega
    subst h0
    simp [pmAux]
  | succ k ih =>
    intro b e m he
    by_cases h0 : e = 0
    · subst h0
      simp [pmAux]
    · have he2 : e / 2 < 2 ^ k := by
        rw [pow_succ] at he
        omega
      have hr := ih (b * b % m) (e / 2) m he2
      have hp1 : (b * b % m) ^ (e / 2) % m = (b * b) ^ (e / 2) % m :=
        (Nat.pow_mod (b * b) (e / 2) m).symm
      by_cases h1 : e % 2 = 1
      · simp only [pmAux, h0, h1, if_true, if_false]
        rw [hr, hp1, Nat.mod_mul_mod]
        have hb : b ^ e = (b * b) ^ (e / 2) * b := by
          rw [← sq, ← pow_mul, ← pow_succ]
          congr 1
          omega
        rw [hb]
      · simp only [pmAux, h0, h1, if_true, if_false]
        rw [hr, hp1]
        have hb : b ^ e = (b * b) ^ (e / 2) := by
          rw [← sq, ← pow_mul]
          congr 1
          omega
        rw [hb]

theorem powMod_eq (b e m : Nat) : powMod b e m = b ^ e % m :=
  pmAux_eq _ _ _ _ Nat.lt_log2_self

/-- Lucas certificate in `Nat` form: `fs` lists the prime powers of `p - 1`. -/
theorem lucas_nat {p a : Nat} (fs : List (Nat × Nat)) (hp : 2 ≤ p)
    (hprod : p - 1 = (fs.map fun x => x.1 ^ x.2).prod)
    (hpr : ∀ x ∈ fs, x.1.Prime)
    (h1 : powMod a (p - 1) p = 1)
    (h2 : fs.all (fun x => decide (powMod a ((p - 1) / x.1) p ≠ 1)) = true) : p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rw [powMod_eq] at h1
    have h3 : ((a ^ (p - 1) : Nat) : ZMod p) = ((1 : Nat) : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff', h1, Nat.mod_eq_of_lt (by omega)]
    simpa using h3
  · intro q hq hqd heq
    have hmem : ∃ x ∈ fs, x.1 = q := by
      obtain ⟨y, hy, hqy⟩ := (Prime.dvd_prod_iff hq.prime).1 (hprod ▸ hqd)
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact ⟨x, hx, ((Nat.prime_dvd_prime_iff_eq hq (hpr x hx)).1 (hq.dvd_of_dvd_pow hqy)).symm⟩
    obtain ⟨x, hx, rfl⟩ := hmem
    have h2' := List.all_eq_true.1 h2 x hx
    rw [decide_eq_true_iff] at h2'
    exact h2' (by
      rw [powMod_eq]
      have h4 : ((a ^ ((p - 1) / x.1) : Nat) : ZMod p) = ((1 : Nat) : ZMod p) := by simpa using heq
      rw [ZMod.natCast_eq_natCast_iff'] at h4
      rw [h4, Nat.mod_eq_of_lt (by omega)])

theorem mem_consP {q e : Nat} {fs : List (Nat × Nat)} (h : q.Prime)
    (hfs : ∀ x ∈ fs, x.1.Prime) : ∀ x ∈ (q, e) :: fs, x.1.Prime := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact h
  · exact hfs x hx'

theorem mem_nilP : ∀ x ∈ ([] : List (Nat × Nat)), x.1.Prime := by
  intro x hx
  simp at hx

/-- A prime `N` has no divisor `q` with `q^2 <= N` besides `N` itself. -/
theorem sieve_of_prime {N p : Nat} (h : N.Prime) :
    ∀ q : Nat, q.Prime → p < q → q ^ 2 ≤ N → ¬ q ∣ N := by
  intro q hq _ hq2 hdvd
  rcases h.eq_one_or_self_of_dvd q hdvd with h1 | hN
  · exact hq.ne_one h1
  · subst hN
    have h2 := hq.two_le
    rw [sq] at hq2
    have h3 : q * 2 ≤ q * q := Nat.mul_le_mul_left q h2
    omega

theorem prime_1031 : (1031 : Nat).Prime := by
  refine lucas_nat (p := 1031) (a := 14) (fs := [(2, 1), (5, 1), (103, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (5 : Nat).Prime) (mem_consP (by norm_num : (103 : Nat).Prime) (mem_nilP)))
theorem prime_1069 : (1069 : Nat).Prime := by
  refine lucas_nat (p := 1069) (a := 6) (fs := [(2, 2), (3, 1), (89, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP (by norm_num : (89 : Nat).Prime) (mem_nilP)))
theorem prime_1307 : (1307 : Nat).Prime := by
  refine lucas_nat (p := 1307) (a := 2) (fs := [(2, 1), (653, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (653 : Nat).Prime) (mem_nilP))
theorem prime_1423 : (1423 : Nat).Prime := by
  refine lucas_nat (p := 1423) (a := 3) (fs := [(2, 1), (3, 2), (79, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP (by norm_num : (79 : Nat).Prime) (mem_nilP)))
theorem prime_1553 : (1553 : Nat).Prime := by
  refine lucas_nat (p := 1553) (a := 3) (fs := [(2, 4), (97, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (97 : Nat).Prime) (mem_nilP))
theorem prime_1609 : (1609 : Nat).Prime := by
  refine lucas_nat (p := 1609) (a := 7) (fs := [(2, 3), (3, 1), (67, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP (by norm_num : (67 : Nat).Prime) (mem_nilP)))
theorem prime_1667 : (1667 : Nat).Prime := by
  refine lucas_nat (p := 1667) (a := 2) (fs := [(2, 1), (7, 2), (17, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (7 : Nat).Prime) (mem_consP (by norm_num : (17 : Nat).Prime) (mem_nilP)))
theorem prime_1847 : (1847 : Nat).Prime := by
  refine lucas_nat (p := 1847) (a := 5) (fs := [(2, 1), (13, 1), (71, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (13 : Nat).Prime) (mem_consP (by norm_num : (71 : Nat).Prime) (mem_nilP)))
theorem prime_2063 : (2063 : Nat).Prime := by
  refine lucas_nat (p := 2063) (a := 5) (fs := [(2, 1), (1031, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP prime_1031 (mem_nilP))
theorem prime_2617 : (2617 : Nat).Prime := by
  refine lucas_nat (p := 2617) (a := 5) (fs := [(2, 3), (3, 1), (109, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP (by norm_num : (109 : Nat).Prime) (mem_nilP)))
theorem prime_3583 : (3583 : Nat).Prime := by
  refine lucas_nat (p := 3583) (a := 3) (fs := [(2, 1), (3, 2), (199, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP (by norm_num : (199 : Nat).Prime) (mem_nilP)))
theorem prime_3631 : (3631 : Nat).Prime := by
  refine lucas_nat (p := 3631) (a := 15) (fs := [(2, 1), (3, 1), (5, 1), (11, 2)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP (by norm_num : (5 : Nat).Prime) (mem_consP (by norm_num : (11 : Nat).Prime) (mem_nilP))))
theorem prime_3923 : (3923 : Nat).Prime := by
  refine lucas_nat (p := 3923) (a := 2) (fs := [(2, 1), (37, 1), (53, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (37 : Nat).Prime) (mem_consP (by norm_num : (53 : Nat).Prime) (mem_nilP)))
theorem prime_4363 : (4363 : Nat).Prime := by
  refine lucas_nat (p := 4363) (a := 2) (fs := [(2, 1), (3, 1), (727, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP (by norm_num : (727 : Nat).Prime) (mem_nilP)))
theorem prime_5443 : (5443 : Nat).Prime := by
  refine lucas_nat (p := 5443) (a := 2) (fs := [(2, 1), (3, 1), (907, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP (by norm_num : (907 : Nat).Prime) (mem_nilP)))
theorem prime_9241 : (9241 : Nat).Prime := by
  refine lucas_nat (p := 9241) (a := 13) (fs := [(2, 3), (3, 1), (5, 1), (7, 1), (11, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP (by norm_num : (5 : Nat).Prime) (mem_consP (by norm_num : (7 : Nat).Prime) (mem_consP (by norm_num : (11 : Nat).Prime) (mem_nilP)))))
theorem prime_9967 : (9967 : Nat).Prime := by
  refine lucas_nat (p := 9967) (a := 3) (fs := [(2, 1), (3, 1), (11, 1), (151, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP (by norm_num : (11 : Nat).Prime) (mem_consP (by norm_num : (151 : Nat).Prime) (mem_nilP))))
theorem prime_10069 : (10069 : Nat).Prime := by
  refine lucas_nat (p := 10069) (a := 2) (fs := [(2, 2), (3, 1), (839, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP (by norm_num : (839 : Nat).Prime) (mem_nilP)))
theorem prime_10093 : (10093 : Nat).Prime := by
  refine lucas_nat (p := 10093) (a := 2) (fs := [(2, 2), (3, 1), (29, 2)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP (by norm_num : (29 : Nat).Prime) (mem_nilP)))
theorem prime_11083 : (11083 : Nat).Prime := by
  refine lucas_nat (p := 11083) (a := 2) (fs := [(2, 1), (3, 1), (1847, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP prime_1847 (mem_nilP)))
theorem prime_12379 : (12379 : Nat).Prime := by
  refine lucas_nat (p := 12379) (a := 2) (fs := [(2, 1), (3, 1), (2063, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP prime_2063 (mem_nilP)))
theorem prime_12829 : (12829 : Nat).Prime := by
  refine lucas_nat (p := 12829) (a := 2) (fs := [(2, 2), (3, 1), (1069, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP prime_1069 (mem_nilP)))
theorem prime_14669 : (14669 : Nat).Prime := by
  refine lucas_nat (p := 14669) (a := 2) (fs := [(2, 2), (19, 1), (193, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (19 : Nat).Prime) (mem_consP (by norm_num : (193 : Nat).Prime) (mem_nilP)))
theorem prime_15991 : (15991 : Nat).Prime := by
  refine lucas_nat (p := 15991) (a := 12) (fs := [(2, 1), (3, 1), (5, 1), (13, 1), (41, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP (by norm_num : (5 : Nat).Prime) (mem_consP (by norm_num : (13 : Nat).Prime) (mem_consP (by norm_num : (41 : Nat).Prime) (mem_nilP)))))
theorem prime_17807 : (17807 : Nat).Prime := by
  refine lucas_nat (p := 17807) (a := 5) (fs := [(2, 1), (29, 1), (307, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (29 : Nat).Prime) (mem_consP (by norm_num : (307 : Nat).Prime) (mem_nilP)))
theorem prime_20549 : (20549 : Nat).Prime := by
  refine lucas_nat (p := 20549) (a := 2) (fs := [(2, 2), (11, 1), (467, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (11 : Nat).Prime) (mem_consP (by norm_num : (467 : Nat).Prime) (mem_nilP)))
theorem prime_23431 : (23431 : Nat).Prime := by
  refine lucas_nat (p := 23431) (a := 3) (fs := [(2, 1), (3, 1), (5, 1), (11, 1), (71, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP (by norm_num : (5 : Nat).Prime) (mem_consP (by norm_num : (11 : Nat).Prime) (mem_consP (by norm_num : (71 : Nat).Prime) (mem_nilP)))))
theorem prime_61409 : (61409 : Nat).Prime := by
  refine lucas_nat (p := 61409) (a := 3) (fs := [(2, 5), (19, 1), (101, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (19 : Nat).Prime) (mem_consP (by norm_num : (101 : Nat).Prime) (mem_nilP)))
theorem prime_68171 : (68171 : Nat).Prime := by
  refine lucas_nat (p := 68171) (a := 2) (fs := [(2, 1), (5, 1), (17, 1), (401, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (5 : Nat).Prime) (mem_consP (by norm_num : (17 : Nat).Prime) (mem_consP (by norm_num : (401 : Nat).Prime) (mem_nilP))))
theorem prime_71569 : (71569 : Nat).Prime := by
  refine lucas_nat (p := 71569) (a := 19) (fs := [(2, 4), (3, 2), (7, 1), (71, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP (by norm_num : (7 : Nat).Prime) (mem_consP (by norm_num : (71 : Nat).Prime) (mem_nilP))))
theorem prime_95947 : (95947 : Nat).Prime := by
  refine lucas_nat (p := 95947) (a := 2) (fs := [(2, 1), (3, 1), (15991, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP prime_15991 (mem_nilP)))
theorem prime_122201 : (122201 : Nat).Prime := by
  refine lucas_nat (p := 122201) (a := 3) (fs := [(2, 3), (5, 2), (13, 1), (47, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (5 : Nat).Prime) (mem_consP (by norm_num : (13 : Nat).Prime) (mem_consP (by norm_num : (47 : Nat).Prime) (mem_nilP))))
theorem prime_122819 : (122819 : Nat).Prime := by
  refine lucas_nat (p := 122819) (a := 2) (fs := [(2, 1), (61409, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP prime_61409 (mem_nilP))
theorem prime_193757 : (193757 : Nat).Prime := by
  refine lucas_nat (p := 193757) (a := 2) (fs := [(2, 2), (59, 1), (821, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (59 : Nat).Prime) (mem_consP (by norm_num : (821 : Nat).Prime) (mem_nilP)))
theorem prime_219143 : (219143 : Nat).Prime := by
  refine lucas_nat (p := 219143) (a := 5) (fs := [(2, 1), (7, 1), (11, 1), (1423, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (7 : Nat).Prime) (mem_consP (by norm_num : (11 : Nat).Prime) (mem_consP prime_1423 (mem_nilP))))
theorem prime_245639 : (245639 : Nat).Prime := by
  refine lucas_nat (p := 245639) (a := 7) (fs := [(2, 1), (122819, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP prime_122819 (mem_nilP))
theorem prime_388373 : (388373 : Nat).Prime := by
  refine lucas_nat (p := 388373) (a := 2) (fs := [(2, 2), (151, 1), (643, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (151 : Nat).Prime) (mem_consP (by norm_num : (643 : Nat).Prime) (mem_nilP)))
theorem prime_438287 : (438287 : Nat).Prime := by
  refine lucas_nat (p := 438287) (a := 5) (fs := [(2, 1), (219143, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP prime_219143 (mem_nilP))
theorem prime_610429 : (610429 : Nat).Prime := by
  refine lucas_nat (p := 610429) (a := 2) (fs := [(2, 2), (3, 1), (7, 1), (13, 2), (43, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP (by norm_num : (7 : Nat).Prime) (mem_consP (by norm_num : (13 : Nat).Prime) (mem_consP (by norm_num : (43 : Nat).Prime) (mem_nilP)))))
theorem prime_871103 : (871103 : Nat).Prime := by
  refine lucas_nat (p := 871103) (a := 5) (fs := [(2, 1), (23, 1), (29, 1), (653, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (23 : Nat).Prime) (mem_consP (by norm_num : (29 : Nat).Prime) (mem_consP (by norm_num : (653 : Nat).Prime) (mem_nilP))))
theorem prime_1068709 : (1068709 : Nat).Prime := by
  refine lucas_nat (p := 1068709) (a := 7) (fs := [(2, 2), (3, 1), (29, 1), (37, 1), (83, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP (by norm_num : (29 : Nat).Prime) (mem_consP (by norm_num : (37 : Nat).Prime) (mem_consP (by norm_num : (83 : Nat).Prime) (mem_nilP)))))
theorem prime_2947669 : (2947669 : Nat).Prime := by
  refine lucas_nat (p := 2947669) (a := 2) (fs := [(2, 2), (3, 1), (245639, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP prime_245639 (mem_nilP)))
theorem prime_23045219 : (23045219 : Nat).Prime := by
  refine lucas_nat (p := 23045219) (a := 2) (fs := [(2, 1), (7, 1), (23, 1), (71569, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (7 : Nat).Prime) (mem_consP (by norm_num : (23 : Nat).Prime) (mem_consP prime_71569 (mem_nilP))))
theorem prime_26133091 : (26133091 : Nat).Prime := by
  refine lucas_nat (p := 26133091) (a := 2) (fs := [(2, 1), (3, 1), (5, 1), (871103, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP (by norm_num : (5 : Nat).Prime) (mem_consP prime_871103 (mem_nilP))))
theorem prime_29803517 : (29803517 : Nat).Prime := by
  refine lucas_nat (p := 29803517) (a := 2) (fs := [(2, 2), (17, 1), (438287, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (17 : Nat).Prime) (mem_consP prime_438287 (mem_nilP)))
theorem prime_128215489 : (128215489 : Nat).Prime := by
  refine lucas_nat (p := 128215489) (a := 7) (fs := [(2, 6), (3, 1), (67, 1), (9967, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP (by norm_num : (67 : Nat).Prime) (mem_consP prime_9967 (mem_nilP))))
theorem prime_139931513 : (139931513 : Nat).Prime := by
  refine lucas_nat (p := 139931513) (a := 3) (fs := [(2, 3), (7, 1), (1553, 1), (1609, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (7 : Nat).Prime) (mem_consP prime_1553 (mem_consP prime_1609 (mem_nilP))))
theorem prime_183681637 : (183681637 : Nat).Prime := by
  refine lucas_nat (p := 183681637) (a := 2) (fs := [(2, 2), (3, 1), (79, 1), (193757, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP (by norm_num : (79 : Nat).Prime) (mem_consP prime_193757 (mem_nilP))))
theorem prime_466047601 : (466047601 : Nat).Prime := by
  refine lucas_nat (p := 466047601) (a := 7) (fs := [(2, 4), (3, 1), (5, 2), (388373, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP (by norm_num : (5 : Nat).Prime) (mem_consP prime_388373 (mem_nilP))))
theorem prime_940791277 : (940791277 : Nat).Prime := by
  refine lucas_nat (p := 940791277) (a := 6) (fs := [(2, 2), (3, 2), (26133091, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP prime_26133091 (mem_nilP)))
theorem prime_1107300136073 : (1107300136073 : Nat).Prime := by
  refine lucas_nat (p := 1107300136073) (a := 5) (fs := [(2, 3), (13, 1), (41, 1), (11083, 1), (23431, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (13 : Nat).Prime) (mem_consP (by norm_num : (41 : Nat).Prime) (mem_consP prime_11083 (mem_consP prime_23431 (mem_nilP)))))
theorem prime_3710369067401 : (3710369067401 : Nat).Prime := by
  refine lucas_nat (p := 3710369067401) (a := 3) (fs := [(2, 3), (5, 2), (101, 1), (183681637, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (5 : Nat).Prime) (mem_consP (by norm_num : (101 : Nat).Prime) (mem_consP prime_183681637 (mem_nilP))))
theorem prime_152125131763603 : (152125131763603 : Nat).Prime := by
  refine lucas_nat (p := 152125131763603) (a := 2) (fs := [(2, 1), (3, 2), (101, 1), (3631, 1), (23045219, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP (by norm_num : (101 : Nat).Prime) (mem_consP prime_3631 (mem_consP prime_23045219 (mem_nilP)))))
theorem prime_246136184457883 : (246136184457883 : Nat).Prime := by
  refine lucas_nat (p := 246136184457883) (a := 2) (fs := [(2, 1), (3, 1), (43, 1), (683, 1), (1307, 1), (1068709, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP (by norm_num : (43 : Nat).Prime) (mem_consP (by norm_num : (683 : Nat).Prime) (mem_consP prime_1307 (mem_consP prime_1068709 (mem_nilP))))))
theorem prime_3074448912942457 : (3074448912942457 : Nat).Prime := by
  refine lucas_nat (p := 3074448912942457) (a := 11) (fs := [(2, 3), (3, 3), (7, 1), (4363, 1), (466047601, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP (by norm_num : (7 : Nat).Prime) (mem_consP prime_4363 (mem_consP prime_466047601 (mem_nilP)))))
theorem prime_6541380632280583 : (6541380632280583 : Nat).Prime := by
  refine lucas_nat (p := 6541380632280583) (a := 6) (fs := [(2, 1), (3, 2), (11, 1), (83, 1), (109, 1), (151, 1), (2617, 1), (9241, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP (by norm_num : (11 : Nat).Prime) (mem_consP (by norm_num : (83 : Nat).Prime) (mem_consP (by norm_num : (109 : Nat).Prime) (mem_consP (by norm_num : (151 : Nat).Prime) (mem_consP prime_2617 (mem_consP prime_9241 (mem_nilP))))))))
theorem prime_31725551103748679 : (31725551103748679 : Nat).Prime := by
  refine lucas_nat (p := 31725551103748679) (a := 11) (fs := [(2, 1), (11, 1), (47, 1), (61, 1), (3923, 1), (128215489, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (11 : Nat).Prime) (mem_consP (by norm_num : (47 : Nat).Prime) (mem_consP (by norm_num : (61 : Nat).Prime) (mem_consP prime_3923 (mem_consP prime_128215489 (mem_nilP))))))
theorem prime_193858684604487407 : (193858684604487407 : Nat).Prime := by
  refine lucas_nat (p := 193858684604487407) (a := 5) (fs := [(2, 1), (7, 1), (19, 1), (1667, 1), (14669, 1), (29803517, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (7 : Nat).Prime) (mem_consP (by norm_num : (19 : Nat).Prime) (mem_consP prime_1667 (mem_consP prime_14669 (mem_consP prime_29803517 (mem_nilP))))))
theorem prime_307444891294245701 : (307444891294245701 : Nat).Prime := by
  refine lucas_nat (p := 307444891294245701) (a := 2) (fs := [(2, 2), (5, 2), (3074448912942457, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (5 : Nat).Prime) (mem_consP prime_3074448912942457 (mem_nilP)))
theorem prime_7395232115977740919 : (7395232115977740919 : Nat).Prime := by
  refine lucas_nat (p := 7395232115977740919) (a := 6) (fs := [(2, 1), (3, 2), (13, 1), (83, 1), (10069, 1), (12829, 1), (2947669, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP (by norm_num : (13 : Nat).Prime) (mem_consP (by norm_num : (83 : Nat).Prime) (mem_consP prime_10069 (mem_consP prime_12829 (mem_consP prime_2947669 (mem_nilP)))))))
theorem prime_16294579238595022363 : (16294579238595022363 : Nat).Prime := by
  refine lucas_nat (p := 16294579238595022363) (a := 2) (fs := [(2, 1), (3, 6), (10093, 1), (1107300136073, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP prime_10093 (mem_consP prime_1107300136073 (mem_nilP))))
theorem prime_20593531883056492081 : (20593531883056492081 : Nat).Prime := by
  refine lucas_nat (p := 20593531883056492081) (a := 11) (fs := [(2, 4), (3, 2), (5, 1), (7, 3), (29, 1), (20549, 1), (139931513, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP (by norm_num : (5 : Nat).Prime) (mem_consP (by norm_num : (7 : Nat).Prime) (mem_consP (by norm_num : (29 : Nat).Prime) (mem_consP prime_20549 (mem_consP prime_139931513 (mem_nilP)))))))
theorem prime_38012860307546817281 : (38012860307546817281 : Nat).Prime := by
  refine lucas_nat (p := 38012860307546817281) (a := 3) (fs := [(2, 8), (5, 1), (7, 1), (47, 1), (95947, 1), (940791277, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (5 : Nat).Prime) (mem_consP (by norm_num : (7 : Nat).Prime) (mem_consP (by norm_num : (47 : Nat).Prime) (mem_consP prime_95947 (mem_consP prime_940791277 (mem_nilP))))))
theorem prime_961380175077106319471 : (961380175077106319471 : Nat).Prime := by
  refine lucas_nat (p := 961380175077106319471) (a := 61) (fs := [(2, 1), (5, 1), (13, 1), (7395232115977740919, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (5 : Nat).Prime) (mem_consP (by norm_num : (13 : Nat).Prime) (mem_consP prime_7395232115977740919 (mem_nilP))))
theorem prime_58644190679703485491571 : (58644190679703485491571 : Nat).Prime := by
  refine lucas_nat (p := 58644190679703485491571) (a := 6) (fs := [(2, 1), (5, 1), (13, 2), (179, 1), (193858684604487407, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (5 : Nat).Prime) (mem_consP (by norm_num : (13 : Nat).Prime) (mem_consP (by norm_num : (179 : Nat).Prime) (mem_consP prime_193858684604487407 (mem_nilP)))))
theorem prime_3929160775540133527415257 : (3929160775540133527415257 : Nat).Prime := by
  refine lucas_nat (p := 3929160775540133527415257) (a := 5) (fs := [(2, 3), (3, 1), (5443, 1), (122201, 1), (246136184457883, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP prime_5443 (mem_consP prime_122201 (mem_consP prime_246136184457883 (mem_nilP)))))
theorem prime_125708890738422914045127491 : (125708890738422914045127491 : Nat).Prime := by
  refine lucas_nat (p := 125708890738422914045127491) (a := 2) (fs := [(2, 1), (5, 1), (610429, 1), (20593531883056492081, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (5 : Nat).Prime) (mem_consP prime_610429 (mem_consP prime_20593531883056492081 (mem_nilP))))
theorem prime_278970415063349480483707693 : (278970415063349480483707693 : Nat).Prime := by
  refine lucas_nat (p := 278970415063349480483707693) (a := 5) (fs := [(2, 2), (3, 2), (3583, 1), (68171, 1), (31725551103748679, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP prime_3583 (mem_consP prime_68171 (mem_consP prime_31725551103748679 (mem_nilP)))))
theorem prime_20364840299624512075310653543 : (20364840299624512075310653543 : Nat).Prime := by
  refine lucas_nat (p := 20364840299624512075310653543) (a := 3) (fs := [(2, 1), (3, 4), (125708890738422914045127491, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP prime_125708890738422914045127491 (mem_nilP)))
theorem prime_1608822383670336453949542277057 : (1608822383670336453949542277057 : Nat).Prime := by
  refine lucas_nat (p := 1608822383670336453949542277057) (a := 5) (fs := [(2, 6), (3, 1), (12379, 1), (17807, 1), (38012860307546817281, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP prime_12379 (mem_consP prime_17807 (mem_consP prime_38012860307546817281 (mem_nilP)))))

end Aux

theorem OMA.solution : OMA.R_oeis_a103513_R1_H2_R1_H2_R1.H1 := by
  intro k h12 h22
  interval_cases k
  · -- k = 12
    have hp : Nat.nth Nat.Prime 11 = 37 := by
      have hc : Nat.count Nat.Prime 37 = 11 := by decide +kernel
      rw [← hc]
      exact Nat.nth_count (by norm_num)
    have hM : primorial 37 / 2 = 3710369067405 := by decide +kernel
    have hN : (3710369067405 : Nat) - 2 ^ 2 = 3710369067401 := by decide +kernel
    refine Or.inr ⟨2, by decide +kernel, ?_, ?_⟩
    · rw [hp, hM]
      decide +kernel
    · rw [hp, hM, hN]
      exact Aux.sieve_of_prime (p := 37) Aux.prime_3710369067401
  · -- k = 13
    have hp : Nat.nth Nat.Prime 12 = 41 := by
      have hc : Nat.count Nat.Prime 41 = 12 := by decide +kernel
      rw [← hc]
      exact Nat.nth_count (by norm_num)
    have hM : primorial 41 / 2 = 152125131763605 := by decide +kernel
    have hN : (152125131763605 : Nat) - 2 ^ 1 = 152125131763603 := by decide +kernel
    refine Or.inr ⟨1, by decide +kernel, ?_, ?_⟩
    · rw [hp, hM]
      decide +kernel
    · rw [hp, hM, hN]
      exact Aux.sieve_of_prime (p := 41) Aux.prime_152125131763603
  · -- k = 14
    have hp : Nat.nth Nat.Prime 13 = 43 := by
      have hc : Nat.count Nat.Prime 43 = 13 := by decide +kernel
      rw [← hc]
      exact Nat.nth_count (by norm_num)
    have hM : primorial 43 / 2 = 6541380665835015 := by decide +kernel
    have hN : (6541380665835015 : Nat) - 2 ^ 25 = 6541380632280583 := by decide +kernel
    refine Or.inr ⟨25, by decide +kernel, ?_, ?_⟩
    · rw [hp, hM]
      decide +kernel
    · rw [hp, hM, hN]
      exact Aux.sieve_of_prime (p := 43) Aux.prime_6541380632280583
  · -- k = 15
    have hp : Nat.nth Nat.Prime 14 = 47 := by
      have hc : Nat.count Nat.Prime 47 = 14 := by decide +kernel
      rw [← hc]
      exact Nat.nth_count (by norm_num)
    have hM : primorial 47 / 2 = 307444891294245705 := by decide +kernel
    have hN : (307444891294245705 : Nat) - 2 ^ 2 = 307444891294245701 := by decide +kernel
    refine Or.inr ⟨2, by decide +kernel, ?_, ?_⟩
    · rw [hp, hM]
      decide +kernel
    · rw [hp, hM, hN]
      exact Aux.sieve_of_prime (p := 47) Aux.prime_307444891294245701
  · -- k = 16
    have hp : Nat.nth Nat.Prime 15 = 53 := by
      have hc : Nat.count Nat.Prime 53 = 15 := by decide +kernel
      rw [← hc]
      exact Nat.nth_count (by norm_num)
    have hM : primorial 53 / 2 = 16294579238595022365 := by decide +kernel
    have hN : (16294579238595022365 : Nat) - 2 ^ 1 = 16294579238595022363 := by decide +kernel
    refine Or.inr ⟨1, by decide +kernel, ?_, ?_⟩
    · rw [hp, hM]
      decide +kernel
    · rw [hp, hM, hN]
      exact Aux.sieve_of_prime (p := 53) Aux.prime_16294579238595022363
  · -- k = 17
    have hp : Nat.nth Nat.Prime 16 = 59 := by
      have hc : Nat.count Nat.Prime 59 = 16 := by decide +kernel
      rw [← hc]
      exact Nat.nth_count (by norm_num)
    have hM : primorial 59 / 2 = 961380175077106319535 := by decide +kernel
    have hN : (961380175077106319535 : Nat) - 2 ^ 6 = 961380175077106319471 := by decide +kernel
    refine Or.inr ⟨6, by decide +kernel, ?_, ?_⟩
    · rw [hp, hM]
      decide +kernel
    · rw [hp, hM, hN]
      exact Aux.sieve_of_prime (p := 59) Aux.prime_961380175077106319471
  · -- k = 18
    have hp : Nat.nth Nat.Prime 17 = 61 := by
      have hc : Nat.count Nat.Prime 61 = 17 := by decide +kernel
      rw [← hc]
      exact Nat.nth_count (by norm_num)
    have hM : primorial 61 / 2 = 58644190679703485491635 := by decide +kernel
    have hN : (58644190679703485491635 : Nat) - 2 ^ 6 = 58644190679703485491571 := by decide +kernel
    refine Or.inr ⟨6, by decide +kernel, ?_, ?_⟩
    · rw [hp, hM]
      decide +kernel
    · rw [hp, hM, hN]
      exact Aux.sieve_of_prime (p := 61) Aux.prime_58644190679703485491571
  · -- k = 19
    have hp : Nat.nth Nat.Prime 18 = 67 := by
      have hc : Nat.count Nat.Prime 67 = 18 := by decide +kernel
      rw [← hc]
      exact Nat.nth_count (by norm_num)
    have hM : primorial 67 / 2 = 3929160775540133527939545 := by decide +kernel
    have hN : (3929160775540133527939545 : Nat) - 2 ^ 19 = 3929160775540133527415257 := by decide +kernel
    refine Or.inr ⟨19, by decide +kernel, ?_, ?_⟩
    · rw [hp, hM]
      decide +kernel
    · rw [hp, hM, hN]
      exact Aux.sieve_of_prime (p := 67) Aux.prime_3929160775540133527415257
  · -- k = 20
    have hp : Nat.nth Nat.Prime 19 = 71 := by
      have hc : Nat.count Nat.Prime 71 = 19 := by decide +kernel
      rw [← hc]
      exact Nat.nth_count (by norm_num)
    have hM : primorial 71 / 2 = 278970415063349480483707695 := by decide +kernel
    have hN : (278970415063349480483707695 : Nat) - 2 ^ 1 = 278970415063349480483707693 := by decide +kernel
    refine Or.inr ⟨1, by decide +kernel, ?_, ?_⟩
    · rw [hp, hM]
      decide +kernel
    · rw [hp, hM, hN]
      exact Aux.sieve_of_prime (p := 71) Aux.prime_278970415063349480483707693
  · -- k = 21
    have hp : Nat.nth Nat.Prime 20 = 73 := by
      have hc : Nat.count Nat.Prime 73 = 20 := by decide +kernel
      rw [← hc]
      exact Nat.nth_count (by norm_num)
    have hM : primorial 73 / 2 = 20364840299624512075310661735 := by decide +kernel
    have hN : (20364840299624512075310661735 : Nat) - 2 ^ 13 = 20364840299624512075310653543 := by decide +kernel
    refine Or.inr ⟨13, by decide +kernel, ?_, ?_⟩
    · rw [hp, hM]
      decide +kernel
    · rw [hp, hM, hN]
      exact Aux.sieve_of_prime (p := 73) Aux.prime_20364840299624512075310653543
  · -- k = 22
    have hp : Nat.nth Nat.Prime 21 = 79 := by
      have hc : Nat.count Nat.Prime 79 = 21 := by decide +kernel
      rw [← hc]
      exact Nat.nth_count (by norm_num)
    have hM : primorial 79 / 2 = 1608822383670336453949542277065 := by decide +kernel
    have hN : (1608822383670336453949542277065 : Nat) - 2 ^ 3 = 1608822383670336453949542277057 := by decide +kernel
    refine Or.inr ⟨3, by decide +kernel, ?_, ?_⟩
    · rw [hp, hM]
      decide +kernel
    · rw [hp, hM, hN]
      exact Aux.sieve_of_prime (p := 79) Aux.prime_1608822383670336453949542277057
