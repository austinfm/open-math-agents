import OMAReductions.R_oeis_a095224_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality

/-!
For each `n` with `7 <= n <= 16` an index `k` is given such that `Nat.fib k` is the product of
exactly `n` distinct primes: the product identity is a kernel computation, and primality of every
factor is proved by `norm_num` below 100000 and by a Lucas certificate (a generator plus the binary
modular exponentiation `powMod`) above, each certificate checked down to primes below 100000.
A product of a `Nodup` list of primes is squarefree and has `List.length` prime factors.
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


theorem one_le_prod_list : ∀ (L : List Nat), (∀ p ∈ L, 2 ≤ p) → 1 ≤ L.prod
  | [], _ => by simp
  | p :: t, h => by
    have hp : 2 ≤ p := h p (by simp)
    have ht : ∀ q ∈ t, 2 ≤ q := fun q hq => h q (by simp [hq])
    have ih := one_le_prod_list t ht
    simp only [List.prod_cons]
    have : 1 ≤ p := by omega
    calc 1 = 1 * 1 := by simp
      _ ≤ p * t.prod := Nat.mul_le_mul this ih

theorem prime_of_mem_prod_list {L : List Nat} (h : ∀ p ∈ L, p.Prime) {q : Nat}
    (hq : q.Prime) (hd : q ∣ L.prod) : q ∈ L := by
  obtain ⟨a, ha, hqa⟩ := (Prime.dvd_prod_iff hq.prime).1 hd
  have hqa' := (Nat.prime_dvd_prime_iff_eq hq (h a ha)).1 hqa
  rwa [hqa']

theorem sqfree_prod_list : ∀ (L : List Nat), (∀ p ∈ L, p.Prime) → L.Nodup → Squarefree L.prod
  | [], _, _ => by simp
  | p :: t, h, hnd => by
    have hp : p.Prime := h p (by simp)
    have ht : ∀ q ∈ t, q.Prime := fun q hq => h q (by simp [hq])
    have hpn : p ∉ t := (List.nodup_cons.mp hnd).1
    have hnd' : t.Nodup := (List.nodup_cons.mp hnd).2
    rw [List.prod_cons, squarefree_mul_iff]
    refine ⟨?_, hp.squarefree, sqfree_prod_list t ht hnd'⟩
    rw [hp.isRelPrime_iff_not_dvd]
    intro hd
    exact hpn (prime_of_mem_prod_list ht hp hd)

theorem card_prod_list : ∀ (L : List Nat), (∀ p ∈ L, p.Prime) → L.Nodup →
    (L.prod).primeFactors.card = L.length
  | [], _, _ => by simp
  | p :: t, h, hnd => by
    have hp : p.Prime := h p (by simp)
    have ht : ∀ q ∈ t, q.Prime := fun q hq => h q (by simp [hq])
    have hpn : p ∉ t := (List.nodup_cons.mp hnd).1
    have hnd' : t.Nodup := (List.nodup_cons.mp hnd).2
    have hne : t.prod ≠ 0 := by
      have := one_le_prod_list t (fun q hq => (ht q hq).two_le)
      omega
    have hnotmem : p ∉ t.prod.primeFactors := by
      intro hmem
      have hpdvd : p ∣ t.prod := (Nat.mem_primeFactors.mp hmem).2.1
      exact hpn (prime_of_mem_prod_list ht hp hpdvd)
    rw [List.prod_cons, List.length_cons, Nat.primeFactors_mul hp.ne_zero hne,
      hp.primeFactors, Finset.singleton_union, Finset.card_insert_of_notMem hnotmem,
      card_prod_list t ht hnd']


theorem prime_108791 : (108791 : Nat).Prime := by
  refine lucas_nat (p := 108791) (a := 7) (fs := [(2, 1), (5, 1), (11, 1), (23, 1), (43, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (5 : Nat).Prime) (mem_consP (by norm_num : (11 : Nat).Prime) (mem_consP (by norm_num : (23 : Nat).Prime) (mem_consP (by norm_num : (43 : Nat).Prime) (mem_nilP)))))
theorem prime_109423 : (109423 : Nat).Prime := by
  refine lucas_nat (p := 109423) (a := 3) (fs := [(2, 1), (3, 2), (6079, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP (by norm_num : (6079 : Nat).Prime) (mem_nilP)))
theorem prime_111973 : (111973 : Nat).Prime := by
  refine lucas_nat (p := 111973) (a := 2) (fs := [(2, 2), (3, 1), (7, 1), (31, 1), (43, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP (by norm_num : (7 : Nat).Prime) (mem_consP (by norm_num : (31 : Nat).Prime) (mem_consP (by norm_num : (43 : Nat).Prime) (mem_nilP)))))
theorem prime_141677 : (141677 : Nat).Prime := by
  refine lucas_nat (p := 141677) (a := 2) (fs := [(2, 2), (35419, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (35419 : Nat).Prime) (mem_nilP))
theorem prime_141961 : (141961 : Nat).Prime := by
  refine lucas_nat (p := 141961) (a := 31) (fs := [(2, 3), (3, 1), (5, 1), (7, 1), (13, 2)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP (by norm_num : (5 : Nat).Prime) (mem_consP (by norm_num : (7 : Nat).Prime) (mem_consP (by norm_num : (13 : Nat).Prime) (mem_nilP)))))
theorem prime_229769 : (229769 : Nat).Prime := by
  refine lucas_nat (p := 229769) (a := 3) (fs := [(2, 3), (7, 1), (11, 1), (373, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (7 : Nat).Prime) (mem_consP (by norm_num : (11 : Nat).Prime) (mem_consP (by norm_num : (373 : Nat).Prime) (mem_nilP))))
theorem prime_474541 : (474541 : Nat).Prime := by
  refine lucas_nat (p := 474541) (a := 13) (fs := [(2, 2), (3, 1), (5, 1), (11, 1), (719, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP (by norm_num : (5 : Nat).Prime) (mem_consP (by norm_num : (11 : Nat).Prime) (mem_consP (by norm_num : (719 : Nat).Prime) (mem_nilP)))))
theorem prime_518101 : (518101 : Nat).Prime := by
  refine lucas_nat (p := 518101) (a := 10) (fs := [(2, 2), (3, 1), (5, 2), (11, 1), (157, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP (by norm_num : (5 : Nat).Prime) (mem_consP (by norm_num : (11 : Nat).Prime) (mem_consP (by norm_num : (157 : Nat).Prime) (mem_nilP)))))
theorem prime_615299 : (615299 : Nat).Prime := by
  refine lucas_nat (p := 615299) (a := 2) (fs := [(2, 1), (17, 1), (18097, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (17 : Nat).Prime) (mem_consP (by norm_num : (18097 : Nat).Prime) (mem_nilP)))
theorem prime_850063 : (850063 : Nat).Prime := by
  refine lucas_nat (p := 850063) (a := 3) (fs := [(2, 1), (3, 1), (141677, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP prime_141677 (mem_nilP)))
theorem prime_870329 : (870329 : Nat).Prime := by
  refine lucas_nat (p := 870329) (a := 3) (fs := [(2, 3), (108791, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP prime_108791 (mem_nilP))
theorem prime_900241 : (900241 : Nat).Prime := by
  refine lucas_nat (p := 900241) (a := 7) (fs := [(2, 4), (3, 1), (5, 1), (11, 2), (31, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP (by norm_num : (5 : Nat).Prime) (mem_consP (by norm_num : (11 : Nat).Prime) (mem_consP (by norm_num : (31 : Nat).Prime) (mem_nilP)))))
theorem prime_988681 : (988681 : Nat).Prime := by
  refine lucas_nat (p := 988681) (a := 13) (fs := [(2, 3), (3, 1), (5, 1), (7, 1), (11, 1), (107, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP (by norm_num : (5 : Nat).Prime) (mem_consP (by norm_num : (7 : Nat).Prime) (mem_consP (by norm_num : (11 : Nat).Prime) (mem_consP (by norm_num : (107 : Nat).Prime) (mem_nilP))))))
theorem prime_1158551 : (1158551 : Nat).Prime := by
  refine lucas_nat (p := 1158551) (a := 7) (fs := [(2, 1), (5, 2), (17, 1), (29, 1), (47, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (5 : Nat).Prime) (mem_consP (by norm_num : (17 : Nat).Prime) (mem_consP (by norm_num : (29 : Nat).Prime) (mem_consP (by norm_num : (47 : Nat).Prime) (mem_nilP)))))
theorem prime_4635269 : (4635269 : Nat).Prime := by
  refine lucas_nat (p := 4635269) (a := 2) (fs := [(2, 2), (11, 2), (61, 1), (157, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (11 : Nat).Prime) (mem_consP (by norm_num : (61 : Nat).Prime) (mem_consP (by norm_num : (157 : Nat).Prime) (mem_nilP))))
theorem prime_4832521 : (4832521 : Nat).Prime := by
  refine lucas_nat (p := 4832521) (a := 23) (fs := [(2, 3), (3, 1), (5, 1), (7, 1), (11, 1), (523, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP (by norm_num : (5 : Nat).Prime) (mem_consP (by norm_num : (7 : Nat).Prime) (mem_consP (by norm_num : (11 : Nat).Prime) (mem_consP (by norm_num : (523 : Nat).Prime) (mem_nilP))))))
theorem prime_7626233 : (7626233 : Nat).Prime := by
  refine lucas_nat (p := 7626233) (a := 3) (fs := [(2, 3), (89, 1), (10711, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (89 : Nat).Prime) (mem_consP (by norm_num : (10711 : Nat).Prime) (mem_nilP)))
theorem prime_9270539 : (9270539 : Nat).Prime := by
  refine lucas_nat (p := 9270539) (a := 2) (fs := [(2, 1), (4635269, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP prime_4635269 (mem_nilP))
theorem prime_9321929 : (9321929 : Nat).Prime := by
  refine lucas_nat (p := 9321929) (a := 13) (fs := [(2, 3), (7, 1), (11, 1), (37, 1), (409, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (7 : Nat).Prime) (mem_consP (by norm_num : (11 : Nat).Prime) (mem_consP (by norm_num : (37 : Nat).Prime) (mem_consP (by norm_num : (409 : Nat).Prime) (mem_nilP)))))
theorem prime_12760031 : (12760031 : Nat).Prime := by
  refine lucas_nat (p := 12760031) (a := 7) (fs := [(2, 1), (5, 1), (17, 1), (47, 1), (1597, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (5 : Nat).Prime) (mem_consP (by norm_num : (17 : Nat).Prime) (mem_consP (by norm_num : (47 : Nat).Prime) (mem_consP (by norm_num : (1597 : Nat).Prime) (mem_nilP)))))
theorem prime_15252467 : (15252467 : Nat).Prime := by
  refine lucas_nat (p := 15252467) (a := 2) (fs := [(2, 1), (7626233, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP prime_7626233 (mem_nilP))
theorem prime_41775793 : (41775793 : Nat).Prime := by
  refine lucas_nat (p := 41775793) (a := 7) (fs := [(2, 4), (3, 1), (870329, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP prime_870329 (mem_nilP)))
theorem prime_93058241 : (93058241 : Nat).Prime := by
  refine lucas_nat (p := 93058241) (a := 3) (fs := [(2, 6), (5, 1), (11, 1), (26437, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (5 : Nat).Prime) (mem_consP (by norm_num : (11 : Nat).Prime) (mem_consP (by norm_num : (26437 : Nat).Prime) (mem_nilP))))
theorem prime_299222177 : (299222177 : Nat).Prime := by
  refine lucas_nat (p := 299222177) (a := 5) (fs := [(2, 5), (11, 1), (850063, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (11 : Nat).Prime) (mem_consP prime_850063 (mem_nilP)))
theorem prime_562418561 : (562418561 : Nat).Prime := by
  refine lucas_nat (p := 562418561) (a := 3) (fs := [(2, 7), (5, 1), (11, 1), (79889, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (5 : Nat).Prime) (mem_consP (by norm_num : (11 : Nat).Prime) (mem_consP (by norm_num : (79889 : Nat).Prime) (mem_nilP))))
theorem prime_3415914041 : (3415914041 : Nat).Prime := by
  refine lucas_nat (p := 3415914041) (a := 6) (fs := [(2, 3), (5, 1), (7, 1), (11, 1), (17, 1), (65239, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (5 : Nat).Prime) (mem_consP (by norm_num : (7 : Nat).Prime) (mem_consP (by norm_num : (11 : Nat).Prime) (mem_consP (by norm_num : (17 : Nat).Prime) (mem_consP (by norm_num : (65239 : Nat).Prime) (mem_nilP))))))
theorem prime_12317523121 : (12317523121 : Nat).Prime := by
  refine lucas_nat (p := 12317523121) (a := 39) (fs := [(2, 4), (3, 3), (5, 1), (7, 1), (47, 1), (17333, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP (by norm_num : (5 : Nat).Prime) (mem_consP (by norm_num : (7 : Nat).Prime) (mem_consP (by norm_num : (47 : Nat).Prime) (mem_consP (by norm_num : (17333 : Nat).Prime) (mem_nilP))))))
theorem prime_14736206161 : (14736206161 : Nat).Prime := by
  refine lucas_nat (p := 14736206161) (a := 7) (fs := [(2, 4), (3, 2), (5, 1), (13, 1), (29, 1), (233, 2)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP (by norm_num : (5 : Nat).Prime) (mem_consP (by norm_num : (13 : Nat).Prime) (mem_consP (by norm_num : (29 : Nat).Prime) (mem_consP (by norm_num : (233 : Nat).Prime) (mem_nilP))))))
theorem prime_17264284061 : (17264284061 : Nat).Prime := by
  refine lucas_nat (p := 17264284061) (a := 2) (fs := [(2, 2), (5, 1), (29, 1), (347, 1), (85781, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (5 : Nat).Prime) (mem_consP (by norm_num : (29 : Nat).Prime) (mem_consP (by norm_num : (347 : Nat).Prime) (mem_consP (by norm_num : (85781 : Nat).Prime) (mem_nilP)))))
theorem prime_186812208641 : (186812208641 : Nat).Prime := by
  refine lucas_nat (p := 186812208641) (a := 3) (fs := [(2, 9), (5, 1), (67, 1), (773, 1), (1409, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (5 : Nat).Prime) (mem_consP (by norm_num : (67 : Nat).Prime) (mem_consP (by norm_num : (773 : Nat).Prime) (mem_consP (by norm_num : (1409 : Nat).Prime) (mem_nilP)))))
theorem prime_6086461133983 : (6086461133983 : Nat).Prime := by
  refine lucas_nat (p := 6086461133983) (a := 6) (fs := [(2, 1), (3, 1), (109423, 1), (9270539, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP prime_109423 (mem_consP prime_9270539 (mem_nilP))))
theorem prime_391036033981651 : (391036033981651 : Nat).Prime := by
  refine lucas_nat (p := 391036033981651) (a := 2) (fs := [(2, 1), (3, 1), (5, 2), (151, 1), (17264284061, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP (by norm_num : (5 : Nat).Prime) (mem_consP (by norm_num : (151 : Nat).Prime) (mem_consP prime_17264284061 (mem_nilP)))))
theorem prime_42426476041450801 : (42426476041450801 : Nat).Prime := by
  refine lucas_nat (p := 42426476041450801) (a := 7) (fs := [(2, 4), (3, 1), (5, 2), (13, 1), (65101, 1), (41775793, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (3 : Nat).Prime) (mem_consP (by norm_num : (5 : Nat).Prime) (mem_consP (by norm_num : (13 : Nat).Prime) (mem_consP (by norm_num : (65101 : Nat).Prime) (mem_consP prime_41775793 (mem_nilP))))))
theorem prime_319702847642258783 : (319702847642258783 : Nat).Prime := by
  refine lucas_nat (p := 319702847642258783) (a := 5) (fs := [(2, 1), (13, 1), (367, 1), (111973, 1), (299222177, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (13 : Nat).Prime) (mem_consP (by norm_num : (367 : Nat).Prime) (mem_consP prime_111973 (mem_consP prime_299222177 (mem_nilP)))))
theorem prime_900164950225760603 : (900164950225760603 : Nat).Prime := by
  refine lucas_nat (p := 900164950225760603) (a := 2) (fs := [(2, 1), (1151, 1), (391036033981651, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (1151 : Nat).Prime) (mem_consP prime_391036033981651 (mem_nilP)))
theorem prime_11614654211954032961 : (11614654211954032961 : Nat).Prime := by
  refine lucas_nat (p := 11614654211954032961) (a := 3) (fs := [(2, 6), (5, 1), (7, 1), (17, 1), (19, 1), (53, 1), (89, 1), (5531, 1), (615299, 1)]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  exact mem_consP (by norm_num : (2 : Nat).Prime) (mem_consP (by norm_num : (5 : Nat).Prime) (mem_consP (by norm_num : (7 : Nat).Prime) (mem_consP (by norm_num : (17 : Nat).Prime) (mem_consP (by norm_num : (19 : Nat).Prime) (mem_consP (by norm_num : (53 : Nat).Prime) (mem_consP (by norm_num : (89 : Nat).Prime) (mem_consP (by norm_num : (5531 : Nat).Prime) (mem_consP prime_615299 (mem_nilP)))))))))

theorem good70 : Squarefree (Nat.fib 70) ∧ (Nat.fib 70).primeFactors.card = 7 := by
  have hfib : Nat.fib 70 = [5, 11, 13, 29, 71, 911, 141961].prod := by decide +kernel
  have hnd : [5, 11, 13, 29, 71, 911, 141961].Nodup := by decide +kernel
  have hp : ∀ p ∈ [5, 11, 13, 29, 71, 911, 141961], p.Prime := by
    intro p hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_141961
  rw [hfib]
  exact ⟨sqfree_prod_list _ hp hnd, by rw [card_prod_list _ hp hnd]; decide +kernel⟩
theorem good128 : Squarefree (Nat.fib 128) ∧ (Nat.fib 128).primeFactors.card = 8 := by
  have hfib : Nat.fib 128 = [3, 7, 47, 127, 1087, 2207, 4481, 186812208641].prod := by decide +kernel
  have hnd : [3, 7, 47, 127, 1087, 2207, 4481, 186812208641].Nodup := by decide +kernel
  have hp : ∀ p ∈ [3, 7, 47, 127, 1087, 2207, 4481, 186812208641], p.Prime := by
    intro p hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_186812208641
  rw [hfib]
  exact ⟨sqfree_prod_list _ hp hnd, by rw [card_prod_list _ hp hnd]; decide +kernel⟩
theorem good80 : Squarefree (Nat.fib 80) ∧ (Nat.fib 80).primeFactors.card = 9 := by
  have hfib : Nat.fib 80 = [3, 5, 7, 11, 41, 47, 1601, 2161, 3041].prod := by decide +kernel
  have hnd : [3, 5, 7, 11, 41, 47, 1601, 2161, 3041].Nodup := by decide +kernel
  have hp : ∀ p ∈ [3, 5, 7, 11, 41, 47, 1601, 2161, 3041], p.Prime := by
    intro p hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  rw [hfib]
  exact ⟨sqfree_prod_list _ hp hnd, by rw [card_prod_list _ hp hnd]; decide +kernel⟩
theorem good165 : Squarefree (Nat.fib 165) ∧ (Nat.fib 165).primeFactors.card = 10 := by
  have hfib : Nat.fib 165 = [2, 5, 61, 89, 661, 19801, 86461, 474541, 518101, 900241].prod := by decide +kernel
  have hnd : [2, 5, 61, 89, 661, 19801, 86461, 474541, 518101, 900241].Nodup := by decide +kernel
  have hp : ∀ p ∈ [2, 5, 61, 89, 661, 19801, 86461, 474541, 518101, 900241], p.Prime := by
    intro p hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_474541
    · exact prime_518101
    · exact prime_900241
  rw [hfib]
  exact ⟨sqfree_prod_list _ hp hnd, by rw [card_prod_list _ hp hnd]; decide +kernel⟩
theorem good140 : Squarefree (Nat.fib 140) ∧ (Nat.fib 140).primeFactors.card = 11 := by
  have hfib : Nat.fib 140 = [3, 5, 11, 13, 29, 41, 71, 281, 911, 141961, 12317523121].prod := by decide +kernel
  have hnd : [3, 5, 11, 13, 29, 41, 71, 281, 911, 141961, 12317523121].Nodup := by decide +kernel
  have hp : ∀ p ∈ [3, 5, 11, 13, 29, 41, 71, 281, 911, 141961, 12317523121], p.Prime := by
    intro p hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_141961
    · exact prime_12317523121
  rw [hfib]
  exact ⟨sqfree_prod_list _ hp hnd, by rw [card_prod_list _ hp hnd]; decide +kernel⟩
theorem good176 : Squarefree (Nat.fib 176) ∧ (Nat.fib 176).primeFactors.card = 12 := by
  have hfib : Nat.fib 176 = [3, 7, 43, 47, 89, 199, 263, 307, 881, 967, 93058241, 562418561].prod := by decide +kernel
  have hnd : [3, 7, 43, 47, 89, 199, 263, 307, 881, 967, 93058241, 562418561].Nodup := by decide +kernel
  have hp : ∀ p ∈ [3, 7, 43, 47, 89, 199, 263, 307, 881, 967, 93058241, 562418561], p.Prime := by
    intro p hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_93058241
    · exact prime_562418561
  rw [hfib]
  exact ⟨sqfree_prod_list _ hp hnd, by rw [card_prod_list _ hp hnd]; decide +kernel⟩
theorem good260 : Squarefree (Nat.fib 260) ∧ (Nat.fib 260).primeFactors.card = 13 := by
  have hfib : Nat.fib 260 = [3, 5, 11, 41, 131, 233, 521, 2081, 3121, 24571, 90481, 14736206161, 42426476041450801].prod := by decide +kernel
  have hnd : [3, 5, 11, 41, 131, 233, 521, 2081, 3121, 24571, 90481, 14736206161, 42426476041450801].Nodup := by decide +kernel
  have hp : ∀ p ∈ [3, 5, 11, 41, 131, 233, 521, 2081, 3121, 24571, 90481, 14736206161, 42426476041450801], p.Prime := by
    intro p hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_14736206161
    · exact prime_42426476041450801
  rw [hfib]
  exact ⟨sqfree_prod_list _ hp hnd, by rw [card_prod_list _ hp hnd]; decide +kernel⟩
theorem good308 : Squarefree (Nat.fib 308) ∧ (Nat.fib 308).primeFactors.card = 14 := by
  have hfib : Nat.fib 308 = [3, 13, 29, 43, 89, 199, 281, 307, 229769, 988681, 4832521, 9321929, 15252467, 900164950225760603].prod := by decide +kernel
  have hnd : [3, 13, 29, 43, 89, 199, 281, 307, 229769, 988681, 4832521, 9321929, 15252467, 900164950225760603].Nodup := by decide +kernel
  have hp : ∀ p ∈ [3, 13, 29, 43, 89, 199, 281, 307, 229769, 988681, 4832521, 9321929, 15252467, 900164950225760603], p.Prime := by
    intro p hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_229769
    · exact prime_988681
    · exact prime_4832521
    · exact prime_9321929
    · exact prime_15252467
    · exact prime_900164950225760603
  rw [hfib]
  exact ⟨sqfree_prod_list _ hp hnd, by rw [card_prod_list _ hp hnd]; decide +kernel⟩
theorem good340 : Squarefree (Nat.fib 340) ∧ (Nat.fib 340).primeFactors.card = 15 := by
  have hfib : Nat.fib 340 = [3, 5, 11, 41, 67, 1361, 1597, 3571, 9521, 40801, 63443, 1158551, 12760031, 3415914041, 11614654211954032961].prod := by decide +kernel
  have hnd : [3, 5, 11, 41, 67, 1361, 1597, 3571, 9521, 40801, 63443, 1158551, 12760031, 3415914041, 11614654211954032961].Nodup := by decide +kernel
  have hp : ∀ p ∈ [3, 5, 11, 41, 67, 1361, 1597, 3571, 9521, 40801, 63443, 1158551, 12760031, 3415914041, 11614654211954032961], p.Prime := by
    intro p hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1158551
    · exact prime_12760031
    · exact prime_3415914041
    · exact prime_11614654211954032961
  rw [hfib]
  exact ⟨sqfree_prod_list _ hp hnd, by rw [card_prod_list _ hp hnd]; decide +kernel⟩
theorem good352 : Squarefree (Nat.fib 352) ∧ (Nat.fib 352).primeFactors.card = 16 := by
  have hfib : Nat.fib 352 = [3, 7, 43, 47, 89, 199, 263, 307, 881, 967, 1409, 2207, 93058241, 562418561, 6086461133983, 319702847642258783].prod := by decide +kernel
  have hnd : [3, 7, 43, 47, 89, 199, 263, 307, 881, 967, 1409, 2207, 93058241, 562418561, 6086461133983, 319702847642258783].Nodup := by decide +kernel
  have hp : ∀ p ∈ [3, 7, 43, 47, 89, 199, 263, 307, 881, 967, 1409, 2207, 93058241, 562418561, 6086461133983, 319702847642258783], p.Prime := by
    intro p hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_93058241
    · exact prime_562418561
    · exact prime_6086461133983
    · exact prime_319702847642258783
  rw [hfib]
  exact ⟨sqfree_prod_list _ hp hnd, by rw [card_prod_list _ hp hnd]; decide +kernel⟩

end Aux

theorem OMA.solution : OMA.R_oeis_a095224_R1_H2_R1_H2_R1.H1 := by
  intro n h6 h16
  interval_cases n
  · exact ⟨70, by decide +kernel, (Aux.good70).1, (Aux.good70).2⟩
  · exact ⟨128, by decide +kernel, (Aux.good128).1, (Aux.good128).2⟩
  · exact ⟨80, by decide +kernel, (Aux.good80).1, (Aux.good80).2⟩
  · exact ⟨165, by decide +kernel, (Aux.good165).1, (Aux.good165).2⟩
  · exact ⟨140, by decide +kernel, (Aux.good140).1, (Aux.good140).2⟩
  · exact ⟨176, by decide +kernel, (Aux.good176).1, (Aux.good176).2⟩
  · exact ⟨260, by decide +kernel, (Aux.good260).1, (Aux.good260).2⟩
  · exact ⟨308, by decide +kernel, (Aux.good308).1, (Aux.good308).2⟩
  · exact ⟨340, by decide +kernel, (Aux.good340).1, (Aux.good340).2⟩
  · exact ⟨352, by decide +kernel, (Aux.good352).1, (Aux.good352).2⟩
