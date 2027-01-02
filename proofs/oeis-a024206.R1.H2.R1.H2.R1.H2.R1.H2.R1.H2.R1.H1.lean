import OMAReductions.R_oeis_a024206_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
For each prime p in (1200, 2400] a prime modulus r > p is listed at which
1 + 4 * p# is a quadratic nonresidue modulo r, certified by raising it to
the exponent (r - 1) / 2. One kernel computation checks the list, the
primality of each r, and that it covers every prime in the interval. Then
m(m+1) = p# gives x = m % r with x(x+1) = p# (mod r), so (2x+1)^2 = 1+4p#
is a square, contradicting the nonresidue certificate and Fermat's theorem.
-/

namespace Aux

def smallPrimes : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]

def isPrimeFast (n : Nat) : Bool :=
  if n < 2 then false
  else if n = 2 then true
  else if n % 2 = 0 then false
  else smallPrimes.all (fun q => q == n || n % q != 0)

def primeList : List Nat := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
  59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
  137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
  227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311,
  313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
  419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
  509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613,
  617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719,
  727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827,
  829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941,
  947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049,
  1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163,
  1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283,
  1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423,
  1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511,
  1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619,
  1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747,
  1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877,
  1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003,
  2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129,
  2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267,
  2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377,
  2381, 2383, 2389, 2393, 2399,
]

def prodMod (r : Nat) : List Nat → Nat
  | [] => 1 % r
  | q :: qs => (q * prodMod r qs) % r

def primProd (p r : Nat) : Nat :=
  prodMod r (primeList.filter (fun q => decide (q ≤ p)))

def cert : List (Nat × Nat) := [
  (1201, 1213),
  (1213, 1231),
  (1217, 1223),
  (1223, 1231),
  (1229, 1231),
  (1231, 1237),
  (1237, 1249),
  (1249, 1279),
  (1259, 1283),
  (1277, 1283),
  (1279, 1289),
  (1283, 1289),
  (1289, 1291),
  (1291, 1301),
  (1297, 1381),
  (1301, 1327),
  (1303, 1307),
  (1307, 1319),
  (1319, 1361),
  (1321, 1327),
  (1327, 1367),
  (1361, 1367),
  (1367, 1409),
  (1373, 1409),
  (1381, 1427),
  (1399, 1423),
  (1409, 1429),
  (1423, 1427),
  (1427, 1433),
  (1429, 1439),
  (1433, 1453),
  (1439, 1451),
  (1447, 1451),
  (1451, 1471),
  (1453, 1471),
  (1459, 1481),
  (1471, 1481),
  (1481, 1487),
  (1483, 1487),
  (1487, 1489),
  (1489, 1499),
  (1493, 1499),
  (1499, 1531),
  (1511, 1531),
  (1523, 1583),
  (1531, 1543),
  (1543, 1549),
  (1549, 1553),
  (1553, 1597),
  (1559, 1579),
  (1567, 1571),
  (1571, 1613),
  (1579, 1583),
  (1583, 1609),
  (1597, 1601),
  (1601, 1609),
  (1607, 1609),
  (1609, 1613),
  (1613, 1619),
  (1619, 1667),
  (1621, 1627),
  (1627, 1669),
  (1637, 1663),
  (1657, 1667),
  (1663, 1667),
  (1667, 1693),
  (1669, 1709),
  (1693, 1723),
  (1697, 1699),
  (1699, 1721),
  (1709, 1733),
  (1721, 1759),
  (1723, 1741),
  (1733, 1741),
  (1741, 1753),
  (1747, 1759),
  (1753, 1787),
  (1759, 1777),
  (1777, 1783),
  (1783, 1789),
  (1787, 1789),
  (1789, 1811),
  (1801, 1823),
  (1811, 1823),
  (1823, 1861),
  (1831, 1861),
  (1847, 1861),
  (1861, 1879),
  (1867, 1877),
  (1871, 1901),
  (1873, 1889),
  (1877, 1879),
  (1879, 1889),
  (1889, 1901),
  (1901, 1913),
  (1907, 1913),
  (1913, 1931),
  (1931, 1949),
  (1933, 1949),
  (1949, 1979),
  (1951, 1979),
  (1973, 1979),
  (1979, 1993),
  (1987, 1997),
  (1993, 2003),
  (1997, 2017),
  (1999, 2011),
  (2003, 2011),
  (2011, 2039),
  (2017, 2027),
  (2027, 2029),
  (2029, 2063),
  (2039, 2063),
  (2053, 2063),
  (2063, 2069),
  (2069, 2111),
  (2081, 2083),
  (2083, 2087),
  (2087, 2089),
  (2089, 2099),
  (2099, 2131),
  (2111, 2113),
  (2113, 2129),
  (2129, 2137),
  (2131, 2141),
  (2137, 2143),
  (2141, 2161),
  (2143, 2153),
  (2153, 2161),
  (2161, 2179),
  (2179, 2203),
  (2203, 2213),
  (2207, 2243),
  (2213, 2221),
  (2221, 2237),
  (2237, 2239),
  (2239, 2243),
  (2243, 2251),
  (2251, 2267),
  (2267, 2287),
  (2269, 2281),
  (2273, 2281),
  (2281, 2293),
  (2287, 2293),
  (2293, 2297),
  (2297, 2309),
  (2309, 2311),
  (2311, 2339),
  (2333, 2339),
  (2339, 2347),
  (2341, 2351),
  (2347, 2383),
  (2351, 2371),
  (2357, 2377),
  (2371, 2399),
  (2377, 2381),
  (2381, 2389),
  (2383, 2417),
  (2389, 2393),
  (2393, 2399),
  (2399, 2411),
]

def powModFuel (a m : Nat) : Nat → Nat → Nat → Nat
  | 0, e, acc => acc % m
  | fuel + 1, e, acc =>
      if e = 0 then acc % m
      else if e % 2 = 0 then
        powModFuel ((a * a) % m) m fuel (e / 2) acc
      else
        powModFuel ((a * a) % m) m fuel (e / 2) ((acc * a) % m)

def powMod (a e m : Nat) : Nat := powModFuel a m 16 e 1

def pairOk (pr : Nat × Nat) : Bool :=
  decide (pr.1 < pr.2) &&
    (decide (pr.2 ≤ 2800) &&
      (isPrimeFast pr.2 &&
        (decide (pr.2 % 2 = 1) &&
          (powMod ((1 + 4 * primProd pr.1 pr.2) % pr.2) ((pr.2 - 1) / 2) pr.2 ==
            pr.2 - 1))))

def covered (q : Nat) : Bool :=
  !(decide (1200 < q) && decide (q ≤ 2400) && isPrimeFast q) ||
    cert.any (fun pr => pr.1 == q)

lemma smallPrimes_check :
    ((List.range 54).all (fun q => !(decide q.Prime) || decide (q ∈ smallPrimes))) = true := by
  decide +kernel

lemma smallPrime_mem {q : Nat} (hq : q.Prime) (hle : q ≤ 53) : q ∈ smallPrimes := by
  have hmem : q ∈ List.range 54 := by simp; omega
  have h := List.all_eq_true.mp smallPrimes_check q hmem
  have hqT : decide q.Prime = true := decide_eq_true hq
  have h2 : decide (q ∈ smallPrimes) = true := by simpa [hqT] using h
  exact of_decide_eq_true h2

lemma smallPrimes_bounds_check :
    smallPrimes.all (fun q => decide (2 ≤ q) && decide (q ≤ 53)) = true := by
  decide +kernel

lemma smallPrimes_bounds {q : Nat} (hq : q ∈ smallPrimes) : 2 ≤ q ∧ q ≤ 53 := by
  have h := List.all_eq_true.mp smallPrimes_bounds_check q hq
  rw [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩

lemma isPrimeFast_iff {n : Nat} (hn : n ≤ 2800) :
    isPrimeFast n = true ↔ n.Prime := by
  constructor
  · intro h
    have hlt : ¬ n < 2 := by
      intro h2
      simp [isPrimeFast, h2] at h
    by_cases he2 : n = 2
    · exact he2 ▸ Nat.prime_two
    have hpar : n % 2 ≠ 0 := by
      intro h2
      simp [isPrimeFast, hlt, he2, h2] at h
    have hall : smallPrimes.all (fun q => q == n || n % q != 0) = true := by
      simpa [isPrimeFast, hlt, he2, hpar] using h
    have hnodiv_lt : ∀ q ∈ smallPrimes, q < n → ¬ q ∣ n := by
      intro q hqmem hqlt hdvd
      have hb := List.all_eq_true.mp hall q hqmem
      have hqne : (q == n) = false := by simp [Nat.ne_of_lt hqlt]
      have hmod : n % q = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hfalse : (q == n || n % q != 0) = false := by simp [hqne, hmod]
      rw [hfalse] at hb
      exact Bool.false_ne_true hb
    refine (Nat.prime_def_lt').mpr ⟨by omega, ?_⟩
    intro m hm2 hmlt hmdvd
    have hmne1 : m ≠ 1 := by omega
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hmne1
    have hp_dvd_n : p ∣ n := dvd_trans hpdvd hmdvd
    have hp_le_m : p ≤ m := Nat.le_of_dvd (by omega) hpdvd
    have hp_lt_n : p < n := lt_of_le_of_lt hp_le_m hmlt
    by_cases hps : p ∈ smallPrimes
    · exact hnodiv_lt p hps hp_lt_n hp_dvd_n
    · have hp_gt : 53 < p := by
        by_contra hle
        exact hps (smallPrime_mem hp (by omega))
      have hp54 : 54 ≤ p := by omega
      rcases hp_dvd_n with ⟨k, hk⟩
      have hk2 : 2 ≤ k := by
        by_contra hkl
        have hk01 : k = 0 ∨ k = 1 := by omega
        rcases hk01 with rfl | rfl
        · simp at hk; omega
        · simp at hk; omega
      have hk_le : k ≤ 51 := by
        by_contra hkgt
        have hk52 : 52 ≤ k := by omega
        have hprod : 54 * 52 ≤ p * k := Nat.mul_le_mul hp54 hk52
        omega
      have hkn1 : k ≠ 1 := by omega
      obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd hkn1
      have hq_le : q ≤ k := Nat.le_of_dvd (by omega) hqk
      have hqmem : q ∈ smallPrimes := smallPrime_mem hq (by omega)
      have hq_lt_n : q < n := by
        have hge : 108 ≤ p * k := by
          have hmul := Nat.mul_le_mul hp54 hk2
          omega
        omega
      have hq_dvd_n : q ∣ n := by
        rw [hk]
        exact dvd_mul_of_dvd_right hqk p
      exact hnodiv_lt q hqmem hq_lt_n hq_dvd_n
  · intro hprime
    have h2 : 2 ≤ n := hprime.two_le
    have hlt : ¬ n < 2 := by omega
    by_cases he2 : n = 2
    · have : isPrimeFast n = true := by simp [isPrimeFast, he2]
      exact this
    have hpar : n % 2 ≠ 0 := by
      have hodd := (hprime.eq_two_or_odd).resolve_left he2
      omega
    have hall : smallPrimes.all (fun q => q == n || n % q != 0) = true := by
      rw [List.all_eq_true]
      intro q hqmem
      by_cases hqn : q = n
      · simp [hqn]
      · have hq2 : 2 ≤ q := (smallPrimes_bounds hqmem).1
        have hmodne : n % q ≠ 0 := by
          intro hmod
          have hdvd : q ∣ n := Nat.dvd_of_mod_eq_zero hmod
          have hqle : q ≤ n := Nat.le_of_dvd (by omega) hdvd
          have hqlt : q < n := lt_of_le_of_ne hqle hqn
          exact ((Nat.prime_def_lt'.mp hprime).2 q hq2 hqlt) hdvd
        simp [hqn, hmodne]
    simp [isPrimeFast, hlt, he2, hpar, hall]

lemma primeList_eq :
    primeList = (List.range 2401).filter isPrimeFast := by
  decide +kernel

lemma primeList_nodup : primeList.Nodup := by
  decide +kernel

lemma prodMod_eq (r : Nat) (l : List Nat) :
    prodMod r l = l.prod % r := by
  induction l with
  | nil => simp [prodMod]
  | cons q qs ih =>
      simp [prodMod, ih]

lemma filter_mem_primeList_iff {p n : Nat} (hp : p ≤ 2400) :
    n ∈ primeList.filter (fun q => decide (q ≤ p)) ↔ n.Prime ∧ n ≤ p := by
  constructor
  · intro hn
    rw [List.mem_filter] at hn
    rcases hn with ⟨hpl, hle⟩
    rw [primeList_eq] at hpl
    rw [List.mem_filter] at hpl
    rcases hpl with ⟨hlt, hfast⟩
    rw [List.mem_range] at hlt
    have hnp : n.Prime := (isPrimeFast_iff (by omega)).mp hfast
    exact ⟨hnp, by simpa using hle⟩
  · rintro ⟨hnp, hle⟩
    rw [List.mem_filter]
    refine ⟨?_, by simpa using hle⟩
    rw [primeList_eq, List.mem_filter]
    refine ⟨by simp; omega, ?_⟩
    exact (isPrimeFast_iff (by omega : n ≤ 2800)).mpr hnp

lemma primeList_filter_prod {p : Nat} (hp : p ≤ 2400) :
    (primeList.filter (fun q => decide (q ≤ p))).prod = primorial p := by
  have hnodup : (primeList.filter (fun q => decide (q ≤ p))).Nodup :=
    primeList_nodup.filter _
  have hset : (primeList.filter (fun q => decide (q ≤ p))).toFinset = Nat.primesLE p := by
    ext n
    constructor
    · intro h
      rw [List.mem_toFinset, filter_mem_primeList_iff hp] at h
      exact Nat.mem_primesLE.mpr ⟨h.2, h.1⟩
    · intro h
      rcases Nat.mem_primesLE.mp h with ⟨hle, hprime⟩
      rw [List.mem_toFinset, filter_mem_primeList_iff hp]
      exact ⟨hprime, hle⟩
  calc
    (primeList.filter (fun q => decide (q ≤ p))).prod
        = (primeList.filter (fun q => decide (q ≤ p))).toFinset.prod id := by
          rw [List.prod_toFinset id hnodup]
          simp
    _ = (Nat.primesLE p).prod id := by rw [hset]
    _ = primorial p := by simp [primorial_eq_prod_primesLE]

lemma primProd_eq_primorial (p r : Nat) (hp : p ≤ 2400) :
    primProd p r = primorial p % r := by
  rw [primProd, prodMod_eq, primeList_filter_prod hp]

lemma powModFuel_spec : ∀ (fuel a m e acc : Nat), e < 2 ^ fuel →
    powModFuel a m fuel e acc ≡ acc * a ^ e [MOD m]
  | 0, a, m, e, acc, h => by
      have he : e = 0 := by
        have h1 : e < 1 := by simpa using h
        omega
      subst he
      simp [powModFuel, Nat.ModEq]
  | fuel + 1, a, m, e, acc, h => by
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ]; ring
      have hlt : e / 2 < 2 ^ fuel := by
        apply Nat.div_lt_of_lt_mul (n := 2) (k := 2 ^ fuel)
        rw [hpow] at h
        exact h
      rw [powModFuel]
      by_cases he0 : e = 0
      · subst he0
        simp [Nat.ModEq]
      · rw [if_neg he0]
        have hdm := Nat.div_add_mod' e 2
        rw [Nat.mul_comm] at hdm
        have hmodlt : e % 2 < 2 := Nat.mod_lt e (by norm_num)
        by_cases hpar : e % 2 = 0
        · rw [if_pos hpar]
          have ih := powModFuel_spec fuel ((a * a) % m) m (e / 2) acc hlt
          refine ih.trans ?_
          have h1 : (a * a) % m ≡ a * a [MOD m] := by simp [Nat.ModEq]
          have hpowmod := h1.pow (e / 2)
          have heven : e = 2 * (e / 2) := by omega
          have hbase : (a * a) ^ (e / 2) = a ^ e := by
            calc (a * a) ^ (e / 2) = (a ^ 2) ^ (e / 2) := by
                  rw [show a * a = a ^ 2 by ring]
              _ = a ^ (2 * (e / 2)) := (pow_mul a 2 (e / 2)).symm
              _ = a ^ e := congrArg (fun n : Nat => a ^ n) heven.symm
          have h2 : acc * ((a * a) % m) ^ (e / 2) ≡
              acc * (a * a) ^ (e / 2) [MOD m] :=
            Nat.ModEq.mul_left acc hpowmod
          refine h2.trans ?_
          rw [hbase]
        · rw [if_neg hpar]
          have ih := powModFuel_spec fuel ((a * a) % m) m (e / 2) ((acc * a) % m) hlt
          refine ih.trans ?_
          have h1 : (acc * a) % m ≡ acc * a [MOD m] := by simp [Nat.ModEq]
          have ha2 : (a * a) % m ≡ a * a [MOD m] := by simp [Nat.ModEq]
          have hpowmod := ha2.pow (e / 2)
          have h2 : ((acc * a) % m) * ((a * a) % m) ^ (e / 2) ≡
              (acc * a) * (a * a) ^ (e / 2) [MOD m] := Nat.ModEq.mul h1 hpowmod
          refine h2.trans ?_
          have heodd : e = 2 * (e / 2) + 1 := by omega
          have hbase : (acc * a) * (a * a) ^ (e / 2) = acc * a ^ e := by
            calc (acc * a) * (a * a) ^ (e / 2)
                = (acc * a) * (a ^ 2) ^ (e / 2) := by
                    rw [show a * a = a ^ 2 by ring]
              _ = (acc * a) * a ^ (2 * (e / 2)) := by
                    rw [← pow_mul]
              _ = acc * a ^ e := by
                    have h1 : a ^ e = a ^ (2 * (e / 2) + 1) :=
                      congrArg (fun n : Nat => a ^ n) heodd
                    have haexp : a ^ e = a ^ (2 * (e / 2)) * a := by
                      rw [h1, pow_succ]
                    rw [haexp]
                    ring
          rw [hbase]

lemma powMod_spec (a e m : Nat) (he : e < 2 ^ 16) :
    powMod a e m ≡ a ^ e [MOD m] := by
  have h := powModFuel_spec 16 a m e 1 he
  unfold powMod
  simpa using h

lemma legendre_no_solution {r P : Nat} (hr : r.Prime) (hr3 : 3 ≤ r)
    (hrle : r ≤ 2800)
    (hcheck : powMod ((1 + 4 * P) % r) ((r - 1) / 2) r = r - 1) :
    ∀ x, (x * (x + 1)) % r ≠ P % r := by
  intro x hx
  haveI : Fact r.Prime := ⟨hr⟩
  have hr1 : 1 ≤ r := by omega
  have hrlt : r - 1 < r := by omega
  have hodd : r % 2 = 1 := by
    have h2o := hr.eq_two_or_odd
    omega
  have he_lt : (r - 1) / 2 < 2 ^ 16 := by
    have h16 : (2 : Nat) ^ 16 = 65536 := by norm_num
    omega
  have hmodPow := powMod_spec ((1 + 4 * P) % r) ((r - 1) / 2) r he_lt
  have hdeq : (((1 + 4 * P) % r) ^ ((r - 1) / 2)) % r = r - 1 := by
    unfold Nat.ModEq at hmodPow
    rw [hcheck] at hmodPow
    rw [Nat.mod_eq_of_lt hrlt] at hmodPow
    exact hmodPow.symm
  have hdeq_Z : ((((1 + 4 * P) % r : Nat) : ZMod r) ^ ((r - 1) / 2)) = -1 := by
    have hnat : (((1 + 4 * P) % r) ^ ((r - 1) / 2)) % r = (r - 1) % r := by
      rw [hdeq, Nat.mod_eq_of_lt hrlt]
    have hcast := (ZMod.natCast_eq_natCast_iff' _ (r - 1) r).mpr hnat
    have hrm1 : ((r - 1 : Nat) : ZMod r) = -1 := by
      have hsub : ((r - 1 : Nat) : ZMod r) = (r : ZMod r) - 1 := by
        simpa using (Nat.cast_sub (R := ZMod r) hr1)
      rw [hsub]
      simp
    rw [← Nat.cast_pow]
    rw [hcast, hrm1]
  have hdcast : (((1 + 4 * P) % r : Nat) : ZMod r) = 1 + 4 * (P : ZMod r) := by
    have h : (((1 + 4 * P) % r : Nat) : ZMod r) = ((1 + 4 * P : Nat) : ZMod r) :=
      (ZMod.natCast_eq_natCast_iff' _ _ r).mpr (by simp)
    simpa [Nat.cast_add, Nat.cast_mul] using h
  have hxZ : (x : ZMod r) * ((x : ZMod r) + 1) = (P : ZMod r) := by
    have hcast := (ZMod.natCast_eq_natCast_iff' (x * (x + 1)) P r).mpr hx
    simpa [Nat.cast_mul, Nat.cast_add] using hcast
  have hy2 : (2 * (x : ZMod r) + 1) ^ 2 = (((1 + 4 * P) % r : Nat) : ZMod r) := by
    rw [hdcast]
    calc (2 * (x : ZMod r) + 1) ^ 2
        = 4 * ((x : ZMod r) * ((x : ZMod r) + 1)) + 1 := by ring
      _ = 4 * (P : ZMod r) + 1 := by rw [hxZ]
      _ = 1 + 4 * (P : ZMod r) := by ring
  by_cases hy0 : (2 * (x : ZMod r) + 1) = 0
  · have hd0 : (((1 + 4 * P) % r : Nat) : ZMod r) = 0 := by
      rw [← hy2, hy0]
      ring
    have hz : (0 : ZMod r) = -1 := by
      have h := hdeq_Z
      rw [hd0] at h
      rw [zero_pow (by omega : (r - 1) / 2 ≠ 0)] at h
      exact h
    have h1z : (1 : ZMod r) = 0 := by
      have h := congrArg (fun t : ZMod r => t + 1) hz
      simpa using h
    have hdvd : r ∣ 1 := (ZMod.natCast_eq_zero_iff 1 r).mp (by simpa using h1z)
    have hle1 : r ≤ 1 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  · have hfermat : (2 * (x : ZMod r) + 1) ^ (r - 1) = 1 :=
      ZMod.pow_card_sub_one_eq_one (p := r) hy0
    have hrsub : r - 1 = 2 * ((r - 1) / 2) := by omega
    have hpow_eq : (2 * (x : ZMod r) + 1) ^ (r - 1) =
        ((((1 + 4 * P) % r : Nat) : ZMod r) ^ ((r - 1) / 2)) := by
      have h1e : (2 * (x : ZMod r) + 1) ^ (r - 1) =
          (2 * (x : ZMod r) + 1) ^ (2 * ((r - 1) / 2)) :=
        congrArg (fun n : Nat => (2 * (x : ZMod r) + 1) ^ n) hrsub
      rw [h1e, pow_mul, hy2]
    have h1m1 : (1 : ZMod r) = -1 := by
      calc (1 : ZMod r) = (2 * (x : ZMod r) + 1) ^ (r - 1) := hfermat.symm
        _ = ((((1 + 4 * P) % r : Nat) : ZMod r) ^ ((r - 1) / 2)) := hpow_eq
        _ = -1 := hdeq_Z
    have htwo : (2 : ZMod r) = 0 := by
      have h := congrArg (fun t : ZMod r => t + 1) h1m1
      have h' : (1 : ZMod r) + 1 = 0 := by simpa using h
      have h2eq : (2 : ZMod r) = 1 + 1 := by ring
      rw [h2eq]
      exact h'
    have hdvd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp htwo
    have hle2 : r ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega

set_option maxRecDepth 10000 in
lemma certOk : cert.all pairOk = true := by
  rfl

lemma covers_check : (List.range 2401).all covered = true := by
  decide +kernel

lemma exists_cert {p : Nat} (hlo : 1200 < p) (hhi : p ≤ 2400)
    (hprime : p.Prime) :
    ∃ r : Nat, (p, r) ∈ cert ∧ p < r ∧ r.Prime ∧ 3 ≤ r ∧ r ≤ 2800 ∧
      powMod ((1 + 4 * primProd p r) % r) ((r - 1) / 2) r = r - 1 := by
  have hfast : isPrimeFast p = true := (isPrimeFast_iff (by omega : p ≤ 2800)).mpr hprime
  have hcov := List.all_eq_true.mp covers_check p (by simp; omega)
  have hcov2 : cert.any (fun pr => pr.1 == p) = true := by
    simpa [covered, hlo, hhi, hfast] using hcov
  rw [List.any_eq_true] at hcov2
  rcases hcov2 with ⟨pr, hmem, hbeq⟩
  rcases pr with ⟨q, r⟩
  simp only at hbeq hmem
  have hqp : q = p := by simpa using hbeq
  have hmem' : (p, r) ∈ cert := by rw [← hqp]; exact hmem
  have hok := List.all_eq_true.mp certOk (p, r) hmem'
  simp only [pairOk] at hok
  rw [Bool.and_eq_true] at hok
  rcases hok with ⟨hltb, hok1⟩
  rw [Bool.and_eq_true] at hok1
  rcases hok1 with ⟨hleb, hok2⟩
  rw [Bool.and_eq_true] at hok2
  rcases hok2 with ⟨hfastb, hok3⟩
  rw [Bool.and_eq_true] at hok3
  rcases hok3 with ⟨hmodb, hchk⟩
  have hlt : p < r := of_decide_eq_true hltb
  have hle2800 : r ≤ 2800 := of_decide_eq_true hleb
  have hrprime : r.Prime := (isPrimeFast_iff hle2800).mp hfastb
  have _hodd : r % 2 = 1 := of_decide_eq_true hmodb
  have hcheck : powMod ((1 + 4 * primProd p r) % r) ((r - 1) / 2) r = r - 1 := by
    simpa using hchk
  have hr3 : 3 ≤ r := by omega
  exact ⟨r, hmem', hlt, hrprime, hr3, hle2800, hcheck⟩

end Aux

theorem OMA.solution :
    OMA.R_oeis_a024206_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p m u v hlo hhi hprime h100 hdvd hu hpu huv hmin hprod
    huv2 h1 h2 h3 h4
  obtain ⟨r, hmem, hpr, hrprime, hr3, hrle, hcheck⟩ := Aux.exists_cert hlo hhi hprime
  have hrpos : 0 < r := by omega
  have hmod : (m * (m + 1)) % r = Aux.primProd p r % r := by
    simp [hprod, Aux.primProd_eq_primorial p r hhi]
  set x := m % r with hx
  have hxlt : x < r := Nat.mod_lt m hrpos
  have hmul : (m * (m + 1)) % r = (x * (x + 1)) % r := by
    have hr1 : 1 < r := by omega
    have h1 : (m * (m + 1)) % r = ((m % r) * ((m + 1) % r)) % r :=
      Nat.mul_mod m (m + 1) r
    have h2 : (m + 1) % r = (m % r + 1) % r := by
      rw [Nat.add_mod]
      simp [Nat.mod_eq_of_lt hr1]
    have h3 : ((m % r) * ((m % r + 1) % r)) % r =
        ((m % r) * (m % r + 1)) % r := Nat.mul_mod_mod (m % r) (m % r + 1) r
    rw [h1, h2, h3, hx]
  have heq : (x * (x + 1)) % r = Aux.primProd p r % r := by
    rw [← hmul, hmod]
  exact (Aux.legendre_no_solution hrprime hr3 hrle hcheck x) heq
