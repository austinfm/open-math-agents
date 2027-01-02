import OMAReductions.R_oeis_a375552_R1_H1_R1_H1_R1_H2_R1

-- Parts of this file are adapted from proofs/oeis-a375552.R1.H1.R1.H1.R1.H1.lean
-- by @Falcury: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a375552.R1.H1.R1.H1.R1.H1.lean

/-!
Proof of `oeis-a375552.R1.H1.R1.H1.R1.H2.R1.H1` by certifying the first 601 primes
`p_0, ..., p_600` (proving `Nat.nth Nat.Prime n = P n` for `n ≤ 600`) together with
verified prime witnesses `q` such that `cat (p_n + q) q` is prime for `301 ≤ n ≤ 600`.
-/

namespace Aux

open OMA.S_oeis_a375552

private def noDivRange (n lo : ℕ) : ℕ → Bool
  | 0 => decide (n = 2 * lo + 3 ∨ n % (2 * lo + 3) ≠ 0)
  | d + 1 => noDivRange n lo d && noDivRange n (lo + 2 ^ d) d

private theorem noDivRange_sound (n : ℕ) :
    ∀ d lo, noDivRange n lo d = true → ∀ j, lo ≤ j → j < lo + 2 ^ d →
      n = 2 * j + 3 ∨ n % (2 * j + 3) ≠ 0
  | 0, lo, h, j, hlo, hhi => by
      have : j = lo := by omega
      subst this
      exact of_decide_eq_true h
  | d + 1, lo, h, j, hlo, hhi => by
      simp only [noDivRange, Bool.and_eq_true] at h
      by_cases hmid : j < lo + 2 ^ d
      · exact noDivRange_sound n d lo h.1 j hlo hmid
      · exact noDivRange_sound n d (lo + 2 ^ d) h.2 j (by omega) (by rw [Nat.pow_succ] at hhi; omega)

private theorem noDivRange_complete (n : ℕ) (hp : n.Prime) :
    ∀ d lo, noDivRange n lo d = true
  | 0, lo => by
      simp only [noDivRange, decide_eq_true_eq]
      by_cases heq : n = 2 * lo + 3
      · exact Or.inl heq
      · right
        intro hmod
        have hdvd : (2 * lo + 3) ∣ n := Nat.dvd_iff_mod_eq_zero.mpr hmod
        rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hs <;> omega
  | d + 1, lo => by
      simp only [noDivRange, Bool.and_eq_true]
      exact ⟨noDivRange_complete n hp d lo, noDivRange_complete n hp d (lo + 2 ^ d)⟩

private theorem prime_of_noDivRange (n d : ℕ)
    (hgt : 2 < n) (hodd : n % 2 ≠ 0)
    (hlt : n < (2 * 2 ^ d + 3) ^ 2)
    (hnd : noDivRange n 0 d = true) : n.Prime := by
  by_contra hnp
  have hmf_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hmf_two : 2 ≤ n.minFac := hmf_prime.two_le
  have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmf_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hmf_lt_n : n.minFac < n := by nlinarith
  have hmf_lt : n.minFac < 2 * 2 ^ d + 3 := by
    by_contra hge
    have hge' : 2 * 2 ^ d + 3 ≤ n.minFac := by omega
    have hsq : (2 * 2 ^ d + 3) ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left hge' 2
    omega
  have hmf_odd : n.minFac % 2 = 1 := by
    by_contra hev
    have h2 : 2 ∣ n.minFac := by omega
    have h2n : 2 ∣ n := dvd_trans h2 hmf_dvd
    omega
  have hmf_ge3 : 3 ≤ n.minFac := by omega
  set j := (n.minFac - 3) / 2
  have hj_lt : j < 0 + 2 ^ d := by omega
  have hj_eq : 2 * j + 3 = n.minFac := by omega
  have hndj := noDivRange_sound n d 0 hnd j (Nat.zero_le j) hj_lt
  rw [hj_eq] at hndj
  rcases hndj with hne | hmod
  · omega
  · exact hmod (Nat.dvd_iff_mod_eq_zero.mp hmf_dvd)

private def isPrime2000 (n : ℕ) : Bool :=
  n == 2 || (decide (2 < n) && decide (n < 4489) && decide (n % 2 ≠ 0) && noDivRange n 0 5)

private theorem isPrime2000_sound (n : ℕ) (h : isPrime2000 n = true) : n.Prime := by
  simp only [isPrime2000, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | ⟨⟨⟨hgt, hlt⟩, hodd⟩, hnd⟩
  · exact Nat.prime_two
  · exact prime_of_noDivRange n 5 hgt hodd (by omega) hnd

private theorem isPrime2000_complete (n : ℕ) (hlt : n < 4489) (hp : n.Prime) :
    isPrime2000 n = true := by
  simp only [isPrime2000, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
  by_cases h2 : n = 2
  · exact Or.inl h2
  · right
    have hgt : 2 < n := by have := hp.two_le; omega
    have hodd : n % 2 ≠ 0 := by
      intro hev
      have hdvd : 2 ∣ n := Nat.dvd_iff_mod_eq_zero.mpr hev
      rcases hp.eq_one_or_self_of_dvd 2 hdvd with h1 | hs <;> omega
    exact ⟨⟨⟨hgt, hlt⟩, hodd⟩, noDivRange_complete n hp 5 0⟩

private def isOddPrimeBig (n : ℕ) : Bool :=
  if n ≤ 2 || n % 2 == 0 then false
  else if n < 16641 then noDivRange n 0 6
  else if n < 66049 then noDivRange n 0 7
  else if n < 263169 then noDivRange n 0 8
  else if n < 1050625 then noDivRange n 0 9
  else if n < 4206601 then noDivRange n 0 10
  else if n < 16801801 then noDivRange n 0 11
  else false

private theorem isOddPrimeBig_prime (n : ℕ) (h : isOddPrimeBig n = true) : n.Prime := by
  unfold isOddPrimeBig at h
  split at h
  · simp at h
  next hbase =>
    have hgt : 2 < n := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or] at hbase; omega
    have hodd : n % 2 ≠ 0 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or] at hbase; exact hbase.2
    split at h
    · exact prime_of_noDivRange n 6 hgt hodd (by omega) h
    split at h
    · exact prime_of_noDivRange n 7 hgt hodd (by omega) h
    split at h
    · exact prime_of_noDivRange n 8 hgt hodd (by omega) h
    split at h
    · exact prime_of_noDivRange n 9 hgt hodd (by omega) h
    split at h
    · exact prime_of_noDivRange n 10 hgt hodd (by omega) h
    split at h
    · exact prime_of_noDivRange n 11 hgt hodd (by omega) h
    · simp at h

private def pow10Digits (y : ℕ) : ℕ :=
  if y < 10 then 10
  else if y < 100 then 100
  else 1000

private theorem pow10Digits_eq (y : ℕ) (hy1 : 1 ≤ y) (hy2 : y < 1000) :
    10 ^ (Nat.digits 10 y).length = pow10Digits y := by
  unfold pow10Digits
  by_cases h1 : y < 10
  · simp only [h1, ↓reduceIte]
    rw [Nat.digits_def' (by omega) (by omega)]
    have h0 : y / 10 = 0 := by omega
    rw [h0]; simp
  · simp only [h1, ↓reduceIte]
    by_cases h2 : y < 100
    · simp only [h2, ↓reduceIte]
      rw [Nat.digits_def' (by omega) (by omega)]
      rw [Nat.digits_def' (by omega) (by omega)]
      have h0 : y / 10 / 10 = 0 := by omega
      rw [h0]; simp
    · simp only [h2, ↓reduceIte]
      rw [Nat.digits_def' (by omega) (by omega)]
      rw [Nat.digits_def' (by omega) (by omega)]
      rw [Nat.digits_def' (by omega) (by omega)]
      have h0 : y / 10 / 10 / 10 = 0 := by omega
      rw [h0]; simp

private def w0 : Array (ℕ × ℕ) := #[(2, 3), (3, 7), (5, 3), (7, 3), (11, 19), (13, 3), (17, 31), (19, 3), (23, 3), (29, 7), (31, 11), (37, 17), (41, 3), (43, 3), (47, 3), (53, 3), (59, 13), (61, 3), (67, 29), (71, 3), (73, 23), (79, 3), (83, 3), (89, 7), (97, 41), (101, 7), (103, 3), (107, 3), (109, 3), (113, 3), (127, 3), (131, 31), (137, 7), (139, 3), (149, 3), (151, 3), (157, 11), (163, 3), (167, 7), (173, 19), (179, 3), (181, 11), (191, 7), (193, 11), (197, 3), (199, 11), (211, 3), (223, 23), (227, 7), (229, 47), (233, 19), (239, 3), (241, 23), (251, 3), (257, 7), (263, 3), (269, 7), (271, 11), (277, 3), (281, 3), (283, 11), (293, 3), (307, 23), (311, 7), (313, 3), (317, 3), (331, 3), (337, 29), (347, 7), (349, 11), (353, 7), (359, 3), (367, 11), (373, 23), (379, 3), (383, 3), (389, 3), (397, 3), (401, 13), (409, 23)]
private def w1 : Array (ℕ × ℕ) := #[(419, 139), (421, 3), (431, 61), (433, 3), (439, 3), (443, 3), (449, 3), (457, 3), (461, 3), (463, 3), (467, 3), (479, 31), (487, 3), (491, 3), (499, 3), (503, 7), (509, 7), (521, 37), (523, 11), (541, 3), (547, 3), (557, 7), (563, 37), (569, 37), (571, 3), (577, 17), (587, 3), (593, 7), (599, 7), (601, 3), (607, 17), (613, 3), (617, 3), (619, 17), (631, 3), (641, 13), (643, 53), (647, 7), (653, 3), (659, 13), (661, 11), (673, 3), (677, 3), (683, 3), (691, 47), (701, 3), (709, 17), (719, 19), (727, 29), (733, 11), (739, 11), (743, 7), (751, 41), (757, 3), (761, 3), (769, 3), (773, 67), (787, 11), (797, 13), (809, 3), (811, 23), (821, 3), (823, 3), (827, 31), (829, 11), (839, 3), (853, 3), (857, 7), (859, 3), (863, 3), (877, 3), (881, 7), (883, 3), (887, 19), (907, 3), (911, 7), (919, 59), (929, 3), (937, 3), (941, 13)]
private def w2 : Array (ℕ × ℕ) := #[(947, 7), (953, 43), (967, 23), (971, 3), (977, 3), (983, 7), (991, 89), (997, 11), (1009, 59), (1013, 3), (1019, 3), (1021, 3), (1031, 3), (1033, 41), (1039, 41), (1049, 7), (1051, 47), (1061, 7), (1063, 3), (1069, 3), (1087, 3), (1091, 7), (1093, 23), (1097, 3), (1103, 43), (1109, 13), (1117, 17), (1123, 59), (1129, 17), (1151, 7), (1153, 11), (1163, 19), (1171, 3), (1181, 7), (1187, 3), (1193, 7), (1201, 3), (1213, 3), (1217, 3), (1223, 3), (1229, 3), (1231, 3), (1237, 23), (1249, 11), (1259, 19), (1277, 37), (1279, 3), (1283, 7), (1289, 3), (1291, 11), (1297, 3), (1301, 3), (1303, 3), (1307, 3), (1319, 7), (1321, 29), (1327, 11), (1361, 7), (1367, 31), (1373, 3), (1381, 23), (1399, 23), (1409, 31), (1423, 47), (1427, 3), (1429, 3), (1433, 7), (1439, 3), (1447, 3), (1451, 3), (1453, 3), (1459, 11), (1471, 17), (1481, 3), (1483, 11), (1487, 7), (1489, 3), (1493, 61), (1499, 13), (1511, 7)]
private def w3 : Array (ℕ × ℕ) := #[(1523, 3), (1531, 11), (1543, 23), (1549, 11), (1553, 7), (1559, 7), (1567, 23), (1571, 7), (1579, 3), (1583, 7), (1597, 29), (1601, 7), (1607, 3), (1609, 11), (1613, 31), (1619, 3), (1621, 11), (1627, 11), (1637, 7), (1657, 3), (1663, 41), (1667, 3), (1669, 17), (1693, 3), (1697, 7), (1699, 17), (1709, 3), (1721, 19), (1723, 17), (1733, 13), (1741, 3), (1747, 11), (1753, 23), (1759, 3), (1777, 23), (1783, 3), (1787, 3), (1789, 3), (1801, 3), (1811, 3), (1823, 7), (1831, 11), (1847, 3), (1861, 11), (1867, 17), (1871, 3), (1873, 17), (1877, 3), (1879, 11), (1889, 37), (1901, 7), (1907, 13), (1913, 3), (1931, 7), (1933, 41), (1949, 31), (1951, 3), (1973, 3), (1979, 7), (1987, 11), (1993, 3), (1997, 7), (1999, 3), (2003, 3), (2011, 3), (2017, 17), (2027, 7), (2029, 3), (2039, 13), (2053, 3), (2063, 3), (2069, 13), (2081, 7), (2083, 29), (2087, 3), (2089, 11), (2099, 3), (2111, 3), (2113, 3), (2129, 3)]
private def w4 : Array (ℕ × ℕ) := #[(2131, 11), (2137, 11), (2141, 7), (2143, 29), (2153, 3), (2161, 23), (2179, 41), (2203, 3), (2207, 7), (2213, 13), (2221, 11), (2237, 7), (2239, 47), (2243, 13), (2251, 3), (2267, 13), (2269, 17), (2273, 7), (2281, 47), (2287, 59), (2293, 3), (2297, 3), (2309, 7), (2311, 3), (2333, 13), (2339, 103), (2341, 11), (2347, 11), (2351, 19), (2357, 3), (2371, 3), (2377, 17), (2381, 7), (2383, 17), (2389, 11), (2393, 7), (2399, 3), (2411, 13), (2417, 3), (2423, 13), (2437, 17), (2441, 3), (2447, 7), (2459, 3), (2467, 11), (2473, 3), (2477, 7), (2503, 17), (2521, 3), (2531, 3), (2539, 3), (2543, 3), (2549, 3), (2551, 11), (2557, 3), (2579, 7), (2591, 3), (2593, 11), (2609, 19), (2617, 3), (2621, 31), (2633, 7), (2647, 17), (2657, 7), (2659, 53), (2663, 13), (2671, 11), (2677, 11), (2683, 3), (2687, 3), (2689, 29), (2693, 43), (2699, 7), (2707, 3), (2711, 3), (2713, 11), (2719, 17), (2729, 7), (2731, 17), (2741, 7)]
private def w5 : Array (ℕ × ℕ) := #[(2749, 11), (2753, 109), (2767, 23), (2777, 3), (2789, 7), (2791, 3), (2797, 11), (2801, 7), (2803, 83), (2819, 31), (2833, 53), (2837, 3), (2843, 3), (2851, 41), (2857, 3), (2861, 3), (2879, 7), (2887, 41), (2897, 13), (2903, 3), (2909, 3), (2917, 23), (2927, 3), (2939, 3), (2953, 23), (2957, 43), (2963, 3), (2969, 3), (2971, 11), (2999, 73), (3001, 11), (3011, 7), (3019, 3), (3023, 7), (3037, 3), (3041, 13), (3049, 11), (3061, 3), (3067, 3), (3079, 11), (3083, 43), (3089, 19), (3109, 3), (3119, 3), (3121, 11), (3137, 13), (3163, 3), (3167, 31), (3169, 3), (3181, 11), (3187, 11), (3191, 43), (3203, 3), (3209, 13), (3217, 3), (3221, 13), (3229, 3), (3251, 7), (3253, 3), (3257, 3), (3259, 11), (3271, 41), (3299, 3), (3301, 29), (3307, 17), (3313, 11), (3319, 3), (3323, 43), (3329, 31), (3331, 3), (3343, 11), (3347, 3), (3359, 3), (3361, 17), (3371, 13), (3373, 11), (3389, 3), (3391, 11), (3407, 7), (3413, 19)]
private def w6 : Array (ℕ × ℕ) := #[(3433, 17), (3449, 31), (3457, 3), (3461, 7), (3463, 11), (3467, 3), (3469, 11), (3491, 37), (3499, 3), (3511, 17), (3517, 23), (3527, 19), (3529, 3), (3533, 3), (3539, 3), (3541, 11), (3547, 11), (3557, 3), (3559, 23), (3571, 41), (3581, 43), (3583, 3), (3593, 3), (3607, 53), (3613, 17), (3617, 19), (3623, 3), (3631, 3), (3637, 41), (3643, 11), (3659, 19), (3671, 7), (3673, 11), (3677, 7), (3691, 3), (3697, 3), (3701, 7), (3709, 3), (3719, 3), (3727, 41), (3733, 3), (3739, 3), (3761, 3), (3767, 7), (3769, 11), (3779, 37), (3793, 3), (3797, 7), (3803, 97), (3821, 7), (3823, 17), (3833, 31), (3847, 11), (3851, 3), (3853, 11), (3863, 7), (3877, 3), (3881, 31), (3889, 3), (3907, 3), (3911, 37), (3917, 13), (3919, 23), (3923, 31), (3929, 3), (3931, 3), (3943, 23), (3947, 3), (3967, 3), (3989, 43), (4001, 7), (4003, 3), (4007, 31), (4013, 3), (4019, 79), (4021, 17), (4027, 59), (4049, 37), (4051, 3), (4057, 11)]
private def w7 : Array (ℕ × ℕ) := #[(4073, 3), (4079, 3), (4091, 13), (4093, 11), (4099, 3), (4111, 3), (4127, 13), (4129, 101), (4133, 37), (4139, 7), (4153, 17), (4157, 3), (4159, 17), (4177, 11), (4201, 3), (4211, 7), (4217, 13), (4219, 3), (4229, 3), (4231, 17), (4241, 3), (4243, 3), (4253, 43), (4259, 7), (4261, 3), (4271, 3), (4273, 11), (4283, 3), (4289, 3), (4297, 3), (4327, 41), (4337, 3), (4339, 53), (4349, 19), (4357, 11), (4363, 17), (4373, 31), (4391, 3), (4397, 19), (4409, 3), (4421, 13)]

private def getPair (n : ℕ) : ℕ × ℕ :=
  if n < 80 then w0.getD n (0, 0)
  else if n < 160 then w1.getD (n - 80) (0, 0)
  else if n < 240 then w2.getD (n - 160) (0, 0)
  else if n < 320 then w3.getD (n - 240) (0, 0)
  else if n < 400 then w4.getD (n - 320) (0, 0)
  else if n < 480 then w5.getD (n - 400) (0, 0)
  else if n < 560 then w6.getD (n - 480) (0, 0)
  else w7.getD (n - 560) (0, 0)

private def P (n : ℕ) : ℕ := (getPair n).1
private def Q (n : ℕ) : ℕ := (getPair n).2

private def noPrimeInGap (a : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => !isPrime2000 (a + 1 + k) && noPrimeInGap a k

private theorem noPrimeInGap_sound (a : ℕ) :
    ∀ len, noPrimeInGap a len = true → ∀ x, a < x → x ≤ a + len → x < 4489 → ¬ x.Prime
  | 0, _, x, h1, h2, _ => by omega
  | len + 1, h, x, h1, h2, hlt => by
      simp only [noPrimeInGap, Bool.and_eq_true, Bool.not_eq_true'] at h
      by_cases hx : x = a + 1 + len
      · subst hx
        intro hp
        have := isPrime2000_complete (a + 1 + len) hlt hp
        rw [h.1] at this; simp at this
      · exact noPrimeInGap_sound a len h.2 x h1 (by omega) hlt

private def checkStep (n : ℕ) : Bool :=
  if 600 < n then true
  else
    let p := P n
    let q := Q n
    let gapOk :=
      if n < 600 then
        let pnext := P (n + 1)
        decide (p < pnext ∧ pnext < 4489) && noPrimeInGap p (pnext - p - 1)
      else true
    isPrime2000 p && isPrime2000 q && decide (1 ≤ q ∧ q < 1000) &&
    isOddPrimeBig ((p + q) * pow10Digits q + q) && gapOk

private def checkRange (lo : ℕ) : ℕ → Bool
  | 0 => checkStep lo
  | d + 1 => checkRange lo d && checkRange (lo + 2 ^ d) d

private theorem checkRange_sound :
    ∀ d lo, checkRange lo d = true → ∀ n, lo ≤ n → n < lo + 2 ^ d → checkStep n = true
  | 0, lo, h, n, hlo, hhi => by
      have : n = lo := by omega
      subst this; exact h
  | d + 1, lo, h, n, hlo, hhi => by
      simp only [checkRange, Bool.and_eq_true] at h
      by_cases hmid : n < lo + 2 ^ d
      · exact checkRange_sound d lo h.1 n hlo hmid
      · exact checkRange_sound d (lo + 2 ^ d) h.2 n (by omega) (by rw [Nat.pow_succ] at hhi; omega)

private theorem chk0 : checkRange 0 7 = true := by decide +kernel
private theorem chk1 : checkRange 128 7 = true := by decide +kernel
private theorem chk2 : checkRange 256 7 = true := by decide +kernel
private theorem chk3 : checkRange 384 7 = true := by decide +kernel
private theorem chk4 : checkRange 512 7 = true := by decide +kernel

private theorem checkStep_true (n : ℕ) (hn : n ≤ 600) : checkStep n = true := by
  by_cases h0 : n < 128
  · exact checkRange_sound 7 0 chk0 n (Nat.zero_le n) h0
  by_cases h1 : n < 256
  · exact checkRange_sound 7 128 chk1 n (by omega) (by omega)
  by_cases h2 : n < 384
  · exact checkRange_sound 7 256 chk2 n (by omega) (by omega)
  by_cases h3 : n < 512
  · exact checkRange_sound 7 384 chk3 n (by omega) (by omega)
  exact checkRange_sound 7 512 chk4 n (by omega) (by omega)

private theorem P_prime (n : ℕ) (hn : n ≤ 600) : (P n).Prime := by
  have hc := checkStep_true n hn
  have hnot : ¬ 600 < n := by omega
  simp only [checkStep, hnot, ↓reduceIte, Bool.and_eq_true] at hc
  exact isPrime2000_sound _ hc.1.1.1.1

private theorem count_eq_between (a b : ℕ) (hab : a < b)
    (ha : a.Prime) (hgap : ∀ x, a < x → x < b → ¬ x.Prime) :
    Nat.count Nat.Prime b = Nat.count Nat.Prime a + 1 := by
  have hstep : ∀ k, Nat.count Nat.Prime (a + 1 + k) =
      if a + 1 + k ≤ b then Nat.count Nat.Prime a + 1 else Nat.count Nat.Prime (a + 1 + k) := by
    intro k
    induction k with
    | zero =>
        split
        · rw [Nat.count_succ, if_pos ha]
        · rfl
    | succ k ih =>
        split
        next hle =>
          have hle' : a + 1 + k ≤ b := by omega
          rw [if_pos hle'] at ih
          have hnp : ¬ (a + 1 + k).Prime := hgap (a + 1 + k) (by omega) (by omega)
          rw [show a + 1 + (k + 1) = (a + 1 + k) + 1 by omega, Nat.count_succ, if_neg hnp, ih]
        · rfl
  have := hstep (b - a - 1)
  have h1 : a + 1 + (b - a - 1) = b := by omega
  rw [h1, if_pos (le_refl b)] at this
  exact this

private theorem count_P : ∀ n, n ≤ 600 → Nat.count Nat.Prime (P n) = n
  | 0, _ => by
      change Nat.count Nat.Prime 2 = 0
      decide
  | n + 1, hn => by
      have ih := count_P n (by omega)
      have hc := checkStep_true n (by omega)
      have hnot : ¬ 600 < n := by omega
      have hlt600 : n < 600 := by omega
      simp only [checkStep, hnot, hlt600, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases hc.2 with ⟨⟨hplt, hpbnd⟩, hngap⟩
      have hgap : ∀ x, P n < x → x < P (n + 1) → ¬ x.Prime := by
        intro x hx1 hx2
        exact noPrimeInGap_sound (P n) (P (n + 1) - P n - 1) hngap x hx1 (by omega) (by omega)
      rw [count_eq_between (P n) (P (n + 1)) hplt (P_prime n (by omega)) hgap, ih]

private theorem nth_prime_eq_P (n : ℕ) (hn : n ≤ 600) :
    Nat.nth Nat.Prime n = P n := by
  have h := Nat.nth_count (P_prime n hn)
  rwa [count_P n hn] at h

end Aux

theorem OMA.solution : OMA.R_oeis_a375552_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hn
  have hc := Aux.checkStep_true n hn
  have hnot : ¬ 600 < n := by omega
  simp only [Aux.checkStep, hnot, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc.1 with ⟨⟨⟨_, hq_p⟩, ⟨hq1, hq2⟩⟩, hcat_p⟩
  refine ⟨Aux.Q n, Aux.isPrime2000_sound _ hq_p, ?_⟩
  rw [Aux.nth_prime_eq_P n hn]
  unfold OMA.S_oeis_a375552.cat
  rw [Aux.pow10Digits_eq _ hq1 hq2]
  exact Aux.isOddPrimeBig_prime _ hcat_p
