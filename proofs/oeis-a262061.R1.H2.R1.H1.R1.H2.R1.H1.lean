import OMAReductions.R_oeis_a262061_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
For 301 < n <= 602 the inequality p_(n+1)^n < p_n^(n+1) is decided directly.
A boolean trial-division test (primeTest) is proved equivalent to Nat.Prime, and one kernel
scan of the integers below 4442 reproduces the list of the 603 primes up to 4441.
A sorted-list counting argument turns that list into Nat.nth Nat.Prime (k-1) for 302 <= k <= 603,
and each of the 301 resulting integer inequalities is checked by kernel evaluation.
-/

namespace Aux

def pl : List ℕ := [
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37,
    41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
    97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
    157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
    227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
    283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359,
    367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
    439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
    509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593,
    599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
    661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743,
    751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827,
    829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911,
    919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997,
    1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069,
    1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163,
    1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249,
    1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321,
    1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439,
    1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511,
    1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601,
    1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693,
    1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783,
    1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877,
    1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987,
    1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069,
    2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143,
    2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267,
    2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347,
    2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423,
    2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543,
    2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657,
    2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713,
    2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801,
    2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903,
    2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011,
    3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119,
    3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221,
    3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323,
    3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413,
    3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527,
    3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607,
    3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697,
    3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797,
    3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907,
    3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003,
    4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093,
    4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211,
    4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283,
    4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409,
    4421, 4423, 4441]

/-- Trial-division primality test: no divisor from 2 to sqrt n. -/
def primeTest (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range' 2 (Nat.sqrt n - 1)).all (fun m => !(n % m == 0))

lemma mem_range'_two {m k : ℕ} : m ∈ List.range' 2 (k - 1) ↔ 2 ≤ m ∧ m ≤ k := by
  rw [List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro h
    exact ⟨m - 2, by omega, by omega⟩

lemma prime_of_primeTest {n : ℕ} (h : primeTest n = true) : Nat.Prime n := by
  unfold primeTest at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, hall⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun m m2 mle mdvd => ?_⟩
  have hmem : m ∈ List.range' 2 (Nat.sqrt n - 1) := mem_range'_two.mpr ⟨m2, by omega⟩
  have htrue := (List.all_eq_true).mp hall m hmem
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at htrue
  exact htrue (Nat.dvd_iff_mod_eq_zero.mp mdvd)

lemma primeTest_of_prime {n : ℕ} (h : Nat.Prime n) : primeTest n = true := by
  unfold primeTest
  rw [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨h.two_le, (List.all_eq_true).mpr fun m hm => ?_⟩
  obtain ⟨m2, mle⟩ := mem_range'_two.mp hm
  have hnd : ¬ m ∣ n := (Nat.prime_def_le_sqrt.mp h).2 m m2 mle
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
  exact fun hd => hnd (Nat.dvd_iff_mod_eq_zero.mpr hd)

lemma primeTest_eq_decide (n : ℕ) : primeTest n = decide (Nat.Prime n) := by
  by_cases h : Nat.Prime n
  · rw [decide_eq_true h, primeTest_of_prime h]
  · cases hb : primeTest n with
    | false => rw [decide_eq_false h]
    | true => exact absurd (prime_of_primeTest hb) h

lemma pl_eq : pl = (List.range 4442).filter primeTest := by
  decide +kernel

lemma pl_pairwise : pl.Pairwise (· < ·) := by
  rw [pl_eq]
  apply List.pairwise_of_forall_sublist
  intro a b hab
  exact List.pairwise_lt_range.forall_sublist (hab.trans List.filter_sublist)

lemma pl_len : pl.length = 603 := by
  decide +kernel

lemma filter_lt_length : ∀ (L : List ℕ) (k : ℕ) (hk : k < L.length),
    L.Pairwise (· < ·) → (L.filter (fun x => decide (x < L[k]))).length = k := by
  intro L
  induction L with
  | nil => intro k hk; simp at hk
  | cons a t ih =>
    intro k hk hpw
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero]
      have hnil : (a :: t).filter (fun x => decide (x < a)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro b hb
        rcases List.mem_cons.mp hb with h | h
        · subst h
          simp
        · have hab : a < b := (List.pairwise_cons.mp hpw).1 b h
          simp [Nat.not_lt.mpr hab.le]
      rw [hnil]
      simp
    | succ j =>
      have hje : j < t.length := by simpa using hk
      have hpwt : t.Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
      have ha : ∀ b ∈ t, a < b := (List.pairwise_cons.mp hpw).1
      have hgt : a < t[j] := ha _ (List.getElem_mem hje)
      simp only [List.getElem_cons_succ]
      have hfilt : (a :: t).filter (fun x => decide (x < t[j])) =
          a :: t.filter (fun x => decide (x < t[j])) := by
        simp [List.filter_cons, hgt]
      rw [hfilt, List.length_cons, ih j hje hpwt]

lemma filter_range_prime_eq {N : ℕ} {L : List ℕ} {f : ℕ → Bool}
    (hL : L = (List.range N).filter f)
    (hgood : ∀ x < N, f x = decide (Nat.Prime x))
    (e : ℕ) (he : e < N) :
    (List.range e).filter (fun x => decide (Nat.Prime x)) =
      L.filter (fun x => decide (x < e)) := by
  have hfilt : (List.range e).filter (fun x => decide (Nat.Prime x)) =
      (List.range e).filter f := by
    apply List.filter_congr
    intro x hx
    rw [List.mem_range] at hx
    exact (hgood x (lt_trans hx he)).symm
  rw [hfilt]
  have h1 : ((List.range N).filter f).filter (fun x => decide (x < e))
      = ((List.range N).filter (fun x => decide (x < e))).filter f :=
        List.filter_comm (fun x => decide (x < e)) f (List.range N)
  have h2 : (List.range N).filter (fun x => decide (x < e)) = List.range e := by
    rw [← List.Ico.zero_bot N, ← List.Ico.zero_bot e, List.Ico.filter_lt,
      Nat.min_eq_right (le_of_lt he)]
  have hL' : L.filter (fun x => decide (x < e))
      = ((List.range N).filter f).filter (fun x => decide (x < e)) := by
    rw [hL]
  rw [hL', h1, h2]

lemma nth_eq_getElem {N : ℕ} {L : List ℕ} {f : ℕ → Bool}
    (hL : L = (List.range N).filter f)
    (hgood : ∀ x < N, f x = decide (Nat.Prime x))
    (hpw : L.Pairwise (· < ·)) {k : ℕ} (hk : k < L.length) :
    Nat.nth Nat.Prime k = L[k] := by
  have hmemL : L[k] ∈ L := List.getElem_mem hk
  have hmem' : L[k] ∈ (List.range N).filter f := by
    rw [← hL]
    exact hmemL
  obtain ⟨hmemRange, hq⟩ := List.mem_filter.mp hmem'
  have hltN : L[k] < N := List.mem_range.mp hmemRange
  have hprime : Nat.Prime L[k] := by
    have hq' : decide (Nat.Prime L[k]) = true := by
      rw [← hgood L[k] hltN]
      exact hq
    exact of_decide_eq_true hq'
  have hcount : Nat.count Nat.Prime L[k] = k := by
    rw [Nat.count, List.countP_eq_length_filter]
    have hlen : ((List.range L[k]).filter (fun x => decide (Nat.Prime x))).length =
        (L.filter (fun x => decide (x < L[k]))).length := by
      rw [filter_range_prime_eq hL hgood L[k] hltN]
    rw [hlen]
    exact filter_lt_length L k hk hpw
  have hfinal : Nat.nth Nat.Prime (Nat.count Nat.Prime L[k]) = L[k] := Nat.nth_count hprime
  rwa [hcount] at hfinal

/-- The k-th entry of the prime list (0 for out-of-range indices). -/
def plget (k : ℕ) : ℕ := pl.getD k 0

lemma nth_eq_plget {k : ℕ} (hk : k < pl.length) :
    Nat.nth Nat.Prime k = plget k := by
  rw [nth_eq_getElem pl_eq (fun x _ => primeTest_eq_decide x) pl_pairwise hk]
  exact (List.getD_eq_getElem (l := pl) (d := 0) hk).symm

end Aux

theorem OMA.solution : OMA.R_oeis_a262061_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi
  have h1 : n - 1 < Aux.pl.length := by rw [Aux.pl_len]; omega
  have h2 : n < Aux.pl.length := by rw [Aux.pl_len]; omega
  have e1 : OMA.S_oeis_a262061.prime n = Aux.plget (n - 1) := by
    unfold OMA.S_oeis_a262061.prime
    exact Aux.nth_eq_plget h1
  have e2 : OMA.S_oeis_a262061.prime (n + 1) = Aux.plget n := by
    unfold OMA.S_oeis_a262061.prime
    rw [Nat.add_sub_cancel]
    exact Aux.nth_eq_plget h2
  rw [e1, e2]
  interval_cases n <;> decide +kernel
