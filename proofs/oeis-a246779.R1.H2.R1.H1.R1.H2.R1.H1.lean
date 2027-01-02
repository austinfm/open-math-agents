import OMAReductions.R_oeis_a246779_R1_H2_R1_H1_R1_H2_R1

/-!
Here `302 < k ≤ 604`, `prime (k + 1) = prime k + 2` and
`e k := floor (prime k) ^ (1 + 1 / k) - prime k > 42`, and we must find a twin index `j < k`
with `e k ≤ e j + 1`.

The proof is one finite computation, kept out of the elaborator:
* `PL` is the literal list of the 690 primes below `5184`. The kernel checks that its elements
  pass the trial-division test `isPB` (`sigma m = m + 1` by trial division by the primes up to
  `71`; valid below `72 ^ 2 = 5184`), that `PL` is strictly increasing of length `690` (by a
  linear scan), and that exactly 690 numbers below `5184` pass `isPB`. So `PL` is that whole
  list, and `PV i = prime i` for `1 ≤ i ≤ 690` follows from the count of primes below `PV i`.
* `EXL` / `JSL` hold `e k` for `302 ≤ k ≤ 604` (via the two integer inequalities
  `(p + e) ^ k ≤ p ^ (k + 1) < (p + e + 1) ^ k`, which pin `floor (p ^ (1 + 1 / k)) = p + e`)
  and, for the 55 twin indices with `e k > 42`, the previous twin index `j`, which always has
  `e j ≥ e k - 1`. Two kernel checks verify the inequalities and the case data.
-/

namespace Aux
open OMA.S_oeis_a246779

open ArithmeticFunction

/-- Strip the prime `p` from `m` (with fuel); returns the cofactor and `sigma (p ^ k)`. -/
def strip (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, m => (m, 1)
  | f + 1, m =>
    if m % p = 0 then ((strip p f (m / p)).1, 1 + p * (strip p f (m / p)).2)
    else (m, 1)

/-- `sigma` by trial division over a list of primes. -/
def sg : List ℕ → ℕ → ℕ
  | [], m => if m = 1 then 1 else m + 1
  | p :: ps, m => (strip p 13 m).2 * sg ps (strip p 13 m).1

/-- The primes up to `71`. -/
def P71 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]

lemma P71_prime : ∀ p ∈ P71, p.Prime := by decide

lemma P71_cover : ∀ q, q < 72 → q.Prime → q ∈ P71 := by decide

lemma sigma_pow_succ {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sigma 1 (p ^ (k + 1)) = 1 + p * sigma 1 (p ^ k) := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, pow_succ]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  have h := sigma_pow_succ hp 0
  simp only [zero_add, pow_one, pow_zero] at h
  rw [h, show sigma 1 1 = 1 from isMultiplicative_sigma.map_one]; ring

lemma strip_spec {p : ℕ} (hp : p.Prime) : ∀ (f m : ℕ), 0 < m → m < 2 ^ f →
    ∃ k, m = p ^ k * (strip p f m).1 ∧ (strip p f m).2 = sigma 1 (p ^ k) ∧
      ¬ p ∣ (strip p f m).1 ∧ 0 < (strip p f m).1
  | 0, m, hm, hlt => by simp at hlt; omega
  | f + 1, m, hm, hlt => by
    by_cases hd : m % p = 0
    · have hdvd : p ∣ m := Nat.dvd_of_mod_eq_zero hd
      have h2 := hp.two_le
      have hq : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm hdvd) hp.pos
      have hmeq : m = p * (m / p) := (Nat.mul_div_cancel' hdvd).symm
      have h3 : 2 * (m / p) ≤ m := by
        calc 2 * (m / p) ≤ p * (m / p) := Nat.mul_le_mul_right _ h2
          _ = m := Nat.mul_div_cancel' hdvd
      have hlt' : m / p < 2 ^ f := by rw [pow_succ] at hlt; omega
      obtain ⟨k, hk1, hk2, hk3, hk4⟩ := strip_spec hp f (m / p) hq hlt'
      simp only [strip, if_pos hd]
      generalize strip p f (m / p) = r at hk1 hk2 hk3 hk4 ⊢
      refine ⟨k + 1, ?_, ?_, hk3, hk4⟩
      · rw [hmeq, hk1]; ring
      · rw [hk2, sigma_pow_succ hp]
    · simp only [strip, if_neg hd]
      refine ⟨0, by simp, by simp, fun h => hd (Nat.mod_eq_zero_of_dvd h), hm⟩

lemma sg_spec : ∀ (L : List ℕ) (m : ℕ), (∀ p ∈ L, p.Prime) → 0 < m → m < 5184 →
    (∀ q, q.Prime → q ∣ m → q ∈ L ∨ 72 ≤ q) → sg L m = sigma 1 m
  | [], m, _, hm, hlt, hcov => by
    simp only [sg]
    by_cases h1 : m = 1
    · subst h1; simp
    · rw [if_neg h1]
      have hpm : m.Prime := by
        by_contra hnp
        have hmf : m.minFac.Prime := Nat.minFac_prime h1
        have h72 := (hcov _ hmf (Nat.minFac_dvd m)).resolve_left (by simp)
        have hsq := Nat.minFac_sq_le_self hm hnp
        nlinarith
      exact (sigma_prime hpm).symm
  | p :: ps, m, hL, hm, hlt, hcov => by
    have hp : p.Prime := hL p (by simp)
    obtain ⟨k, hk1, hk2, hk3, hk4⟩ := strip_spec hp 13 m hm (by norm_num; omega)
    simp only [sg]
    generalize strip p 13 m = r at hk1 hk2 hk3 hk4 ⊢
    have hr_dvd : r.1 ∣ m := ⟨p ^ k, by rw [hk1]; ring⟩
    have hrle : r.1 ≤ m := Nat.le_of_dvd hm hr_dvd
    have ih := sg_spec ps r.1 (fun q hq => hL q (by simp [hq])) hk4 (by omega)
      (fun q hq hqd => by
        rcases hcov q hq (dvd_trans hqd hr_dvd) with h | h
        · rcases List.mem_cons.mp h with rfl | h
          · exact absurd hqd hk3
          · exact Or.inl h
        · exact Or.inr h)
    rw [ih, hk2]
    conv_rhs => rw [hk1]
    exact (isMultiplicative_sigma.map_mul_of_coprime
      (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 hk3))).symm

lemma sgP_eq {m : ℕ} (hm : 0 < m) (hlt : m < 5184) : sg P71 m = sigma 1 m :=
  sg_spec P71 m P71_prime hm hlt fun q hq _ => by
    by_cases h : q < 72
    · exact Or.inl (P71_cover q h hq)
    · exact Or.inr (by omega)

lemma prime_of_sigma {m : ℕ} (hm : 2 ≤ m) (h : sigma 1 m = m + 1) : m.Prime := by
  rw [← Nat.sum_properDivisors_eq_one_iff_prime]
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  omega

/-- Fast primality below `72 ^ 2`. -/
def isPB (x : ℕ) : Bool := decide (2 ≤ x) && sg P71 x == x + 1

lemma isPB_iff {x : ℕ} (hx : x < 5184) : isPB x = true ↔ x.Prime := by
  simp only [isPB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨h2, h⟩
    rw [sgP_eq (by omega) hx] at h
    exact prime_of_sigma h2 h
  · intro hp
    exact ⟨hp.two_le, by rw [sgP_eq hp.pos hx, sigma_prime hp]⟩

/-- The primes below `5184`. -/
def PL : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,
   131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,
   263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,
   409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,
   569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,
   719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,
   881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,
   1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,
   1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,
   1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,
   1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,
   1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,
   1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,
   1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,
   2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,
   2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,
   2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,
   2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,
   2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,
   2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,
   2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,
   3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,
   3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,
   3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,
   3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,
   3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,
   3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,
   4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,
   4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,
   4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,
   4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,
   4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,
   4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,
   4993,4999,5003,5009,5011,5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,
   5153,5167,5171,5179]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
lemma PL_all : PL.all isPB = true := by decide +kernel

set_option maxRecDepth 200000 in
lemma PL_lt : PL.all (fun x => decide (x < 5184)) = true := by decide

set_option maxRecDepth 200000 in
lemma PL_len : PL.length = 690 := by decide

/-- Is a list of naturals strictly increasing (checked by a linear scan)? -/
def isSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: (b :: l) => decide (a < b) && isSorted (b :: l)

lemma pairwise_of_isSorted : ∀ (l : List ℕ), isSorted l = true → l.Pairwise (· < ·)
  | [], _ => by simp
  | [a], _ => by simp
  | a :: b :: l, h => by
    simp only [isSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_of_isSorted (b :: l) h.2
    rw [List.pairwise_cons]
    refine ⟨?_, ih⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · have hb : b < x := (List.pairwise_cons.mp ih).1 x hx'
      omega

set_option maxRecDepth 200000 in
lemma sorted_PL : PL.Pairwise (· < ·) := pairwise_of_isSorted PL (by decide +kernel)

lemma PL_nodup : PL.Nodup := by
  rw [List.nodup_iff_pairwise_ne]
  refine sorted_PL.imp ?_
  intro a b h
  omega

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
lemma cnt_all : ((List.range 5184).filter (fun x => isPB x)).length = 690 := by decide +kernel

lemma PL_sub : PL ⊆ (List.range 5184).filter (fun x => isPB x) := by
  intro x hx
  rw [List.mem_filter, List.mem_range]
  exact ⟨by simpa using (List.all_eq_true.mp PL_lt) x hx, (List.all_eq_true.mp PL_all) x hx⟩

lemma PL_complete : ∀ x < 5184, isPB x = true → x ∈ PL := by
  intro x hx hpb
  by_contra hxn
  have hnodF : ((List.range 5184).filter (fun x => isPB x)).Nodup :=
    List.Nodup.filter _ List.nodup_range
  have hcardF : (((List.range 5184).filter (fun x => isPB x)).toFinset).card = 690 := by
    rw [List.toFinset_card_of_nodup hnodF, cnt_all]
  have hsub : (x :: PL).toFinset ⊆ ((List.range 5184).filter (fun x => isPB x)).toFinset := by
    intro y hy
    rw [List.mem_toFinset] at hy ⊢
    rcases List.mem_cons.mp hy with rfl | hy
    · rw [List.mem_filter, List.mem_range]
      exact ⟨hx, hpb⟩
    · exact PL_sub hy
  have hxnot : x ∉ PL.toFinset := by
    rw [List.mem_toFinset]
    exact hxn
  have hcard2 : (x :: PL).toFinset.card = 691 := by
    rw [List.toFinset_cons, Finset.card_insert_of_notMem hxnot,
      List.toFinset_card_of_nodup PL_nodup, PL_len]
  have := Finset.card_le_card hsub
  omega

lemma count_eq_list : ∀ n ≤ 5184,
    Nat.count Nat.Prime n = ((List.range n).filter (fun x => isPB x)).length
  | 0, _ => rfl
  | m + 1, h => by
    have hlt : m < 5184 := by omega
    have ih := count_eq_list m (by omega)
    rw [Nat.count_succ, ih, List.range_succ, List.filter_append, List.length_append]
    cases hv : isPB m with
    | false =>
      have hp : ¬ Nat.Prime m := fun hh => by
        have h2 := (isPB_iff hlt).mpr hh
        rw [hv] at h2
        exact Bool.noConfusion h2
      rw [if_neg hp]
      simp [hv]
    | true =>
      have hp : Nat.Prime m := (isPB_iff hlt).mp hv
      rw [if_pos hp]
      simp [hv]

lemma filter_range_lt (a b : ℕ) (hab : a ≤ b) (f : ℕ → Bool) :
    (List.range b).filter (fun x => decide (x < a) && f x) = (List.range a).filter f := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    simp
  | succ b ih =>
    by_cases hle : a ≤ b
    · rw [List.range_succ, List.filter_append, ih hle]
      have hnb : ¬ b < a := by omega
      simp [List.filter_cons, hnb]
    · have hae : a = b + 1 := by omega
      subst hae
      rw [List.range_succ, List.filter_append]
      have hcg : (List.range b).filter (fun x => decide (x < b + 1) && f x)
          = (List.range b).filter f := by
        refine List.filter_congr fun x hx => ?_
        have hx' : x < b := List.mem_range.mp hx
        simp [show x < b + 1 by omega]
      rw [hcg]
      simp [List.filter_cons]

lemma cnt_eq (p : ℕ) (hp : p ≤ 5184) :
    ((List.range p).filter (fun x => isPB x)).length
      = (PL.filter (fun x => decide (x < p))).length := by
  have hnod1 : ((List.range p).filter (fun x => isPB x)).Nodup :=
    List.Nodup.filter _ List.nodup_range
  have hnod2 : (PL.filter (fun x => decide (x < p))).Nodup :=
    List.Nodup.filter _ PL_nodup
  rw [← List.toFinset_card_of_nodup hnod1, ← List.toFinset_card_of_nodup hnod2]
  congr 1
  ext y
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨PL_complete y (by omega) h2, by simp [h1]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨of_decide_eq_true h2, (List.all_eq_true.mp PL_all) y h1⟩

/-- The `i`-th prime (`1`-indexed), computed from `PL`. -/
def PV (i : ℕ) : ℕ := PL.getD (i - 1) 0

lemma PV_eq (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ 690) : PV i = PL[i - 1]'(by rw [PL_len]; omega) := by
  have h : i - 1 < PL.length := by rw [PL_len]; omega
  rw [PV, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

lemma PV_lt (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ 690) : PV i < 5184 := by
  have hmem : PV i ∈ PL := by
    rw [PV_eq i h1 h2]
    exact List.getElem_mem _
  have h := (List.all_eq_true.mp PL_lt) (PV i) hmem
  simpa using h

lemma PV_prime (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ 690) : (PV i).Prime := by
  have hmem : PV i ∈ PL := by
    rw [PV_eq i h1 h2]
    exact List.getElem_mem _
  have hlt := PV_lt i h1 h2
  exact (isPB_iff hlt).mp ((List.all_eq_true.mp PL_all) (PV i) hmem)

lemma filter_lt_length : ∀ (L : List ℕ), L.Pairwise (· < ·) → ∀ (j : ℕ) (h : j < L.length),
    (L.filter (fun x => decide (x < L[j]))).length = j
  | [], _, j, h => by simp at h
  | a :: l, hL, 0, h => by
    rw [List.getElem_cons_zero]
    have hall : ∀ x ∈ a :: l, decide (x < a) = false := by
      intro x hx
      rw [List.pairwise_cons] at hL
      rcases List.mem_cons.mp hx with rfl | hx'
      · simp
      · have := hL.1 x hx'
        simp [show ¬ x < a by omega]
    rw [List.filter_eq_nil_iff.mpr (fun x hx => by
      have h := hall x hx
      simp [h])]
    rfl
  | a :: l, hL, j + 1, h => by
    rw [List.getElem_cons_succ]
    rw [List.pairwise_cons] at hL
    have ha : a < l[j]'(by simp at h; omega) := hL.1 _ (List.getElem_mem _)
    rw [List.filter_cons, if_pos (by simp [ha]), List.length_cons,
      filter_lt_length l hL.2 j (by simp at h; omega)]

lemma cnt_PV (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ 690) :
    ((List.range (PV i)).filter (fun x => isPB x)).length = i - 1 := by
  rw [cnt_eq (PV i) (by have := PV_lt i h1 h2; omega)]
  rw [PV_eq i h1 h2]
  have h := filter_lt_length PL sorted_PL (i - 1) (by rw [PL_len]; omega)
  exact h

lemma prime_eq_PV (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ 690) : prime i = PV i := by
  have hp : (PV i).Prime := PV_prime i h1 h2
  have hcnt : Nat.count Nat.Prime (PV i) = i - 1 := by
    rw [count_eq_list (PV i) (by have := PV_lt i h1 h2; omega)]
    exact cnt_PV i h1 h2
  have h := Nat.nth_count hp
  rw [hcnt] at h
  exact h

/-- `e k`, the excess of the floor at index `k`, for `302 ≤ k ≤ 604`. -/
def EXL : List ℕ :=
  [50,50,50,50,50,50,50,50,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,52,52,52,52,52,52,
   52,52,52,52,52,52,52,52,52,52,52,53,53,52,52,52,52,53,53,53,52,52,52,52,53,53,53,53,53,53,53,53,
   53,53,53,54,54,54,54,54,54,54,54,54,54,54,54,54,54,55,55,55,54,55,55,55,54,54,54,54,54,54,54,54,
   54,54,54,54,54,54,55,55,55,55,55,54,55,55,55,55,55,55,55,55,55,55,55,55,55,55,55,56,55,55,55,55,
   56,56,56,56,56,56,56,56,56,56,56,56,56,56,57,56,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,
   57,58,58,58,58,58,58,58,57,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,59,58,
   58,58,58,58,58,58,58,58,58,58,59,59,59,59,59,59,59,59,59,59,59,59,59,59,59,59,59,59,59,59,59,59,
   59,59,59,59,59,59,59,60,60,59,59,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,60,
   60,60,60,60,60,60,60,60,60,61,60,60,60,61,60,60,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,61,
   61,61,61,61,61,61,61,61,62,62,62,62,62,62,62]

def JSL : List ℕ :=
  [0,0,0,0,302,0,0,0,0,0,307,0,313,0,0,315,0,318,0,0,320,0,0,0,0,0,0,0,0,323,0,0,0,332,0,0,0,0,0,0,
   336,0,0,343,0,0,0,0,0,0,346,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,353,0,0,0,373,0,0,0,0,0,0,377,
   0,0,0,0,0,384,0,0,0,0,390,0,0,395,0,0,0,0,0,0,398,0,0,405,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   408,0,428,0,0,0,0,0,0,0,0,0,0,0,0,0,430,0,0,0,444,0,0,0,0,0,0,0,0,0,448,0,458,0,0,460,0,0,0,0,0,
   463,0,0,0,469,0,473,0,475,0,0,0,0,0,0,477,0,484,0,0,0,0,0,486,0,0,492,0,0,495,0,0,498,0,0,0,0,0,
   0,0,0,0,0,501,0,0,0,0,0,0,0,0,0,0,0,512,0,0,0,0,0,524,0,0,0,530,0,0,0,0,0,0,0,534,0,0,542,0,0,0,
   0,0,545,0,0,0,551,0,0,555,0,0,0,0,558,0,0,0,563,0,0,0,0,567,0,0,0,0,572,0,577,0,579,0,0,581,0,
   584,0,0,0,0,0,586,0,0,0,0,0,0,0,0,592,0,0,0]

def EX (k : ℕ) : ℕ := EXL.getD (k - 302) 0

def JS (k : ℕ) : ℕ := JSL.getD (k - 303) 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
lemma checkA : ∀ i : Fin 303,
    (PV (302 + i.val) + EXL.getD i.val 0) ^ (302 + i.val) ≤ (PV (302 + i.val)) ^ (302 + i.val + 1) ∧
    (PV (302 + i.val)) ^ (302 + i.val + 1) <
      (PV (302 + i.val) + EXL.getD i.val 0 + 1) ^ (302 + i.val) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
lemma checkB : ∀ i : Fin 302,
    PV (303 + i.val + 1) = PV (303 + i.val) + 2 → 42 < EX (303 + i.val) →
      2 ≤ JS (303 + i.val) ∧ 302 ≤ JS (303 + i.val) ∧ JS (303 + i.val) < 303 + i.val ∧
        PV (JS (303 + i.val) + 1) = PV (JS (303 + i.val)) + 2 ∧
        EX (303 + i.val) ≤ EX (JS (303 + i.val)) + 1 := by
  decide +kernel

lemma floor_eq_rpow (p k e : ℕ) (hk : 1 ≤ k)
    (hlo : (p + e) ^ k ≤ p ^ (k + 1)) (hhi : p ^ (k + 1) < (p + e + 1) ^ k) :
    ⌊((p : ℝ) ^ ((1 : ℝ) + 1 / (k : ℝ)))⌋ = ((p + e : ℕ) : ℤ) := by
  have hkne : k ≠ 0 := by omega
  have hk0 : (k : ℝ) ≠ 0 := by
    have hk1 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    linarith
  have hxnn : 0 ≤ (p : ℝ) ^ ((1 : ℝ) + 1 / (k : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg p) _
  have hpow : ((p : ℝ) ^ ((1 : ℝ) + 1 / (k : ℝ))) ^ k = ((p ^ (k + 1) : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast ((p : ℝ) ^ ((1 : ℝ) + 1 / (k : ℝ))) k]
    rw [← Real.rpow_mul (Nat.cast_nonneg p)]
    have hmul : ((1 : ℝ) + 1 / (k : ℝ)) * (k : ℝ) = ((k + 1 : ℕ) : ℝ) := by
      field_simp
      push_cast
      ring
    rw [hmul, Real.rpow_natCast]
    push_cast
    rfl
  rw [Int.floor_eq_iff]
  push_cast
  constructor
  · have h1 : (((p + e : ℕ) : ℝ)) ^ k ≤ ((p : ℝ) ^ ((1 : ℝ) + 1 / (k : ℝ))) ^ k := by
      rw [hpow]
      exact_mod_cast hlo
    have h2 := (pow_le_pow_iff_left₀ (Nat.cast_nonneg (p + e)) hxnn hkne).mp h1
    push_cast at h2
    exact h2
  · have h1 : ((p : ℝ) ^ ((1 : ℝ) + 1 / (k : ℝ))) ^ k < (((p + e + 1 : ℕ) : ℝ)) ^ k := by
      rw [hpow]
      exact_mod_cast hhi
    have h2 := (pow_lt_pow_iff_left₀ hxnn (Nat.cast_nonneg (p + e + 1)) hkne).mp h1
    push_cast at h2 ⊢
    linarith

end Aux

set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
open OMA.S_oeis_a246779 in
theorem OMA.solution :
    OMA.R_oeis_a246779_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro k hlo hhi htwin hbig
  have hk1 : 1 ≤ k := by omega
  have hk2 : k ≤ 690 := by omega
  have hk3 : 1 ≤ k + 1 := by omega
  have hk4 : k + 1 ≤ 690 := by omega
  have hpv : prime k = Aux.PV k := Aux.prime_eq_PV k hk1 hk2
  have hpv1 : prime (k + 1) = Aux.PV (k + 1) := Aux.prime_eq_PV (k + 1) hk3 hk4
  rw [hpv, hpv1] at htwin
  -- the floor at k
  have hbi : k - 302 < 303 := by omega
  have hkval : 302 + (k - 302) = k := by omega
  have hA := Aux.checkA ⟨k - 302, hbi⟩
  rw [hkval] at hA
  have hexk : Aux.EXL.getD (k - 302) 0 = Aux.EX k := rfl
  have hfloor : ⌊((Aux.PV k : ℝ) ^ ((1 : ℝ) + 1 / (k : ℝ)))⌋ = ((Aux.PV k + Aux.EX k : ℕ) : ℤ) :=
    Aux.floor_eq_rpow (Aux.PV k) k (Aux.EX k) hk1 hA.1 hA.2
  rw [hpv, hfloor] at hbig
  push_cast at hbig
  have hbig' : 42 < Aux.EX k := by omega
  -- the finite table
  have hbi2 : k - 303 < 302 := by omega
  have hkval2 : 303 + (k - 303) = k := by omega
  have hB := Aux.checkB ⟨k - 303, hbi2⟩
  rw [hkval2] at hB
  have hBk := hB htwin hbig'
  obtain ⟨hj2, hj302, hjlt, hjtw, hjex⟩ := hBk
  have hj1 : 1 ≤ Aux.JS k := by omega
  have hj2' : Aux.JS k ≤ 690 := by omega
  have hj3 : 1 ≤ Aux.JS k + 1 := by omega
  have hj4 : Aux.JS k + 1 ≤ 690 := by omega
  refine ⟨Aux.JS k, hj2, hjlt, ?_, ?_⟩
  · rw [Aux.prime_eq_PV (Aux.JS k + 1) hj3 hj4, Aux.prime_eq_PV (Aux.JS k) hj1 hj2']
    exact hjtw
  · -- the floor inequality
    have hji : Aux.JS k - 302 < 303 := by omega
    have hjval : 302 + (Aux.JS k - 302) = Aux.JS k := by omega
    have hAj := Aux.checkA ⟨Aux.JS k - 302, hji⟩
    rw [hjval] at hAj
    have hfloorj : ⌊((Aux.PV (Aux.JS k) : ℝ) ^ ((1 : ℝ) + 1 / (Aux.JS k : ℝ)))⌋ =
        ((Aux.PV (Aux.JS k) + Aux.EX (Aux.JS k) : ℕ) : ℤ) :=
      Aux.floor_eq_rpow (Aux.PV (Aux.JS k)) (Aux.JS k) (Aux.EX (Aux.JS k)) hj1 hAj.1 hAj.2
    have hjk : prime (Aux.JS k) = Aux.PV (Aux.JS k) := Aux.prime_eq_PV _ hj1 hj2'
    rw [hpv, hjk, hfloor, hfloorj]
    push_cast
    omega
