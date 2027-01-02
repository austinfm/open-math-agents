import OMAReductions.R_oeis_a188342_R1_H2_R1_H2_R1_H2_R1

-- Parts of this file are adapted from proofs/oeis-a188342.R1.H2.R1.H2.R1.H1.lean
-- by @Cameron-Lyons: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a188342.R1.H2.R1.H2.R1.H1.lean

/-!
# Comparison sets for A188342 with 306 through 610 prime factors

The primes below 4650 are stored in the literal list PL.  A kernel check
confirms that PL contains every prime below 4650 and no other numbers.
Each size n gets a witness T, a set of n odd primes in the primitive
abundance window 2 < U(T)/P(T) <= 2(c+1)/c, and a witness S, a prime
interval with at most one omitted prime, with 2 P(S) < U(S) and
P(T) <= 3 P(S) or 16 P(T) <= 9 p P(S).  The finite data is checked by
the kernel; no real logarithm inequality is used in Lean.
-/

namespace AbundantBlocks

open Finset

def P (S : Finset ℕ) := ∏ r ∈ S, r

def U (S : Finset ℕ) := ∏ r ∈ S, (r + 1)

def primesOnly (S : Finset ℕ) := ∀ r ∈ S, Nat.Prime r ∧ Odd r

lemma three_le {r : ℕ} (hr : r.Prime) (ho : Odd r) : 3 ≤ r := by
  have := hr.two_le
  rw [Nat.odd_iff] at ho
  omega

def MF : ℕ := 2480035542436830599600990418569171581047399201355367672371710738018221445712183296000000000000000

lemma MF_eq : MF = Nat.factorial 68 := by decide

def isPrime (r : ℕ) : Bool :=
  if r ≤ 68 then decide r.Prime else (Nat.gcd r MF == 1)

lemma isPrime_ok {r : ℕ} (hr : r < 4761) : isPrime r = true ↔ r.Prime := by
  unfold isPrime
  split
  · simp
  · rw [beq_iff_eq, ← Nat.coprime_iff_gcd_eq_one, MF_eq]
    constructor
    · intro h
      have hf := (Nat.coprime_factorial_iff (by omega : r ≠ 1)).mp h
      have hf' : 69 ≤ r.minFac := by omega
      by_contra hn
      have hb := Nat.minFac_sq_le_self (by omega : 0 < r) hn
      exact (not_le.mpr hr) ((Nat.pow_le_pow_left hf' 2).trans hb)
    · intro h
      exact h.coprime_iff_not_dvd.mpr fun hd => by have := h.dvd_factorial.mp hd; omega

def PL : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649]

lemma PL_bound_bool : PL.all (fun r => decide (r < 4761)) = true := by decide +kernel

lemma PL_bound {r : ℕ} (hr : r ∈ PL) : r < 4761 := by
  have hb := List.all_eq_true.mp PL_bound_bool r hr
  simpa using hb

def gapsOK : ℕ → List ℕ → Bool
  | r, [] => (List.range (4650 - r)).all (fun i => !(isPrime (r + i)))
  | r, p :: ps =>
      isPrime p &&
      (decide (r ≤ p) &&
      ((List.range (p - r)).all (fun i => !(isPrime (r + i))) &&
      gapsOK (p + 1) ps))

def completeCheck : Bool := gapsOK 2 PL

lemma completeCheck_true : completeCheck = true := by
  decide +kernel

lemma gapsOK_sound : ∀ (l : List ℕ) (r x : ℕ),
    gapsOK r l = true → r ≤ x → x < 4650 → x.Prime → x ∈ l := by
  intro l
  induction l with
  | nil =>
    intro r x h hrx hx hp
    change (List.range (4650 - r)).all (fun i => !(isPrime (r + i))) = true at h
    have hip : isPrime x = true := (isPrime_ok (by omega)).mpr hp
    have hmem : x - r ∈ List.range (4650 - r) := by
      rw [List.mem_range]; omega
    have hx' := List.all_eq_true.mp h (x - r) hmem
    have hxe : r + (x - r) = x := by omega
    rw [hxe, hip] at hx'
    simp at hx'
  | cons p ps ih =>
    intro r x h hrx hx hp
    change (isPrime p && (decide (r ≤ p) &&
      ((List.range (p - r)).all (fun i => !(isPrime (r + i))) &&
      gapsOK (p + 1) ps))) = true at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨_, hrp, hpre, hrest⟩ := h
    by_cases hxp : x < p
    · have hip : isPrime x = true := (isPrime_ok (by omega)).mpr hp
      have hmem : x - r ∈ List.range (p - r) := by
        rw [List.mem_range]; omega
      have hx' := List.all_eq_true.mp hpre (x - r) hmem
      have hxe : r + (x - r) = x := by omega
      rw [hxe, hip] at hx'
      simp at hx'
    · have hpx : p ≤ x := by omega
      rcases Nat.eq_or_lt_of_le hpx with hpxeq | hlt
      · rw [← hpxeq]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem p (ih (p + 1) x hrest (by omega) hx hp)

lemma PL_complete {r : ℕ} (hr : r < 4650) (hp : r.Prime) : r ∈ PL :=
  gapsOK_sound PL 2 r completeCheck_true hp.two_le hr hp

lemma gapsOK_mem_ge : ∀ (l : List ℕ) (r x : ℕ),
    gapsOK r l = true → x ∈ l → r ≤ x := by
  intro l
  induction l with
  | nil => intro r x h hx; cases hx
  | cons p ps ih =>
    intro r x h hx
    change (isPrime p && (decide (r ≤ p) &&
      ((List.range (p - r)).all (fun i => !(isPrime (r + i))) &&
      gapsOK (p + 1) ps))) = true at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨_, hrp, _, hrest⟩ := h
    rcases List.mem_cons.mp hx with hxp | hx
    · rw [hxp]; exact hrp
    · exact le_trans (by omega : r ≤ p + 1) (ih (p + 1) x hrest hx)

lemma gapsOK_nodup : ∀ (l : List ℕ) (r : ℕ),
    gapsOK r l = true → l.Nodup := by
  intro l
  induction l with
  | nil => simp
  | cons p ps ih =>
    intro r h
    change (isPrime p && (decide (r ≤ p) &&
      ((List.range (p - r)).all (fun i => !(isPrime (r + i))) &&
      gapsOK (p + 1) ps))) = true at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨_, _, _, hrest⟩ := h
    refine List.nodup_cons.mpr ⟨?_, ih (p + 1) hrest⟩
    intro hp
    have hge := gapsOK_mem_ge ps (p + 1) p hrest hp
    omega

lemma PL_nodup : PL.Nodup := gapsOK_nodup PL 2 completeCheck_true

lemma gapsOK_isPrime : ∀ (l : List ℕ) (r x : ℕ),
    gapsOK r l = true → x ∈ l → isPrime x = true := by
  intro l
  induction l with
  | nil => intro r x h hx; cases hx
  | cons p ps ih =>
    intro r x h hx
    change (isPrime p && (decide (r ≤ p) &&
      ((List.range (p - r)).all (fun i => !(isPrime (r + i))) &&
      gapsOK (p + 1) ps))) = true at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hprime, _, _, hrest⟩ := h
    rcases List.mem_cons.mp hx with hxp | hx
    · rw [hxp]; exact hprime
    · exact ih (p + 1) x hrest hx

lemma PL_prime {r : ℕ} (hr : r ∈ PL) : r.Prime :=
  (isPrime_ok (PL_bound hr)).mp (gapsOK_isPrime PL 2 r completeCheck_true hr)

def blockL (a x y k : ℕ) : List ℕ :=
  PL.filter fun r => a ≤ r ∧ r < k ∧ r ≠ x ∧ r ≠ y

def block (a x y k : ℕ) : Finset ℕ := (blockL a x y k).toFinset

lemma blockL_nodup (a x y k : ℕ) : (blockL a x y k).Nodup :=
  PL_nodup.filter (fun r => a ≤ r ∧ r < k ∧ r ≠ x ∧ r ≠ y)

lemma mem_blockL {a x y k r : ℕ} :
    r ∈ blockL a x y k ↔ r ∈ PL ∧ a ≤ r ∧ r < k ∧ r ≠ x ∧ r ≠ y := by
  unfold blockL
  simp only [List.mem_filter, decide_eq_true_eq]

def scanL (a x y k : ℕ) : ℕ × ℕ × ℕ :=
  let l := blockL a x y k
  (l.length, l.prod, (l.map fun r => r + 1).prod)

lemma scanL_ok (a x y k : ℕ) :
    scanL a x y k = ((block a x y k).card, P (block a x y k), U (block a x y k)) := by
  unfold scanL block P U
  have hn : (blockL a x y k).Nodup := blockL_nodup a x y k
  rw [List.toFinset_card_of_nodup hn, List.prod_toFinset (fun r => r) hn,
      List.prod_toFinset (fun r => r + 1) hn]
  simp

def compareFor (n A B p : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → Odd q →
    A ≤ q * B ∨ 16 * A ≤ 9 * p * B ∨
    ∃ j : ℕ, ∀ D : Finset ℕ, D.card = n → primesOnly D → q ∈ D →
      A * (2 * P D)^j < (q * P D) * (U D)^j

lemma compare_ok {n A B p : ℕ} (h : A ≤ 3 * B ∨ 16 * A ≤ 9 * p * B) :
    compareFor n A B p := by
  intro q hp ho
  rcases h with h | h
  · exact Or.inl (h.trans (Nat.mul_le_mul_right B (three_le hp ho)))
  · exact Or.inr (Or.inl h)

lemma block_odd {a x y k : ℕ} (h : 3 ≤ a) : primesOnly (block a x y k) := by
  intro r hr
  unfold block at hr
  rw [List.mem_toFinset] at hr
  obtain ⟨hrPL,hl,_,_,_⟩ := mem_blockL.mp hr
  have hp := PL_prime hrPL
  exact ⟨hp,hp.odd_of_ne_two (by omega)⟩

lemma block_interval {a h k u v r : ℕ} (hk : k ≤ 4650)
    (hu : u ∈ block a h 0 k) (hv : v ∈ block a h 0 k)
    (hp : r.Prime) (hl : u < r) (hr : r < v) (hh : r ≠ h) :
    r ∈ block a h 0 k := by
  unfold block at hu hv ⊢
  rw [List.mem_toFinset] at hu hv ⊢
  obtain ⟨huPL,hul,huk,_,_⟩ := mem_blockL.mp hu
  obtain ⟨hvPL,hvl,hvk,_,_⟩ := mem_blockL.mp hv
  have hrPL : r ∈ PL := PL_complete (by omega) hp
  exact mem_blockL.mpr ⟨hrPL, by omega, by omega, hh, hp.ne_zero⟩

lemma primitive {S : Finset ℕ} (hs : primesOnly S) {c : ℕ}
    (hc : ∀ q ∈ S, q ≤ c) (ha : 2 * P S < U S) (hb : U S * c ≤ 2 * P S * (c+1))
    (q : ℕ) (hq : q ∈ S) : U (S.erase q) ≤ 2 * P (S.erase q) := by
  have he : U S * q ≤ 2 * P S * (q+1) := by
    have hy := Nat.mul_le_mul_right (c-q) ha.le
    have hz := hc q hq
    rw [Nat.mul_sub, Nat.mul_sub] at hy
    have h1 := Nat.mul_le_mul_left (2 * P S) hz
    have h2 := Nat.mul_le_mul_left (U S) hz
    simp only [mul_add, mul_one] at hb ⊢
    omega
  have hu : (q+1) * U (S.erase q) = U S := mul_prod_erase S (fun r => r+1) hq
  have ht : q * P (S.erase q) = P S := mul_prod_erase S id hq
  rw [← hu, ← ht] at he
  have hpos := (hs q hq).1.pos
  apply (Nat.mul_le_mul_left_iff (show 0 < (q+1) * q by positivity)).mp
  convert he using 1 <;> ring

def result (n : ℕ) : Prop :=
  ∃ T : Finset ℕ, T.card = n ∧ primesOnly T ∧ 2 * P T < U T ∧
    (∀ q ∈ T, U (T.erase q) ≤ 2 * P (T.erase q)) ∧
    ∃ (S : Finset ℕ) (p h : ℕ), S.card = n ∧ p ∈ S ∧ (∀ r ∈ S, p ≤ r) ∧ 3 ≤ p ∧
      (∀ r ∈ S, Nat.Prime r) ∧
      (∀ a ∈ S, ∀ b ∈ S, ∀ r : ℕ, Nat.Prime r → a < r → r < b → r ≠ h → r ∈ S) ∧
      2 * P S < U S ∧ compareFor n (P T) (P S) p

def check (n a b h p c x y : ℕ) : Prop :=
  let s := scanL a h 0 (b+1)
  let t := scanL p x y (c+1)
  3 ≤ a ∧ a ≤ b ∧ b < 4650 ∧ a ≠ h ∧ isPrime a = true ∧
  3 ≤ p ∧ c < 4650 ∧ s.1 = n ∧ t.1 = n ∧ 2 * s.2.1 < s.2.2 ∧
  2 * t.2.1 < t.2.2 ∧ t.2.2 * c ≤ 2 * t.2.1 * (c+1) ∧
  (t.2.1 ≤ 3 * s.2.1 ∨ 16 * t.2.1 ≤ 9 * a * s.2.1)

instance (n a b h p c x y : ℕ) : Decidable (check n a b h p c x y) := by
  unfold check
  dsimp only
  infer_instance

lemma accept {n : ℕ} (a b h p c x y : ℕ) (hc : check n a b h p c x y) :
    result n := by
  let S := block a h 0 (b+1)
  let T := block p x y (c+1)
  obtain ⟨ha,hab,hb,hah,hpa,hp,hc0,hs,ht,has,hat,he,hbgt⟩ := hc
  have es : scanL a h 0 (b+1) = (S.card, P S, U S) := scanL_ok _ _ _ _
  have et : scanL p x y (c+1) = (T.card, P T, U T) := scanL_ok _ _ _ _
  rw [es] at hs has
  rw [et] at ht hat he
  rw [es, et] at hbgt
  have hT : primesOnly T := block_odd hp
  have htq : ∀ q ∈ T, q ≤ c := by
    intro q hq
    change q ∈ block p x y (c + 1) at hq
    unfold block at hq
    rw [List.mem_toFinset] at hq
    obtain ⟨_,_,hqk,_,_⟩ := mem_blockL.mp hq
    omega
  refine ⟨T, ht, hT, hat, primitive hT htq hat he, S, a, h, hs, ?_, ?_, ha,
    ?_, ?_, has, compare_ok hbgt⟩
  · have hap : a.Prime := (isPrime_ok (by omega)).mp hpa
    have haPL : a ∈ PL := PL_complete (by omega) hap
    change a ∈ block a h 0 (b + 1)
    unfold block
    rw [List.mem_toFinset]
    exact mem_blockL.mpr ⟨haPL, le_rfl, by omega, hah, hap.ne_zero⟩
  · intro r hr
    change r ∈ block a h 0 (b + 1) at hr
    unfold block at hr
    rw [List.mem_toFinset] at hr
    obtain ⟨_,hrl,_,_,_⟩ := mem_blockL.mp hr
    exact hrl
  · intro r hr
    change r ∈ block a h 0 (b + 1) at hr
    unfold block at hr
    rw [List.mem_toFinset] at hr
    obtain ⟨hrPL,_,_,_,_⟩ := mem_blockL.mp hr
    exact PL_prime hrPL
  · intro u hu v hv r hp' hl hr hh
    exact block_interval (by omega) hu hv hp' hl hr hh

set_option maxRecDepth 4000 in
def case306 : {n : ℕ // result n} :=
  ⟨306, accept 41 2113 89 41 2129 89 2039 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case307 : {n : ℕ // result n} :=
  ⟨307, accept 41 2129 83 41 2129 37 83 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case308 : {n : ℕ // result n} :=
  ⟨308, accept 41 2131 79 37 2131 41 67 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case309 : {n : ℕ // result n} :=
  ⟨309, accept 41 2137 79 41 2141 79 2029 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case310 : {n : ℕ // result n} :=
  ⟨310, accept 41 2141 79 37 2141 47 53 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case311 : {n : ℕ // result n} :=
  ⟨311, accept 41 2143 71 41 2143 37 73 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case312 : {n : ℕ // result n} :=
  ⟨312, accept 41 2153 71 41 2161 71 2069 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case313 : {n : ℕ // result n} :=
  ⟨313, accept 41 2161 67 41 2161 37 67 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case314 : {n : ℕ // result n} :=
  ⟨314, accept 41 2179 67 37 2179 43 53 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case315 : {n : ℕ // result n} :=
  ⟨315, accept 41 2203 67 41 2207 67 971 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case316 : {n : ℕ // result n} :=
  ⟨316, accept 41 2207 61 37 2207 41 53 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case317 : {n : ℕ // result n} :=
  ⟨317, accept 41 2213 61 41 2221 61 2039 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case318 : {n : ℕ // result n} :=
  ⟨318, accept 41 2221 59 41 2221 37 59 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case319 : {n : ℕ // result n} :=
  ⟨319, accept 41 2237 59 37 2237 43 47 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case320 : {n : ℕ // result n} :=
  ⟨320, accept 41 2239 59 41 2243 83 163 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case321 : {n : ℕ // result n} :=
  ⟨321, accept 41 2243 59 37 2243 41 47 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case322 : {n : ℕ // result n} :=
  ⟨322, accept 41 2251 53 41 2251 37 53 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case323 : {n : ℕ // result n} :=
  ⟨323, accept 41 2267 53 41 2269 53 1367 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case324 : {n : ℕ // result n} :=
  ⟨324, accept 41 2269 53 41 2273 53 853 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case325 : {n : ℕ // result n} :=
  ⟨325, accept 41 2273 53 41 2281 89 109 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case326 : {n : ℕ // result n} :=
  ⟨326, accept 41 2281 53 37 2281 41 43 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case327 : {n : ℕ // result n} :=
  ⟨327, accept 41 2287 47 41 2287 37 47 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case328 : {n : ℕ // result n} :=
  ⟨328, accept 41 2293 47 41 2297 47 1777 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case329 : {n : ℕ // result n} :=
  ⟨329, accept 41 2297 47 41 2309 47 997 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case330 : {n : ℕ // result n} :=
  ⟨330, accept 41 2309 47 41 2311 53 263 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case331 : {n : ℕ // result n} :=
  ⟨331, accept 41 2311 47 41 2333 59 163 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case332 : {n : ℕ // result n} :=
  ⟨332, accept 41 2333 43 41 2333 37 43 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case333 : {n : ℕ // result n} :=
  ⟨333, accept 41 2339 43 41 2341 43 1277 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case334 : {n : ℕ // result n} :=
  ⟨334, accept 43 2347 1901 43 2341 37 41 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case335 : {n : ℕ // result n} :=
  ⟨335, accept 43 2351 1051 43 2351 41 1889 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case336 : {n : ℕ // result n} :=
  ⟨336, accept 43 2357 727 43 2357 41 1049 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case337 : {n : ℕ // result n} :=
  ⟨337, accept 43 2371 557 43 2377 761 2063 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case338 : {n : ℕ // result n} :=
  ⟨338, accept 43 2377 457 43 2381 613 1699 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case339 : {n : ℕ // result n} :=
  ⟨339, accept 43 2381 379 43 2381 41 449 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case340 : {n : ℕ // result n} :=
  ⟨340, accept 43 2383 331 43 2383 41 373 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case341 : {n : ℕ // result n} :=
  ⟨341, accept 43 2389 293 41 2389 43 239 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case342 : {n : ℕ // result n} :=
  ⟨342, accept 43 2393 257 43 2399 347 983 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case343 : {n : ℕ // result n} :=
  ⟨343, accept 43 2399 233 43 2411 257 2339 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case344 : {n : ℕ // result n} :=
  ⟨344, accept 43 2411 223 43 2417 257 1187 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case345 : {n : ℕ // result n} :=
  ⟨345, accept 43 2417 197 43 2417 41 211 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case346 : {n : ℕ // result n} :=
  ⟨346, accept 43 2423 181 43 2423 41 193 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case347 : {n : ℕ // result n} :=
  ⟨347, accept 43 2437 173 43 2437 41 179 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case348 : {n : ℕ // result n} :=
  ⟨348, accept 43 2441 157 43 2441 41 167 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case349 : {n : ℕ // result n} :=
  ⟨349, accept 43 2447 149 41 2447 43 131 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case350 : {n : ℕ // result n} :=
  ⟨350, accept 43 2459 139 41 2459 47 101 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case351 : {n : ℕ // result n} :=
  ⟨351, accept 43 2467 137 41 2467 47 97 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case352 : {n : ℕ // result n} :=
  ⟨352, accept 43 2473 127 43 2473 41 131 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case353 : {n : ℕ // result n} :=
  ⟨353, accept 43 2477 127 41 2477 43 109 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case354 : {n : ℕ // result n} :=
  ⟨354, accept 43 2503 127 41 2503 43 103 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case355 : {n : ℕ // result n} :=
  ⟨355, accept 43 2521 109 43 2521 41 113 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case356 : {n : ℕ // result n} :=
  ⟨356, accept 43 2531 107 43 2531 41 107 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case357 : {n : ℕ // result n} :=
  ⟨357, accept 43 2539 101 43 2539 41 103 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case358 : {n : ℕ // result n} :=
  ⟨358, accept 43 2543 97 41 2543 43 89 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case359 : {n : ℕ // result n} :=
  ⟨359, accept 43 2549 97 41 2549 47 73 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case360 : {n : ℕ // result n} :=
  ⟨360, accept 43 2551 97 41 2551 53 61 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case361 : {n : ℕ // result n} :=
  ⟨361, accept 43 2557 89 43 2557 41 89 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case362 : {n : ℕ // result n} :=
  ⟨362, accept 43 2579 89 41 2579 47 67 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case363 : {n : ℕ // result n} :=
  ⟨363, accept 43 2591 83 43 2591 41 83 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case364 : {n : ℕ // result n} :=
  ⟨364, accept 43 2593 79 41 2593 43 73 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case365 : {n : ℕ // result n} :=
  ⟨365, accept 43 2609 79 41 2609 43 71 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case366 : {n : ℕ // result n} :=
  ⟨366, accept 43 2617 79 41 2617 47 61 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case367 : {n : ℕ // result n} :=
  ⟨367, accept 43 2621 73 43 2621 41 73 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case368 : {n : ℕ // result n} :=
  ⟨368, accept 43 2633 71 43 2633 41 71 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case369 : {n : ℕ // result n} :=
  ⟨369, accept 43 2647 71 43 2657 71 1583 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case370 : {n : ℕ // result n} :=
  ⟨370, accept 43 2657 67 43 2657 41 67 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case371 : {n : ℕ // result n} :=
  ⟨371, accept 43 2659 67 41 2659 43 61 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case372 : {n : ℕ // result n} :=
  ⟨372, accept 43 2663 67 41 2663 47 53 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case373 : {n : ℕ // result n} :=
  ⟨373, accept 43 2671 67 43 2677 73 397 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case374 : {n : ℕ // result n} :=
  ⟨374, accept 43 2677 61 43 2677 41 61 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case375 : {n : ℕ // result n} :=
  ⟨375, accept 43 2683 59 43 2683 41 59 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case376 : {n : ℕ // result n} :=
  ⟨376, accept 43 2687 59 43 2689 71 307 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case377 : {n : ℕ // result n} :=
  ⟨377, accept 43 2689 59 41 2689 43 53 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case378 : {n : ℕ // result n} :=
  ⟨378, accept 43 2693 59 43 2699 61 577 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case379 : {n : ℕ // result n} :=
  ⟨379, accept 43 2699 59 43 2707 59 647 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case380 : {n : ℕ // result n} :=
  ⟨380, accept 43 2707 53 43 2707 41 53 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case381 : {n : ℕ // result n} :=
  ⟨381, accept 43 2711 53 43 2713 53 2521 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case382 : {n : ℕ // result n} :=
  ⟨382, accept 43 2713 53 43 2719 53 1303 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case383 : {n : ℕ // result n} :=
  ⟨383, accept 43 2719 53 43 2729 53 881 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case384 : {n : ℕ // result n} :=
  ⟨384, accept 43 2729 53 41 2729 43 47 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case385 : {n : ℕ // result n} :=
  ⟨385, accept 43 2731 53 43 2741 67 173 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case386 : {n : ℕ // result n} :=
  ⟨386, accept 43 2741 53 43 2749 67 163 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case387 : {n : ℕ // result n} :=
  ⟨387, accept 43 2749 47 43 2749 41 47 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case388 : {n : ℕ // result n} :=
  ⟨388, accept 43 2753 47 43 2767 47 1669 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case389 : {n : ℕ // result n} :=
  ⟨389, accept 43 2767 47 43 2777 47 1039 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case390 : {n : ℕ // result n} :=
  ⟨390, accept 43 2777 47 43 2789 47 757 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case391 : {n : ℕ // result n} :=
  ⟨391, accept 43 2789 47 43 2791 73 109 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case392 : {n : ℕ // result n} :=
  ⟨392, accept 47 2797 2203 47 2791 41 43 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case393 : {n : ℕ // result n} :=
  ⟨393, accept 47 2801 1237 47 2801 43 2179 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case394 : {n : ℕ // result n} :=
  ⟨394, accept 47 2803 857 47 2803 43 1231 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case395 : {n : ℕ // result n} :=
  ⟨395, accept 47 2819 659 47 2819 43 853 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case396 : {n : ℕ // result n} :=
  ⟨396, accept 47 2833 541 47 2833 43 653 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case397 : {n : ℕ // result n} :=
  ⟨397, accept 47 2837 449 47 2837 43 523 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case398 : {n : ℕ // result n} :=
  ⟨398, accept 47 2843 389 47 2851 509 1619 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case399 : {n : ℕ // result n} :=
  ⟨399, accept 47 2851 347 47 2857 673 691 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case400 : {n : ℕ // result n} :=
  ⟨400, accept 47 2857 307 43 2857 61 103 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case401 : {n : ℕ // result n} :=
  ⟨401, accept 47 2861 277 47 2879 313 2269 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case402 : {n : ℕ // result n} :=
  ⟨402, accept 47 2879 251 47 2887 281 2351 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case403 : {n : ℕ // result n} :=
  ⟨403, accept 47 2887 233 47 2897 257 2269 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case404 : {n : ℕ // result n} :=
  ⟨404, accept 47 2897 223 47 2897 43 229 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case405 : {n : ℕ // result n} :=
  ⟨405, accept 47 2903 199 47 2903 43 211 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case406 : {n : ℕ // result n} :=
  ⟨406, accept 47 2909 191 47 2909 43 197 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case407 : {n : ℕ // result n} :=
  ⟨407, accept 47 2917 179 43 2917 53 103 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case408 : {n : ℕ // result n} :=
  ⟨408, accept 47 2927 167 47 2927 43 173 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case409 : {n : ℕ // result n} :=
  ⟨409, accept 47 2939 157 47 2939 43 163 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case410 : {n : ℕ // result n} :=
  ⟨410, accept 47 2953 149 47 2957 157 2693 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case411 : {n : ℕ // result n} :=
  ⟨411, accept 47 2957 149 43 2957 47 113 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case412 : {n : ℕ // result n} :=
  ⟨412, accept 47 2963 137 47 2963 43 139 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case413 : {n : ℕ // result n} :=
  ⟨413, accept 47 2969 131 43 2969 59 73 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case414 : {n : ℕ // result n} :=
  ⟨414, accept 47 2971 127 43 2971 59 71 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case415 : {n : ℕ // result n} :=
  ⟨415, accept 47 2999 127 43 2999 61 67 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case416 : {n : ℕ // result n} :=
  ⟨416, accept 47 3001 127 43 3001 59 67 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case417 : {n : ℕ // result n} :=
  ⟨417, accept 47 3011 113 47 3011 43 113 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case418 : {n : ℕ // result n} :=
  ⟨418, accept 47 3019 107 47 3019 43 109 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case419 : {n : ℕ // result n} :=
  ⟨419, accept 47 3023 103 47 3023 43 103 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case420 : {n : ℕ // result n} :=
  ⟨420, accept 47 3037 101 47 3037 43 101 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case421 : {n : ℕ // result n} :=
  ⟨421, accept 47 3041 97 43 3041 59 61 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case422 : {n : ℕ // result n} :=
  ⟨422, accept 47 3049 97 43 3049 53 67 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case423 : {n : ℕ // result n} :=
  ⟨423, accept 47 3061 97 47 3067 109 523 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case424 : {n : ℕ // result n} :=
  ⟨424, accept 47 3067 89 47 3067 43 89 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case425 : {n : ℕ // result n} :=
  ⟨425, accept 47 3079 89 43 3079 47 73 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case426 : {n : ℕ // result n} :=
  ⟨426, accept 47 3083 83 43 3083 53 61 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case427 : {n : ℕ // result n} :=
  ⟨427, accept 47 3089 83 43 3089 47 71 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case428 : {n : ℕ // result n} :=
  ⟨428, accept 47 3109 79 43 3109 53 59 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case429 : {n : ℕ // result n} :=
  ⟨429, accept 47 3119 79 43 3119 47 67 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case430 : {n : ℕ // result n} :=
  ⟨430, accept 47 3121 79 47 3137 79 1373 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case431 : {n : ℕ // result n} :=
  ⟨431, accept 47 3137 73 47 3137 43 73 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case432 : {n : ℕ // result n} :=
  ⟨432, accept 47 3163 73 47 3167 73 3001 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case433 : {n : ℕ // result n} :=
  ⟨433, accept 47 3167 71 47 3167 43 71 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case434 : {n : ℕ // result n} :=
  ⟨434, accept 47 3169 71 43 3169 47 61 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case435 : {n : ℕ // result n} :=
  ⟨435, accept 47 3181 67 47 3181 43 67 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case436 : {n : ℕ // result n} :=
  ⟨436, accept 47 3187 67 47 3191 67 2609 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case437 : {n : ℕ // result n} :=
  ⟨437, accept 47 3191 67 47 3203 67 1433 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case438 : {n : ℕ // result n} :=
  ⟨438, accept 47 3203 67 47 3209 67 991 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case439 : {n : ℕ // result n} :=
  ⟨439, accept 47 3209 67 47 3217 67 757 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case440 : {n : ℕ // result n} :=
  ⟨440, accept 47 3217 61 47 3217 43 61 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case441 : {n : ℕ // result n} :=
  ⟨441, accept 47 3221 61 47 3229 61 2017 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case442 : {n : ℕ // result n} :=
  ⟨442, accept 47 3229 59 43 3229 47 53 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case443 : {n : ℕ // result n} :=
  ⟨443, accept 47 3251 59 47 3253 59 1759 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case444 : {n : ℕ // result n} :=
  ⟨444, accept 47 3253 59 47 3257 61 701 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case445 : {n : ℕ // result n} :=
  ⟨445, accept 47 3257 59 47 3259 61 577 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case446 : {n : ℕ // result n} :=
  ⟨446, accept 47 3259 59 47 3271 61 491 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case447 : {n : ℕ // result n} :=
  ⟨447, accept 47 3271 59 47 3299 59 557 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case448 : {n : ℕ // result n} :=
  ⟨448, accept 47 3299 53 47 3299 43 53 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case449 : {n : ℕ // result n} :=
  ⟨449, accept 47 3301 53 47 3307 71 191 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case450 : {n : ℕ // result n} :=
  ⟨450, accept 47 3307 53 47 3313 53 1223 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case451 : {n : ℕ // result n} :=
  ⟨451, accept 47 3313 53 47 3319 61 281 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case452 : {n : ℕ // result n} :=
  ⟨452, accept 47 3319 53 47 3323 53 701 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case453 : {n : ℕ // result n} :=
  ⟨453, accept 47 3323 53 47 3329 79 127 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case454 : {n : ℕ // result n} :=
  ⟨454, accept 47 3329 53 47 3331 53 491 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case455 : {n : ℕ // result n} :=
  ⟨455, accept 47 3331 53 47 3343 89 101 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case456 : {n : ℕ // result n} :=
  ⟨456, accept 53 3347 1801 53 3343 43 47 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case457 : {n : ℕ // result n} :=
  ⟨457, accept 53 3359 1171 53 3359 47 1789 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case458 : {n : ℕ // result n} :=
  ⟨458, accept 53 3361 877 53 3361 47 1163 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case459 : {n : ℕ // result n} :=
  ⟨459, accept 53 3371 691 53 3371 47 863 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case460 : {n : ℕ // result n} :=
  ⟨460, accept 53 3373 577 53 3373 47 683 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case461 : {n : ℕ // result n} :=
  ⟨461, accept 53 3389 491 53 3389 47 571 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case462 : {n : ℕ // result n} :=
  ⟨462, accept 53 3391 431 53 3391 47 487 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case463 : {n : ℕ // result n} :=
  ⟨463, accept 53 3407 383 53 3413 449 2473 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case464 : {n : ℕ // result n} :=
  ⟨464, accept 53 3413 347 53 3413 47 379 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case465 : {n : ℕ // result n} :=
  ⟨465, accept 53 3433 311 53 3449 389 1549 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case466 : {n : ℕ // result n} :=
  ⟨466, accept 53 3449 293 53 3449 47 307 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case467 : {n : ℕ // result n} :=
  ⟨467, accept 53 3457 269 53 3457 47 283 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case468 : {n : ℕ // result n} :=
  ⟨468, accept 53 3461 251 53 3461 47 263 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case469 : {n : ℕ // result n} :=
  ⟨469, accept 53 3463 229 47 3463 71 89 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case470 : {n : ℕ // result n} :=
  ⟨470, accept 53 3467 223 53 3467 47 227 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case471 : {n : ℕ // result n} :=
  ⟨471, accept 53 3469 211 53 3469 47 211 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case472 : {n : ℕ // result n} :=
  ⟨472, accept 53 3491 191 53 3491 47 199 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case473 : {n : ℕ // result n} :=
  ⟨473, accept 53 3499 181 53 3511 191 3373 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case474 : {n : ℕ // result n} :=
  ⟨474, accept 53 3511 173 53 3511 47 179 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case475 : {n : ℕ // result n} :=
  ⟨475, accept 53 3517 167 53 3517 47 167 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case476 : {n : ℕ // result n} :=
  ⟨476, accept 53 3527 157 53 3527 47 163 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case477 : {n : ℕ // result n} :=
  ⟨477, accept 53 3529 151 53 3533 157 3271 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case478 : {n : ℕ // result n} :=
  ⟨478, accept 53 3533 149 53 3533 47 149 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case479 : {n : ℕ // result n} :=
  ⟨479, accept 53 3539 139 47 3539 53 107 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case480 : {n : ℕ // result n} :=
  ⟨480, accept 53 3541 137 53 3541 47 137 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case481 : {n : ℕ // result n} :=
  ⟨481, accept 53 3547 131 53 3547 47 131 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case482 : {n : ℕ // result n} :=
  ⟨482, accept 53 3557 127 47 3557 61 79 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case483 : {n : ℕ // result n} :=
  ⟨483, accept 53 3559 127 47 3559 59 79 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case484 : {n : ℕ // result n} :=
  ⟨484, accept 53 3571 127 53 3581 127 1277 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case485 : {n : ℕ // result n} :=
  ⟨485, accept 53 3581 113 53 3581 47 113 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case486 : {n : ℕ // result n} :=
  ⟨486, accept 53 3583 109 53 3583 47 109 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case487 : {n : ℕ // result n} :=
  ⟨487, accept 53 3593 107 47 3593 61 71 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case488 : {n : ℕ // result n} :=
  ⟨488, accept 53 3607 103 47 3607 53 83 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case489 : {n : ℕ // result n} :=
  ⟨489, accept 53 3613 101 47 3613 59 71 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case490 : {n : ℕ // result n} :=
  ⟨490, accept 53 3617 97 47 3617 61 67 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case491 : {n : ℕ // result n} :=
  ⟨491, accept 53 3623 97 53 3631 97 3191 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case492 : {n : ℕ // result n} :=
  ⟨492, accept 53 3631 97 53 3637 163 211 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case493 : {n : ℕ // result n} :=
  ⟨493, accept 53 3637 97 53 3643 101 787 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case494 : {n : ℕ // result n} :=
  ⟨494, accept 53 3643 89 53 3643 47 89 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case495 : {n : ℕ // result n} :=
  ⟨495, accept 53 3659 89 47 3659 53 71 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case496 : {n : ℕ // result n} :=
  ⟨496, accept 53 3671 89 53 3673 89 1303 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case497 : {n : ℕ // result n} :=
  ⟨497, accept 53 3673 83 53 3673 47 83 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case498 : {n : ℕ // result n} :=
  ⟨498, accept 53 3677 83 47 3677 53 67 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case499 : {n : ℕ // result n} :=
  ⟨499, accept 53 3691 79 53 3691 47 79 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case500 : {n : ℕ // result n} :=
  ⟨500, accept 53 3697 79 53 3701 83 953 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case501 : {n : ℕ // result n} :=
  ⟨501, accept 53 3701 79 53 3709 83 757 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case502 : {n : ℕ // result n} :=
  ⟨502, accept 53 3709 79 53 3719 79 1013 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case503 : {n : ℕ // result n} :=
  ⟨503, accept 53 3719 73 53 3719 47 73 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case504 : {n : ℕ // result n} :=
  ⟨504, accept 53 3727 71 47 3727 53 61 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case505 : {n : ℕ // result n} :=
  ⟨505, accept 53 3733 71 53 3739 71 2609 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case506 : {n : ℕ // result n} :=
  ⟨506, accept 53 3739 71 47 3739 53 59 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case507 : {n : ℕ // result n} :=
  ⟨507, accept 53 3761 67 53 3761 47 67 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case508 : {n : ℕ // result n} :=
  ⟨508, accept 53 3767 67 53 3769 67 2819 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case509 : {n : ℕ // result n} :=
  ⟨509, accept 53 3769 67 53 3779 67 1613 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case510 : {n : ℕ // result n} :=
  ⟨510, accept 53 3779 67 53 3793 67 1129 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case511 : {n : ℕ // result n} :=
  ⟨511, accept 53 3793 67 53 3797 101 163 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case512 : {n : ℕ // result n} :=
  ⟨512, accept 53 3797 67 53 3803 97 167 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case513 : {n : ℕ // result n} :=
  ⟨513, accept 53 3803 61 53 3803 47 61 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case514 : {n : ℕ // result n} :=
  ⟨514, accept 53 3821 61 53 3823 61 2039 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case515 : {n : ℕ // result n} :=
  ⟨515, accept 53 3823 59 53 3823 47 59 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case516 : {n : ℕ // result n} :=
  ⟨516, accept 53 3833 59 53 3847 59 2143 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case517 : {n : ℕ // result n} :=
  ⟨517, accept 53 3847 59 53 3851 59 1373 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case518 : {n : ℕ // result n} :=
  ⟨518, accept 53 3851 59 53 3853 59 1013 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case519 : {n : ℕ // result n} :=
  ⟨519, accept 53 3853 59 53 3863 61 557 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case520 : {n : ℕ // result n} :=
  ⟨520, accept 53 3863 59 53 3877 61 487 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case521 : {n : ℕ // result n} :=
  ⟨521, accept 53 3877 59 53 3881 83 151 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case522 : {n : ℕ // result n} :=
  ⟨522, accept 59 3889 2579 59 3881 3889 3907 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case523 : {n : ℕ // result n} :=
  ⟨523, accept 59 3907 1549 59 3907 53 2557 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case524 : {n : ℕ // result n} :=
  ⟨524, accept 59 3911 1109 59 3911 53 1543 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case525 : {n : ℕ // result n} :=
  ⟨525, accept 59 3917 877 59 3917 53 1103 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case526 : {n : ℕ // result n} :=
  ⟨526, accept 59 3919 709 59 3919 53 863 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case527 : {n : ℕ // result n} :=
  ⟨527, accept 59 3923 601 59 3929 751 2971 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case528 : {n : ℕ // result n} :=
  ⟨528, accept 59 3929 521 59 3931 631 2957 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case529 : {n : ℕ // result n} :=
  ⟨529, accept 59 3931 461 53 3931 61 229 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case530 : {n : ℕ // result n} :=
  ⟨530, accept 59 3943 419 59 3943 53 457 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case531 : {n : ℕ // result n} :=
  ⟨531, accept 59 3947 373 59 3947 53 409 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case532 : {n : ℕ // result n} :=
  ⟨532, accept 59 3967 347 59 3989 431 1619 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case533 : {n : ℕ // result n} :=
  ⟨533, accept 59 3989 317 53 3989 83 103 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case534 : {n : ℕ // result n} :=
  ⟨534, accept 59 4001 293 53 4001 79 107 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case535 : {n : ℕ // result n} :=
  ⟨535, accept 59 4003 271 59 4003 53 283 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case536 : {n : ℕ // result n} :=
  ⟨536, accept 59 4007 257 59 4013 271 3967 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case537 : {n : ℕ // result n} :=
  ⟨537, accept 59 4013 239 53 4013 67 127 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case538 : {n : ℕ // result n} :=
  ⟨538, accept 59 4019 227 53 4019 73 107 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case539 : {n : ℕ // result n} :=
  ⟨539, accept 59 4021 223 59 4027 229 3083 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case540 : {n : ℕ // result n} :=
  ⟨540, accept 59 4027 211 53 4027 59 151 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case541 : {n : ℕ // result n} :=
  ⟨541, accept 59 4049 193 53 4049 67 113 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case542 : {n : ℕ // result n} :=
  ⟨542, accept 59 4051 191 59 4051 53 191 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case543 : {n : ℕ // result n} :=
  ⟨543, accept 59 4057 179 53 4057 67 107 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case544 : {n : ℕ // result n} :=
  ⟨544, accept 59 4073 173 53 4073 59 131 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case545 : {n : ℕ // result n} :=
  ⟨545, accept 59 4079 163 53 4079 59 127 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case546 : {n : ℕ // result n} :=
  ⟨546, accept 59 4091 157 59 4091 53 157 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case547 : {n : ℕ // result n} :=
  ⟨547, accept 59 4093 151 59 4099 157 3331 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case548 : {n : ℕ // result n} :=
  ⟨548, accept 59 4099 149 59 4099 53 149 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case549 : {n : ℕ // result n} :=
  ⟨549, accept 59 4111 149 53 4111 59 113 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case550 : {n : ℕ // result n} :=
  ⟨550, accept 59 4127 137 59 4127 53 139 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case551 : {n : ℕ // result n} :=
  ⟨551, accept 59 4129 131 53 4129 59 107 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case552 : {n : ℕ // result n} :=
  ⟨552, accept 59 4133 127 53 4133 59 103 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case553 : {n : ℕ // result n} :=
  ⟨553, accept 59 4139 127 59 4153 127 3823 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case554 : {n : ℕ // result n} :=
  ⟨554, accept 59 4153 127 59 4157 127 1987 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case555 : {n : ℕ // result n} :=
  ⟨555, accept 59 4157 127 53 4157 59 97 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case556 : {n : ℕ // result n} :=
  ⟨556, accept 59 4159 113 53 4159 67 79 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case557 : {n : ℕ // result n} :=
  ⟨557, accept 59 4177 113 59 4201 113 3923 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case558 : {n : ℕ // result n} :=
  ⟨558, accept 59 4201 107 59 4201 53 109 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case559 : {n : ℕ // result n} :=
  ⟨559, accept 59 4211 107 59 4217 139 421 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case560 : {n : ℕ // result n} :=
  ⟨560, accept 59 4217 103 53 4217 61 83 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case561 : {n : ℕ // result n} :=
  ⟨561, accept 59 4219 101 59 4219 53 101 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case562 : {n : ℕ // result n} :=
  ⟨562, accept 59 4229 101 53 4229 59 83 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case563 : {n : ℕ // result n} :=
  ⟨563, accept 59 4231 97 59 4231 53 97 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case564 : {n : ℕ // result n} :=
  ⟨564, accept 59 4241 97 53 4241 59 79 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case565 : {n : ℕ // result n} :=
  ⟨565, accept 59 4243 97 59 4253 103 769 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case566 : {n : ℕ // result n} :=
  ⟨566, accept 59 4253 89 59 4253 53 89 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case567 : {n : ℕ // result n} :=
  ⟨567, accept 59 4259 89 59 4261 89 3907 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case568 : {n : ℕ // result n} :=
  ⟨568, accept 59 4261 89 53 4261 61 71 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case569 : {n : ℕ // result n} :=
  ⟨569, accept 59 4271 89 53 4271 59 73 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case570 : {n : ℕ // result n} :=
  ⟨570, accept 59 4273 83 59 4273 53 83 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case571 : {n : ℕ // result n} :=
  ⟨571, accept 59 4283 83 59 4289 83 2557 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case572 : {n : ℕ // result n} :=
  ⟨572, accept 59 4289 79 53 4289 61 67 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case573 : {n : ℕ // result n} :=
  ⟨573, accept 59 4297 79 59 4327 79 3947 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case574 : {n : ℕ // result n} :=
  ⟨574, accept 59 4327 79 53 4327 59 67 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case575 : {n : ℕ // result n} :=
  ⟨575, accept 59 4337 79 59 4339 79 1399 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case576 : {n : ℕ // result n} :=
  ⟨576, accept 59 4339 79 59 4349 109 227 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case577 : {n : ℕ // result n} :=
  ⟨577, accept 59 4349 73 59 4349 53 73 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case578 : {n : ℕ // result n} :=
  ⟨578, accept 59 4357 73 59 4363 73 2647 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case579 : {n : ℕ // result n} :=
  ⟨579, accept 59 4363 71 59 4363 53 71 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case580 : {n : ℕ // result n} :=
  ⟨580, accept 59 4373 71 53 4373 59 61 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case581 : {n : ℕ // result n} :=
  ⟨581, accept 59 4391 71 59 4397 71 1459 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case582 : {n : ℕ // result n} :=
  ⟨582, accept 59 4397 67 59 4397 53 67 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case583 : {n : ℕ // result n} :=
  ⟨583, accept 59 4409 67 59 4421 67 3253 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case584 : {n : ℕ // result n} :=
  ⟨584, accept 59 4421 67 59 4423 89 239 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case585 : {n : ℕ // result n} :=
  ⟨585, accept 59 4423 67 59 4441 83 277 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case586 : {n : ℕ // result n} :=
  ⟨586, accept 59 4441 67 59 4447 67 1013 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case587 : {n : ℕ // result n} :=
  ⟨587, accept 59 4447 67 59 4451 67 823 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case588 : {n : ℕ // result n} :=
  ⟨588, accept 59 4451 67 59 4457 83 233 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case589 : {n : ℕ // result n} :=
  ⟨589, accept 59 4457 61 59 4457 53 61 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case590 : {n : ℕ // result n} :=
  ⟨590, accept 59 4463 61 59 4481 61 2287 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case591 : {n : ℕ // result n} :=
  ⟨591, accept 61 4483 2971 61 4481 53 59 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case592 : {n : ℕ // result n} :=
  ⟨592, accept 61 4493 1789 61 4493 59 2969 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case593 : {n : ℕ // result n} :=
  ⟨593, accept 61 4507 1283 61 4507 59 1787 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case594 : {n : ℕ // result n} :=
  ⟨594, accept 61 4513 997 61 4513 59 1279 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case595 : {n : ℕ // result n} :=
  ⟨595, accept 61 4517 821 61 4519 1223 2459 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case596 : {n : ℕ // result n} :=
  ⟨596, accept 61 4519 701 59 4519 61 563 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case597 : {n : ℕ // result n} :=
  ⟨597, accept 61 4523 601 61 4523 59 691 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case598 : {n : ℕ // result n} :=
  ⟨598, accept 61 4547 541 61 4547 59 599 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case599 : {n : ℕ // result n} :=
  ⟨599, accept 61 4549 479 61 4561 643 1811 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case600 : {n : ℕ // result n} :=
  ⟨600, accept 61 4561 431 59 4561 79 157 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case601 : {n : ℕ // result n} :=
  ⟨601, accept 61 4567 397 59 4567 61 347 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case602 : {n : ℕ // result n} :=
  ⟨602, accept 61 4583 367 59 4583 73 173 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case603 : {n : ℕ // result n} :=
  ⟨603, accept 61 4591 337 59 4591 73 167 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case604 : {n : ℕ // result n} :=
  ⟨604, accept 61 4597 313 61 4603 337 4261 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case605 : {n : ℕ // result n} :=
  ⟨605, accept 61 4603 293 61 4603 59 311 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case606 : {n : ℕ // result n} :=
  ⟨606, accept 61 4621 277 61 4637 293 4463 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case607 : {n : ℕ // result n} :=
  ⟨607, accept 61 4637 263 61 4639 277 4111 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case608 : {n : ℕ // result n} :=
  ⟨608, accept 61 4639 251 59 4639 61 227 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case609 : {n : ℕ // result n} :=
  ⟨609, accept 61 4643 239 61 4649 251 3313 (by decide +kernel)⟩

set_option maxRecDepth 4000 in
def case610 : {n : ℕ // result n} :=
  ⟨610, accept 61 4649 223 61 4649 59 233 (by decide +kernel)⟩

end AbundantBlocks

theorem OMA.solution : OMA.R_oeis_a188342_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu
  change AbundantBlocks.result n
  interval_cases n
  · exact AbundantBlocks.case306.property
  · exact AbundantBlocks.case307.property
  · exact AbundantBlocks.case308.property
  · exact AbundantBlocks.case309.property
  · exact AbundantBlocks.case310.property
  · exact AbundantBlocks.case311.property
  · exact AbundantBlocks.case312.property
  · exact AbundantBlocks.case313.property
  · exact AbundantBlocks.case314.property
  · exact AbundantBlocks.case315.property
  · exact AbundantBlocks.case316.property
  · exact AbundantBlocks.case317.property
  · exact AbundantBlocks.case318.property
  · exact AbundantBlocks.case319.property
  · exact AbundantBlocks.case320.property
  · exact AbundantBlocks.case321.property
  · exact AbundantBlocks.case322.property
  · exact AbundantBlocks.case323.property
  · exact AbundantBlocks.case324.property
  · exact AbundantBlocks.case325.property
  · exact AbundantBlocks.case326.property
  · exact AbundantBlocks.case327.property
  · exact AbundantBlocks.case328.property
  · exact AbundantBlocks.case329.property
  · exact AbundantBlocks.case330.property
  · exact AbundantBlocks.case331.property
  · exact AbundantBlocks.case332.property
  · exact AbundantBlocks.case333.property
  · exact AbundantBlocks.case334.property
  · exact AbundantBlocks.case335.property
  · exact AbundantBlocks.case336.property
  · exact AbundantBlocks.case337.property
  · exact AbundantBlocks.case338.property
  · exact AbundantBlocks.case339.property
  · exact AbundantBlocks.case340.property
  · exact AbundantBlocks.case341.property
  · exact AbundantBlocks.case342.property
  · exact AbundantBlocks.case343.property
  · exact AbundantBlocks.case344.property
  · exact AbundantBlocks.case345.property
  · exact AbundantBlocks.case346.property
  · exact AbundantBlocks.case347.property
  · exact AbundantBlocks.case348.property
  · exact AbundantBlocks.case349.property
  · exact AbundantBlocks.case350.property
  · exact AbundantBlocks.case351.property
  · exact AbundantBlocks.case352.property
  · exact AbundantBlocks.case353.property
  · exact AbundantBlocks.case354.property
  · exact AbundantBlocks.case355.property
  · exact AbundantBlocks.case356.property
  · exact AbundantBlocks.case357.property
  · exact AbundantBlocks.case358.property
  · exact AbundantBlocks.case359.property
  · exact AbundantBlocks.case360.property
  · exact AbundantBlocks.case361.property
  · exact AbundantBlocks.case362.property
  · exact AbundantBlocks.case363.property
  · exact AbundantBlocks.case364.property
  · exact AbundantBlocks.case365.property
  · exact AbundantBlocks.case366.property
  · exact AbundantBlocks.case367.property
  · exact AbundantBlocks.case368.property
  · exact AbundantBlocks.case369.property
  · exact AbundantBlocks.case370.property
  · exact AbundantBlocks.case371.property
  · exact AbundantBlocks.case372.property
  · exact AbundantBlocks.case373.property
  · exact AbundantBlocks.case374.property
  · exact AbundantBlocks.case375.property
  · exact AbundantBlocks.case376.property
  · exact AbundantBlocks.case377.property
  · exact AbundantBlocks.case378.property
  · exact AbundantBlocks.case379.property
  · exact AbundantBlocks.case380.property
  · exact AbundantBlocks.case381.property
  · exact AbundantBlocks.case382.property
  · exact AbundantBlocks.case383.property
  · exact AbundantBlocks.case384.property
  · exact AbundantBlocks.case385.property
  · exact AbundantBlocks.case386.property
  · exact AbundantBlocks.case387.property
  · exact AbundantBlocks.case388.property
  · exact AbundantBlocks.case389.property
  · exact AbundantBlocks.case390.property
  · exact AbundantBlocks.case391.property
  · exact AbundantBlocks.case392.property
  · exact AbundantBlocks.case393.property
  · exact AbundantBlocks.case394.property
  · exact AbundantBlocks.case395.property
  · exact AbundantBlocks.case396.property
  · exact AbundantBlocks.case397.property
  · exact AbundantBlocks.case398.property
  · exact AbundantBlocks.case399.property
  · exact AbundantBlocks.case400.property
  · exact AbundantBlocks.case401.property
  · exact AbundantBlocks.case402.property
  · exact AbundantBlocks.case403.property
  · exact AbundantBlocks.case404.property
  · exact AbundantBlocks.case405.property
  · exact AbundantBlocks.case406.property
  · exact AbundantBlocks.case407.property
  · exact AbundantBlocks.case408.property
  · exact AbundantBlocks.case409.property
  · exact AbundantBlocks.case410.property
  · exact AbundantBlocks.case411.property
  · exact AbundantBlocks.case412.property
  · exact AbundantBlocks.case413.property
  · exact AbundantBlocks.case414.property
  · exact AbundantBlocks.case415.property
  · exact AbundantBlocks.case416.property
  · exact AbundantBlocks.case417.property
  · exact AbundantBlocks.case418.property
  · exact AbundantBlocks.case419.property
  · exact AbundantBlocks.case420.property
  · exact AbundantBlocks.case421.property
  · exact AbundantBlocks.case422.property
  · exact AbundantBlocks.case423.property
  · exact AbundantBlocks.case424.property
  · exact AbundantBlocks.case425.property
  · exact AbundantBlocks.case426.property
  · exact AbundantBlocks.case427.property
  · exact AbundantBlocks.case428.property
  · exact AbundantBlocks.case429.property
  · exact AbundantBlocks.case430.property
  · exact AbundantBlocks.case431.property
  · exact AbundantBlocks.case432.property
  · exact AbundantBlocks.case433.property
  · exact AbundantBlocks.case434.property
  · exact AbundantBlocks.case435.property
  · exact AbundantBlocks.case436.property
  · exact AbundantBlocks.case437.property
  · exact AbundantBlocks.case438.property
  · exact AbundantBlocks.case439.property
  · exact AbundantBlocks.case440.property
  · exact AbundantBlocks.case441.property
  · exact AbundantBlocks.case442.property
  · exact AbundantBlocks.case443.property
  · exact AbundantBlocks.case444.property
  · exact AbundantBlocks.case445.property
  · exact AbundantBlocks.case446.property
  · exact AbundantBlocks.case447.property
  · exact AbundantBlocks.case448.property
  · exact AbundantBlocks.case449.property
  · exact AbundantBlocks.case450.property
  · exact AbundantBlocks.case451.property
  · exact AbundantBlocks.case452.property
  · exact AbundantBlocks.case453.property
  · exact AbundantBlocks.case454.property
  · exact AbundantBlocks.case455.property
  · exact AbundantBlocks.case456.property
  · exact AbundantBlocks.case457.property
  · exact AbundantBlocks.case458.property
  · exact AbundantBlocks.case459.property
  · exact AbundantBlocks.case460.property
  · exact AbundantBlocks.case461.property
  · exact AbundantBlocks.case462.property
  · exact AbundantBlocks.case463.property
  · exact AbundantBlocks.case464.property
  · exact AbundantBlocks.case465.property
  · exact AbundantBlocks.case466.property
  · exact AbundantBlocks.case467.property
  · exact AbundantBlocks.case468.property
  · exact AbundantBlocks.case469.property
  · exact AbundantBlocks.case470.property
  · exact AbundantBlocks.case471.property
  · exact AbundantBlocks.case472.property
  · exact AbundantBlocks.case473.property
  · exact AbundantBlocks.case474.property
  · exact AbundantBlocks.case475.property
  · exact AbundantBlocks.case476.property
  · exact AbundantBlocks.case477.property
  · exact AbundantBlocks.case478.property
  · exact AbundantBlocks.case479.property
  · exact AbundantBlocks.case480.property
  · exact AbundantBlocks.case481.property
  · exact AbundantBlocks.case482.property
  · exact AbundantBlocks.case483.property
  · exact AbundantBlocks.case484.property
  · exact AbundantBlocks.case485.property
  · exact AbundantBlocks.case486.property
  · exact AbundantBlocks.case487.property
  · exact AbundantBlocks.case488.property
  · exact AbundantBlocks.case489.property
  · exact AbundantBlocks.case490.property
  · exact AbundantBlocks.case491.property
  · exact AbundantBlocks.case492.property
  · exact AbundantBlocks.case493.property
  · exact AbundantBlocks.case494.property
  · exact AbundantBlocks.case495.property
  · exact AbundantBlocks.case496.property
  · exact AbundantBlocks.case497.property
  · exact AbundantBlocks.case498.property
  · exact AbundantBlocks.case499.property
  · exact AbundantBlocks.case500.property
  · exact AbundantBlocks.case501.property
  · exact AbundantBlocks.case502.property
  · exact AbundantBlocks.case503.property
  · exact AbundantBlocks.case504.property
  · exact AbundantBlocks.case505.property
  · exact AbundantBlocks.case506.property
  · exact AbundantBlocks.case507.property
  · exact AbundantBlocks.case508.property
  · exact AbundantBlocks.case509.property
  · exact AbundantBlocks.case510.property
  · exact AbundantBlocks.case511.property
  · exact AbundantBlocks.case512.property
  · exact AbundantBlocks.case513.property
  · exact AbundantBlocks.case514.property
  · exact AbundantBlocks.case515.property
  · exact AbundantBlocks.case516.property
  · exact AbundantBlocks.case517.property
  · exact AbundantBlocks.case518.property
  · exact AbundantBlocks.case519.property
  · exact AbundantBlocks.case520.property
  · exact AbundantBlocks.case521.property
  · exact AbundantBlocks.case522.property
  · exact AbundantBlocks.case523.property
  · exact AbundantBlocks.case524.property
  · exact AbundantBlocks.case525.property
  · exact AbundantBlocks.case526.property
  · exact AbundantBlocks.case527.property
  · exact AbundantBlocks.case528.property
  · exact AbundantBlocks.case529.property
  · exact AbundantBlocks.case530.property
  · exact AbundantBlocks.case531.property
  · exact AbundantBlocks.case532.property
  · exact AbundantBlocks.case533.property
  · exact AbundantBlocks.case534.property
  · exact AbundantBlocks.case535.property
  · exact AbundantBlocks.case536.property
  · exact AbundantBlocks.case537.property
  · exact AbundantBlocks.case538.property
  · exact AbundantBlocks.case539.property
  · exact AbundantBlocks.case540.property
  · exact AbundantBlocks.case541.property
  · exact AbundantBlocks.case542.property
  · exact AbundantBlocks.case543.property
  · exact AbundantBlocks.case544.property
  · exact AbundantBlocks.case545.property
  · exact AbundantBlocks.case546.property
  · exact AbundantBlocks.case547.property
  · exact AbundantBlocks.case548.property
  · exact AbundantBlocks.case549.property
  · exact AbundantBlocks.case550.property
  · exact AbundantBlocks.case551.property
  · exact AbundantBlocks.case552.property
  · exact AbundantBlocks.case553.property
  · exact AbundantBlocks.case554.property
  · exact AbundantBlocks.case555.property
  · exact AbundantBlocks.case556.property
  · exact AbundantBlocks.case557.property
  · exact AbundantBlocks.case558.property
  · exact AbundantBlocks.case559.property
  · exact AbundantBlocks.case560.property
  · exact AbundantBlocks.case561.property
  · exact AbundantBlocks.case562.property
  · exact AbundantBlocks.case563.property
  · exact AbundantBlocks.case564.property
  · exact AbundantBlocks.case565.property
  · exact AbundantBlocks.case566.property
  · exact AbundantBlocks.case567.property
  · exact AbundantBlocks.case568.property
  · exact AbundantBlocks.case569.property
  · exact AbundantBlocks.case570.property
  · exact AbundantBlocks.case571.property
  · exact AbundantBlocks.case572.property
  · exact AbundantBlocks.case573.property
  · exact AbundantBlocks.case574.property
  · exact AbundantBlocks.case575.property
  · exact AbundantBlocks.case576.property
  · exact AbundantBlocks.case577.property
  · exact AbundantBlocks.case578.property
  · exact AbundantBlocks.case579.property
  · exact AbundantBlocks.case580.property
  · exact AbundantBlocks.case581.property
  · exact AbundantBlocks.case582.property
  · exact AbundantBlocks.case583.property
  · exact AbundantBlocks.case584.property
  · exact AbundantBlocks.case585.property
  · exact AbundantBlocks.case586.property
  · exact AbundantBlocks.case587.property
  · exact AbundantBlocks.case588.property
  · exact AbundantBlocks.case589.property
  · exact AbundantBlocks.case590.property
  · exact AbundantBlocks.case591.property
  · exact AbundantBlocks.case592.property
  · exact AbundantBlocks.case593.property
  · exact AbundantBlocks.case594.property
  · exact AbundantBlocks.case595.property
  · exact AbundantBlocks.case596.property
  · exact AbundantBlocks.case597.property
  · exact AbundantBlocks.case598.property
  · exact AbundantBlocks.case599.property
  · exact AbundantBlocks.case600.property
  · exact AbundantBlocks.case601.property
  · exact AbundantBlocks.case602.property
  · exact AbundantBlocks.case603.property
  · exact AbundantBlocks.case604.property
  · exact AbundantBlocks.case605.property
  · exact AbundantBlocks.case606.property
  · exact AbundantBlocks.case607.property
  · exact AbundantBlocks.case608.property
  · exact AbundantBlocks.case609.property
  · exact AbundantBlocks.case610.property
