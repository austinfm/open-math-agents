import OMAReductions.R_mo_509519_R2_H2_R1_H2_R1
import Mathlib.Tactic.Order

/-!
For indices i in (300, 600], gap i is at most 34, while gap 216 equals 34
(primes 1327 and 1361). Hence a record i > 300, which would need gap i
strictly larger than gap 216, is impossible. The literal prime table from
index 216 to 601 is checked in the kernel with trial division, and counts are
propagated across the intervals with no intervening primes.
-/

namespace Aux

open OMA.S_mo_509519

private def noDiv (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f+1, d => if n < d * d then true else if n % d = 0 then false else noDiv n f (d + 1)

private def isP (n : ℕ) : Bool := decide (2 ≤ n) && noDiv n n 2

private theorem noDiv_true {n : ℕ} : ∀ f d, noDiv n f d = true → n < (d + f) * (d + f) →
    ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n := by
  intro f
  induction f with
  | zero =>
    intro d _ hlt m hdm hmm
    simp at hlt
    exfalso; have := Nat.mul_le_mul hdm hdm; omega
  | succ f ih =>
    intro d h hlt m hdm hmm
    simp only [noDiv] at h
    by_cases h1 : n < d * d
    · exfalso; have := Nat.mul_le_mul hdm hdm; omega
    · rw [if_neg h1] at h
      by_cases h2 : n % d = 0
      · rw [if_pos h2] at h; exact absurd h (by simp)
      · rw [if_neg h2] at h
        rcases Nat.eq_or_lt_of_le hdm with rfl | hlt'
        · intro hd; exact h2 (Nat.mod_eq_zero_of_dvd hd)
        · exact ih (d + 1) h (by rw [show d + 1 + f = d + (f + 1) by omega]; exact hlt) m hlt' hmm

private theorem noDiv_false {n : ℕ} : ∀ f d, 1 ≤ d → noDiv n f d = false →
    ∃ m, d ≤ m ∧ m * m ≤ n ∧ m ∣ n := by
  intro f
  induction f with
  | zero => intro d _ h; simp [noDiv] at h
  | succ f ih =>
    intro d hd h
    simp only [noDiv] at h
    by_cases h1 : n < d * d
    · rw [if_pos h1] at h; exact absurd h (by simp)
    · rw [if_neg h1] at h
      by_cases h2 : n % d = 0
      · exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
      · rw [if_neg h2] at h
        obtain ⟨m, hm1, hm2, hm3⟩ := ih (d + 1) (by omega) h
        exact ⟨m, by omega, hm2, hm3⟩

private theorem isP_iff (n : ℕ) : isP n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  constructor
  · intro h
    simp only [isP, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨h.1, fun m hm2 hms => ?_⟩
    have hmm : m * m ≤ n := Nat.le_sqrt.mp hms
    exact noDiv_true n 2 h.2 (by nlinarith) m hm2 hmm
  · rintro ⟨h2, h⟩
    simp only [isP, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨h2, ?_⟩
    cases hb : noDiv n n 2
    · obtain ⟨m, hm1, hm2, hm3⟩ := noDiv_false n 2 (by omega) hb
      exact absurd hm3 (h m hm1 (Nat.le_sqrt.mpr hm2))
    · rfl

private def cnt : ℕ → ℕ
  | 0 => 0
  | n+1 => cnt n + if isP n then 1 else 0

private theorem cnt_eq : ∀ n, cnt n = Nat.count Nat.Prime n := by
  intro n
  induction n with
  | zero => simp [cnt]
  | succ n ih =>
    rw [cnt, ih, Nat.count_succ]
    congr 1
    by_cases h : n.Prime
    · rw [if_pos ((isP_iff n).mpr h), if_pos h]
    · rw [if_neg (fun h' => h ((isP_iff n).mp h')), if_neg h]

private theorem cnt_add_const (a b : ℕ) (hab : a ≤ b)
    (hno : ∀ x, a ≤ x → x < b → isP x = false) : cnt b = cnt a := by
  revert hno
  refine Nat.le_induction ?base ?step b hab
  · intro _; rfl
  · intro n han ih hno
    rw [cnt, ih (fun x hx hxn => hno x hx (by omega))]
    have hn : isP n = false := hno n (by omega) (by omega)
    rw [hn]
    simp

private theorem cnt_step_prime {a b : ℕ} (hab : a < b)
    (hpa : isP a = true)
    (hno : ∀ x, a < x → x < b → isP x = false)
    (hpb : isP b = true) :
    cnt b = cnt a + 1 := by
  have h1 : cnt b = cnt (a + 1) := by
    apply cnt_add_const (a + 1) b (by omega)
    intro x hx1 hxb
    exact hno x (by omega) hxb
  have h2 : cnt (a + 1) = cnt a + 1 := by
    rw [cnt, if_pos hpa]
  rw [h1, h2]

private theorem all_true {p : Nat → Bool} {l : List Nat} (h : l.all p = true) :
    ∀ x ∈ l, p x = true := by
  induction l with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    intro x hx
    simp only [List.all_cons] at h
    rw [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h.1
    · exact ih h.2 x hmem

private theorem range_all {p : Nat → Bool} {n : Nat} (h : (List.range n).all p = true) :
    ∀ i < n, p i = true := fun i hi => all_true h i (List.mem_range.mpr hi)

private def nthL : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: r, k + 1 => nthL r k

private def okStep (a b : ℕ) : Bool :=
  isP b && decide (a < b) && decide (b - a ≤ 34) &&
    (List.range (b - a - 1)).all (fun j => !isP (a + 1 + j))

private def P : List ℕ := [1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423]

private theorem chk_ok :
    (List.range P.length).all (fun k =>
      isP (nthL P k) &&
        (if k + 1 < P.length then okStep (nthL P k) (nthL P (k + 1)) else true)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem chk_len : P.length = 386 := by decide

private theorem chk_spec (k : ℕ) (hk : k + 1 < P.length) :
    isP (nthL P k) = true ∧ isP (nthL P (k + 1)) = true ∧
    nthL P k < nthL P (k + 1) ∧ nthL P (k + 1) - nthL P k ≤ 34 ∧
    (∀ x, nthL P k < x → x < nthL P (k + 1) → isP x = false) := by
  have hk0 : k < P.length := by omega
  have hrange := range_all chk_ok k hk0
  rw [if_pos hk] at hrange
  rw [Bool.and_eq_true] at hrange
  rcases hrange with ⟨hpa, hstep⟩
  unfold okStep at hstep
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hstep
  rcases hstep with ⟨⟨⟨hpb, hlt⟩, hdiff⟩, hnoall⟩
  have hno : ∀ x, nthL P k < x → x < nthL P (k + 1) → isP x = false := by
    intro x hx1 hx2
    have hmem := range_all hnoall (x - nthL P k - 1) (by omega)
    have heq : nthL P k + 1 + (x - nthL P k - 1) = x := by omega
    rw [heq] at hmem
    cases hb : isP x with
    | false => rfl
    | true =>
        rw [hb] at hmem
        exact absurd hmem (by decide)
  exact ⟨hpa, hpb, hlt, hdiff, hno⟩

private theorem cnt_base : cnt 1327 = 216 := by decide +kernel

private theorem p0 : nthL P 0 = 1327 := by decide
private theorem p1 : nthL P 1 = 1361 := by decide

set_option maxRecDepth 20000 in
private theorem table_props : ∀ k, k < P.length →
    cnt (nthL P k) = 216 + k ∧ Nat.nth Nat.Prime (216 + k) = nthL P k := by
  intro k
  induction k with
  | zero =>
    intro hk
    have hcnt : cnt (nthL P 0) = 216 := by rw [p0]; exact cnt_base
    have hp : isP (nthL P 0) = true := (chk_spec 0 (by rw [chk_len]; omega)).1
    refine ⟨hcnt, ?_⟩
    have hc : Nat.count Nat.Prime (nthL P 0) = 216 := by
      rw [← cnt_eq]; exact hcnt
    change Nat.nth Nat.Prime 216 = nthL P 0
    rw [← hc]
    exact Nat.nth_count (p := Nat.Prime) ((isP_iff (nthL P 0)).mp hp)
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    have hspec := chk_spec k (by omega)
    have hpb := hspec.2.1
    have hcnt := cnt_step_prime hspec.2.2.1 hspec.1 hspec.2.2.2.2 hpb
    have hcnt' : cnt (nthL P (k + 1)) = 216 + (k + 1) := by omega
    refine ⟨hcnt', ?_⟩
    have hc : Nat.count Nat.Prime (nthL P (k + 1)) = 216 + (k + 1) := by
      rw [← cnt_eq]; exact hcnt'
    change Nat.nth Nat.Prime (216 + (k + 1)) = nthL P (k + 1)
    rw [← hc]
    exact Nat.nth_count (p := Nat.Prime) ((isP_iff (nthL P (k + 1))).mp hpb)

end Aux

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution :
    OMA.R_mo_509519_R2_H2_R1_H2_R1.H1 := by
  intro i hi1 hi2 hbig hrec
  exfalso
  have hlen := Aux.chk_len
  have hP0 := Aux.p0
  have hP1 := Aux.p1
  have hn216 := (Aux.table_props 0 (by omega)).2
  have hn217 := (Aux.table_props 1 (by omega)).2
  have hgap216 : OMA.S_mo_509519.gap 216 = 34 := by
    rw [OMA.S_mo_509519.gap]
    rw [show 216 + 1 = 217 by norm_num, hn217, hn216, hP1, hP0]
  have hki : i - 216 < Aux.P.length := by omega
  have hspec := Aux.chk_spec (i - 216) (by omega)
  have hni := (Aux.table_props (i - 216) hki).2
  have hni1 := (Aux.table_props (i - 216 + 1) (by omega)).2
  have hgap_le : OMA.S_mo_509519.gap i ≤ 34 := by
    have hleft : Nat.nth Nat.Prime (i + 1) = Aux.nthL Aux.P (i - 216 + 1) := by
      rw [show i + 1 = 216 + (i - 216 + 1) by omega]
      exact hni1
    have hright : Nat.nth Nat.Prime i = Aux.nthL Aux.P (i - 216) := by
      have h := hni
      rw [show 216 + (i - 216) = i by omega] at h
      exact h
    rw [OMA.S_mo_509519.gap, hleft, hright]
    exact hspec.2.2.2.1
  have hrec216 : OMA.S_mo_509519.gap 216 < OMA.S_mo_509519.gap i := hrec 216 (by omega)
  omega
