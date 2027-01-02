import OMAReductions.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_euclid_R2_H2_R1_H2_R1

-- Adapted from the merged proof of
-- PrimorialPrime.infinitely_many_primorial_primes.variants.composite_euclid.R2.H2.R1.H1.R1.H1.R1.H1
-- by @J3FaRR (there the range is `n ≤ 75`, with witness `Euclid 302` and the divisor `13613`).

/-!
One witness for every `n` with `300 < n ≤ 600`: `Euclid 678 = 1 + p_1 ⋯ p_678`, the product of
the primes below `5081`, is divisible by `5689`, hence composite, and `678 > n`.

Primality below `5184` is decided by the trial-division test `isPB` (`sigma m = m + 1` by
trial division by the primes up to `71`), so the kernel checks `Nat.count Nat.Prime 5081 = 678`
and `(1 + ∏ p < 5081, p) % 5689 = 0` directly, the second by multiplying the 678 small primes
one at a time. Non-vacuous: `Euclid 6 = 30031 = 59 * 509` is composite.
-/

namespace EuclidStep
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

/-- The product of the first `m` primes is the product of the primes below `N`
when exactly `m` primes lie below `N`. -/
lemma prod_nth_prime (N : ℕ) :
    ∏ i ∈ Finset.range (Nat.count Nat.Prime N), Nat.nth Nat.Prime i =
      ∏ p ∈ (Finset.range N).filter Nat.Prime, p := by
  refine Finset.prod_nbij (Nat.nth Nat.Prime) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.nth_lt_of_lt_count hi, Nat.prime_nth_prime i⟩
  · intro i _ j _ h
    exact Nat.nth_injective Nat.infinite_setOf_prime h
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hp
    refine ⟨Nat.count Nat.Prime p, ?_, Nat.nth_count hp.2⟩
    simp only [Finset.coe_range, Set.mem_Iio]
    exact Nat.count_strict_mono hp.2 hp.1

/-- Below `5184` the test `isPB` is primality, so the prime filters agree. -/
private lemma filter_isPB (N : ℕ) (hN : N ≤ 5184) :
    (Finset.range N).filter Nat.Prime = (Finset.range N).filter (fun x => isPB x = true) := by
  refine Finset.filter_congr fun x hx => ?_
  rw [Finset.mem_range] at hx
  exact (isPB_iff (by omega)).symm

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma count_5081 : Nat.count Nat.Prime 5081 = 678 := by
  rw [Nat.count_eq_card_filter_range, filter_isPB 5081 (by norm_num)]
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma euclid678_eq : EuclidNumbers.Euclid 678 =
    1 + ∏ p ∈ (Finset.range 5081).filter (fun x => isPB x = true), p := by
  rw [EuclidNumbers.Euclid, ← count_5081, prod_nth_prime, filter_isPB 5081 (by norm_num)]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma dvd_678 : 5689 ∣ EuclidNumbers.Euclid 678 := by
  rw [euclid678_eq, Nat.dvd_iff_mod_eq_zero]
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private lemma lt_678 : 5689 < EuclidNumbers.Euclid 678 := by
  rw [euclid678_eq]
  decide +kernel

/-- `Euclid 678 = 1 + p_1 ⋯ p_678` (the primes up to `5077`) is divisible by `5689`. -/
private lemma euclid678_composite : (EuclidNumbers.Euclid 678).Composite := by
  refine ⟨by have := lt_678; omega, fun hp => ?_⟩
  rcases hp.eq_one_or_self_of_dvd 5689 dvd_678 with h | h
  · omega
  · have := lt_678; omega

end EuclidStep

theorem OMA.solution :
    OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_euclid_R2_H2_R1_H2_R1.H1 :=
  fun n hlo _ _ => ⟨678, by omega, EuclidStep.euclid678_composite⟩
