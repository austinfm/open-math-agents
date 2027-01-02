import OMAReductions.R_oeis_a162657_R3_H2_R1_H2_R1
-- Parts of this file are adapted from proofs/oeis-a162657.R3.H2.R1.H1.lean
-- by @para1lel: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a162657.R3.H2.R1.H1.lean

/-!
Proof of `oeis-a162657.R3.H2.R1.H2.R1.H1`: for every `300 < n ≤ 600` with
`¬ Nat.Coprime (sigma 1 n) n` and a prime factor `q` of multiplicity one
(`n = N * q`, `¬ q ∣ N`), there exist `k, u > 0` with
`sigma 1 (n * k) = k * u` and `Nat.Coprime u n`.
Method: an explicit 300-entry table supplies `(k, u, facs)` for every
`301 ≤ n ≤ 600` having a multiplicity-1 prime factor (`k = 1` when
`gcd(σ(n), n) = 1`; `k ≤ 5728320` for the remaining cases, with
`k = 5728320, u = 1519` at `n = 330`). Certified multiplicative
`sigma 1 (prodFacs facs) = sigmaFacs facs` and structural `gcdAux` verify all
entries via `decide +kernel`.
-/

namespace OeisA162657R3H2R1H2R1H1Proof

open ArithmeticFunction

private def gcdAux : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | f + 1, a, b => if b == 0 then a else gcdAux f b (a % b)

private theorem gcdAux_eq_gcd :
    ∀ (k a b : ℕ), b < 2 ^ k → gcdAux (2 * k + 1) a b = Nat.gcd a b := by
  intro k
  induction k with
  | zero =>
    intro a b hb
    have hb0 : b = 0 := by omega
    subst hb0; simp [gcdAux]
  | succ k ih =>
    intro a b hb
    have heq : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
    rw [heq]
    unfold gcdAux
    by_cases hb0 : b = 0
    · subst hb0; simp
    · have hb_ne : (b == 0) = false := beq_false_of_ne hb0
      simp only [hb_ne, Bool.false_eq_true, ↓reduceIte]
      unfold gcdAux
      by_cases hr0 : a % b = 0
      · simp only [hr0, beq_self_eq_true, ↓reduceIte]
        rw [Nat.gcd_comm, Nat.gcd_rec, hr0, Nat.gcd_zero_left]
      · have hr_ne : (a % b == 0) = false := beq_false_of_ne hr0
        simp only [hr_ne, Bool.false_eq_true, ↓reduceIte]
        have hlt : b % (a % b) < 2 ^ k := by
          set r := a % b
          have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
          have hrb : r < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb0)
          have h2k : b < 2 * 2 ^ k := by rw [pow_succ'] at hb; exact hb
          by_cases h2 : 2 * r ≤ b
          · have h1 : b % r < r := Nat.mod_lt b hrpos
            omega
          · have hdiv : b / r = 1 := by apply Nat.div_eq_of_lt_le <;> omega
            have hrem : b % r = b - r := by
              have h := Nat.div_add_mod b r; rw [hdiv, mul_one] at h; omega
            omega
        rw [ih (a % b) (b % (a % b)) hlt]
        have h1 : Nat.gcd (a % b) (b % (a % b)) = Nat.gcd b (a % b) := by
          rw [Nat.gcd_comm (a % b), ← Nat.gcd_rec, Nat.gcd_comm]
        have h2 : Nat.gcd b (a % b) = Nat.gcd a b := by
          rw [Nat.gcd_comm b, ← Nat.gcd_rec, Nat.gcd_comm]
        rw [h1, h2]

private def hasDivSmall (n d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | f + 1 =>
    if d * d > n then false
    else if n % d == 0 then true
    else hasDivSmall n (d + 1) f

private def isPrimeFast (n : ℕ) : Bool :=
  decide (2 ≤ n) && !hasDivSmall n 2 25

private theorem hasDivSmall_false_of_prime {p : ℕ} (hp : p.Prime) :
    ∀ fuel d, 2 ≤ d → hasDivSmall p d fuel = false := by
  intro fuel
  induction fuel with
  | zero => intro d _; rfl
  | succ f ih =>
    intro d hd
    unfold hasDivSmall
    by_cases hgt : d * d > p
    · simp [hgt]
    · simp only [hgt, ↓reduceIte]
      have hndvd : ¬ d ∣ p := by
        intro hdvd
        rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself
        · omega
        · rw [hself] at hgt
          have : p * p > p := by nlinarith [hp.two_le]
          exact hgt this
      have hrem : (p % d == 0) = false := by
        simp [Nat.dvd_iff_mod_eq_zero.mpr.mt hndvd]
      simp only [hrem, Bool.false_eq_true, ↓reduceIte]
      exact ih (d + 1) (by omega)

private theorem hasDivSmall_true_of_not_prime {n : ℕ} (hn2 : 2 ≤ n) (hnlt : n < 601)
    (hnp : ¬ n.Prime) : hasDivSmall n 2 25 = true := by
  have hmf : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hmdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmsq : n.minFac * n.minFac ≤ n := by
    simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hnp
  have hm_lt : n.minFac < 25 := by nlinarith
  have hm_ge : 2 ≤ n.minFac := hmf.two_le
  suffices ∀ fuel d, 2 ≤ d → d ≤ n.minFac → n.minFac < d + fuel →
      hasDivSmall n d fuel = true from this 25 2 (by decide) hm_ge (by omega)
  intro fuel
  induction fuel with
  | zero => intro d _ _ h; omega
  | succ f ih =>
    intro d hd hle hlt
    unfold hasDivSmall
    have hnotgt : ¬ d * d > n := by nlinarith
    simp only [hnotgt, ↓reduceIte]
    by_cases hdiv : n % d == 0
    · simp [hdiv]
    · simp only [hdiv, Bool.false_eq_true, ↓reduceIte]
      have hdne : d ≠ n.minFac := by
        intro heq
        subst heq
        have h0 : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd hmdvd
        simp [h0] at hdiv
      exact ih (d + 1) (by omega) (by omega) (by omega)

private theorem isPrimeFast_iff {n : ℕ} (hnlt : n < 601) :
    isPrimeFast n = true ↔ n.Prime := by
  unfold isPrimeFast
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨hn2, hnd⟩
    by_contra hnp
    have ht := hasDivSmall_true_of_not_prime hn2 hnlt hnp
    rw [hnd] at ht
    simp at ht
  · intro hp
    exact ⟨hp.two_le, hasDivSmall_false_of_prime hp 25 2 (by decide)⟩

private def prodFacs : List (ℕ × ℕ) → ℕ
  | [] => 1
  | pe :: rest => pe.1 ^ pe.2 * prodFacs rest

private def sigmaPow (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => p ^ (e + 1) + sigmaPow p e

private def sigmaFacs : List (ℕ × ℕ) → ℕ
  | [] => 1
  | pe :: rest => sigmaPow pe.1 pe.2 * sigmaFacs rest

private def checkFacsGt (lo : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | pe :: rest =>
    decide (lo < pe.1) && decide (pe.1 < 601) && isPrimeFast pe.1 &&
    checkFacsGt pe.1 rest

private theorem sigma_prime_pow_eq {p : ℕ} (hp : p.Prime) :
    ∀ e : ℕ, sigma 1 (p ^ e) = sigmaPow p e := by
  intro e
  rw [sigma_one_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  induction e with
  | zero => simp [sigmaPow]
  | succ e ih =>
    rw [Finset.sum_range_succ, ih, sigmaPow, add_comm]

private theorem checkFacsGt_coprime {p : ℕ} (hp : p.Prime) :
    ∀ (l : List (ℕ × ℕ)) (lo : ℕ), p ≤ lo → checkFacsGt lo l = true →
      Nat.Coprime p (prodFacs l) := by
  intro l
  induction l with
  | nil => intro _ _ _; simp [prodFacs]
  | cons pe rest ih =>
    intro lo hle hchk
    unfold checkFacsGt at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨hlo, hbd⟩, hpb⟩, hrest⟩ := hchk
    have hq : pe.1.Prime := (isPrimeFast_iff hbd).mp hpb
    have hne : p ≠ pe.1 := by omega
    have hcop1 : Nat.Coprime p (pe.1 ^ pe.2) :=
      ((Nat.coprime_primes hp hq).mpr hne).pow_right pe.2
    have hcop2 : Nat.Coprime p (prodFacs rest) := ih pe.1 (by omega) hrest
    exact hcop1.mul_right hcop2

private theorem sigma_prodFacs_eq :
    ∀ (l : List (ℕ × ℕ)) (lo : ℕ), checkFacsGt lo l = true →
      sigma 1 (prodFacs l) = sigmaFacs l := by
  intro l
  induction l with
  | nil => intro _ _; simp [prodFacs, sigmaFacs]
  | cons pe rest ih =>
    intro lo hchk
    unfold checkFacsGt at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨_, hbd⟩, hpb⟩, hrest⟩ := hchk
    have hp : pe.1.Prime := (isPrimeFast_iff hbd).mp hpb
    have hcop : Nat.Coprime (pe.1 ^ pe.2) (prodFacs rest) :=
      (checkFacsGt_coprime hp rest pe.1 (le_refl _) hrest).pow_left pe.2
    simp only [prodFacs, sigmaFacs]
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_prime_pow_eq hp pe.2, ih pe.1 hrest]

private def hasSimplePrime (n : ℕ) : Bool :=
  (List.range 601).any fun p =>
    isPrimeFast p && (n % p == 0) && (n % (p * p) != 0)

private theorem hasSimplePrime_of_factor {n N q : ℕ} (hn600 : n ≤ 600) (hq : q.Prime)
    (hnd : ¬ q ∣ N) (heq : n = N * q) : hasSimplePrime n = true := by
  unfold hasSimplePrime
  rw [List.any_eq_true]
  have hqle : q ≤ 600 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN0
    · simp at heq; exact absurd (dvd_zero q) hnd
    · have : q ≤ N * q := Nat.le_mul_of_pos_left q hN0
      omega
  refine ⟨q, List.mem_range.mpr (by omega), ?_⟩
  have hqp : isPrimeFast q = true := (isPrimeFast_iff (by omega)).mpr hq
  have hdvd : n % q = 0 := by rw [heq]; exact Nat.mul_mod_left N q
  have hnd2 : ¬ q * q ∣ n := by
    intro h
    obtain ⟨t, ht⟩ := h
    rw [heq] at ht
    have hN : N = q * t := by
      have h1 : N * q = (q * t) * q := by linarith
      exact Nat.eq_of_mul_eq_mul_right hq.pos h1
    exact hnd ⟨t, hN⟩
  have hmod2 : n % (q * q) ≠ 0 := Nat.dvd_iff_mod_eq_zero.mpr.mt hnd2
  simp [hqp, hdvd, hmod2]

private def witnessTable : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [
  (1, 352, [(7, 1), (43, 1)]),
  (8, 589, [(2, 4), (151, 1)]),
  (3, 442, [(3, 2), (101, 1)]),
  (4, 635, [(2, 6), (19, 1)]),
  (1, 372, [(5, 1), (61, 1)]),
  (18, 847, [(2, 2), (3, 4), (17, 1)]),
  (1, 308, [(307, 1)]),
  (32, 765, [(2, 7), (7, 1), (11, 1)]),
  (1, 416, [(3, 1), (103, 1)]),
  (744, 993, [(2, 4), (3, 1), (5, 1), (31, 2)]),
  (1, 312, [(311, 1)]),
  (8, 889, [(2, 6), (3, 1), (13, 1)]),
  (1, 314, [(313, 1)]),
  (2, 553, [(2, 2), (157, 1)]),
  (18, 968, [(2, 1), (3, 4), (5, 1), (7, 1)]),
  (16, 635, [(2, 6), (79, 1)]),
  (1, 318, [(317, 1)]),
  (54, 847, [(2, 2), (3, 4), (53, 1)]),
  (1, 360, [(11, 1), (29, 1)]),
  (24, 1023, [(2, 9), (3, 1), (5, 1)]),
  (27, 484, [(3, 4), (107, 1)]),
  (64, 765, [(2, 7), (7, 1), (23, 1)]),
  (1, 360, [(17, 1), (19, 1)]),
  (0, 0, []),
  (1, 434, [(5, 2), (13, 1)]),
  (4, 615, [(2, 3), (163, 1)]),
  (1, 440, [(3, 1), (109, 1)]),
  (2, 651, [(2, 4), (41, 1)]),
  (1, 384, [(7, 1), (47, 1)]),
  (5728320, 1519, [(2, 7), (3, 5), (5, 2), (11, 1), (13, 1), (17, 1)]),
  (1, 332, [(331, 1)]),
  (4, 651, [(2, 4), (83, 1)]),
  (1, 494, [(3, 2), (37, 1)]),
  (8, 651, [(2, 4), (167, 1)]),
  (1, 408, [(5, 1), (67, 1)]),
  (24, 1105, [(2, 7), (3, 2), (7, 1)]),
  (1, 338, [(337, 1)]),
  (1, 549, [(2, 1), (13, 2)]),
  (3, 494, [(3, 2), (113, 1)]),
  (4, 837, [(2, 4), (5, 1), (17, 1)]),
  (1, 384, [(11, 1), (31, 1)]),
  (104, 1085, [(2, 4), (3, 2), (13, 1), (19, 1)]),
  (0, 0, []),
  (4, 693, [(2, 5), (43, 1)]),
  (54, 968, [(2, 1), (3, 4), (5, 1), (23, 1)]),
  (2, 609, [(2, 2), (173, 1)]),
  (1, 348, [(347, 1)]),
  (156, 1085, [(2, 4), (3, 2), (13, 1), (29, 1)]),
  (1, 350, [(349, 1)]),
  (8, 961, [(2, 4), (5, 2), (7, 1)]),
  (1, 560, [(3, 3), (13, 1)]),
  (4, 765, [(2, 7), (11, 1)]),
  (1, 354, [(353, 1)]),
  (312, 1085, [(2, 4), (3, 2), (13, 1), (59, 1)]),
  (1, 432, [(5, 1), (71, 1)]),
  (2, 675, [(2, 3), (89, 1)]),
  (9, 640, [(3, 3), (7, 1), (17, 1)]),
  (4, 675, [(2, 3), (179, 1)]),
  (1, 360, [(359, 1)]),
  (792, 1397, [(2, 6), (3, 4), (5, 1), (11, 1)]),
  (0, 0, []),
  (2, 637, [(2, 2), (181, 1)]),
  (1, 532, [(3, 1), (11, 2)]),
  (14, 855, [(2, 3), (7, 2), (13, 1)]),
  (1, 444, [(5, 1), (73, 1)]),
  (8, 961, [(2, 4), (3, 1), (61, 1)]),
  (1, 368, [(367, 1)]),
  (8, 765, [(2, 7), (23, 1)]),
  (3, 560, [(3, 3), (41, 1)]),
  (48, 1197, [(2, 5), (3, 1), (5, 1), (37, 1)]),
  (1, 432, [(7, 1), (53, 1)]),
  (96, 1105, [(2, 7), (3, 2), (31, 1)]),
  (1, 374, [(373, 1)]),
  (8, 837, [(2, 4), (11, 1), (17, 1)]),
  (3, 676, [(3, 2), (5, 3)]),
  (16, 765, [(2, 7), (47, 1)]),
  (1, 420, [(13, 1), (29, 1)]),
  (252, 1235, [(2, 3), (3, 5), (7, 2)]),
  (1, 380, [(379, 1)]),
  (20, 961, [(2, 4), (5, 2), (19, 1)]),
  (1, 512, [(3, 1), (127, 1)]),
  (64, 765, [(2, 7), (191, 1)]),
  (1, 384, [(383, 1)]),
  (3, 1105, [(2, 7), (3, 2)]),
  (1, 576, [(5, 1), (7, 1), (11, 1)]),
  (2, 679, [(2, 2), (193, 1)]),
  (1, 572, [(3, 2), (43, 1)]),
  (2, 735, [(2, 3), (97, 1)]),
  (1, 390, [(389, 1)]),
  (720, 1519, [(2, 5), (3, 3), (5, 2), (13, 1)]),
  (1, 432, [(17, 1), (23, 1)]),
  (0, 0, []),
  (3, 572, [(3, 2), (131, 1)]),
  (2, 693, [(2, 2), (197, 1)]),
  (5, 496, [(5, 2), (79, 1)]),
  (4320, 1547, [(2, 7), (3, 5), (5, 1), (11, 1)]),
  (1, 398, [(397, 1)]),
  (8, 775, [(2, 4), (199, 1)]),
  (1, 640, [(3, 1), (7, 1), (19, 1)]),
  (0, 0, []),
  (1, 402, [(401, 1)]),
  (12, 1105, [(2, 3), (3, 2), (67, 1)]),
  (1, 448, [(13, 1), (31, 1)]),
  (2, 765, [(2, 3), (101, 1)]),
  (3, 728, [(3, 5), (5, 1)]),
  (14, 855, [(2, 2), (7, 2), (29, 1)]),
  (1, 456, [(11, 1), (37, 1)]),
  (2376, 1397, [(2, 6), (3, 4), (11, 1), (17, 1)]),
  (1, 410, [(409, 1)]),
  (48, 1323, [(2, 5), (3, 1), (5, 1), (41, 1)]),
  (3, 598, [(3, 2), (137, 1)]),
  (8, 819, [(2, 5), (103, 1)]),
  (1, 480, [(7, 1), (59, 1)]),
  (3168, 1397, [(2, 6), (3, 4), (11, 1), (23, 1)]),
  (1, 504, [(5, 1), (83, 1)]),
  (2, 889, [(2, 6), (13, 1)]),
  (1, 560, [(3, 1), (139, 1)]),
  (16, 945, [(2, 5), (11, 1), (19, 1)]),
  (1, 420, [(419, 1)]),
  (48, 1651, [(2, 6), (3, 2), (5, 1), (7, 1)]),
  (1, 422, [(421, 1)]),
  (4, 795, [(2, 3), (211, 1)]),
  (3, 640, [(3, 3), (47, 1)]),
  (2, 837, [(2, 4), (53, 1)]),
  (1, 558, [(5, 2), (17, 1)]),
  (9504, 1397, [(2, 6), (3, 4), (11, 1), (71, 1)]),
  (1, 496, [(7, 1), (61, 1)]),
  (4, 837, [(2, 4), (107, 1)]),
  (18, 1120, [(2, 1), (3, 3), (11, 1), (13, 1)]),
  (8, 1023, [(2, 4), (5, 1), (43, 1)]),
  (1, 432, [(431, 1)]),
  (0, 0, []),
  (1, 434, [(433, 1)]),
  (248, 993, [(2, 4), (7, 1), (31, 2)]),
  (15, 806, [(3, 2), (5, 2), (29, 1)]),
  (2, 825, [(2, 3), (109, 1)]),
  (1, 480, [(19, 1), (23, 1)]),
  (8, 1147, [(2, 4), (3, 1), (73, 1)]),
  (1, 440, [(439, 1)]),
  (8, 1143, [(2, 6), (5, 1), (11, 1)]),
  (0, 0, []),
  (4, 945, [(2, 3), (13, 1), (17, 1)]),
  (1, 444, [(443, 1)]),
  (6, 1235, [(2, 3), (3, 2), (37, 1)]),
  (5, 558, [(5, 2), (89, 1)]),
  (32, 889, [(2, 6), (223, 1)]),
  (3, 650, [(3, 2), (149, 1)]),
  (8, 1023, [(2, 9), (7, 1)]),
  (1, 450, [(449, 1)]),
  (26, 1519, [(2, 2), (3, 2), (5, 2), (13, 1)]),
  (1, 504, [(11, 1), (41, 1)]),
  (2, 855, [(2, 3), (113, 1)]),
  (1, 608, [(3, 1), (151, 1)]),
  (4, 855, [(2, 3), (227, 1)]),
  (7, 684, [(5, 1), (7, 2), (13, 1)]),
  (120, 1651, [(2, 6), (3, 2), (5, 1), (19, 1)]),
  (1, 458, [(457, 1)]),
  (2, 805, [(2, 2), (229, 1)]),
  (9, 728, [(3, 5), (17, 1)]),
  (16, 1143, [(2, 6), (5, 1), (23, 1)]),
  (1, 462, [(461, 1)]),
  (96, 1651, [(2, 6), (3, 2), (7, 1), (11, 1)]),
  (1, 464, [(463, 1)]),
  (2, 945, [(2, 5), (29, 1)]),
  (3, 832, [(3, 2), (5, 1), (31, 1)]),
  (2, 819, [(2, 2), (233, 1)]),
  (1, 468, [(467, 1)]),
  (2688, 1705, [(2, 9), (3, 3), (7, 1), (13, 1)]),
  (1, 544, [(7, 1), (67, 1)]),
  (32, 1143, [(2, 6), (5, 1), (47, 1)]),
  (1, 632, [(3, 1), (157, 1)]),
  (4, 945, [(2, 5), (59, 1)]),
  (11, 532, [(11, 2), (43, 1)]),
  (480, 1651, [(2, 6), (3, 2), (5, 1), (79, 1)]),
  (5, 624, [(5, 3), (19, 1)]),
  (16, 1143, [(2, 6), (7, 1), (17, 1)]),
  (27, 728, [(3, 5), (53, 1)]),
  (16, 945, [(2, 5), (239, 1)]),
  (1, 480, [(479, 1)]),
  (6, 1651, [(2, 6), (3, 2), (5, 1)]),
  (1, 532, [(13, 1), (37, 1)]),
  (2, 847, [(2, 2), (241, 1)]),
  (3, 832, [(3, 2), (7, 1), (23, 1)]),
  (0, 0, []),
  (1, 588, [(5, 1), (97, 1)]),
  (3, 1093, [(2, 1), (3, 6)]),
  (1, 488, [(487, 1)]),
  (2, 961, [(2, 4), (61, 1)]),
  (1, 656, [(3, 1), (163, 1)]),
  (24, 1767, [(2, 4), (3, 1), (5, 1), (7, 2)]),
  (1, 492, [(491, 1)]),
  (156, 1519, [(2, 4), (3, 2), (13, 1), (41, 1)]),
  (1, 540, [(17, 1), (29, 1)]),
  (8, 1085, [(2, 4), (13, 1), (19, 1)]),
  (15, 992, [(3, 3), (5, 2), (11, 1)]),
  (31, 993, [(2, 4), (31, 2)]),
  (1, 576, [(7, 1), (71, 1)]),
  (312, 1519, [(2, 4), (3, 2), (13, 1), (83, 1)]),
  (1, 500, [(499, 1)]),
  (0, 0, []),
  (3, 728, [(3, 2), (167, 1)]),
  (4, 945, [(2, 3), (251, 1)]),
  (1, 504, [(503, 1)]),
  (8, 1651, [(2, 6), (3, 2), (7, 1)]),
  (1, 612, [(5, 1), (101, 1)]),
  (32, 1143, [(2, 6), (11, 1), (23, 1)]),
  (18, 1220, [(2, 1), (3, 3), (13, 2)]),
  (128, 1023, [(2, 9), (127, 1)]),
  (1, 510, [(509, 1)]),
  (40320, 2263, [(2, 8), (3, 3), (5, 2), (7, 1), (17, 1)]),
  (1, 592, [(7, 1), (73, 1)]),
  (0, 0, []),
  (1, 800, [(3, 3), (19, 1)]),
  (2, 903, [(2, 2), (257, 1)]),
  (1, 624, [(5, 1), (103, 1)]),
  (16, 1397, [(2, 6), (3, 1), (43, 1)]),
  (1, 576, [(11, 1), (47, 1)]),
  (14, 1083, [(2, 2), (7, 2), (37, 1)]),
  (3, 754, [(3, 2), (173, 1)]),
  (4, 1323, [(2, 5), (5, 1), (13, 1)]),
  (1, 522, [(521, 1)]),
  (792, 1705, [(2, 4), (3, 4), (11, 1), (29, 1)]),
  (1, 524, [(523, 1)]),
  (4, 1023, [(2, 4), (131, 1)]),
  (1, 992, [(3, 1), (5, 2), (7, 1)]),
  (8, 1023, [(2, 4), (263, 1)]),
  (1, 576, [(17, 1), (31, 1)]),
  (12, 1651, [(2, 6), (3, 2), (11, 1)]),
  (0, 0, []),
  (48, 1701, [(2, 5), (3, 1), (5, 1), (53, 1)]),
  (3, 800, [(3, 3), (59, 1)]),
  (32, 1275, [(2, 7), (7, 1), (19, 1)]),
  (1, 588, [(13, 1), (41, 1)]),
  (2376, 1705, [(2, 4), (3, 4), (11, 1), (89, 1)]),
  (1, 648, [(5, 1), (107, 1)]),
  (4, 1071, [(2, 5), (67, 1)]),
  (9, 800, [(3, 3), (179, 1)]),
  (2, 945, [(2, 2), (269, 1)]),
  (1, 684, [(7, 2), (11, 1)]),
  (2240, 2263, [(2, 8), (3, 3), (5, 2), (7, 1)]),
  (1, 542, [(541, 1)]),
  (16, 1071, [(2, 5), (271, 1)]),
  (1, 728, [(3, 1), (181, 1)]),
  (2, 1143, [(2, 6), (17, 1)]),
  (5, 682, [(5, 2), (109, 1)]),
  (312, 1891, [(2, 4), (3, 2), (7, 1), (13, 2)]),
  (1, 548, [(547, 1)]),
  (2, 1035, [(2, 3), (137, 1)]),
  (1, 806, [(3, 2), (61, 1)]),
  (48, 1953, [(2, 5), (3, 1), (5, 2), (11, 1)]),
  (1, 600, [(19, 1), (29, 1)]),
  (24, 1651, [(2, 6), (3, 2), (23, 1)]),
  (1, 640, [(7, 1), (79, 1)]),
  (2, 973, [(2, 2), (277, 1)]),
  (3, 988, [(3, 2), (5, 1), (37, 1)]),
  (4, 1085, [(2, 4), (139, 1)]),
  (1, 558, [(557, 1)]),
  (32, 1651, [(2, 6), (3, 2), (31, 1)]),
  (1, 616, [(13, 1), (43, 1)]),
  (14, 1539, [(2, 5), (5, 1), (7, 2)]),
  (162, 1456, [(2, 1), (3, 5), (11, 1), (17, 1)]),
  (2, 987, [(2, 2), (281, 1)]),
  (1, 564, [(563, 1)]),
  (48, 1651, [(2, 6), (3, 2), (47, 1)]),
  (1, 684, [(5, 1), (113, 1)]),
  (4, 1065, [(2, 3), (283, 1)]),
  (1, 968, [(3, 4), (7, 1)]),
  (8, 1143, [(2, 6), (71, 1)]),
  (1, 570, [(569, 1)]),
  (4480, 2263, [(2, 8), (3, 1), (5, 2), (7, 1), (19, 1)]),
  (1, 572, [(571, 1)]),
  (8, 1323, [(2, 5), (11, 1), (13, 1)]),
  (3, 832, [(3, 2), (191, 1)]),
  (140, 1539, [(2, 3), (5, 1), (7, 2), (41, 1)]),
  (1, 744, [(5, 2), (23, 1)]),
  (0, 0, []),
  (1, 578, [(577, 1)]),
  (1, 921, [(2, 1), (17, 2)]),
  (1, 776, [(3, 1), (193, 1)]),
  (120, 1953, [(2, 5), (3, 1), (5, 2), (29, 1)]),
  (7, 684, [(7, 2), (83, 1)]),
  (8, 1519, [(2, 4), (3, 1), (97, 1)]),
  (1, 648, [(11, 1), (53, 1)]),
  (2, 1147, [(2, 4), (73, 1)]),
  (18, 1694, [(2, 1), (3, 4), (5, 1), (13, 1)]),
  (2, 1029, [(2, 2), (293, 1)]),
  (1, 588, [(587, 1)]),
  (228, 2015, [(2, 4), (3, 2), (7, 2), (19, 1)]),
  (1, 640, [(19, 1), (31, 1)]),
  (240, 1953, [(2, 5), (3, 1), (5, 2), (59, 1)]),
  (9, 880, [(3, 3), (197, 1)]),
  (2, 1197, [(2, 5), (37, 1)]),
  (1, 594, [(593, 1)]),
  (2904, 1891, [(2, 4), (3, 4), (11, 3)]),
  (1, 864, [(5, 1), (7, 1), (17, 1)]),
  (2, 1125, [(2, 3), (149, 1)]),
  (1, 800, [(3, 1), (199, 1)]),
  (16, 1323, [(2, 5), (13, 1), (23, 1)]),
  (1, 600, [(599, 1)]),
  (224, 2263, [(2, 8), (3, 1), (5, 2), (7, 1)])
  ]

private def checkTable : ℕ → List (ℕ × ℕ × List (ℕ × ℕ)) → Bool
  | _, [] => true
  | n, (k, u, facs) :: rest =>
    let ok :=
      if n == 0 || !hasSimplePrime n then true
      else
        decide (0 < k) &&
        checkFacsGt 0 facs &&
        (prodFacs facs == n * k) &&
        (sigmaFacs facs == k * u) &&
        (gcdAux 21 u n == 1)
    ok && checkTable (n + 1) rest

private theorem checkTable_true : checkTable 301 witnessTable = true := by
  decide +kernel

private theorem checkTable_sound :
    ∀ (l : List (ℕ × ℕ × List (ℕ × ℕ))) (m : ℕ),
      checkTable m l = true →
      ∀ j, j < l.length →
        0 < m + j → m + j ≤ 600 → hasSimplePrime (m + j) = true →
        let ent := l.getD j (0, 0, [])
        0 < ent.1 ∧ sigma 1 ((m + j) * ent.1) = ent.1 * ent.2.1 ∧ Nat.Coprime ent.2.1 (m + j) := by
  intro l
  induction l with
  | nil => intro _ _ j hj; simp at hj
  | cons ent rest ih =>
    intro m hchk j hj
    rcases ent with ⟨k, u, facs⟩
    unfold checkTable at hchk
    rw [Bool.and_eq_true] at hchk
    obtain ⟨hok, hrest⟩ := hchk
    cases j with
    | zero =>
      intro hn0 hn600 hsp
      have hne0 : (m == 0) = false := beq_false_of_ne (by omega)
      have hsp' : hasSimplePrime m = true := by simpa using hsp
      simp only [hne0, hsp', Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
      obtain ⟨⟨⟨⟨hk0, hfacs⟩, hprod⟩, hsig⟩, hgcd⟩ := hok
      have hsig_eq : sigma 1 (m * k) = k * u := by
        rw [← hprod, sigma_prodFacs_eq facs 0 hfacs, hsig]
      have hcop : Nat.Coprime u m := by
        have hpow : (2:ℕ) ^ 10 = 1024 := by norm_num
        have h1 := gcdAux_eq_gcd 10 u m (by rw [hpow]; omega)
        rw [h1] at hgcd
        exact hgcd
      simpa using ⟨hk0, hsig_eq, hcop⟩
    | succ j' =>
      intro hn0 hn600 hsp
      have hres := ih (m + 1) hrest j' (by simp only [List.length_cons] at hj; omega)
        (by omega) (by omega) (by simpa [show m + 1 + j' = m + (j' + 1) by omega] using hsp)
      simpa [show m + 1 + j' = m + (j' + 1) by omega] using hres

end OeisA162657R3H2R1H2R1H1Proof

theorem OMA.solution : OMA.R_oeis_a162657_R3_H2_R1_H2_R1.H1 := by
  intro n hn300 hn600 _ hfac _
  obtain ⟨N, q, hq, hnd, heq⟩ := hfac
  have hsp : OeisA162657R3H2R1H2R1H1Proof.hasSimplePrime n = true :=
    OeisA162657R3H2R1H2R1H1Proof.hasSimplePrime_of_factor hn600 hq hnd heq
  have hlen : OeisA162657R3H2R1H2R1H1Proof.witnessTable.length = 300 := by decide +kernel
  have heq301 : 301 + (n - 301) = n := by omega
  have h := OeisA162657R3H2R1H2R1H1Proof.checkTable_sound
    OeisA162657R3H2R1H2R1H1Proof.witnessTable 301 OeisA162657R3H2R1H2R1H1Proof.checkTable_true
    (n - 301) (by omega) (by omega) (by omega) (by simpa [heq301] using hsp)
  set ent := OeisA162657R3H2R1H2R1H1Proof.witnessTable.getD (n - 301) (0, 0, [])
  exact ⟨ent.1, ent.2.1, h.1, by simpa [heq301] using h.2.1, by simpa [heq301] using h.2.2⟩
