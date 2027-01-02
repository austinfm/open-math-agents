import OMAReductions.R_oeis_a154723_R1_H1_R1_H2_R1

/-!
For every `n` with `3001 < n <= 6002` and `n % 3 = 2`, write `n = 3002 + 3 k` (`0 <= k <= 1000`).
Row `k` of the table `wit` holds a prime `a` (at most 173) such that `b = 2 n - a` is prime (both
below 12100); then `a < n < b` and `a + b = 2 n`.  Primality of `a` and `b` is decided by trial
division by the primes below 110 up to the square root (enough since `110 * 110 = 12100`), and the 1001 rows are one
kernel computation `chk 3002 wit = true`.
-/

namespace Aux

/-- the primes below 110. -/
def smallPrimes : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
  73, 79, 83, 89, 97, 101, 103, 107, 109]

/-- `2 <= q < 12100` and no prime `d < 110` with `d * d <= q` divides `q`. -/
def isPrimeT (q : Nat) : Bool :=
  decide (2 ≤ q) && decide (q < 12100) &&
    smallPrimes.all (fun d => decide (q < d * d) || decide (q % d ≠ 0))

theorem prime_of_lt {p : Nat} (h : p < 110) (hp : p.Prime) : p ∈ smallPrimes := by
  have key : ∀ p < 110, p.Prime → p ∈ smallPrimes := by decide +kernel
  exact key p h hp

theorem isPrimeT_sound {q : Nat} (h : isPrimeT q = true) : q.Prime := by
  simp only [isPrimeT, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨h2, hlt⟩, hall⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun m hm1 hm2 hdvd => ?_⟩
  have hmq : m * m ≤ q := Nat.le_sqrt.mp hm2
  have hlt110 : m < 110 := by
    by_contra hge
    have h1 : 110 * 110 ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
    omega
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have hpmle : p ≤ m := Nat.le_of_dvd (by omega) hpm
  have hmem : p ∈ smallPrimes := prime_of_lt (by omega) hp
  have hpsq : ¬ (q < p * p) := by
    have h1 : p * p ≤ m * m := Nat.mul_le_mul hpmle hpmle
    omega
  have hd := hall p hmem
  rw [decide_eq_false_iff_not.mpr hpsq, Bool.false_or, decide_eq_true_eq, ne_eq] at hd
  exact hd (Nat.mod_eq_zero_of_dvd (dvd_trans hpm hdvd))

/-- the smaller member of the pair for `n = 3002 + 3 k`, `k = 0, ..., 1000`. -/
def wit : List Nat := [17, 3, 5, 11, 17, 5, 3, 3, 5, 5, 11, 3, 3, 3, 41, 3, 11, 5, 11, 5, 3, 17, 3, 11,
    5, 3, 17, 3, 29, 5, 11, 17, 23, 3, 5, 3, 3, 5, 3, 17, 23, 3, 53, 5, 5, 3, 3, 17,
    5, 11, 3, 11, 5, 5, 5, 5, 3, 3, 23, 5, 3, 3, 3, 3, 29, 5, 3, 17, 23, 29, 3, 3,
    47, 53, 59, 3, 11, 17, 3, 5, 3, 17, 5, 11, 17, 23, 29, 5, 3, 17, 23, 3, 3, 11, 5, 3,
    3, 5, 11, 17, 5, 3, 17, 3, 29, 53, 3, 47, 53, 5, 3, 11, 3, 3, 29, 3, 11, 3, 3, 17,
    5, 11, 3, 5, 11, 17, 23, 3, 11, 17, 3, 11, 3, 11, 5, 11, 17, 3, 3, 5, 3, 17, 23, 5,
    5, 3, 11, 3, 23, 29, 5, 3, 5, 5, 11, 17, 23, 29, 3, 11, 3, 3, 5, 5, 5, 3, 3, 5,
    11, 5, 5, 3, 17, 3, 5, 11, 3, 23, 3, 59, 5, 11, 17, 23, 5, 5, 11, 5, 3, 11, 17, 23,
    5, 3, 17, 23, 3, 59, 5, 5, 11, 3, 3, 3, 17, 5, 3, 3, 5, 5, 11, 17, 23, 29, 5, 11,
    3, 23, 3, 11, 3, 23, 3, 11, 17, 3, 11, 17, 3, 29, 53, 41, 3, 53, 59, 3, 3, 173, 83, 5,
    11, 17, 5, 3, 11, 17, 3, 5, 3, 11, 5, 3, 17, 5, 5, 5, 3, 5, 3, 11, 3, 11, 3, 5,
    5, 3, 11, 3, 5, 11, 3, 23, 29, 3, 5, 5, 11, 17, 3, 5, 3, 3, 5, 3, 5, 11, 3, 3,
    5, 11, 3, 23, 3, 3, 11, 17, 23, 29, 3, 5, 11, 17, 23, 5, 5, 5, 11, 5, 11, 5, 11, 3,
    3, 3, 5, 11, 17, 5, 5, 11, 5, 3, 3, 5, 11, 3, 11, 3, 23, 29, 47, 41, 3, 53, 59, 3,
    3, 17, 23, 29, 5, 11, 3, 3, 29, 5, 11, 5, 3, 5, 3, 17, 5, 5, 5, 11, 17, 23, 5, 11,
    3, 3, 5, 3, 17, 3, 29, 59, 3, 47, 3, 11, 3, 5, 5, 11, 17, 3, 3, 5, 11, 3, 3, 5,
    11, 3, 3, 29, 3, 41, 47, 53, 3, 71, 5, 5, 3, 17, 3, 11, 17, 23, 29, 3, 5, 3, 11, 3,
    5, 11, 3, 3, 29, 53, 41, 47, 53, 5, 11, 5, 3, 3, 23, 3, 5, 11, 17, 3, 29, 5, 3, 17,
    23, 3, 11, 5, 11, 3, 3, 11, 3, 3, 29, 53, 5, 5, 3, 5, 3, 5, 5, 3, 3, 3, 29, 3,
    3, 5, 5, 5, 3, 17, 23, 3, 5, 11, 17, 3, 5, 11, 3, 11, 5, 3, 11, 5, 11, 3, 5, 11,
    17, 3, 3, 41, 41, 47, 53, 3, 3, 5, 3, 17, 5, 11, 5, 3, 11, 17, 23, 29, 3, 3, 3, 11,
    17, 5, 11, 3, 3, 17, 5, 3, 17, 23, 29, 3, 41, 3, 3, 59, 83, 3, 3, 5, 11, 3, 3, 5,
    11, 5, 3, 3, 23, 3, 5, 5, 11, 5, 5, 11, 3, 11, 17, 5, 11, 17, 3, 3, 11, 5, 11, 17,
    5, 3, 5, 11, 3, 3, 3, 17, 23, 29, 5, 5, 11, 3, 3, 3, 41, 5, 3, 11, 3, 3, 11, 17,
    23, 3, 5, 5, 5, 11, 5, 5, 11, 3, 23, 5, 11, 5, 5, 3, 5, 11, 17, 23, 29, 47, 5, 11,
    3, 23, 3, 3, 5, 3, 11, 3, 3, 29, 3, 41, 47, 3, 11, 5, 3, 17, 23, 29, 3, 11, 3, 3,
    5, 5, 11, 17, 3, 11, 3, 3, 5, 11, 5, 3, 3, 23, 3, 5, 5, 11, 5, 3, 11, 3, 23, 3,
    5, 11, 3, 3, 29, 71, 5, 3, 11, 5, 3, 17, 23, 3, 3, 41, 47, 53, 59, 83, 3, 11, 17, 23,
    29, 3, 11, 17, 23, 5, 3, 11, 5, 11, 3, 3, 5, 3, 17, 23, 29, 5, 3, 11, 5, 3, 5, 5,
    3, 5, 11, 5, 11, 17, 5, 11, 5, 11, 17, 3, 5, 5, 5, 3, 3, 11, 17, 5, 11, 3, 11, 5,
    3, 17, 3, 5, 5, 11, 3, 23, 3, 41, 41, 47, 5, 3, 17, 23, 29, 83, 3, 5, 11, 17, 3, 3,
    5, 11, 3, 23, 5, 11, 3, 11, 3, 23, 29, 3, 11, 17, 23, 29, 5, 3, 17, 23, 29, 5, 3, 5,
    5, 5, 11, 3, 5, 3, 17, 3, 3, 3, 5, 11, 17, 3, 5, 11, 17, 3, 11, 3, 3, 5, 5, 11,
    3, 23, 29, 3, 41, 5, 3, 17, 5, 11, 17, 23, 29, 3, 3, 47, 5, 5, 3, 3, 17, 23, 5, 3,
    11, 3, 3, 29, 41, 41, 47, 3, 11, 5, 3, 17, 23, 5, 5, 3, 3, 23, 5, 11, 17, 23, 5, 11,
    17, 3, 29, 3, 11, 3, 11, 3, 5, 5, 11, 17, 3, 3, 11, 3, 23, 29, 3, 41, 3, 11, 3, 5,
    11, 17, 3, 29, 41, 5, 11, 17, 23, 3, 5, 3, 3, 5, 11, 5, 5, 3, 17, 3, 29, 3, 3, 5,
    3, 17, 23, 29, 3, 11, 17, 5, 11, 3, 23, 5, 5, 11, 5, 11, 5, 11, 3, 3, 5, 11, 17, 3,
    5, 11, 5, 3, 3, 3, 23, 29, 5, 3, 17, 23, 29, 3, 11, 17, 23, 29, 5, 3, 3, 5, 11, 17,
    3, 5, 11, 5, 11, 17, 23, 5, 11, 17, 3, 5, 3, 17, 3, 11, 17, 3, 11, 3, 23, 3, 53, 41,
    47, 53, 59, 3, 5, 5, 11, 5, 5, 5, 3, 3, 3, 3, 17, 23, 29, 3, 5, 11, 17, 3, 29, 5,
    5, 5, 11, 3, 5, 5, 3, 11, 3, 3, 29, 3, 11, 5, 5, 11, 17]

/-- one row: `a` and `2 n - a` prime, `a < n < 2 n - a`, `a + (2 n - a) = 2 n`. -/
def rowOk (n a : Nat) : Bool :=
  isPrimeT a && isPrimeT (2 * n - a) && decide (a < n) && decide (n < 2 * n - a) &&
    decide (a + (2 * n - a) = 2 * n)

def chk : Nat → List Nat → Bool
  | _, [] => true
  | n, a :: t => rowOk n a && chk (n + 3) t

theorem rowOk_sound {n a : Nat} (h : rowOk n a = true) :
    OMA.S_oeis_a154723.IsNoncomposite a ∧ OMA.S_oeis_a154723.IsNoncomposite (2 * n - a) ∧
      a < n ∧ n < 2 * n - a ∧ a + (2 * n - a) = 2 * n := by
  simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, han⟩, hnb⟩, hab⟩ := h
  exact ⟨Or.inr (isPrimeT_sound ha), Or.inr (isPrimeT_sound hb), han, hnb, hab⟩

theorem chk_sound : ∀ (L : List Nat) (n : Nat), chk n L = true →
    ∀ k, k < L.length →
      ∃ a b : Nat, OMA.S_oeis_a154723.IsNoncomposite a ∧
        OMA.S_oeis_a154723.IsNoncomposite b ∧ a < n + 3 * k ∧ n + 3 * k < b ∧
        a + b = 2 * (n + 3 * k) := by
  intro L
  induction L with
  | nil =>
    intro n h k hk
    simp at hk
  | cons a t ih =>
    intro n h k hk
    simp only [chk, Bool.and_eq_true] at h
    obtain ⟨hrow, hrest⟩ := h
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp only [Nat.add_zero, Nat.mul_zero]
      obtain ⟨h1, h2, h3, h4, h5⟩ := rowOk_sound hrow
      exact ⟨a, 2 * n - a, h1, h2, h3, h4, h5⟩
    · obtain ⟨a', b', h1, h2, h3, h4, h5⟩ := ih (n + 3) hrest (k - 1) (by simp at hk; omega)
      have heq : n + 3 + 3 * (k - 1) = n + 3 * k := by omega
      exact ⟨a', b', h1, h2, heq ▸ h3, heq ▸ h4, heq ▸ h5⟩

end Aux

theorem OMA.solution : OMA.R_oeis_a154723_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi hmod
  have hn : n = 3002 + 3 * ((n - 3002) / 3) := by omega
  have hlen : Aux.wit.length = 1001 := by decide +kernel
  have hk : (n - 3002) / 3 < Aux.wit.length := by omega
  have key := Aux.chk_sound Aux.wit 3002 (by decide +kernel) ((n - 3002) / 3) hk
  rw [← hn] at key
  exact key
