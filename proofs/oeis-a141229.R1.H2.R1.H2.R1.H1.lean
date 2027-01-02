import OMAReductions.R_oeis_a141229_R1_H2_R1_H2_R1
import Mathlib
/-!
For every prime p with 300 < p <= 600 and 2 a primitive root mod p (orderOf 2 = p - 1),
the number of cyclotomic cosets of doubling mod p^3 is four: the orbits are the four
gcd classes 1, p, p^2, p^3.  The proof checks by kernel that 2^(p-1) != 1 mod p^2 on
301..600, lifts the order of 2 to p^2 and p^3, and shows that every unit mod p^k is a
power of 2 because the powers of 2 exhaust the totient many units.
-/

namespace Aux

open OMA.S_oeis_a141229

def wchk : List ℕ → Bool
  | [] => true
  | p :: ps => decide (2 ^ (p - 1) % (p * p) ≠ 1 % (p * p)) && wchk ps

theorem wchk_true : wchk (List.range' 301 300) = true := by decide +kernel

theorem wchk_spec {l : List ℕ} (h : wchk l = true) :
    ∀ p ∈ l, 2 ^ (p - 1) % (p * p) ≠ 1 % (p * p) := by
  induction l with
  | nil => intro p hp; simp at hp
  | cons a t ih =>
    intro p hp
    simp only [wchk, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h.1
    · exact ih h.2 p hp

theorem wief_mod {p : ℕ} (h1 : 300 < p) (h2 : p ≤ 600) :
    2 ^ (p - 1) % (p * p) ≠ 1 % (p * p) := by
  refine wchk_spec wchk_true p ?_
  rw [List.mem_range']
  exact ⟨p - 301, by omega, by omega⟩

theorem wief_not_dvd {p : ℕ} (h1 : 300 < p) (h2 : p ≤ 600) :
    ¬ (p * p ∣ 2 ^ (p - 1) - 1) := by
  intro hd
  have h := wief_mod h1 h2
  obtain ⟨q, hq⟩ := hd
  have hp2 : 2 ≤ p := by omega
  have hle : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ _ (by norm_num)
  have heq : 2 ^ (p - 1) = 1 + (p * p) * q := by omega
  have h1lt : 1 < p * p := by nlinarith
  apply h
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1lt]

theorem pow_one_add_sq {R : Type*} [CommRing R] {x : R} (hx : x ^ 2 = 0) (n : ℕ) :
    (1 + x) ^ n = 1 + (n : R) * x := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    have hxx : x * x = 0 := by rw [← pow_two]; exact hx
    calc (1 + (k : R) * x) * (1 + x) = 1 + x + (k : R) * x + (k : R) * (x * x) := by ring
      _ = 1 + x + (k : R) * x := by rw [hxx, mul_zero, add_zero]
      _ = 1 + ((k : R) + 1) * x := by ring
      _ = 1 + ((k + 1 : ℕ) : R) * x := by push_cast; ring

theorem pow_one_add_cube {R : Type*} [CommRing R] {x : R} (hx : x ^ 3 = 0) {p : ℕ}
    (hp : 2 ≤ p) :
    (1 + x) ^ p = 1 + (p : R) * x + ((p.choose 2 : ℕ) : R) * x ^ 2 := by
  have h := add_pow x 1 p
  rw [add_comm x 1] at h
  rw [h]
  simp only [one_pow, mul_one]
  have hsum : ∑ k ∈ Finset.range (p + 1), x ^ k * ((p.choose k : ℕ) : R)
      = ∑ k ∈ Finset.range 3, x ^ k * ((p.choose k : ℕ) : R) := by
    rw [← Finset.sum_sdiff (Finset.range_subset_range.mpr (by omega : 3 ≤ p + 1))]
    have hz : ∑ k ∈ Finset.range (p + 1) \ Finset.range 3,
        x ^ k * ((p.choose k : ℕ) : R) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      simp only [Finset.mem_sdiff, Finset.mem_range] at hk
      obtain ⟨h1, h2⟩ := hk
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
      have hx0 : x ^ (j + 3) = 0 := by rw [pow_add]; simp [hx]
      rw [hx0, zero_mul]
    rw [hz, zero_add]
  rw [hsum]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.cast_one, Nat.cast_zero, pow_zero, one_mul, pow_one, mul_one,
    Nat.cast_ofNat, zero_mul, add_zero]
  ring

theorem pow_zmod_eq_one_iff (p : ℕ) (hp : 0 < p) (k : ℕ) :
    ((2 : ZMod p) ^ k = 1) ↔ (p ∣ 2 ^ k - 1) := by
  have hle : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  constructor
  · intro h
    have h1 : ((2 ^ k : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      push_cast
      exact h
    rw [ZMod.natCast_eq_natCast_iff] at h1
    exact (Nat.modEq_iff_dvd' hle).mp h1.symm
  · intro hd
    have h1 : (1 : ℕ) ≡ 2 ^ k [MOD p] := (Nat.modEq_iff_dvd' hle).mpr hd
    have h2 : ((2 ^ k : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff]
      exact h1.symm
    push_cast at h2
    exact h2

theorem pow_eq_one_of_zmod (p : ℕ) (hp : p.Prime) {r r' k : ℕ} (hr : r' ≤ r) (hr' : 1 ≤ r')
    (h : (2 : ZMod (p ^ r)) ^ k = 1) : (2 : ZMod (p ^ r')) ^ k = 1 := by
  have hd : p ^ r ∣ 2 ^ k - 1 := (pow_zmod_eq_one_iff (p ^ r) (pow_pos hp.pos r) k).mp h
  have hpd : p ^ r' ∣ p ^ r := Nat.pow_dvd_pow p hr
  exact (pow_zmod_eq_one_iff (p ^ r') (pow_pos hp.pos r') k).mpr (dvd_trans hpd hd)

/- modular order of 2 modulo p ^ 2 and p ^ 3 -/

theorem orderOf_p2 {p : ℕ} (hp : p.Prime) (h300 : 300 < p) (h600 : p ≤ 600)
    (hord : orderOf (2 : ZMod p) = p - 1) :
    orderOf (2 : ZMod (p ^ 2)) = p * (p - 1) := by
  have hp2 : 2 ≤ p := by omega
  have hpow1 : (2 : ZMod p) ^ (p - 1) = 1 := by
    rw [← hord]; exact pow_orderOf_eq_one 2
  have hd1 : p ∣ 2 ^ (p - 1) - 1 := (pow_zmod_eq_one_iff p hp.pos (p - 1)).mp hpow1
  obtain ⟨c, hc⟩ := hd1
  have hle : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ _ (by norm_num)
  have hval : 2 ^ (p - 1) = 1 + p * c := by omega
  have hpc : ¬ (p ∣ c) := by
    intro hdvd
    obtain ⟨k, hk⟩ := hdvd
    exact wief_not_dvd h300 h600 ⟨k, by rw [hc, hk]; ring⟩
  have hx2 : ((p * c : ℕ) : ZMod (p ^ 2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact ⟨c ^ 2, by ring⟩
  have hpow2 : (2 : ZMod (p ^ 2)) ^ (p - 1) = 1 + ((p * c : ℕ) : ZMod (p ^ 2)) := by
    have h1 : ((2 ^ (p - 1) : ℕ) : ZMod (p ^ 2)) = ((1 + p * c : ℕ) : ZMod (p ^ 2)) := by
      rw [hval]
    push_cast at h1
    simpa using h1
  have h2d : (2 : ZMod (p ^ 2)) ^ (p * (p - 1)) = 1 := by
    rw [show p * (p - 1) = (p - 1) * p by ring, pow_mul, hpow2, pow_one_add_sq hx2]
    have h0 : (p : ZMod (p ^ 2)) * ((p * c : ℕ) : ZMod (p ^ 2)) = 0 := by
      have h1 : (p : ZMod (p ^ 2)) * ((p * c : ℕ) : ZMod (p ^ 2)) =
          ((p ^ 2 * c : ℕ) : ZMod (p ^ 2)) := by push_cast; ring
      rw [h1, ZMod.natCast_eq_zero_iff]
      exact ⟨c, by ring⟩
    rw [h0, add_zero]
  have h2ne : (2 : ZMod (p ^ 2)) ^ (p - 1) ≠ 1 := by
    intro h
    have h' : p ^ 2 ∣ 2 ^ (p - 1) - 1 :=
      (pow_zmod_eq_one_iff (p ^ 2) (pow_pos hp.pos 2) (p - 1)).mp h
    rw [pow_two] at h'
    exact wief_not_dvd h300 h600 h'
  have hdvd : orderOf (2 : ZMod (p ^ 2)) ∣ p * (p - 1) :=
    orderOf_dvd_iff_pow_eq_one.mpr h2d
  have hdp : (p - 1) ∣ orderOf (2 : ZMod (p ^ 2)) := by
    rw [← hord, orderOf_dvd_iff_pow_eq_one]
    have h := pow_eq_one_of_zmod p hp (by norm_num : 1 ≤ 2) (by norm_num : 1 ≤ 1)
      (pow_orderOf_eq_one (2 : ZMod (p ^ 2)))
    rw [pow_one] at h
    exact h
  obtain ⟨m, hm⟩ := hdp
  have hmp : m ∣ p := by
    obtain ⟨k, hk⟩ := hdvd
    have hpm : p * (p - 1) = (p - 1) * p := by ring
    rw [hm, hpm] at hk
    have h1 : p = m * k := by
      have h2 : (p - 1) * p = (p - 1) * (m * k) := by rw [hk]; ring
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p - 1) h2
    exact ⟨k, h1⟩
  rcases (Nat.dvd_prime hp).mp hmp with h1 | h1
  · rw [h1, mul_one] at hm
    exact absurd (by rw [← hm]; exact pow_orderOf_eq_one _) h2ne
  · rw [h1] at hm
    rw [hm]
    ring

theorem orderOf_p3 {p : ℕ} (hp : p.Prime) (h300 : 300 < p) (h600 : p ≤ 600)
    (hord : orderOf (2 : ZMod p) = p - 1) :
    orderOf (2 : ZMod (p ^ 3)) = p ^ 2 * (p - 1) := by
  have hp2 : 2 ≤ p := by omega
  have hpow1 : (2 : ZMod p) ^ (p - 1) = 1 := by
    rw [← hord]; exact pow_orderOf_eq_one 2
  have hd1 : p ∣ 2 ^ (p - 1) - 1 := (pow_zmod_eq_one_iff p hp.pos (p - 1)).mp hpow1
  obtain ⟨c, hc⟩ := hd1
  have hle : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ _ (by norm_num)
  have hval : 2 ^ (p - 1) = 1 + p * c := by omega
  have hpc : ¬ (p ∣ c) := by
    intro hdvd
    obtain ⟨k, hk⟩ := hdvd
    exact wief_not_dvd h300 h600 ⟨k, by rw [hc, hk]; ring⟩
  have hx3 : ((p * c : ℕ) : ZMod (p ^ 3)) ^ 3 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact ⟨c ^ 3, by ring⟩
  have hch0 : ((p.choose 2 : ℕ) : ZMod (p ^ 3)) * ((p * c : ℕ) : ZMod (p ^ 3)) ^ 2 = 0 := by
    obtain ⟨k, hk⟩ := hp.dvd_choose_self (by norm_num : (2:ℕ) ≠ 0) (by omega : 2 < p)
    rw [hk]
    have h1 : ((p * k : ℕ) : ZMod (p ^ 3)) * ((p * c : ℕ) : ZMod (p ^ 3)) ^ 2 =
        ((p ^ 3 * (k * c ^ 2) : ℕ) : ZMod (p ^ 3)) := by push_cast; ring
    rw [h1, ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_mul_right _ _
  have hpow3 : (2 : ZMod (p ^ 3)) ^ (p - 1) = 1 + ((p * c : ℕ) : ZMod (p ^ 3)) := by
    have h1 : ((2 ^ (p - 1) : ℕ) : ZMod (p ^ 3)) = ((1 + p * c : ℕ) : ZMod (p ^ 3)) := by
      rw [hval]
    push_cast at h1
    simpa using h1
  have h3val : (2 : ZMod (p ^ 3)) ^ (p * (p - 1)) =
      1 + ((p ^ 2 * c : ℕ) : ZMod (p ^ 3)) := by
    rw [show p * (p - 1) = (p - 1) * p by ring, pow_mul, hpow3, pow_one_add_cube hx3 hp2, hch0]
    have hpe : (p : ZMod (p ^ 3)) * ((p * c : ℕ) : ZMod (p ^ 3)) =
        ((p ^ 2 * c : ℕ) : ZMod (p ^ 3)) := by
      push_cast; ring
    rw [hpe, add_zero]
  have h3ne : (2 : ZMod (p ^ 3)) ^ (p * (p - 1)) ≠ 1 := by
    intro h
    rw [h3val] at h
    have hx0 : ((p ^ 2 * c : ℕ) : ZMod (p ^ 3)) = 0 := by
      have h2 : (1 : ZMod (p ^ 3)) + ((p ^ 2 * c : ℕ) : ZMod (p ^ 3)) = 1 + 0 := by
        rw [add_zero]; exact h
      exact add_left_cancel h2
    rw [ZMod.natCast_eq_zero_iff] at hx0
    obtain ⟨k, hk⟩ := hx0
    apply hpc
    refine ⟨k, ?_⟩
    have h2 : p ^ 2 * c = p ^ 2 * (p * k) := by rw [hk]; ring
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) h2
  have h3eq1 : (2 : ZMod (p ^ 3)) ^ (p ^ 2 * (p - 1)) = 1 := by
    rw [show p ^ 2 * (p - 1) = (p * (p - 1)) * p by ring, pow_mul, h3val]
    have hy2 : ((p ^ 2 * c : ℕ) : ZMod (p ^ 3)) ^ 2 = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      exact ⟨p * c ^ 2, by ring⟩
    rw [pow_one_add_sq hy2]
    have h0 : (p : ZMod (p ^ 3)) * ((p ^ 2 * c : ℕ) : ZMod (p ^ 3)) = 0 := by
      have h1 : (p : ZMod (p ^ 3)) * ((p ^ 2 * c : ℕ) : ZMod (p ^ 3)) =
          ((p ^ 3 * c : ℕ) : ZMod (p ^ 3)) := by push_cast; ring
      rw [h1, ZMod.natCast_eq_zero_iff]
      exact Nat.dvd_mul_right _ _
    rw [h0, add_zero]
  have hdvd : orderOf (2 : ZMod (p ^ 3)) ∣ p ^ 2 * (p - 1) :=
    orderOf_dvd_iff_pow_eq_one.mpr h3eq1
  have hdp : (p - 1) ∣ orderOf (2 : ZMod (p ^ 3)) := by
    rw [← hord, orderOf_dvd_iff_pow_eq_one]
    have h := pow_eq_one_of_zmod p hp (by norm_num : 1 ≤ 3) (by norm_num : 1 ≤ 1)
      (pow_orderOf_eq_one (2 : ZMod (p ^ 3)))
    rw [pow_one] at h
    exact h
  obtain ⟨m, hm⟩ := hdp
  have hmp : m ∣ p ^ 2 := by
    obtain ⟨k, hk⟩ := hdvd
    have hpm : p ^ 2 * (p - 1) = (p - 1) * p ^ 2 := by ring
    rw [hm, hpm] at hk
    have h1 : p ^ 2 = m * k := by
      have h2 : (p - 1) * p ^ 2 = (p - 1) * (m * k) := by rw [hk]; ring
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p - 1) h2
    exact ⟨k, h1⟩
  obtain ⟨j, hj, hjeq⟩ := (Nat.dvd_prime_pow hp).mp hmp
  have hne1 : m ≠ 1 := by
    intro h1
    rw [h1, mul_one] at hm
    have h2 : (2 : ZMod (p ^ 3)) ^ (p - 1) = 1 := by
      rw [← hm]; exact pow_orderOf_eq_one 2
    have h3 : (2 : ZMod (p ^ 2)) ^ (p - 1) = 1 :=
      pow_eq_one_of_zmod p hp (by norm_num : 2 ≤ 3) (by norm_num : 1 ≤ 2) h2
    have h4 : p ^ 2 ∣ 2 ^ (p - 1) - 1 :=
      (pow_zmod_eq_one_iff (p ^ 2) (pow_pos hp.pos 2) (p - 1)).mp h3
    rw [pow_two] at h4
    exact wief_not_dvd h300 h600 h4
  have hne2 : m ≠ p := by
    intro h1
    rw [h1] at hm
    have h2 : (2 : ZMod (p ^ 3)) ^ ((p - 1) * p) = 1 := by
      rw [← hm]; exact pow_orderOf_eq_one 2
    exact h3ne (by rw [show p * (p - 1) = (p - 1) * p by ring]; exact h2)
  have hj2 : j = 2 := by
    have h0 : j ≠ 0 := by
      intro h; apply hne1; rw [hjeq, h]; simp
    have h1 : j ≠ 1 := by
      intro h; apply hne2; rw [hjeq, h]; simp
    omega
  rw [show m = p ^ 2 by rw [hjeq, hj2]] at hm
  rw [hm]
  ring


/- cosets of doubling and gcd classes -/

theorem gcd_mod_self (a m : ℕ) : Nat.gcd (a % m) m = Nat.gcd a m := by
  have h : a = m * (a / m) + a % m := (Nat.div_add_mod a m).symm
  conv_rhs => rw [h, mul_comm m (a / m)]
  rw [Nat.gcd_comm (a % m) m, Nat.gcd_comm ((a / m) * m + a % m) m]
  exact (Nat.gcd_mul_right_add_right m (a % m) (a / m)).symm

theorem coprime_two_pow {p j : ℕ} (hp : p.Prime) (hne : p ≠ 2) : Nat.Coprime (2 ^ j) (p ^ 3) := by
  have h1 : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hne)
  have h2 : Nat.Coprime 2 (p ^ 3) :=
    (Nat.coprime_pow_right_iff (by norm_num : (0:ℕ) < 3) 2 p).mpr h1
  exact h2.pow_left j

theorem coprime_pow_of_coprime {a p : ℕ} (ha : Nat.Coprime a p) :
    ∀ m : ℕ, Nat.Coprime a (p ^ m) := fun m => ha.pow_right m

theorem subset_gcd_coset {p : ℕ} (hp : p.Prime) (h300 : 300 < p) (x : ℕ) :
    coset (p ^ 3) x ⊆ (Finset.range (p ^ 3)).filter
      (fun y => Nat.gcd y (p ^ 3) = Nat.gcd x (p ^ 3)) := by
  intro y hy
  rw [coset, Finset.mem_image] at hy
  obtain ⟨j, hj, rfl⟩ := hy
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos 3)), ?_⟩
  rw [gcd_mod_self]
  have hc : Nat.Coprime (2 ^ j) (p ^ 3) := coprime_two_pow hp (by omega)
  apply Nat.dvd_antisymm
  · have hd1 : Nat.gcd (x * 2 ^ j) (p ^ 3) ∣ x * 2 ^ j := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd (x * 2 ^ j) (p ^ 3) ∣ p ^ 3 := Nat.gcd_dvd_right _ _
    have hdd : Nat.gcd (Nat.gcd (x * 2 ^ j) (p ^ 3)) (2 ^ j) = 1 := by
      have h1 : Nat.gcd (Nat.gcd (x * 2 ^ j) (p ^ 3)) (2 ^ j) ∣ p ^ 3 :=
        Nat.dvd_trans (Nat.gcd_dvd_left _ _) hd2
      have h2 : Nat.gcd (Nat.gcd (x * 2 ^ j) (p ^ 3)) (2 ^ j) ∣ 2 ^ j :=
        Nat.gcd_dvd_right _ _
      have h3 : Nat.gcd (Nat.gcd (x * 2 ^ j) (p ^ 3)) (2 ^ j) ∣
          Nat.gcd (2 ^ j) (p ^ 3) := Nat.dvd_gcd h2 h1
      rw [hc.gcd_eq_one] at h3
      exact Nat.eq_one_of_dvd_one h3
    have hcop : Nat.Coprime (Nat.gcd (x * 2 ^ j) (p ^ 3)) (2 ^ j) :=
      Nat.coprime_iff_gcd_eq_one.mpr hdd
    have hdx : Nat.gcd (x * 2 ^ j) (p ^ 3) ∣ x := (hcop.dvd_mul_right).mp hd1
    exact Nat.dvd_gcd hdx hd2
  · exact Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left x (p ^ 3)) (Nat.dvd_mul_right x (2 ^ j)))
      (Nat.gcd_dvd_right x (p ^ 3))

theorem pow_image_card {n : ℕ} (hn : 0 < n) (h2n : Nat.Coprime 2 n)
    (hord : orderOf (2 : ZMod n) = Nat.totient n)
    {a : ℕ} (ha : Nat.Coprime a n) :
    ((Finset.range (Nat.totient n)).image (fun j => a * 2 ^ j % n)).card = Nat.totient n := by
  have key : ∀ i j : ℕ, i < j → i < Nat.totient n → j < Nat.totient n →
      a * 2 ^ i % n = a * 2 ^ j % n → False := by
    intro i j hlt hi hj hij
    have hmod : ((a * 2 ^ i : ℕ) : ZMod n) = ((a * 2 ^ j : ℕ) : ZMod n) := by
      rw [ZMod.natCast_eq_natCast_iff']
      exact hij
    push_cast at hmod
    have hau : IsUnit (a : ZMod n) := (ZMod.isUnit_iff_coprime a n).mpr ha
    have h2eq : (2 : ZMod n) ^ i = (2 : ZMod n) ^ j := hau.mul_left_cancel hmod
    have h2u : IsUnit ((2 : ZMod n) ^ i) :=
      ((ZMod.isUnit_iff_coprime 2 n).mpr h2n).pow i
    have h1 : (2 : ZMod n) ^ (j - i) = 1 := by
      apply h2u.mul_left_cancel
      rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt), h2eq, mul_one]
    have hdvd : orderOf (2 : ZMod n) ∣ j - i := orderOf_dvd_iff_pow_eq_one.mpr h1
    rw [hord] at hdvd
    exact absurd hdvd (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  rw [Finset.card_image_of_injOn]
  · simp
  intro i hi j hj hij
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact absurd hij (key i j hlt hi hj)
  · exact heq
  · exact absurd hij.symm (key j i hgt hj hi)

theorem mul_pow_surj {n : ℕ} (hn : 0 < n) (h2n : Nat.Coprime 2 n)
    (hord : orderOf (2 : ZMod n) = Nat.totient n)
    {a b : ℕ} (ha : Nat.Coprime a n) (hb : Nat.Coprime b n) (hbL : b < n) :
    ∃ j < n, a * 2 ^ j % n = b := by
  have hcard := pow_image_card hn h2n hord ha
  have hsub : (Finset.range (Nat.totient n)).image (fun j => a * 2 ^ j % n)
      ⊆ (Finset.range n).filter (fun y => Nat.Coprime y n) := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one, gcd_mod_self]
    have h2j : Nat.Coprime (2 ^ j) n := by
      rcases Nat.eq_zero_or_pos j with h | h
      · subst h; simp
      · exact (Nat.coprime_pow_left_iff h 2 n).mpr h2n
    exact (Nat.coprime_mul_iff_left.mpr ⟨ha, h2j⟩).gcd_eq_one
  have hBcard : ((Finset.range n).filter (fun y => Nat.Coprime y n)).card = Nat.totient n := by
    rw [Nat.totient_eq_card_coprime n]
    congr 1
    ext y
    simp [Nat.coprime_comm]
  have heq : (Finset.range (Nat.totient n)).image (fun j => a * 2 ^ j % n) =
      (Finset.range n).filter (fun y => Nat.Coprime y n) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hBcard])
  have hbB : b ∈ (Finset.range n).filter (fun y => Nat.Coprime y n) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hbL, hb⟩
  rw [← heq] at hbB
  obtain ⟨j, hj, hjb⟩ := Finset.mem_image.mp hbB
  rw [Finset.mem_range] at hj
  exact ⟨j, lt_of_lt_of_le hj (Nat.totient_le n), hjb⟩

theorem mul_mod_mul (g u v : ℕ) (hg : 0 < g) (hv : 0 < v) :
    (g * u) % (g * v) = g * (u % v) := by
  have hu : u = v * (u / v) + u % v := (Nat.div_add_mod u v).symm
  calc (g * u) % (g * v)
      = (g * (v * (u / v) + u % v)) % (g * v) := by rw [← hu]
    _ = (g * (u % v) + (g * v) * (u / v)) % (g * v) := by ring_nf
    _ = (g * (u % v)) % (g * v) := Nat.add_mul_mod_self_left _ _ _
    _ = g * (u % v) := Nat.mod_eq_of_lt
        (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt u hv) hg)

theorem coset_gcd {p : ℕ} (hp : p.Prime) (h300 : 300 < p) (h600 : p ≤ 600)
    (hord : orderOf (2 : ZMod p) = p - 1) {x y : ℕ} (hx : x < p ^ 3) (hy : y < p ^ 3) :
    y ∈ coset (p ^ 3) x ↔ Nat.gcd y (p ^ 3) = Nat.gcd x (p ^ 3) := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp (subset_gcd_coset hp h300 x h)).2
  · intro hg
    have hord2 := orderOf_p2 hp h300 h600 hord
    have hord3 := orderOf_p3 hp h300 h600 hord
    have hphi1 : Nat.totient (p ^ 1) = p - 1 := by rw [pow_one]; exact Nat.totient_prime hp
    have hphi2 : Nat.totient (p ^ 2) = p * (p - 1) := by
      have h := Nat.totient_prime_pow_succ hp 1
      simpa using h
    have hphi3 : Nat.totient (p ^ 3) = p ^ 2 * (p - 1) := by
      have h := Nat.totient_prime_pow_succ hp 2
      simpa using h
    have h2p : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
    have hgx : Nat.gcd x (p ^ 3) ∣ p ^ 3 := Nat.gcd_dvd_right x (p ^ 3)
    obtain ⟨k, hk, hkeq⟩ := (Nat.dvd_prime_pow hp).mp hgx
    rcases Nat.lt_or_ge k 3 with hk3 | hk3
    · -- k <= 2
      have hk2 : k ≤ 2 := by omega
      have hgy : Nat.gcd y (p ^ 3) = p ^ k := by rw [hg, hkeq]
      have hxd : p ^ k ∣ x := by rw [← hkeq]; exact Nat.gcd_dvd_left x (p ^ 3)
      have hyd : p ^ k ∣ y := by rw [← hgy]; exact Nat.gcd_dvd_left y (p ^ 3)
      obtain ⟨a, ha⟩ := hxd
      obtain ⟨b, hb⟩ := hyd
      have hpowk : 0 < p ^ k := pow_pos hp.pos k
      have hbk3 : b < p ^ (3 - k) := by
        have h1 : p ^ k * b < p ^ k * p ^ (3 - k) := by
          rw [← pow_add, show k + (3 - k) = 3 by omega]
          rw [← hb]; exact hy
        exact Nat.lt_of_mul_lt_mul_left h1
      have hak3 : a < p ^ (3 - k) := by
        have h1 : p ^ k * a < p ^ k * p ^ (3 - k) := by
          rw [← pow_add, show k + (3 - k) = 3 by omega]
          rw [← ha]; exact hx
        exact Nat.lt_of_mul_lt_mul_left h1
      have hnot : ¬ (p ∣ a) := by
        intro hd
        obtain ⟨t, ht⟩ := hd
        have h1 : p ^ (k + 1) ∣ x := ⟨t, by rw [ha, ht, pow_succ]; ring⟩
        have hdvd3 : p ^ (k + 1) ∣ p ^ 3 :=
          Nat.pow_dvd_pow p (by omega : k + 1 ≤ 3)
        have h2 : p ^ (k + 1) ∣ Nat.gcd x (p ^ 3) := Nat.dvd_gcd h1 hdvd3
        rw [hkeq] at h2
        have hle := Nat.le_of_dvd hpowk h2
        have hps : p ^ (k + 1) = p ^ k * p := pow_succ p k
        have hltm : p ^ k < p ^ k * p := by
          have h1 : p ^ k * 1 < p ^ k * p := Nat.mul_lt_mul_of_pos_left hp.one_lt hpowk
          rwa [mul_one] at h1
        omega
      have hnotb : ¬ (p ∣ b) := by
        intro hd
        obtain ⟨t, ht⟩ := hd
        have h1 : p ^ (k + 1) ∣ y := ⟨t, by rw [hb, ht, pow_succ]; ring⟩
        have hdvd3 : p ^ (k + 1) ∣ p ^ 3 :=
          Nat.pow_dvd_pow p (by omega : k + 1 ≤ 3)
        have h2 : p ^ (k + 1) ∣ Nat.gcd y (p ^ 3) := Nat.dvd_gcd h1 hdvd3
        rw [hgy] at h2
        have hle := Nat.le_of_dvd hpowk h2
        have hps : p ^ (k + 1) = p ^ k * p := pow_succ p k
        have hltm : p ^ k < p ^ k * p := by
          have h1 : p ^ k * 1 < p ^ k * p := Nat.mul_lt_mul_of_pos_left hp.one_lt hpowk
          rwa [mul_one] at h1
        omega
      have hap : Nat.Coprime a p := ((hp.coprime_iff_not_dvd).mpr hnot).symm
      have hbp : Nat.Coprime b p := ((hp.coprime_iff_not_dvd).mpr hnotb).symm
      set nn := p ^ (3 - k) with hnn
      have hnnpos : 0 < nn := by rw [hnn]; exact pow_pos hp.pos _
      have h2nn : Nat.Coprime 2 nn := by
        rw [hnn]; exact coprime_pow_of_coprime h2p _
      have hordnn : orderOf (2 : ZMod nn) = Nat.totient nn := by
        have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hcases with h | h | h
        · subst h
          rw [hnn, show (3:ℕ) - 0 = 3 by norm_num, hphi3]
          exact hord3
        · subst h
          rw [hnn, show (3:ℕ) - 1 = 2 by norm_num, hphi2]
          exact hord2
        · subst h
          rw [hnn, show (3:ℕ) - 2 = 1 by norm_num, pow_one, Nat.totient_prime hp]
          exact hord
      have hann : Nat.Coprime a nn := by
        rw [hnn]; exact coprime_pow_of_coprime hap _
      have hbnn : Nat.Coprime b nn := by
        rw [hnn]; exact coprime_pow_of_coprime hbp _
      obtain ⟨j, hj, hjeq⟩ := mul_pow_surj hnnpos h2nn hordnn hann hbnn hbk3
      refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr ?_, ?_⟩
      · have hle : nn ≤ p ^ 3 := by
          rw [hnn]
          exact Nat.pow_dvd_pow p (by omega : 3 - k ≤ 3) |> Nat.le_of_dvd (pow_pos hp.pos 3)
        exact lt_of_lt_of_le hj hle
      · rw [ha, hb]
        have heq : p ^ k * a * 2 ^ j = p ^ k * (a * 2 ^ j) := by ring
        have hmeq : p ^ 3 = p ^ k * nn := by rw [hnn, ← pow_add, show k + (3 - k) = 3 by omega]
        rw [heq, hmeq, mul_mod_mul _ _ _ hpowk hnnpos, hjeq]
    · have hk3' : k = 3 := by omega
      subst hk3'
      have hx0 : x = 0 := by
        have h1 : p ^ 3 ∣ x := by rw [← hkeq]; exact Nat.gcd_dvd_left x (p ^ 3)
        exact Nat.eq_zero_of_dvd_of_lt h1 hx
      have hy0 : y = 0 := by
        have h1 : Nat.gcd y (p ^ 3) = p ^ 3 := by rw [hg, hkeq]
        have h2 : p ^ 3 ∣ y := by rw [← h1]; exact Nat.gcd_dvd_left y (p ^ 3)
        exact Nat.eq_zero_of_dvd_of_lt h2 hy
      rw [hx0, hy0]
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (pow_pos hp.pos 3), by simp⟩


theorem numCosets_p3 {p : ℕ} (hp : p.Prime) (h300 : 300 < p) (h600 : p ≤ 600)
    (hord : orderOf (2 : ZMod p) = p - 1) : numCosets (p ^ 3) = 4 := by
  have hp2 : 2 ≤ p := by omega
  have hp3pos : 0 < p ^ 3 := pow_pos hp.pos 3
  have h4 : 4 ≤ p ^ 2 := by
    have h := Nat.mul_le_mul hp2 hp2
    have e : p * p = p ^ 2 := by ring
    omega
  have h8 : 8 ≤ p ^ 3 := by
    have h : 4 ≤ p * p := Nat.mul_le_mul hp2 hp2
    have h' : 4 * 2 ≤ (p * p) * p := Nat.mul_le_mul h hp2
    have e : (p * p) * p = p ^ 3 := by ring
    omega
  have hlt1 : (1 : ℕ) < p ^ 3 := by omega
  have hltp : p < p ^ 3 := by
    have h1 : (1 : ℕ) < p ^ 2 := by omega
    have h2' : p * 1 < p * p ^ 2 := Nat.mul_lt_mul_of_pos_left h1 hp.pos
    have e : p ^ 3 = p * p ^ 2 := by ring
    omega
  have hltp2 : p ^ 2 < p ^ 3 := by
    have h1 : (1 : ℕ) < p := by omega
    have h2' : p ^ 2 * 1 < p ^ 2 * p := Nat.mul_lt_mul_of_pos_left h1 (pow_pos hp.pos 2)
    have e : p ^ 3 = p ^ 2 * p := by ring
    omega
  have hpdvd : p ∣ p ^ 3 := by
    simpa using Nat.pow_dvd_pow p (show (1:ℕ) ≤ 3 by norm_num)
  have hp2dvd : p ^ 2 ∣ p ^ 3 := Nat.pow_dvd_pow p (show (2:ℕ) ≤ 3 by norm_num)
  let C : ℕ → Finset ℕ := fun d => (Finset.range (p ^ 3)).filter (fun y => Nat.gcd y (p ^ 3) = d)
  have hC : ∀ x < p ^ 3, coset (p ^ 3) x = C (Nat.gcd x (p ^ 3)) := by
    intro x hx
    ext y
    constructor
    · intro hy
      have hy' : y < p ^ 3 := by
        rw [coset, Finset.mem_image] at hy
        obtain ⟨j, hj, rfl⟩ := hy
        exact Nat.mod_lt _ hp3pos
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hy', (coset_gcd hp h300 h600 hord hx hy').mp hy⟩
    · intro hy
      rw [Finset.mem_filter, Finset.mem_range] at hy
      exact (coset_gcd hp h300 h600 hord hx hy.1).mpr hy.2
  have hsub : (Finset.range (p ^ 3)).image (fun x => coset (p ^ 3) x)
      ⊆ ({C 1, C p, C (p ^ 2), C (p ^ 3)} : Finset (Finset ℕ)) := by
    intro S hS
    rw [Finset.mem_image] at hS
    obtain ⟨x, hx, rfl⟩ := hS
    rw [Finset.mem_range] at hx
    rw [hC x hx]
    obtain ⟨k, hk, hkeq⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right x (p ^ 3))
    rw [hkeq]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    interval_cases k
    · left; rw [pow_zero]
    · right; left; rw [pow_one]
    · right; right; left; rfl
    · right; right; right; rfl
  have hin1 : C 1 = coset (p ^ 3) 1 := by
    rw [hC 1 hlt1]; congr 1; exact (Nat.gcd_one_left _).symm
  have hinp : C p = coset (p ^ 3) p := by
    rw [hC p hltp]; congr 1
    exact ((Nat.gcd_eq_left_iff_dvd).mpr hpdvd).symm
  have hinp2 : C (p ^ 2) = coset (p ^ 3) (p ^ 2) := by
    rw [hC (p ^ 2) hltp2]; congr 1
    exact ((Nat.gcd_eq_left_iff_dvd).mpr
      hp2dvd).symm
  have hin0 : C (p ^ 3) = coset (p ^ 3) 0 := by
    rw [hC 0 hp3pos]
    congr 1
    exact (Nat.gcd_zero_left (p ^ 3)).symm
  have hsup : ({C 1, C p, C (p ^ 2), C (p ^ 3)} : Finset (Finset ℕ))
      ⊆ (Finset.range (p ^ 3)).image (fun x => coset (p ^ 3) x) := by
    intro S hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · rw [hin1]; exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr hlt1, rfl⟩
    · rw [hinp]; exact Finset.mem_image.mpr ⟨p, Finset.mem_range.mpr hltp, rfl⟩
    · rw [hinp2]; exact Finset.mem_image.mpr ⟨p ^ 2, Finset.mem_range.mpr hltp2, rfl⟩
    · rw [hin0]; exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp3pos, rfl⟩
  have hmem1 : p ∈ C p := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hltp,
      (Nat.gcd_eq_left_iff_dvd).mpr hpdvd⟩
  have hmem2 : p ^ 2 ∈ C (p ^ 2) := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hltp2,
      (Nat.gcd_eq_left_iff_dvd).mpr hp2dvd⟩
  have hmem0 : 0 ∈ C (p ^ 3) := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hp3pos, Nat.gcd_zero_left (p ^ 3)⟩
  have hne12 : C 1 ≠ C p := by
    intro h
    have h1 : p ∈ C 1 := by rw [h]; exact hmem1
    rw [Finset.mem_filter] at h1
    have h2 : Nat.gcd p (p ^ 3) = 1 := h1.2
    have h3 : Nat.gcd p (p ^ 3) = p :=
      (Nat.gcd_eq_left_iff_dvd).mpr hpdvd
    omega
  have hne13 : C 1 ≠ C (p ^ 2) := by
    intro h
    have h1 : p ^ 2 ∈ C 1 := by rw [h]; exact hmem2
    rw [Finset.mem_filter] at h1
    have h2 : Nat.gcd (p ^ 2) (p ^ 3) = 1 := h1.2
    have h3 : Nat.gcd (p ^ 2) (p ^ 3) = p ^ 2 :=
      (Nat.gcd_eq_left_iff_dvd).mpr hp2dvd
    have : p ^ 2 = 1 := by omega
    omega
  have hne23 : C p ≠ C (p ^ 2) := by
    intro h
    have h1 : p ^ 2 ∈ C p := by rw [h]; exact hmem2
    rw [Finset.mem_filter] at h1
    have h2 : Nat.gcd (p ^ 2) (p ^ 3) = p := h1.2
    have h3 : Nat.gcd (p ^ 2) (p ^ 3) = p ^ 2 :=
      (Nat.gcd_eq_left_iff_dvd).mpr hp2dvd
    have : p ^ 2 = p := by omega
    have e : p ^ 2 = p * p := by ring
    have h3 : p * p = p * 1 := by omega
    have hp1 : p = 1 := Nat.eq_of_mul_eq_mul_left hp.pos h3
    omega
  have hne14 : C 1 ≠ C (p ^ 3) := by
    intro h
    have h1 : 0 ∈ C 1 := by rw [h]; exact hmem0
    rw [Finset.mem_filter] at h1
    have h2 : Nat.gcd 0 (p ^ 3) = 1 := h1.2
    rw [Nat.gcd_zero_left] at h2
    omega
  have hne24 : C p ≠ C (p ^ 3) := by
    intro h
    have h1 : 0 ∈ C p := by rw [h]; exact hmem0
    rw [Finset.mem_filter] at h1
    have h2 : Nat.gcd 0 (p ^ 3) = p := h1.2
    rw [Nat.gcd_zero_left] at h2
    omega
  have hne34 : C (p ^ 2) ≠ C (p ^ 3) := by
    intro h
    have h1 : 0 ∈ C (p ^ 2) := by rw [h]; exact hmem0
    rw [Finset.mem_filter] at h1
    have h2 : Nat.gcd 0 (p ^ 3) = p ^ 2 := h1.2
    rw [Nat.gcd_zero_left] at h2
    have e : p ^ 3 = p ^ 2 * p := by ring
    have h3 : p ^ 2 * p = p ^ 2 * 1 := by omega
    have hp1 : p = 1 := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) h3
    omega
  have hcard4 : ({C 1, C p, C (p ^ 2), C (p ^ 3)} : Finset (Finset ℕ)).card = 4 := by
    have e1 : ({C 1, C p, C (p ^ 2), C (p ^ 3)} : Finset (Finset ℕ))
        = insert (C 1) (insert (C p) (insert (C (p ^ 2))
            ({C (p ^ 3)} : Finset (Finset ℕ)))) := rfl
    have a1 : C 1 ∉ insert (C p) (insert (C (p ^ 2)) ({C (p ^ 3)} : Finset (Finset ℕ))) := by
      simp [hne12, hne13, hne14]
    have a2 : C p ∉ insert (C (p ^ 2)) ({C (p ^ 3)} : Finset (Finset ℕ)) := by
      simp [hne23, hne24]
    have a3 : C (p ^ 2) ∉ ({C (p ^ 3)} : Finset (Finset ℕ)) := by simp [hne34]
    rw [e1, Finset.card_insert_of_notMem a1, Finset.card_insert_of_notMem a2,
      Finset.card_insert_of_notMem a3, Finset.card_singleton]
  have himg : ((Finset.range (p ^ 3)).image (fun x => coset (p ^ 3) x)).card = 4 := by
    apply le_antisymm
    · exact le_trans (Finset.card_le_card hsub) (le_of_eq hcard4)
    · exact le_trans (le_of_eq hcard4.symm) (Finset.card_le_card hsup)
  exact himg

theorem main_step : ∀ p : ℕ, 300 < p → p ≤ 600 → p.Prime → InA001122 p → InSeq (p ^ 3) := by
  intro p h300 h600 hp hA
  have hp2 : 2 ≤ p := by omega
  have hord : orderOf (2 : ZMod p) = p - 1 := hA.2
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hp3odd : Odd (p ^ 3) := hodd.pow
  refine ⟨hp3odd, ?_⟩
  have h2n : 2 * ((p ^ 3 - 1) / 2) + 1 = p ^ 3 := by
    obtain ⟨k, hk⟩ := hp3odd
    omega
  rw [A006694, h2n, numCosets_p3 hp h300 h600 hord]

end Aux

theorem OMA.solution : OMA.R_oeis_a141229_R1_H2_R1_H2_R1.H1 := by
  intro p h1 h2 hp hA
  exact Aux.main_step p h1 h2 hp hA
