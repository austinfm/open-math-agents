import OMAReductions.R_oeis_a025529_R1_H2_R1_H2_R1

/-!
For 300 < n <= 600 the admissible n are odd, not divisible by 9, and not a prime power.
Choose a prime p dividing n, let a = Nat.log p (n - 1), and let q = (n - 1) / p ^ a.
The p^a-multiple terms of the harmonic sum have valuation -a; all other terms have larger valuation.
For each admissible n one finds a prime factor p in a fixed finite list with q <= 14 and
padicValRat p (harmonic q) = 0, so the required padic valuation is exactly -a.
-/

namespace Aux

open Finset

lemma sum_ge_of_ge {ι : Type*} {p : ℕ} [Fact p.Prime] (s : Finset ι) (F : ι → ℚ) (B : ℤ)
    (hF : ∀ i ∈ s, B ≤ padicValRat p (F i))
    (hs : ∑ i ∈ s, F i ≠ 0) :
    B ≤ padicValRat p (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hs ⊢
    by_cases h1 : F a = 0
    · rw [h1, zero_add]
      exact ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)) (by simpa [h1] using hs)
    · by_cases h2 : ∑ i ∈ s, F i = 0
      · rw [h2, add_zero]
        exact hF a (Finset.mem_insert_self a s)
      · have hmin := padicValRat.min_le_padicValRat_add (p := p) (q := F a) (r := ∑ i ∈ s, F i) hs
        have hA := hF a (Finset.mem_insert_self a s)
        have hB := ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)) h2
        exact le_trans (le_min hA hB) hmin

lemma sum_multiples (p a m q : ℕ) (hp : 0 < p) (hq : m / p ^ a = q) :
    (∑ k ∈ (Finset.Icc 1 m).filter (fun k => p ^ a ∣ k), ((k : ℚ)⁻¹)) =
      ((p ^ a : ℕ) : ℚ)⁻¹ * harmonic q := by
  classical
  rw [harmonic_eq_sum_Icc, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun u _ => p ^ a * u) ?_ ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_Icc] at hu
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · constructor
      · exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.pow_pos hp) (by omega))
      · have huq : u ≤ m / p ^ a := by rw [hq]; exact hu.2
        have := (Nat.le_div_iff_mul_le (Nat.pow_pos hp)).mp huq
        simpa [mul_comm] using this
    · exact dvd_mul_right _ _
  · intro u1 _ u2 _ heq
    exact Nat.mul_left_cancel (Nat.pow_pos hp) heq
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨hk1, hkm⟩, hdvd⟩ := hk
    refine ⟨k / p ^ a, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      constructor
      · exact Nat.div_pos (Nat.le_of_dvd (by omega : 0 < k) hdvd) (Nat.pow_pos hp)
      · rw [← hq]
        exact Nat.div_le_div_right hkm
    · rcases hdvd with ⟨u, rfl⟩
      rw [Nat.mul_div_cancel_left u (Nat.pow_pos hp)]
  · intro u hu
    push_cast
    rw [mul_inv_rev]
    ring

lemma val_harmonic_of_unit {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0)
    (hunit : padicValRat p (harmonic (m / p ^ Nat.log p m)) = 0) :
    padicValRat p (harmonic m) = -(Nat.log p m : ℤ) := by
  letI : Fact p.Prime := ⟨hp⟩
  let a := Nat.log p m
  let q := m / p ^ a
  have hunit' : padicValRat p (harmonic q) = 0 := by simpa [a, q] using hunit
  have hpa_pos : 0 < p ^ a := Nat.pow_pos hp.pos
  have hle : p ^ a ≤ m := Nat.pow_log_le_self p hm
  have hq_pos : 0 < q := Nat.div_pos hle hpa_pos
  have hqne : q ≠ 0 := Nat.ne_of_gt hq_pos
  have hqlt : q < p := by
    have hm_lt : m < p ^ (a + 1) := Nat.lt_pow_succ_log_self hp.one_lt m
    change m / p ^ a < p
    rw [Nat.div_lt_iff_lt_mul hpa_pos]
    calc m < p ^ (a + 1) := hm_lt
      _ = p ^ a * p := pow_succ _ _
      _ = p * p ^ a := mul_comm _ _
  have hpa_ne : p ^ a ≠ 0 := Nat.ne_of_gt hpa_pos
  have hqcast : ((p ^ a : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpa_ne
  have hhqne : harmonic q ≠ 0 := (harmonic_pos hqne).ne'
  have hval_pa : padicValRat p ((p ^ a : ℕ) : ℚ) = (a : ℤ) := by
    rw [padicValRat.of_nat]
    simp [a, padicValNat.prime_pow]
  have hval_top : padicValRat p (((p ^ a : ℕ) : ℚ)⁻¹ * harmonic q) = -(a : ℤ) := by
    rw [padicValRat.mul (inv_ne_zero hqcast) hhqne, padicValRat.inv, hval_pa, hunit']
    ring
  by_cases ha0 : a = 0
  · have hqeq : q = m := by simp [q, a, ha0]
    have : padicValRat p (harmonic m) = 0 := by
      simpa [hqeq] using hunit'
    change padicValRat p (harmonic m) = -(a : ℤ)
    rw [this, ha0]
    norm_num
  · have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha0
    let R := ∑ k ∈ (Finset.Icc 1 m).filter (fun k => ¬ p ^ a ∣ k), ((k : ℚ)⁻¹)
    have hsplit : harmonic m = ((p ^ a : ℕ) : ℚ)⁻¹ * harmonic q + R := by
      rw [harmonic_eq_sum_Icc]
      have hs := Finset.sum_filter_add_sum_filter_not (s := Finset.Icc 1 m)
        (p := fun k => p ^ a ∣ k) (f := fun k => ((k : ℚ)⁻¹))
      rw [← hs, sum_multiples p a m q hp.pos]
      rfl
    have hterm : ∀ k ∈ (Finset.Icc 1 m).filter (fun k => ¬ p ^ a ∣ k),
        (1 : ℤ) - (a : ℤ) ≤ padicValRat p ((k : ℚ)⁻¹) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      obtain ⟨⟨hk1, hkm⟩, hnd⟩ := hk
      have hkne : k ≠ 0 := by omega
      have hlt : padicValNat p k < a := by
        by_contra hge
        exact hnd ((Nat.pow_dvd_iff_le_padicValNat hp.ne_one hkne).mpr (by omega))
      rw [padicValRat.inv, padicValRat.of_nat]
      omega
    by_cases hR0 : R = 0
    · have hhm : harmonic m = ((p ^ a : ℕ) : ℚ)⁻¹ * harmonic q := by
        rw [hsplit, hR0, add_zero]
      change padicValRat p (harmonic m) = -(a : ℤ)
      rw [hhm, hval_top]
    · have hRge : (1 : ℤ) - (a : ℤ) ≤ padicValRat p R := by
        exact sum_ge_of_ge _ _ _ hterm hR0
      have htopne : ((p ^ a : ℕ) : ℚ)⁻¹ * harmonic q ≠ 0 :=
        mul_ne_zero (inv_ne_zero hqcast) hhqne
      have hhmne : harmonic m ≠ 0 := (harmonic_pos hm).ne'
      have hsumne : ((p ^ a : ℕ) : ℚ)⁻¹ * harmonic q + R ≠ 0 := by
        rw [← hsplit]; exact hhmne
      have hlt : padicValRat p (((p ^ a : ℕ) : ℚ)⁻¹ * harmonic q) < padicValRat p R := by
        rw [hval_top]; omega
      change padicValRat p (harmonic m) = -(a : ℤ)
      rw [hsplit]
      rw [padicValRat.add_eq_of_lt hsumne htopne hR0 hlt, hval_top]

lemma good_of_prime_factor (n p : ℕ) (hp : p.Prime) (hn : n ≠ 0) (hd : p ∣ n)
    (hu : padicValRat p (harmonic ((n - 1) / p ^ Nat.log p (n - 1))) = 0) :
    ∃ p ∈ n.primeFactors, padicValRat p (harmonic (n - 1)) + (Nat.log p (n - 1) : ℤ) <
      2 * (n.factorization p : ℤ) := by
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  have hle : p ≤ n := Nat.le_of_dvd hpos hd
  have hm : n - 1 ≠ 0 := by have := hp.two_le; omega
  have hval := val_harmonic_of_unit hp hm hu
  refine ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩, ?_⟩
  rw [hval]
  have hfac : 0 < n.factorization p := hp.factorization_pos_of_dvd hn hd
  omega

def findW (n : ℕ) : List ℕ → Bool
  | [] => false
  | p :: ps =>
      if p ∣ n ∧ p.Prime ∧
          padicValRat p (harmonic ((n - 1) / p ^ Nat.log p (n - 1))) = 0 then true
      else findW n ps

lemma findW_sound (n : ℕ) (ps : List ℕ) (h : findW n ps = true) :
    ∃ p ∈ ps, p ∣ n ∧ p.Prime ∧
      padicValRat p (harmonic ((n - 1) / p ^ Nat.log p (n - 1))) = 0 := by
  induction ps with
  | nil => simp [findW] at h
  | cons p ps ih =>
    unfold findW at h
    split_ifs at h with hc
    · rcases hc with ⟨hd, hp, hu⟩
      exact ⟨p, by simp, hd, hp, hu⟩
    · obtain ⟨q, hq, hd, hp, hu⟩ := ih h
      exact ⟨q, by simp [hq], hd, hp, hu⟩

def primes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
   157, 163, 167, 173, 179, 181, 191, 193, 197, 199]

end Aux

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a025529_R1_H2_R1_H2_R1.H1 := by
  intro n h300 h600 h2 h9 hp
  have hfind : Aux.findW n Aux.primes = true := by
    interval_cases n <;> first
      | (exfalso; apply h2; decide)
      | (exfalso; apply h9; decide)
      | (exfalso; apply hp; apply Nat.Prime.isPrimePow; norm_num; done)
      | (exfalso; apply hp; exact ((Nat.Prime.isPrimePow (p := 7) (by norm_num)).pow (k := 3) (by norm_num)))
      | (exfalso; apply hp; exact ((Nat.Prime.isPrimePow (p := 19) (by norm_num)).pow (k := 2) (by norm_num)))
      | (exfalso; apply hp; exact ((Nat.Prime.isPrimePow (p := 23) (by norm_num)).pow (k := 2) (by norm_num)))
      | decide +kernel
  obtain ⟨p, hps, hd, hpp, hu⟩ := Aux.findW_sound n Aux.primes hfind
  exact Aux.good_of_prime_factor n p hpp (by omega) hd hu
