import OMAReductions.R_oeis_a099120_R1_H2_R1_H2_R1_H2_R1

/-!
The Kempner function S(k) is the least m with k | m!, so it is computed by
searching m = 1, 2, ... for the first m with k | m! (checked through m! mod k).
For odd k in (300, 600] with prime p, q and p^2 | k, q^2 | k+1 and pq | S(k),
a finite case check over p, q <= 23 leaves only k = 363, 507, 539 (k = 512 is
even); and S(363), S(507), S(539) are 22, 26, 14 while S(k+1) is 13, 127, 9.
-/

namespace Aux

open OMA.S_oeis_a099120

lemma mem_set {n : ℕ} (hn : 1 ≤ n) : n ∈ {m : ℕ | 1 ≤ m ∧ n ∣ m.factorial} :=
  ⟨hn, Nat.dvd_factorial (by omega) le_rfl⟩

lemma kempner_spec {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ kempner n ∧ n ∣ (kempner n).factorial :=
  Nat.sInf_mem ⟨n, mem_set hn⟩

lemma kempner_le {n m : ℕ} (hm : 1 ≤ m) (h : n ∣ m.factorial) : kempner n ≤ m :=
  Nat.sInf_le ⟨hm, h⟩

def facMod (n : ℕ) : ℕ → ℕ
  | 0 => 1 % n
  | k + 1 => (facMod n k * (k + 1)) % n

lemma facMod_spec (n : ℕ) (hn : 0 < n) : ∀ k : ℕ, facMod n k = k.factorial % n
  | 0 => rfl
  | k + 1 => by
      show (facMod n k * (k + 1)) % n = (k + 1).factorial % n
      rw [facMod_spec n hn k, Nat.factorial_succ, Nat.mul_comm (k + 1) (k.factorial)]
      rw [Nat.mul_mod (k.factorial) (k + 1) n, Nat.mul_mod (k.factorial % n) (k + 1) n,
        Nat.mod_mod]

def Ksearch (n : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | f + 1, m => if facMod n m = 0 then m else Ksearch n f (m + 1)

def K (n : ℕ) : ℕ := Ksearch n (n + 1) 1

lemma Ksearch_spec (n : ℕ) (hn : 0 < n) : ∀ (f m : ℕ), 1 ≤ m → facMod n (m + f) = 0 →
    m ≤ Ksearch n f m ∧ facMod n (Ksearch n f m) = 0 ∧
      ∀ j : ℕ, m ≤ j → j < Ksearch n f m → facMod n j ≠ 0
  | 0, m, _, h => by
      simp only [Ksearch]
      refine ⟨le_rfl, ?_, fun j _ hj => by omega⟩
      simpa using h
  | f + 1, m, hm, h => by
      simp only [Ksearch]
      split_ifs with h0
      · exact ⟨le_rfl, h0, fun j _ hj => by omega⟩
      · have h' : facMod n (m + 1 + f) = 0 := by
          have hc : m + 1 + f = m + (f + 1) := by omega
          rw [hc]
          exact h
        obtain ⟨h1, h2, h3⟩ := Ksearch_spec n hn f (m + 1) (by omega) h'
        refine ⟨by omega, h2, fun j hj1 hj2 => ?_⟩
        rcases Nat.eq_or_lt_of_le hj1 with rfl | hlt
        · exact h0
        · exact h3 j (by omega) hj2

lemma K_spec (n : ℕ) (hn : 1 ≤ n) : K n = kempner n := by
  have h0 : 0 < n := by omega
  have hfac : facMod n (1 + (n + 1)) = 0 := by
    rw [facMod_spec n h0, ← Nat.dvd_iff_mod_eq_zero]
    exact dvd_trans (Nat.dvd_factorial h0 le_rfl) (Nat.factorial_dvd_factorial (by omega))
  have hK := Ksearch_spec n h0 (n + 1) 1 le_rfl hfac
  obtain ⟨hk1, hk2, hk3⟩ := hK
  obtain ⟨ks1, ks2⟩ := kempner_spec hn
  apply le_antisymm
  · by_contra hlt
    push_neg at hlt
    apply hk3 (kempner n) ks1 hlt
    rw [facMod_spec n h0, ← Nat.dvd_iff_mod_eq_zero]
    exact ks2
  · by_contra hlt
    push_neg at hlt
    have hnk : n ∣ (K n).factorial := by
      rw [facMod_spec n h0, ← Nat.dvd_iff_mod_eq_zero] at hk2
      exact hk2
    exact absurd (kempner_le hk1 hnk) (not_le.mpr hlt)

lemma prime_le_23 {p : ℕ} (hp : p.Prime) (h : p ≤ 23) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 := by
  interval_cases p <;> first | (exfalso; revert hp; decide) | simp

lemma restrict (k p q : ℕ) (hk1 : 300 < k) (hk2 : k ≤ 600) (hodd : Odd k)
    (hp : p.Prime) (hq : q.Prime) (hpk : p * p ∣ k) (hqk : q * q ∣ k + 1)
    (hpq : p * q ∣ kempner k) :
    k = 363 ∨ k = 507 ∨ k = 539 := by
  have hp2 : p * p ≤ k := Nat.le_of_dvd (by omega) hpk
  have hq2 : q * q ≤ k + 1 := Nat.le_of_dvd (by omega) hqk
  have hp24 : p ≤ 24 := by nlinarith [Nat.zero_le p]
  have hq24 : q ≤ 24 := by nlinarith [Nat.zero_le q]
  have hp24' : p ≠ 24 := by rintro rfl; exact absurd hp (by decide)
  have hq24' : q ≠ 24 := by rintro rfl; exact absurd hq (by decide)
  have hp23 : p ≤ 23 := by omega
  have hq23 : q ≤ 23 := by omega
  have hq9 := prime_le_23 hq hq23
  rw [← K_spec k (by omega)] at hpq
  rcases prime_le_23 hp hp23 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- p = 2, so 4 divides k and k is even
    obtain ⟨a, rfl⟩ := hpk
    obtain ⟨t, ht⟩ := hodd
    omega
  · -- p = 3
    obtain ⟨a, rfl⟩ := hpk
    have hlo : 34 ≤ a := by omega
    have hhi : a < 67 := by omega
    interval_cases a <;>
      (rcases hq9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact absurd hodd (by decide)
        | exact absurd hqk (by decide)
        | exact absurd hpq (by decide)
        | decide)
  · -- p = 5
    obtain ⟨a, rfl⟩ := hpk
    have hlo : 13 ≤ a := by omega
    have hhi : a < 25 := by omega
    interval_cases a <;>
      (rcases hq9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact absurd hodd (by decide)
        | exact absurd hqk (by decide)
        | exact absurd hpq (by decide)
        | decide)
  · -- p = 7
    obtain ⟨a, rfl⟩ := hpk
    have hlo : 7 ≤ a := by omega
    have hhi : a < 13 := by omega
    interval_cases a <;>
      (rcases hq9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact absurd hodd (by decide)
        | exact absurd hqk (by decide)
        | exact absurd hpq (by decide)
        | decide)
  · -- p = 11
    obtain ⟨a, rfl⟩ := hpk
    have hlo : 3 ≤ a := by omega
    have hhi : a < 5 := by omega
    interval_cases a <;>
      (rcases hq9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact absurd hodd (by decide)
        | exact absurd hqk (by decide)
        | exact absurd hpq (by decide)
        | decide)
  · -- p = 13
    obtain ⟨a, rfl⟩ := hpk
    have hlo : 2 ≤ a := by omega
    have hhi : a < 4 := by omega
    interval_cases a <;>
      (rcases hq9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact absurd hodd (by decide)
        | exact absurd hqk (by decide)
        | exact absurd hpq (by decide)
        | decide)
  · -- p = 17
    obtain ⟨a, rfl⟩ := hpk
    have hlo : 2 ≤ a := by omega
    have hhi : a < 3 := by omega
    interval_cases a <;>
      (rcases hq9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact absurd hodd (by decide)
        | exact absurd hqk (by decide)
        | exact absurd hpq (by decide)
        | decide)
  · -- p = 19
    obtain ⟨a, rfl⟩ := hpk
    have hlo : 1 ≤ a := by omega
    have hhi : a < 2 := by omega
    interval_cases a <;>
      (rcases hq9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact absurd hodd (by decide)
        | exact absurd hqk (by decide)
        | exact absurd hpq (by decide)
        | decide)
  · -- p = 23
    obtain ⟨a, rfl⟩ := hpk
    have hlo : 1 ≤ a := by omega
    have hhi : a < 2 := by omega
    interval_cases a <;>
      (rcases hq9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact absurd hodd (by decide)
        | exact absurd hqk (by decide)
        | exact absurd hpq (by decide)
        | decide)

end Aux

open OMA.S_oeis_a099120

theorem OMA.solution : OMA.R_oeis_a099120_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k hk1 hk2 hodd hkp hkp1 hex
  obtain ⟨p, q, hp, hq, hpk, hqk, hpq, hlt⟩ := hex
  have h3 := Aux.restrict k p q hk1 hk2 hodd hp hq hpk hqk hpq
  rcases h3 with rfl | rfl | rfl
  · show kempner 363 ≠ kempner 364
    rw [← Aux.K_spec 363 (by omega), ← Aux.K_spec 364 (by omega)]
    decide
  · show kempner 507 ≠ kempner 508
    rw [← Aux.K_spec 507 (by omega), ← Aux.K_spec 508 (by omega)]
    decide
  · show kempner 539 ≠ kempner 540
    rw [← Aux.K_spec 539 (by omega), ← Aux.K_spec 540 (by omega)]
    decide
