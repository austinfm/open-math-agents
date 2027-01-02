import OMAReductions.R_Grimm_grimm_conjecture_weak_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Parts of this file are adapted from proofs/oeis-a355521.R1.H2.R1.H1.lean
-- by @KoaOkano: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a355521.R1.H2.R1.H1.lean

/-! For 300 < j ≤ 600 the j-th and (j+1)-st primes lie in [1024, 4500).
Every prime gap in that range is at most 300, and 300^2 < 10^5 ≤ (log₂(p_j+1))^5. -/


namespace Aux

-- Boolean primality check adapted from proofs/oeis-a355521.R1.H2.R1.H1.lean
private def noDivFrom (n d : ℕ) : Bool := if d * d > n then true else if d < 2 then false else if n % d == 0 then false else if h : d < n then noDivFrom n (d + 1) else true
termination_by n - d
decreasing_by omega
private lemma noDivFrom_sound (n d : ℕ) (hd : 2 ≤ d) (h : noDivFrom n d = true) (k : ℕ) (hlo : d ≤ k) (hsq : k * k ≤ n) : ¬ k ∣ n := by
  unfold noDivFrom at h; split at h
  · nlinarith
  · rw [if_neg (by omega : ¬ d < 2)] at h; split at h
    · contradiction
    · rename_i hmod; split at h
      · by_cases hk : k = d
        · subst hk; intro hdvd; apply hmod; simp [Nat.mod_eq_zero_of_dvd hdvd]
        · exact noDivFrom_sound n (d + 1) (by omega) h k (by omega) hsq
      · nlinarith
termination_by n - d
decreasing_by omega
private def isPrimeBool (n : ℕ) : Bool := if n < 2 then false else noDivFrom n 2
private lemma isPrimeBool_sound (n : ℕ) (h : isPrimeBool n = true) : n.Prime := by
  unfold isPrimeBool at h; split at h
  · contradiction
  · rename_i hge; by_contra hnp
    have hmin_ge : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
    have hmin_sq : n.minFac * n.minFac ≤ n := by simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hnp
    exact noDivFrom_sound n 2 (le_refl 2) h n.minFac hmin_ge hmin_sq (Nat.minFac_dvd n)
private lemma noDivFrom_complete (n d : ℕ) (hd : 2 ≤ d) (h : ∀ k : ℕ, d ≤ k → k < n → ¬ k ∣ n) : noDivFrom n d = true := by
  unfold noDivFrom; split
  · rfl
  · rw [if_neg (by omega : ¬ d < 2)]; split
    · rename_i hmod; exact absurd (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)) (h d (le_refl d) (by nlinarith))
    · split
      · exact noDivFrom_complete n (d + 1) (by omega) (fun k hk hkn => h k (by omega) hkn)
      · rfl
termination_by n - d
decreasing_by omega
private lemma isPrimeBool_complete (n : ℕ) (hp : n.Prime) : isPrimeBool n = true := by
  unfold isPrimeBool; have h2 : 2 ≤ n := hp.two_le; simp only [show ¬ n < 2 by omega, ite_false]
  exact noDivFrom_complete n 2 (le_refl 2) (fun k hk hkn hdvd => by rcases hp.eq_one_or_self_of_dvd k hdvd with rfl | rfl <;> omega)

private lemma prime_iff_bool (n : ℕ) : Nat.Prime n ↔ isPrimeBool n = true := by
  constructor
  · exact isPrimeBool_complete n
  · intro h; exact isPrimeBool_sound n h

private def countBool (m : ℕ) : ℕ := (List.range m).countP isPrimeBool

private lemma count_eq (m : ℕ) : Nat.count Nat.Prime m = countBool m := by
  unfold Nat.count countBool
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.countP_append, List.countP_append, ih]
    simp only [List.countP_cons, List.countP_nil]
    have hiff := prime_iff_bool m
    by_cases hp : Nat.Prime m
    · have hb : isPrimeBool m = true := hiff.mp hp
      simp [hp, hb]
    · have hb : isPrimeBool m = false := by
        cases h : isPrimeBool m
        · rfl
        · exact absurd (hiff.mpr h) hp
      simp [hp, hb]

set_option maxRecDepth 12000 in
private lemma count1024 : countBool 1024 = 172 := by decide +kernel

set_option maxRecDepth 12000 in
private lemma count4500 : countBool 4500 = 610 := by decide +kernel

private def qs : List ℕ := [1031, 1327, 1621, 1913, 2207, 2503, 2801,
  3089, 3373, 3671, 3967, 4261, 4549]

private lemma qs_ok : qs.all isPrimeBool = true := by
  decide +kernel
private def cover (n : ℕ) : Bool :=
  qs.any (fun q => decide (n ≤ q ∧ q < n + 300))
set_option maxRecDepth 200000 in
private lemma cover_0 : ∀ i : Fin 300, cover (1024 + i.val) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private lemma cover_1 : ∀ i : Fin 300, cover (1324 + i.val) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private lemma cover_2 : ∀ i : Fin 300, cover (1624 + i.val) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private lemma cover_3 : ∀ i : Fin 300, cover (1924 + i.val) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private lemma cover_4 : ∀ i : Fin 300, cover (2224 + i.val) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private lemma cover_5 : ∀ i : Fin 300, cover (2524 + i.val) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private lemma cover_6 : ∀ i : Fin 300, cover (2824 + i.val) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private lemma cover_7 : ∀ i : Fin 300, cover (3124 + i.val) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private lemma cover_8 : ∀ i : Fin 300, cover (3424 + i.val) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private lemma cover_9 : ∀ i : Fin 300, cover (3724 + i.val) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private lemma cover_10 : ∀ i : Fin 300, cover (4024 + i.val) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private lemma cover_11 : ∀ i : Fin 176, cover (4324 + i.val) = true := by
  decide +kernel
private lemma cover_ok (n : ℕ) (hlo : 1024 ≤ n) (hhi : n ≤ 4499) : cover n = true := by
  by_cases h1024 : n < 1324
  · let i : Fin 300 := ⟨n - 1024, by omega⟩
    have hi : i.val = n - 1024 := rfl
    have h := cover_0 i
    have heq : 1024 + i.val = n := by rw [hi]; omega
    exact heq ▸ h
  by_cases h1324 : n < 1624
  · let i : Fin 300 := ⟨n - 1324, by omega⟩
    have hi : i.val = n - 1324 := rfl
    have h := cover_1 i
    have heq : 1324 + i.val = n := by rw [hi]; omega
    exact heq ▸ h
  by_cases h1624 : n < 1924
  · let i : Fin 300 := ⟨n - 1624, by omega⟩
    have hi : i.val = n - 1624 := rfl
    have h := cover_2 i
    have heq : 1624 + i.val = n := by rw [hi]; omega
    exact heq ▸ h
  by_cases h1924 : n < 2224
  · let i : Fin 300 := ⟨n - 1924, by omega⟩
    have hi : i.val = n - 1924 := rfl
    have h := cover_3 i
    have heq : 1924 + i.val = n := by rw [hi]; omega
    exact heq ▸ h
  by_cases h2224 : n < 2524
  · let i : Fin 300 := ⟨n - 2224, by omega⟩
    have hi : i.val = n - 2224 := rfl
    have h := cover_4 i
    have heq : 2224 + i.val = n := by rw [hi]; omega
    exact heq ▸ h
  by_cases h2524 : n < 2824
  · let i : Fin 300 := ⟨n - 2524, by omega⟩
    have hi : i.val = n - 2524 := rfl
    have h := cover_5 i
    have heq : 2524 + i.val = n := by rw [hi]; omega
    exact heq ▸ h
  by_cases h2824 : n < 3124
  · let i : Fin 300 := ⟨n - 2824, by omega⟩
    have hi : i.val = n - 2824 := rfl
    have h := cover_6 i
    have heq : 2824 + i.val = n := by rw [hi]; omega
    exact heq ▸ h
  by_cases h3124 : n < 3424
  · let i : Fin 300 := ⟨n - 3124, by omega⟩
    have hi : i.val = n - 3124 := rfl
    have h := cover_7 i
    have heq : 3124 + i.val = n := by rw [hi]; omega
    exact heq ▸ h
  by_cases h3424 : n < 3724
  · let i : Fin 300 := ⟨n - 3424, by omega⟩
    have hi : i.val = n - 3424 := rfl
    have h := cover_8 i
    have heq : 3424 + i.val = n := by rw [hi]; omega
    exact heq ▸ h
  by_cases h3724 : n < 4024
  · let i : Fin 300 := ⟨n - 3724, by omega⟩
    have hi : i.val = n - 3724 := rfl
    have h := cover_9 i
    have heq : 3724 + i.val = n := by rw [hi]; omega
    exact heq ▸ h
  by_cases h4024 : n < 4324
  · let i : Fin 300 := ⟨n - 4024, by omega⟩
    have hi : i.val = n - 4024 := rfl
    have h := cover_10 i
    have heq : 4024 + i.val = n := by rw [hi]; omega
    exact heq ▸ h
  let i : Fin 176 := ⟨n - 4324, by omega⟩
  have hi : i.val = n - 4324 := rfl
  have h := cover_11 i
  have heq : 4324 + i.val = n := by rw [hi]; omega
  exact heq ▸ h
private lemma cover_exists {n : ℕ} (h : cover n = true) :
    ∃ q ∈ qs, q.Prime ∧ n ≤ q ∧ q < n + 300 := by
  simp only [cover, List.any_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨q, hq, hqn⟩
  have hp := List.all_eq_true.mp qs_ok q hq
  exact ⟨q, hq, (prime_iff_bool q).mpr hp, hqn.1, hqn.2⟩

private lemma prime_infty : (Set.ofPred Nat.Prime).Infinite :=
  Nat.infinite_setOfPred_prime

private lemma prime_ge_next {j q : ℕ} (hq : q.Prime) (ha : Nat.nth Nat.Prime j < q) :
    Nat.nth Nat.Prime (j + 1) ≤ q := by
  by_contra hlt
  have hlt' : q < Nat.nth Nat.Prime (j + 1) := by omega
  have h1 := Nat.count_strict_mono (p := Nat.Prime)
    (Nat.nth_mem_of_infinite prime_infty j) ha
  have h2 := Nat.count_strict_mono (p := Nat.Prime) hq hlt'
  have ha_count := Nat.count_nth_of_infinite prime_infty j
  have hb_count := Nat.count_nth_of_infinite prime_infty (j + 1)
  omega
end Aux

theorem OMA.solution :
    OMA.R_Grimm_grimm_conjecture_weak_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro j hj300 hj600 hgap
  set a : ℕ := Nat.nth Nat.Prime j
  set b : ℕ := Nat.nth Nat.Prime (j + 1)
  have ha_ge : 1024 ≤ a := by
    have hnat : Nat.count Nat.Prime 1024 ≤ j := by
      rw [Aux.count_eq, Aux.count1024]
      omega
    have h := (Nat.count_le_iff_le_nth Aux.prime_infty).mp hnat
    simpa [a] using h
  have hb_lt : b < 4500 := by
    by_contra hge
    have hmono : Nat.count Nat.Prime 4500 ≤ Nat.count Nat.Prime b :=
      Nat.count_monotone Nat.Prime (by omega)
    have hcount_b : Nat.count Nat.Prime b = j + 1 := by
      simpa [b] using Nat.count_nth_of_infinite Aux.prime_infty (j + 1)
    rw [Aux.count_eq, Aux.count4500, hcount_b] at hmono
    omega
  have hgap_le : b - a ≤ 300 := by
    by_contra hgt
    have hgt' : 300 < b - a := by omega
    have ha_lt_b : a < b := by
      have h := (Nat.nth_lt_nth Aux.prime_infty).mpr (Nat.lt_succ_self j)
      simpa [a, b] using h
    have hnlo : 1024 ≤ a + 1 := by omega
    have hnhi : a + 1 ≤ 4499 := by omega
    have hcov := Aux.cover_ok (a + 1) hnlo hnhi
    obtain ⟨q, hq_mem, hq_prime, hnq, hqn⟩ := Aux.cover_exists hcov
    have hq_gt : a < q := by omega
    have hq_ge : b ≤ q := Aux.prime_ge_next hq_prime hq_gt
    omega
  have hsq : (b - a - 1) ^ 2 ≤ 299 ^ 2 :=
    Nat.pow_le_pow_left (by omega : b - a - 1 ≤ 299) 2
  have hlog : 10 ≤ Nat.log 2 (a + 1) := by
    apply Nat.le_log_of_pow_le (by norm_num : 1 < 2)
    have h1024 : (2 : ℕ) ^ 10 = 1024 := by norm_num
    omega
  have hpow : (10 : ℕ) ^ 5 ≤ (Nat.log 2 (a + 1)) ^ 5 :=
    Nat.pow_le_pow_left hlog 5
  have e1 : (299 : ℕ) ^ 2 = 89401 := by norm_num
  have e2 : (10 : ℕ) ^ 5 = 100000 := by norm_num
  omega
