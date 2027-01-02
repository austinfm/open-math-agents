import OMAReductions.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H1_R1_H2_R1_H2_R1
-- Parts of this file are adapted from proofs/HardyLittlewood.second_hardy_littlewood_conjecture.R2.H1.R1.H2.R1.H1.lean
-- by @seionwon: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/HardyLittlewood.second_hardy_littlewood_conjecture.R2.H1.R1.H2.R1.H1.lean

/-!
For `647 < n ≤ 1294` we prove `π n ≤ n / log n * (1 + 13 / (10 * log n))`.
Since `1301 / 1250 ≤ Real.exp (1 / 25)`, we get `log n ≤ m / 25` as soon as
`n * 1250 ^ m ≤ 1301 ^ m`.  The right-hand side above decreases in `log n`, so
it suffices to check the rational inequality `2 * π n * m ^ 2 ≤ 25 * n * (2 * m + 65)`
for `n` in the range with `m` taken from a table of nineteen thresholds and
`L = m / 25`; thresholds and the scan over the prime counts are kernel checks.
-/

open scoped Nat.Prime

namespace Aux

private lemma exp_lower : (1301 : ℝ) / 1250 ≤ Real.exp (1 / 25) := by
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 25 by norm_num) 3
  simp [Finset.sum_range_succ, Nat.factorial] at h
  norm_num at h ⊢
  linarith

private lemma log_le_of_pow (n m : ℕ) (hn : 0 < n) (h : n * 1250 ^ m ≤ 1301 ^ m) :
    Real.log (n : ℝ) ≤ (m : ℝ) / 25 := by
  have h1 : (n : ℝ) * (1250 : ℝ) ^ m ≤ (1301 : ℝ) ^ m := by exact_mod_cast h
  have h2 : (n : ℝ) ≤ ((1301 : ℝ) / 1250) ^ m := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    exact h1
  have h3 : ((1301 : ℝ) / 1250) ^ m ≤ Real.exp ((m : ℝ) / 25) := by
    calc
      ((1301 : ℝ) / 1250) ^ m ≤ (Real.exp (1 / 25)) ^ m :=
        pow_le_pow_left₀ (by norm_num) exp_lower m
      _ = Real.exp ((m : ℝ) * (1 / 25)) := (Real.exp_nat_mul (1 / 25) m).symm
      _ = Real.exp ((m : ℝ) / 25) := by rw [mul_one_div]
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  calc
    Real.log (n : ℝ) ≤ Real.log (Real.exp ((m : ℝ) / 25)) :=
      Real.log_le_log hnR (h2.trans h3)
    _ = (m : ℝ) / 25 := Real.log_exp _

private lemma bound_of_log_le {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m)
    (hlog : Real.log (n : ℝ) ≤ (m : ℝ) / 25)
    (hnat : 2 * π n * m ^ 2 ≤ 25 * n * (2 * m + 65)) :
    (π n : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) * (1 + 13 / (10 * Real.log (n : ℝ))) := by
  have hLpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hnR : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hnatR : 2 * (π n : ℝ) * (m : ℝ) ^ 2 ≤ 25 * (n : ℝ) * (2 * (m : ℝ) + 65) := by
    exact_mod_cast hnat
  have hstep : (π n : ℝ) ≤ (n : ℝ) / ((m : ℝ) / 25) * (1 + 13 / (10 * ((m : ℝ) / 25))) := by
    have hsimp : (n : ℝ) / ((m : ℝ) / 25) * (1 + 13 / (10 * ((m : ℝ) / 25))) =
        25 * (n : ℝ) * (2 * (m : ℝ) + 65) / (2 * (m : ℝ) ^ 2) := by
      field_simp
      ring
    rw [hsimp, le_div_iff₀ (by positivity)]
    linarith
  have hmono : (n : ℝ) / ((m : ℝ) / 25) * (1 + 13 / (10 * ((m : ℝ) / 25))) ≤
      (n : ℝ) / Real.log (n : ℝ) * (1 + 13 / (10 * Real.log (n : ℝ))) := by
    have hdiv1 : (n : ℝ) / ((m : ℝ) / 25) ≤ (n : ℝ) / Real.log (n : ℝ) :=
      div_le_div_of_nonneg_left hnR hLpos hlog
    have hdiv2 : 13 / (10 * ((m : ℝ) / 25)) ≤ 13 / (10 * Real.log (n : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    exact mul_le_mul hdiv1 (by linarith) (by positivity) (by positivity)
  exact hstep.trans hmono

private def smallP : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private def isPrimeF (n : ℕ) : Bool :=
  decide (2 ≤ n) && (decide (n ∈ smallP) || smallP.all (fun p => n % p != 0))

private lemma smallP_prime : ∀ p ∈ smallP, p.Prime := by decide

private lemma smallP_complete : ∀ p : Fin 37, p.val.Prime → p.val ∈ smallP := by decide

private lemma isPrimeF_iff (n : ℕ) (hn : n ≤ 1294) : isPrimeF n = true ↔ n.Prime := by
  constructor
  · intro h
    simp only [isPrimeF, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.all_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨h2, hmem | hall⟩ := h
    · exact smallP_prime n hmem
    · by_contra hnp
      have hmp : n.minFac.Prime := Nat.minFac_prime (by omega)
      have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
      have hlt : n.minFac < 37 := by nlinarith
      have hmem' : n.minFac ∈ smallP := smallP_complete ⟨n.minFac, hlt⟩ hmp
      exact hall n.minFac hmem' (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro hp
    have h2 : 2 ≤ n := hp.two_le
    by_cases hmem : n ∈ smallP
    · simp [isPrimeF, h2, hmem]
    · have hnd : ∀ p ∈ smallP, n % p ≠ 0 := by
        intro p hp_mem
        have hpp : p.Prime := smallP_prime p hp_mem
        have hne : p ≠ n := fun h => hmem (h ▸ hp_mem)
        intro hmod
        exact hne ((hp.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero hmod)).resolve_left hpp.ne_one)
      have hall : smallP.all (fun p => n % p != 0) = true := by
        rw [List.all_eq_true]
        intro p hp_mem
        simp [bne_iff_ne, hnd p hp_mem]
      simp [isPrimeF, h2, hmem, hall]

private def off (n : ℕ) : ℕ :=
  if n ≤ 650 then 0
  else if n ≤ 677 then 1
  else if n ≤ 705 then 2
  else if n ≤ 733 then 3
  else if n ≤ 763 then 4
  else if n ≤ 794 then 5
  else if n ≤ 827 then 6
  else if n ≤ 861 then 7
  else if n ≤ 896 then 8
  else if n ≤ 932 then 9
  else if n ≤ 970 then 10
  else if n ≤ 1010 then 11
  else if n ≤ 1051 then 12
  else if n ≤ 1094 then 13
  else if n ≤ 1139 then 14
  else if n ≤ 1185 then 15
  else if n ≤ 1234 then 16
  else if n ≤ 1284 then 17
  else 18

private def mOf (n : ℕ) : ℕ := 162 + off n

private lemma mOf_bound_reflect :
    ((List.range 647).map (fun i => 648 + i)).all
      (fun n => Nat.ble (n * 1250 ^ mOf n) (1301 ^ mOf n)) = true := by
  decide +kernel

private lemma mOf_bound (n : ℕ) (hlo : 648 ≤ n) (hhi : n ≤ 1294) :
    n * 1250 ^ mOf n ≤ 1301 ^ mOf n := by
  have hall := List.all_eq_true.mp mOf_bound_reflect
  have hmem : n ∈ (List.range 647).map (fun i => 648 + i) := by
    rw [List.mem_map]
    exact ⟨n - 648, List.mem_range.mpr (by omega), by omega⟩
  exact Nat.le_of_ble_eq_true (hall n hmem)

private def stepOk (n acc : ℕ) : Bool :=
  if Nat.ble 648 n then
    Nat.ble (2 * acc * (mOf n * mOf n)) (25 * n * (2 * mOf n + 65))
  else true

private def scan : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | len + 1, n, acc =>
    let acc' := acc + if isPrimeF n then 1 else 0
    if stepOk n acc' then scan len (n + 1) acc' else false

private lemma count_succ_F (n : ℕ) (hn : n ≤ 1294) :
    Nat.count Nat.Prime (n + 1) = Nat.count Nat.Prime n + if isPrimeF n then 1 else 0 := by
  rw [Nat.count_succ]
  have hiff := isPrimeF_iff n hn
  by_cases hp : Nat.Prime n
  · rw [if_pos hp, if_pos (hiff.mpr hp)]
  · rw [if_neg hp, if_neg (fun h => hp (hiff.mp h))]

private lemma scan_sound :
    ∀ len n, n + len ≤ 1295 → scan len n (Nat.count Nat.Prime n) = true →
      ∀ m, n ≤ m → m < n + len → 648 ≤ m →
        2 * π m * (mOf m) ^ 2 ≤ 25 * m * (2 * mOf m + 65)
  | 0, _, _, _, _, hm1, hm2, _ => by omega
  | len + 1, n, hlen, h, m, hm1, hm2, hm648 => by
    rw [scan] at h
    have hcount := count_succ_F n (by omega)
    by_cases hs : stepOk n (Nat.count Nat.Prime n + if isPrimeF n then 1 else 0) = true
    · rw [if_pos hs] at h
      rcases Nat.eq_or_lt_of_le hm1 with rfl | hlt
      · have hb : Nat.ble 648 n = true := Nat.ble_eq.mpr hm648
        have hs' : Nat.ble (2 * (Nat.count Nat.Prime n + if isPrimeF n then 1 else 0) *
            (mOf n * mOf n)) (25 * n * (2 * mOf n + 65)) = true := by
          simpa [stepOk, hb] using hs
        have hle := Nat.le_of_ble_eq_true hs'
        rw [← hcount] at hle
        simpa [sq, Nat.primeCounting, Nat.primeCounting'] using hle
      · refine scan_sound len (n + 1) (by omega) ?_ m (by omega) (by omega) hm648
        rwa [← hcount] at h
    · rw [if_neg hs] at h
      exact Bool.noConfusion h

private lemma scan_ok : scan 1295 0 0 = true := by decide +kernel

end Aux

theorem OMA.solution :
    OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  have hm : 0 < Aux.mOf n := by unfold Aux.mOf; omega
  have hlog : Real.log (n : ℝ) ≤ (Aux.mOf n : ℝ) / 25 :=
    Aux.log_le_of_pow n (Aux.mOf n) (by omega) (Aux.mOf_bound n (by omega) hhi)
  have h0 : Nat.count Nat.Prime 0 = 0 := by simp
  have hscan :=
    Aux.scan_sound 1295 0 (by omega) (by simpa [h0] using Aux.scan_ok) n (by omega) (by omega)
      (by omega)
  exact Aux.bound_of_log_le (by omega) hm hlog hscan
