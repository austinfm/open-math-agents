import OMAReductions.R_oeis_a225775_R1_H2_R1_H2_R1
import Mathlib

/-!
Band 300 < k ≤ 600 for A225775.  For n ≥ 60 one has antisigma n > 600 (all
proper divisors of n are ≤ n/2, so sigma(n) ≤ n + (n/2)^2), so any two
distinct preimages n, m of k ≤ 600 are below 60.  The kernel check tbl_eq
computes antisigma on 0..59 into the table tbl, and the kernel check on
List.range 60 × List.range 60 shows two distinct indices with equal table
value only when that value is ≤ 300.  Contradiction with 300 < k.
-/

open ArithmeticFunction
open OMA.S_oeis_a225775

namespace Aux

def tbl : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 2
  | 4 => 3
  | 5 => 9
  | 6 => 9
  | 7 => 20
  | 8 => 21
  | 9 => 32
  | 10 => 37
  | 11 => 54
  | 12 => 50
  | 13 => 77
  | 14 => 81
  | 15 => 96
  | 16 => 105
  | 17 => 135
  | 18 => 132
  | 19 => 170
  | 20 => 168
  | 21 => 199
  | 22 => 217
  | 23 => 252
  | 24 => 240
  | 25 => 294
  | 26 => 309
  | 27 => 338
  | 28 => 350
  | 29 => 405
  | 30 => 393
  | 31 => 464
  | 32 => 465
  | 33 => 513
  | 34 => 541
  | 35 => 582
  | 36 => 575
  | 37 => 665
  | 38 => 681
  | 39 => 724
  | 40 => 730
  | 41 => 819
  | 42 => 807
  | 43 => 902
  | 44 => 906
  | 45 => 957
  | 46 => 1009
  | 47 => 1080
  | 48 => 1052
  | 49 => 1168
  | 50 => 1182
  | 51 => 1254
  | 52 => 1280
  | 53 => 1377
  | 54 => 1365
  | 55 => 1468
  | 56 => 1476
  | 57 => 1573
  | 58 => 1621
  | 59 => 1710
  | _ => 0

theorem tbl_eq : ∀ n < 60, antisigma n = tbl n := by
  decide +kernel

theorem pairChk_true :
    (List.range 60).all (fun n => (List.range 60).all (fun m =>
      if n == 0 then true
      else if m == 0 then true
      else if n == m then true
      else if tbl n == tbl m then decide (tbl n ≤ 300) else true)) = true := by
  decide +kernel

theorem pair_elim {n m : Nat} (hn : n < 60) (hm : m < 60) (hn1 : 1 ≤ n) (hm1 : 1 ≤ m)
    (hnm : n ≠ m) (hval : tbl n = tbl m) : tbl n ≤ 300 := by
  have h1 := List.all_eq_true.mp pairChk_true n (List.mem_range.mpr hn)
  have h2 := List.all_eq_true.mp h1 m (List.mem_range.mpr hm)
  have c1 : (n == 0) = false := by
    have : n ≠ 0 := by omega
    simp [this]
  have c2 : (m == 0) = false := by
    have : m ≠ 0 := by omega
    simp [this]
  have c3 : (n == m) = false := by simp [hnm]
  have c4 : (tbl n == tbl m) = true := by simp [hval]
  simp only [c1, c2, c3, c4, if_false] at h2
  exact of_decide_eq_true h2

theorem sigma_bound (t : Nat) (ht : 0 < t) : sigma 1 t ≤ t + (t / 2) * (t / 2) := by
  rw [sigma_one_apply]
  rw [← Nat.insert_self_properDivisors (Nat.pos_iff_ne_zero.mp ht),
    Finset.sum_insert Nat.self_notMem_properDivisors]
  have hterm : ∀ d ∈ t.properDivisors, d ≤ t / 2 := by
    intro d hd
    obtain ⟨hdv, hlt⟩ := Nat.mem_properDivisors.mp hd
    obtain ⟨k, hk⟩ := hdv
    have hk0 : k ≠ 0 := by
      intro h
      rw [h] at hk
      simp at hk
      omega
    have hk1 : k ≠ 1 := by
      intro h
      rw [h] at hk
      simp at hk
      omega
    have hk2 : 2 ≤ k := by omega
    have hmul : d * 2 ≤ d * k := Nat.mul_le_mul_left d hk2
    omega
  have hsub : t.properDivisors ⊆ (Finset.range (t / 2 + 1)).erase 0 := by
    intro d hd
    obtain ⟨hdv, hlt⟩ := Nat.mem_properDivisors.mp hd
    rw [Finset.mem_erase, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · intro h0
      rw [h0] at hdv
      simp at hdv
      omega
    · have := hterm d hd
      omega
  have hcard : t.properDivisors.card ≤ t / 2 := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega : 0 < t / 2 + 1)),
      Finset.card_range] at h1
    omega
  have hsum : ∑ d ∈ t.properDivisors, d ≤ (t / 2) * (t / 2) := by
    have h1 : ∑ d ∈ t.properDivisors, d ≤ ∑ _d ∈ t.properDivisors, (t / 2) :=
      Finset.sum_le_sum hterm
    have h2 : (∑ _d ∈ t.properDivisors, (t / 2)) = t.properDivisors.card * (t / 2) := by
      rw [Finset.sum_const, Nat.nsmul_eq_mul]
    have h3 : t.properDivisors.card * (t / 2) ≤ (t / 2) * (t / 2) :=
      Nat.mul_le_mul_right (t / 2) hcard
    omega
  omega

theorem antisigma_gt (t : Nat) (ht : 60 ≤ t) : 600 < antisigma t := by
  have ht0 : 0 < t := by omega
  have hs := sigma_bound t ht0
  have hq : 30 ≤ t / 2 := by omega
  have h2q : 2 * (t / 2) ≤ t := by omega
  have h2q1 : t ≤ 2 * (t / 2) + 1 := by omega
  have hmul : (2 * (t / 2)) * (2 * (t / 2) + 1) ≤ t * (t + 1) :=
    Nat.mul_le_mul h2q (Nat.succ_le_succ h2q)
  have hlow : 2 * ((t / 2) * (t / 2)) + (t / 2) ≤ t * (t + 1) / 2 := by
    have he : (2 * (t / 2)) * (2 * (t / 2) + 1) =
        (2 * ((t / 2) * (t / 2)) + (t / 2)) * 2 := by ring
    rw [he] at hmul
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr hmul
  have hqq : (t / 2) + 602 ≤ (t / 2) * (t / 2) := by
    have hq1 : 1 ≤ t / 2 := by omega
    have h1 : 30 * 29 ≤ (t / 2) * (t / 2 - 1) := Nat.mul_le_mul hq (by omega)
    have h2 : (t / 2) * (t / 2 - 1) + (t / 2) = (t / 2) * (t / 2) := by
      rw [← Nat.mul_succ]
      congr 1
      exact Nat.sub_add_cancel hq1
    omega
  have hqq2 : t + 601 ≤ (t / 2) * (t / 2) + (t / 2) := by omega
  have harith : t + (t / 2) * (t / 2) + 601 ≤ t * (t + 1) / 2 := by omega
  unfold antisigma
  omega

end Aux

theorem OMA.solution : OMA.R_oeis_a225775_R1_H2_R1_H2_R1.H1 := by
  intro k hk300 hk600 h
  obtain ⟨n, m, hn1, hm1, hnm, hsn, hsm⟩ := h
  have hbn : n < 60 := by
    by_contra hge
    have h1 : 600 < antisigma n := Aux.antisigma_gt n (by omega)
    rw [hsn] at h1
    exact absurd h1 (not_lt.mpr hk600)
  have hbm : m < 60 := by
    by_contra hge
    have h1 : 600 < antisigma m := Aux.antisigma_gt m (by omega)
    rw [hsm] at h1
    exact absurd h1 (not_lt.mpr hk600)
  have hval : Aux.tbl n = Aux.tbl m := by
    rw [← Aux.tbl_eq n hbn, ← Aux.tbl_eq m hbm, hsn, hsm]
  have hle : Aux.tbl n ≤ 300 := Aux.pair_elim hbn hbm hn1 hm1 hnm hval
  have h2 : antisigma n ≤ 300 := by
    rw [Aux.tbl_eq n hbn]
    exact hle
  rw [hsn] at h2
  exact absurd hk300 (not_lt.mpr h2)
