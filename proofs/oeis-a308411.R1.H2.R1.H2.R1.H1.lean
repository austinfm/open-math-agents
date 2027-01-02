import OMAReductions.R_oeis_a308411_R1_H2_R1_H2_R1

-- Parts of this file are adapted from proofs/oeis-a246810.R1.H1.lean
-- by @58trgrgy2s-oss: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a246810.R1.H1.lean
-- Parts of this file are adapted from proofs/oeis-a308411.R1.H2.R1.H1.lean
-- by @KoaOkano: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a308411.R1.H2.R1.H1.lean

/-! For every `n` with `501 ≤ n ≤ 1000` an explicit triple `(i, j, k)` with `k ≤ 255`
and `n = 2^i * 3^j + s k` is listed. The first 255 primes are certified by a packed
prime table and a factorization wheel, and the alternating sums `s k` are checked by
kernel evaluation. -/
open Finset (Icc)
open Nat

-- Evaluate alternating sums of the first 255 primes.

-- proofs/oeis-a246810.R1.H1.lean, via my A246810 interval proof.
namespace PrimeRanks


def wheel : ℕ := 0x5628da9dc960ba04d0efe0e71eb66ae0eba4032ef99e0395b390ee5e47e07a4ef89bfde0cf710a6253453c89dc1c94a0baf8bd26ea7e578b6e70f7efc204c57ddd1c844822ed27a0d951b8869713edaed299fc113ca07505dbb7ffb44bb7595a33890b6db909ead3b0964431f97e673668cac0000000000000000000000000000000000000000000

theorem wheel_eq : wheel = factorial 179 := by decide +kernel

def flag (n : ℕ) : ℕ :=
  if n ≤ 179 then if n.Prime then 1 else 0
  else if n.gcd wheel = 1 then 1 else 0

theorem flag_eq (n : ℕ) (hn : n < 180^2) :
    flag n = if n.Prime then 1 else 0 := by
  by_cases h : n ≤ 179
  · simp only [flag, if_pos h]
  · have eqv : n.Coprime wheel ↔ n.Prime := by
      rw [wheel_eq, coprime_factorial_iff (by omega : n ≠ 1)]
      constructor
      · intro hmin
        by_contra hnp
        have hsq := minFac_sq_le_self (by omega : 0 < n) hnp
        have hle : 180^2 ≤ n.minFac^2 := Nat.pow_le_pow_left (by omega) 2
        omega
      · intro hp
        simpa [hp.minFac_eq] using (show 179 < n by omega)
    simp only [flag, if_neg h]
    change (if n.Coprime wheel then 1 else 0) = _
    simp only [eqv]

def countInterval (base : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => countInterval base k + flag (base+k)

theorem count_add_interval (base k : ℕ) (h : base+k ≤ 180^2) :
    count Nat.Prime (base+k) = count Nat.Prime base + countInterval base k := by
  induction k with
  | zero => simp [countInterval]
  | succ k ih =>
    rw [add_succ, count_succ, ih (by omega), countInterval,
      flag_eq _ (by omega), Nat.add_assoc]

/- Each word packs 64 consecutive primes, least-significant field first. -/
def primeAtBlock : ℕ → ℕ
  | 0 => 0x26e04cc092811b02320454087810d020e040407d80f101de03a407280e301be034c06380c5018202fc05a80b3015a029c051809d012e02540458089010601fc038806d00d6019c032806100b2014c0278049008e010c01e803b006a00bc0158029004a007c00e801700260044006800b000e00140018002
  | 1 => 0x59e0b1415e82b305560a94150829505260a341438283050209dc135826904ca097c12c825704a2092c120823b047208cc1168223043a082c10481fd03ee07cc0f581e703be074c0e781cd039207040dd81b7036206bc0d281a3033206440c6818502fe05ec0ba816f02ce05840ae815b02a2052c09e8139
  | 2 => 0x916120423f846908c6117422a844f08921114221843f085a109c212841b0832103c204840707fa0fec1fa83f107ca0f7c1eb83d107960f1c1dc83b3075a0ea41d08397071e0e2c1bb837306e20db41af835b06b20d541a3833d06760cdc19a832b06520c74189830506020be417a82ef05ce0b8c16e82d7
  | 3 => 0xca6193432486470c8218f4317862b0c46187c30b86110c1a181c2fd85f30bce176c2ea85d10b9e172c2e485bf0b6616b42d585a70b3e16642ca85930b1e16042bb85650aba155c2a8852f0a52149c28d85170a2a144428585090a0613fc27e84eb09c2135426784cd098e130425e84b10952128c24e8493
  | _ => 0

def primeAt (j : ℕ) : ℕ :=
  (primeAtBlock (j/64) >>> (15*(j%64))) % 32768

def Step (j : ℕ) : Prop :=
  let p := primeAt j
  let q := primeAt (j+1)
  p < q ∧ q < 180^2 ∧ flag p = 1 ∧ flag q = 1 ∧
    countInterval p (q-p) = 1

private instance (j : ℕ) : Decidable (Step j) := by
  unfold Step
  infer_instance

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
theorem steps : ∀ i : Fin 255, Step i.val := by decide +kernel

theorem prime_count (i : ℕ) (hi : i ≤ 255) :
    count Nat.Prime (primeAt i) = i := by
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    obtain ⟨hlt, hq, _, _, hgap⟩ := steps ⟨i, by omega⟩
    change primeAt i < primeAt (i+1) at hlt
    change primeAt (i+1) < 180^2 at hq
    change countInterval (primeAt i) (primeAt (i+1)-primeAt i) = 1 at hgap
    have hadd := add_sub_of_le hlt.le
    have h := count_add_interval (primeAt i) (primeAt (i+1)-primeAt i) (by omega)
    rw [hadd, hgap, ih (by omega)] at h
    exact h

theorem nth_eq (j : ℕ) (hj : j < 255) :
    nth Nat.Prime j = primeAt j := by
  obtain ⟨hlt, hq, hp, _, _⟩ := steps ⟨j, hj⟩
  change primeAt j < primeAt (j+1) at hlt
  change primeAt (j+1) < 180^2 at hq
  change flag (primeAt j) = 1 at hp
  have hprime : (primeAt j).Prime := by
    by_contra hn
    simp [flag_eq _ (hlt.trans hq), hn] at hp
  have hc := prime_count j hj.le
  simpa only [hc] using Nat.nth_count hprime

end PrimeRanks

open OMA.S_oeis_a308411


private def val (k : ℕ) : ℤ :=
  ∑ m ∈ Icc 1 k, (-1) ^ (k-m) * (PrimeRanks.primeAt (m-1) : ℤ)

private theorem agrees (k : ℕ) (hk : k ≤ 255) : s k = val k := by
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_Icc.1 hi
  rw [pr, PrimeRanks.nth_eq _ (by omega)]


private abbrev Row (i : ℕ) : Prop :=
  let i0 := i
  ∃ i j k : ℕ, 0 < k ∧ k ≤ 255 ∧ (i0 : ℤ) = 2 ^ i * 3 ^ j + val k

set_option maxHeartbeats 2000000 in
section
set_option maxRecDepth 4096 in
section

private theorem cases501 (i : ℕ) (lo : 501 ≤ i) (hi : i ≤ 510) : Row i := by
  interval_cases i
  exacts [⟨0, 5, 87, by decide +kernel⟩, ⟨1, 5, 9, by decide +kernel⟩, ⟨4, 3, 38, by decide +kernel⟩, ⟨1, 5, 11, by decide +kernel⟩, ⟨1, 5, 12, by decide +kernel⟩, ⟨3, 3, 99, by decide +kernel⟩, ⟨1, 5, 14, by decide +kernel⟩, ⟨1, 5, 13, by decide +kernel⟩, ⟨4, 3, 40, by decide +kernel⟩, ⟨5, 2, 77, by decide +kernel⟩]

private theorem cases511 (i : ℕ) (lo : 511 ≤ i) (hi : i ≤ 520) : Row i := by
  interval_cases i
  exacts [⟨4, 3, 42, by decide +kernel⟩, ⟨1, 5, 15, by decide +kernel⟩, ⟨9, 0, 2, by decide +kernel⟩, ⟨9, 0, 1, by decide +kernel⟩, ⟨9, 0, 4, by decide +kernel⟩, ⟨9, 0, 3, by decide +kernel⟩, ⟨9, 0, 6, by decide +kernel⟩, ⟨1, 5, 17, by decide +kernel⟩, ⟨9, 0, 8, by decide +kernel⟩, ⟨9, 0, 5, by decide +kernel⟩]

private theorem cases521 (i : ℕ) (lo : 521 ≤ i) (hi : i ≤ 530) : Row i := by
  interval_cases i
  exacts [⟨5, 2, 98, by decide +kernel⟩, ⟨7, 1, 53, by decide +kernel⟩, ⟨7, 1, 64, by decide +kernel⟩, ⟨9, 0, 7, by decide +kernel⟩, ⟨9, 0, 10, by decide +kernel⟩, ⟨1, 5, 21, by decide +kernel⟩, ⟨4, 3, 48, by decide +kernel⟩, ⟨9, 0, 9, by decide +kernel⟩, ⟨4, 3, 50, by decide +kernel⟩, ⟨9, 0, 11, by decide +kernel⟩]

private theorem cases531 (i : ℕ) (lo : 531 ≤ i) (hi : i ≤ 540) : Row i := by
  interval_cases i
  exacts [⟨9, 0, 12, by decide +kernel⟩, ⟨0, 5, 114, by decide +kernel⟩, ⟨9, 0, 14, by decide +kernel⟩, ⟨9, 0, 13, by decide +kernel⟩, ⟨1, 5, 26, by decide +kernel⟩, ⟨3, 3, 109, by decide +kernel⟩, ⟨2, 4, 92, by decide +kernel⟩, ⟨9, 0, 15, by decide +kernel⟩, ⟨9, 0, 16, by decide +kernel⟩, ⟨1, 5, 27, by decide +kernel⟩]

private theorem cases541 (i : ℕ) (lo : 541 ≤ i) (hi : i ≤ 550) : Row i := by
  interval_cases i
  exacts [⟨9, 0, 18, by decide +kernel⟩, ⟨1, 5, 29, by decide +kernel⟩, ⟨1, 5, 30, by decide +kernel⟩, ⟨9, 0, 17, by decide +kernel⟩, ⟨9, 0, 20, by decide +kernel⟩, ⟨2, 4, 77, by decide +kernel⟩, ⟨1, 5, 32, by decide +kernel⟩, ⟨4, 3, 45, by decide +kernel⟩, ⟨1, 5, 34, by decide +kernel⟩, ⟨9, 0, 19, by decide +kernel⟩]

private theorem cases551 (i : ℕ) (lo : 551 ≤ i) (hi : i ≤ 560) : Row i := by
  interval_cases i
  exacts [⟨9, 0, 22, by decide +kernel⟩, ⟨9, 0, 21, by decide +kernel⟩, ⟨4, 3, 58, by decide +kernel⟩, ⟨5, 2, 91, by decide +kernel⟩, ⟨5, 2, 104, by decide +kernel⟩, ⟨9, 0, 23, by decide +kernel⟩, ⟨9, 0, 24, by decide +kernel⟩, ⟨7, 1, 65, by decide +kernel⟩, ⟨7, 1, 78, by decide +kernel⟩, ⟨4, 3, 47, by decide +kernel⟩]

private theorem cases561 (i : ℕ) (lo : 561 ≤ i) (hi : i ≤ 570) : Row i := by
  interval_cases i
  exacts [⟨9, 0, 26, by decide +kernel⟩, ⟨1, 5, 33, by decide +kernel⟩, ⟨1, 5, 40, by decide +kernel⟩, ⟨9, 0, 25, by decide +kernel⟩, ⟨9, 0, 28, by decide +kernel⟩, ⟨9, 0, 27, by decide +kernel⟩, ⟨1, 5, 44, by decide +kernel⟩, ⟨9, 0, 29, by decide +kernel⟩, ⟨9, 0, 30, by decide +kernel⟩, ⟨4, 3, 53, by decide +kernel⟩]

private theorem cases571 (i : ℕ) (lo : 571 ≤ i) (hi : i ≤ 580) : Row i := by
  interval_cases i
  exacts [⟨4, 3, 64, by decide +kernel⟩, ⟨1, 5, 35, by decide +kernel⟩, ⟨9, 0, 32, by decide +kernel⟩, ⟨1, 4, 139, by decide +kernel⟩, ⟨9, 0, 34, by decide +kernel⟩, ⟨4, 3, 55, by decide +kernel⟩, ⟨6, 2, 2, by decide +kernel⟩, ⟨6, 2, 1, by decide +kernel⟩, ⟨6, 2, 4, by decide +kernel⟩, ⟨6, 2, 3, by decide +kernel⟩]

private theorem cases581 (i : ℕ) (lo : 581 ≤ i) (hi : i ≤ 590) : Row i := by
  interval_cases i
  exacts [⟨6, 2, 6, by decide +kernel⟩, ⟨9, 0, 31, by decide +kernel⟩, ⟨6, 2, 8, by decide +kernel⟩, ⟨6, 2, 5, by decide +kernel⟩, ⟨7, 1, 90, by decide +kernel⟩, ⟨7, 1, 71, by decide +kernel⟩, ⟨5, 2, 116, by decide +kernel⟩, ⟨6, 2, 7, by decide +kernel⟩, ⟨6, 2, 10, by decide +kernel⟩, ⟨4, 3, 61, by decide +kernel⟩]

private theorem cases591 (i : ℕ) (lo : 591 ≤ i) (hi : i ≤ 600) : Row i := by
  interval_cases i
  exacts [⟨9, 0, 42, by decide +kernel⟩, ⟨6, 2, 9, by decide +kernel⟩, ⟨9, 0, 44, by decide +kernel⟩, ⟨6, 2, 11, by decide +kernel⟩, ⟨6, 2, 12, by decide +kernel⟩, ⟨3, 3, 129, by decide +kernel⟩, ⟨6, 2, 14, by decide +kernel⟩, ⟨6, 2, 13, by decide +kernel⟩, ⟨1, 5, 54, by decide +kernel⟩, ⟨7, 1, 75, by decide +kernel⟩]

private theorem cases601 (i : ℕ) (lo : 601 ≤ i) (hi : i ≤ 610) : Row i := by
  interval_cases i
  exacts [⟨7, 1, 94, by decide +kernel⟩, ⟨6, 2, 15, by decide +kernel⟩, ⟨6, 2, 16, by decide +kernel⟩, ⟨9, 0, 37, by decide +kernel⟩, ⟨6, 2, 18, by decide +kernel⟩, ⟨4, 3, 65, by decide +kernel⟩, ⟨9, 0, 48, by decide +kernel⟩, ⟨6, 2, 17, by decide +kernel⟩, ⟨6, 2, 20, by decide +kernel⟩, ⟨7, 1, 79, by decide +kernel⟩]

private theorem cases611 (i : ℕ) (lo : 611 ≤ i) (hi : i ≤ 620) : Row i := by
  interval_cases i
  exacts [⟨1, 5, 60, by decide +kernel⟩, ⟨2, 4, 97, by decide +kernel⟩, ⟨2, 4, 114, by decide +kernel⟩, ⟨6, 2, 19, by decide +kernel⟩, ⟨6, 2, 22, by decide +kernel⟩, ⟨6, 2, 21, by decide +kernel⟩, ⟨4, 3, 82, by decide +kernel⟩, ⟨1, 5, 49, by decide +kernel⟩, ⟨4, 3, 84, by decide +kernel⟩, ⟨6, 2, 23, by decide +kernel⟩]

private theorem cases621 (i : ℕ) (lo : 621 ≤ i) (hi : i ≤ 630) : Row i := by
  interval_cases i
  exacts [⟨6, 2, 24, by decide +kernel⟩, ⟨1, 5, 51, by decide +kernel⟩, ⟨4, 3, 86, by decide +kernel⟩, ⟨9, 0, 43, by decide +kernel⟩, ⟨6, 2, 26, by decide +kernel⟩, ⟨2, 4, 103, by decide +kernel⟩, ⟨2, 4, 118, by decide +kernel⟩, ⟨6, 2, 25, by decide +kernel⟩, ⟨6, 2, 28, by decide +kernel⟩, ⟨6, 2, 27, by decide +kernel⟩]

private theorem cases631 (i : ℕ) (lo : 631 ≤ i) (hi : i ≤ 640) : Row i := by
  interval_cases i
  exacts [⟨9, 0, 56, by decide +kernel⟩, ⟨6, 2, 29, by decide +kernel⟩, ⟨6, 2, 30, by decide +kernel⟩, ⟨4, 3, 71, by decide +kernel⟩, ⟨1, 5, 68, by decide +kernel⟩, ⟨1, 5, 57, by decide +kernel⟩, ⟨6, 2, 32, by decide +kernel⟩, ⟨2, 4, 107, by decide +kernel⟩, ⟨6, 2, 34, by decide +kernel⟩, ⟨9, 0, 47, by decide +kernel⟩]

private theorem cases641 (i : ℕ) (lo : 641 ≤ i) (hi : i ≤ 650) : Row i := by
  interval_cases i
  exacts [⟨6, 2, 36, by decide +kernel⟩, ⟨1, 5, 59, by decide +kernel⟩, ⟨1, 5, 72, by decide +kernel⟩, ⟨9, 0, 49, by decide +kernel⟩, ⟨4, 3, 92, by decide +kernel⟩, ⟨6, 2, 31, by decide +kernel⟩, ⟨6, 2, 38, by decide +kernel⟩, ⟨9, 0, 51, by decide +kernel⟩, ⟨3, 4, 2, by decide +kernel⟩, ⟨3, 4, 1, by decide +kernel⟩]

private theorem cases651 (i : ℕ) (lo : 651 ≤ i) (hi : i ≤ 660) : Row i := by
  interval_cases i
  exacts [⟨3, 4, 4, by decide +kernel⟩, ⟨3, 4, 3, by decide +kernel⟩, ⟨3, 4, 6, by decide +kernel⟩, ⟨4, 3, 77, by decide +kernel⟩, ⟨3, 4, 8, by decide +kernel⟩, ⟨3, 4, 5, by decide +kernel⟩, ⟨6, 2, 44, by decide +kernel⟩, ⟨1, 5, 63, by decide +kernel⟩, ⟨6, 2, 46, by decide +kernel⟩, ⟨3, 4, 7, by decide +kernel⟩]

private theorem cases661 (i : ℕ) (lo : 661 ≤ i) (hi : i ≤ 670) : Row i := by
  interval_cases i
  exacts [⟨3, 4, 10, by decide +kernel⟩, ⟨6, 2, 35, by decide +kernel⟩, ⟨9, 0, 70, by decide +kernel⟩, ⟨3, 4, 9, by decide +kernel⟩, ⟨4, 3, 98, by decide +kernel⟩, ⟨3, 4, 11, by decide +kernel⟩, ⟨3, 4, 12, by decide +kernel⟩, ⟨6, 2, 37, by decide +kernel⟩, ⟨3, 4, 14, by decide +kernel⟩, ⟨3, 4, 13, by decide +kernel⟩]

private theorem cases671 (i : ℕ) (lo : 671 ≤ i) (hi : i ≤ 680) : Row i := by
  interval_cases i
  exacts [⟨6, 2, 48, by decide +kernel⟩, ⟨6, 2, 39, by decide +kernel⟩, ⟨6, 2, 50, by decide +kernel⟩, ⟨3, 4, 15, by decide +kernel⟩, ⟨3, 4, 16, by decide +kernel⟩, ⟨2, 4, 121, by decide +kernel⟩, ⟨3, 4, 18, by decide +kernel⟩, ⟨6, 2, 41, by decide +kernel⟩, ⟨6, 2, 52, by decide +kernel⟩, ⟨3, 4, 17, by decide +kernel⟩]

private theorem cases681 (i : ℕ) (lo : 681 ≤ i) (hi : i ≤ 690) : Row i := by
  interval_cases i
  exacts [⟨3, 4, 20, by decide +kernel⟩, ⟨5, 2, 133, by decide +kernel⟩, ⟨4, 3, 100, by decide +kernel⟩, ⟨9, 0, 63, by decide +kernel⟩, ⟨1, 5, 88, by decide +kernel⟩, ⟨3, 4, 19, by decide +kernel⟩, ⟨3, 4, 22, by decide +kernel⟩, ⟨3, 4, 21, by decide +kernel⟩, ⟨6, 2, 54, by decide +kernel⟩, ⟨4, 3, 87, by decide +kernel⟩]

private theorem cases691 (i : ℕ) (lo : 691 ≤ i) (hi : i ≤ 700) : Row i := by
  interval_cases i
  exacts [⟨0, 5, 151, by decide +kernel⟩, ⟨3, 4, 23, by decide +kernel⟩, ⟨3, 4, 24, by decide +kernel⟩, ⟨4, 3, 89, by decide +kernel⟩, ⟨6, 2, 56, by decide +kernel⟩, ⟨1, 5, 73, by decide +kernel⟩, ⟨3, 4, 26, by decide +kernel⟩, ⟨4, 3, 91, by decide +kernel⟩, ⟨9, 0, 84, by decide +kernel⟩, ⟨3, 4, 25, by decide +kernel⟩]

private theorem cases701 (i : ℕ) (lo : 701 ≤ i) (hi : i ≤ 710) : Row i := by
  interval_cases i
  exacts [⟨3, 4, 28, by decide +kernel⟩, ⟨3, 4, 27, by decide +kernel⟩, ⟨9, 0, 86, by decide +kernel⟩, ⟨3, 4, 29, by decide +kernel⟩, ⟨3, 4, 30, by decide +kernel⟩, ⟨4, 3, 93, by decide +kernel⟩, ⟨1, 5, 96, by decide +kernel⟩, ⟨6, 2, 49, by decide +kernel⟩, ⟨3, 4, 32, by decide +kernel⟩, ⟨9, 0, 69, by decide +kernel⟩]

private theorem cases711 (i : ℕ) (lo : 711 ≤ i) (hi : i ≤ 720) : Row i := by
  interval_cases i
  exacts [⟨3, 4, 34, by decide +kernel⟩, ⟨6, 2, 51, by decide +kernel⟩, ⟨3, 4, 36, by decide +kernel⟩, ⟨6, 2, 53, by decide +kernel⟩, ⟨6, 2, 64, by decide +kernel⟩, ⟨1, 4, 175, by decide +kernel⟩, ⟨5, 2, 150, by decide +kernel⟩, ⟨3, 4, 31, by decide +kernel⟩, ⟨3, 4, 38, by decide +kernel⟩, ⟨6, 2, 55, by decide +kernel⟩]

private theorem cases721 (i : ℕ) (lo : 721 ≤ i) (hi : i ≤ 730) : Row i := by
  interval_cases i
  exacts [⟨4, 3, 114, by decide +kernel⟩, ⟨9, 0, 73, by decide +kernel⟩, ⟨6, 1, 188, by decide +kernel⟩, ⟨3, 4, 33, by decide +kernel⟩, ⟨3, 4, 40, by decide +kernel⟩, ⟨6, 2, 57, by decide +kernel⟩, ⟨3, 4, 42, by decide +kernel⟩, ⟨9, 0, 75, by decide +kernel⟩, ⟨3, 4, 44, by decide +kernel⟩, ⟨0, 6, 2, by decide +kernel⟩]

private theorem cases731 (i : ℕ) (lo : 731 ≤ i) (hi : i ≤ 740) : Row i := by
  interval_cases i
  exacts [⟨0, 6, 1, by decide +kernel⟩, ⟨0, 6, 4, by decide +kernel⟩, ⟨0, 6, 3, by decide +kernel⟩, ⟨0, 6, 6, by decide +kernel⟩, ⟨4, 3, 118, by decide +kernel⟩, ⟨0, 6, 8, by decide +kernel⟩, ⟨0, 6, 5, by decide +kernel⟩, ⟨9, 0, 79, by decide +kernel⟩, ⟨6, 2, 74, by decide +kernel⟩, ⟨3, 4, 37, by decide +kernel⟩]

private theorem cases741 (i : ℕ) (lo : 741 ≤ i) (hi : i ≤ 750) : Row i := by
  interval_cases i
  exacts [⟨0, 6, 7, by decide +kernel⟩, ⟨0, 6, 10, by decide +kernel⟩, ⟨3, 4, 48, by decide +kernel⟩, ⟨3, 4, 39, by decide +kernel⟩, ⟨0, 6, 9, by decide +kernel⟩, ⟨4, 3, 107, by decide +kernel⟩, ⟨0, 6, 11, by decide +kernel⟩, ⟨0, 6, 12, by decide +kernel⟩, ⟨2, 4, 148, by decide +kernel⟩, ⟨0, 6, 14, by decide +kernel⟩]

private theorem cases751 (i : ℕ) (lo : 751 ≤ i) (hi : i ≤ 760) : Row i := by
  interval_cases i
  exacts [⟨0, 6, 13, by decide +kernel⟩, ⟨1, 5, 91, by decide +kernel⟩, ⟨1, 5, 104, by decide +kernel⟩, ⟨3, 3, 171, by decide +kernel⟩, ⟨0, 6, 15, by decide +kernel⟩, ⟨0, 6, 16, by decide +kernel⟩, ⟨2, 4, 152, by decide +kernel⟩, ⟨0, 6, 18, by decide +kernel⟩, ⟨6, 2, 80, by decide +kernel⟩, ⟨3, 4, 43, by decide +kernel⟩]

private theorem cases761 (i : ℕ) (lo : 761 ≤ i) (hi : i ≤ 770) : Row i := by
  interval_cases i
  exacts [⟨0, 6, 17, by decide +kernel⟩, ⟨0, 6, 20, by decide +kernel⟩, ⟨6, 2, 84, by decide +kernel⟩, ⟨3, 4, 45, by decide +kernel⟩, ⟨1, 5, 108, by decide +kernel⟩, ⟨5, 2, 157, by decide +kernel⟩, ⟨0, 6, 19, by decide +kernel⟩, ⟨0, 6, 22, by decide +kernel⟩, ⟨8, 1, 2, by decide +kernel⟩, ⟨8, 1, 1, by decide +kernel⟩]

private theorem cases771 (i : ℕ) (lo : 771 ≤ i) (hi : i ≤ 780) : Row i := by
  interval_cases i
  exacts [⟨8, 1, 4, by decide +kernel⟩, ⟨8, 1, 3, by decide +kernel⟩, ⟨8, 1, 6, by decide +kernel⟩, ⟨0, 6, 24, by decide +kernel⟩, ⟨8, 1, 8, by decide +kernel⟩, ⟨8, 1, 5, by decide +kernel⟩, ⟨6, 2, 90, by decide +kernel⟩, ⟨0, 6, 26, by decide +kernel⟩, ⟨9, 0, 104, by decide +kernel⟩, ⟨8, 1, 7, by decide +kernel⟩]

private theorem cases781 (i : ℕ) (lo : 781 ≤ i) (hi : i ≤ 790) : Row i := by
  interval_cases i
  exacts [⟨8, 1, 10, by decide +kernel⟩, ⟨0, 6, 28, by decide +kernel⟩, ⟨0, 6, 27, by decide +kernel⟩, ⟨8, 1, 9, by decide +kernel⟩, ⟨0, 6, 29, by decide +kernel⟩, ⟨8, 1, 11, by decide +kernel⟩, ⟨8, 1, 12, by decide +kernel⟩, ⟨1, 5, 103, by decide +kernel⟩, ⟨8, 1, 14, by decide +kernel⟩, ⟨8, 1, 13, by decide +kernel⟩]

private theorem cases791 (i : ℕ) (lo : 791 ≤ i) (hi : i ≤ 800) : Row i := by
  interval_cases i
  exacts [⟨3, 4, 66, by decide +kernel⟩, ⟨0, 6, 34, by decide +kernel⟩, ⟨6, 2, 94, by decide +kernel⟩, ⟨8, 1, 15, by decide +kernel⟩, ⟨8, 1, 16, by decide +kernel⟩, ⟨4, 3, 125, by decide +kernel⟩, ⟨8, 1, 18, by decide +kernel⟩, ⟨3, 4, 57, by decide +kernel⟩, ⟨0, 6, 31, by decide +kernel⟩, ⟨8, 1, 17, by decide +kernel⟩]

private theorem cases801 (i : ℕ) (lo : 801 ≤ i) (hi : i ≤ 810) : Row i := by
  interval_cases i
  exacts [⟨8, 1, 20, by decide +kernel⟩, ⟨6, 2, 79, by decide +kernel⟩, ⟨4, 3, 136, by decide +kernel⟩, ⟨3, 4, 59, by decide +kernel⟩, ⟨0, 6, 33, by decide +kernel⟩, ⟨8, 1, 19, by decide +kernel⟩, ⟨8, 1, 22, by decide +kernel⟩, ⟨8, 1, 21, by decide +kernel⟩, ⟨6, 2, 98, by decide +kernel⟩, ⟨0, 6, 44, by decide +kernel⟩]

private theorem cases811 (i : ℕ) (lo : 811 ≤ i) (hi : i ≤ 820) : Row i := by
  interval_cases i
  exacts [⟨3, 4, 74, by decide +kernel⟩, ⟨8, 1, 23, by decide +kernel⟩, ⟨8, 1, 24, by decide +kernel⟩, ⟨9, 0, 103, by decide +kernel⟩, ⟨0, 6, 35, by decide +kernel⟩, ⟨9, 0, 105, by decide +kernel⟩, ⟨8, 1, 26, by decide +kernel⟩, ⟨4, 3, 131, by decide +kernel⟩, ⟨2, 4, 176, by decide +kernel⟩, ⟨8, 1, 25, by decide +kernel⟩]

private theorem cases821 (i : ℕ) (lo : 821 ≤ i) (hi : i ≤ 830) : Row i := by
  interval_cases i
  exacts [⟨8, 1, 28, by decide +kernel⟩, ⟨8, 1, 27, by decide +kernel⟩, ⟨3, 4, 78, by decide +kernel⟩, ⟨8, 1, 29, by decide +kernel⟩, ⟨8, 1, 30, by decide +kernel⟩, ⟨0, 6, 50, by decide +kernel⟩, ⟨6, 2, 100, by decide +kernel⟩, ⟨6, 2, 85, by decide +kernel⟩, ⟨8, 1, 32, by decide +kernel⟩, ⟨1, 5, 117, by decide +kernel⟩]

private theorem cases831 (i : ℕ) (lo : 831 ≤ i) (hi : i ≤ 840) : Row i := by
  interval_cases i
  exacts [⟨8, 1, 34, by decide +kernel⟩, ⟨0, 6, 52, by decide +kernel⟩, ⟨8, 1, 36, by decide +kernel⟩, ⟨6, 2, 87, by decide +kernel⟩, ⟨3, 4, 84, by decide +kernel⟩, ⟨3, 4, 67, by decide +kernel⟩, ⟨6, 2, 102, by decide +kernel⟩, ⟨8, 1, 31, by decide +kernel⟩, ⟨8, 1, 38, by decide +kernel⟩, ⟨8, 0, 185, by decide +kernel⟩]

private theorem cases841 (i : ℕ) (lo : 841 ≤ i) (hi : i ≤ 850) : Row i := by
  interval_cases i
  exacts [⟨0, 6, 43, by decide +kernel⟩, ⟨0, 6, 54, by decide +kernel⟩, ⟨6, 2, 104, by decide +kernel⟩, ⟨8, 1, 33, by decide +kernel⟩, ⟨8, 1, 40, by decide +kernel⟩, ⟨3, 4, 69, by decide +kernel⟩, ⟨8, 1, 42, by decide +kernel⟩, ⟨0, 6, 56, by decide +kernel⟩, ⟨8, 1, 44, by decide +kernel⟩, ⟨0, 6, 58, by decide +kernel⟩]

private theorem cases851 (i : ℕ) (lo : 851 ≤ i) (hi : i ≤ 860) : Row i := by
  interval_cases i
  exacts [⟨8, 1, 46, by decide +kernel⟩, ⟨7, 0, 231, by decide +kernel⟩, ⟨4, 3, 146, by decide +kernel⟩, ⟨8, 1, 35, by decide +kernel⟩, ⟨6, 2, 108, by decide +kernel⟩, ⟨9, 0, 117, by decide +kernel⟩, ⟨0, 6, 47, by decide +kernel⟩, ⟨3, 4, 73, by decide +kernel⟩, ⟨9, 0, 128, by decide +kernel⟩, ⟨8, 1, 37, by decide +kernel⟩]

private theorem cases861 (i : ℕ) (lo : 861 ≤ i) (hi : i ≤ 870) : Row i := by
  interval_cases i
  exacts [⟨0, 6, 49, by decide +kernel⟩, ⟨9, 0, 119, by decide +kernel⟩, ⟨8, 1, 48, by decide +kernel⟩, ⟨8, 1, 39, by decide +kernel⟩, ⟨5, 3, 2, by decide +kernel⟩, ⟨5, 3, 1, by decide +kernel⟩, ⟨5, 3, 4, by decide +kernel⟩, ⟨5, 3, 3, by decide +kernel⟩, ⟨5, 3, 6, by decide +kernel⟩, ⟨8, 1, 41, by decide +kernel⟩]

private theorem cases871 (i : ℕ) (lo : 871 ≤ i) (hi : i ≤ 880) : Row i := by
  interval_cases i
  exacts [⟨5, 3, 8, by decide +kernel⟩, ⟨5, 3, 5, by decide +kernel⟩, ⟨0, 6, 55, by decide +kernel⟩, ⟨3, 4, 79, by decide +kernel⟩, ⟨6, 2, 116, by decide +kernel⟩, ⟨5, 3, 7, by decide +kernel⟩, ⟨5, 3, 10, by decide +kernel⟩, ⟨0, 6, 68, by decide +kernel⟩, ⟨0, 6, 57, by decide +kernel⟩, ⟨5, 3, 9, by decide +kernel⟩]

private theorem cases881 (i : ℕ) (lo : 881 ≤ i) (hi : i ≤ 890) : Row i := by
  interval_cases i
  exacts [⟨8, 1, 54, by decide +kernel⟩, ⟨5, 3, 11, by decide +kernel⟩, ⟨5, 3, 12, by decide +kernel⟩, ⟨8, 1, 45, by decide +kernel⟩, ⟨5, 3, 14, by decide +kernel⟩, ⟨5, 3, 13, by decide +kernel⟩, ⟨8, 1, 56, by decide +kernel⟩, ⟨1, 5, 137, by decide +kernel⟩, ⟨8, 1, 58, by decide +kernel⟩, ⟨5, 3, 15, by decide +kernel⟩]

private theorem cases891 (i : ℕ) (lo : 891 ≤ i) (hi : i ≤ 900) : Row i := by
  interval_cases i
  exacts [⟨5, 3, 16, by decide +kernel⟩, ⟨0, 6, 74, by decide +kernel⟩, ⟨5, 3, 18, by decide +kernel⟩, ⟨3, 4, 83, by decide +kernel⟩, ⟨7, 1, 180, by decide +kernel⟩, ⟨5, 3, 17, by decide +kernel⟩, ⟨5, 3, 20, by decide +kernel⟩, ⟨9, 0, 131, by decide +kernel⟩, ⟨3, 4, 100, by decide +kernel⟩, ⟨8, 1, 49, by decide +kernel⟩]

private theorem cases901 (i : ℕ) (lo : 901 ≤ i) (hi : i ≤ 910) : Row i := by
  interval_cases i
  exacts [⟨0, 6, 63, by decide +kernel⟩, ⟨5, 3, 19, by decide +kernel⟩, ⟨5, 3, 22, by decide +kernel⟩, ⟨5, 3, 21, by decide +kernel⟩, ⟨0, 5, 211, by decide +kernel⟩, ⟨8, 1, 53, by decide +kernel⟩, ⟨8, 1, 64, by decide +kernel⟩, ⟨5, 3, 23, by decide +kernel⟩, ⟨5, 3, 24, by decide +kernel⟩, ⟨3, 4, 89, by decide +kernel⟩]

private theorem cases911 (i : ℕ) (lo : 911 ≤ i) (hi : i ≤ 920) : Row i := by
  interval_cases i
  exacts [⟨8, 1, 66, by decide +kernel⟩, ⟨8, 1, 55, by decide +kernel⟩, ⟨5, 3, 26, by decide +kernel⟩, ⟨0, 6, 82, by decide +kernel⟩, ⟨3, 4, 104, by decide +kernel⟩, ⟨5, 3, 25, by decide +kernel⟩, ⟨5, 3, 28, by decide +kernel⟩, ⟨5, 3, 27, by decide +kernel⟩, ⟨8, 1, 70, by decide +kernel⟩, ⟨5, 3, 29, by decide +kernel⟩]

private theorem cases921 (i : ℕ) (lo : 921 ≤ i) (hi : i ≤ 930) : Row i := by
  interval_cases i
  exacts [⟨5, 3, 30, by decide +kernel⟩, ⟨3, 4, 93, by decide +kernel⟩, ⟨6, 2, 128, by decide +kernel⟩, ⟨8, 1, 59, by decide +kernel⟩, ⟨5, 3, 32, by decide +kernel⟩, ⟨8, 1, 61, by decide +kernel⟩, ⟨5, 3, 34, by decide +kernel⟩, ⟨0, 6, 88, by decide +kernel⟩, ⟨5, 3, 36, by decide +kernel⟩, ⟨0, 6, 90, by decide +kernel⟩]

private theorem cases931 (i : ℕ) (lo : 931 ≤ i) (hi : i ≤ 940) : Row i := by
  interval_cases i
  exacts [⟨0, 6, 71, by decide +kernel⟩, ⟨6, 2, 123, by decide +kernel⟩, ⟨6, 2, 132, by decide +kernel⟩, ⟨5, 3, 31, by decide +kernel⟩, ⟨5, 3, 38, by decide +kernel⟩, ⟨3, 4, 97, by decide +kernel⟩, ⟨3, 4, 114, by decide +kernel⟩, ⟨3, 4, 99, by decide +kernel⟩, ⟨0, 6, 73, by decide +kernel⟩, ⟨5, 3, 33, by decide +kernel⟩]

private theorem cases941 (i : ℕ) (lo : 941 ≤ i) (hi : i ≤ 950) : Row i := by
  interval_cases i
  exacts [⟨5, 3, 40, by decide +kernel⟩, ⟨8, 1, 65, by decide +kernel⟩, ⟨5, 3, 42, by decide +kernel⟩, ⟨3, 4, 101, by decide +kernel⟩, ⟨5, 3, 44, by decide +kernel⟩, ⟨0, 6, 94, by decide +kernel⟩, ⟨5, 3, 46, by decide +kernel⟩, ⟨6, 2, 127, by decide +kernel⟩, ⟨9, 0, 154, by decide +kernel⟩, ⟨5, 3, 35, by decide +kernel⟩]

private theorem cases951 (i : ℕ) (lo : 951 ≤ i) (hi : i ≤ 960) : Row i := by
  interval_cases i
  exacts [⟨0, 6, 77, by decide +kernel⟩, ⟨3, 4, 105, by decide +kernel⟩, ⟨8, 1, 82, by decide +kernel⟩, ⟨3, 3, 235, by decide +kernel⟩, ⟨0, 6, 79, by decide +kernel⟩, ⟨5, 3, 37, by decide +kernel⟩, ⟨3, 4, 120, by decide +kernel⟩, ⟨4, 2, 255, by decide +kernel⟩, ⟨5, 3, 48, by decide +kernel⟩, ⟨5, 3, 39, by decide +kernel⟩]

private theorem cases961 (i : ℕ) (lo : 961 ≤ i) (hi : i ≤ 970) : Row i := by
  interval_cases i
  exacts [⟨5, 3, 50, by decide +kernel⟩, ⟨0, 6, 98, by decide +kernel⟩, ⟨9, 0, 158, by decide +kernel⟩, ⟨1, 5, 157, by decide +kernel⟩, ⟨0, 6, 81, by decide +kernel⟩, ⟨5, 3, 41, by decide +kernel⟩, ⟨5, 3, 52, by decide +kernel⟩, ⟨3, 4, 109, by decide +kernel⟩, ⟨8, 1, 90, by decide +kernel⟩, ⟨8, 1, 71, by decide +kernel⟩]

private theorem cases971 (i : ℕ) (lo : 971 ≤ i) (hi : i ≤ 980) : Row i := by
  interval_cases i
  exacts [⟨1, 5, 174, by decide +kernel⟩, ⟨1, 5, 159, by decide +kernel⟩, ⟨2, 5, 2, by decide +kernel⟩, ⟨2, 5, 1, by decide +kernel⟩, ⟨2, 5, 4, by decide +kernel⟩, ⟨2, 5, 3, by decide +kernel⟩, ⟨2, 5, 6, by decide +kernel⟩, ⟨8, 1, 73, by decide +kernel⟩, ⟨2, 5, 8, by decide +kernel⟩, ⟨2, 5, 5, by decide +kernel⟩]

private theorem cases981 (i : ℕ) (lo : 981 ≤ i) (hi : i ≤ 990) : Row i := by
  interval_cases i
  exacts [⟨0, 6, 85, by decide +kernel⟩, ⟨9, 0, 155, by decide +kernel⟩, ⟨5, 3, 56, by decide +kernel⟩, ⟨2, 5, 7, by decide +kernel⟩, ⟨2, 5, 10, by decide +kernel⟩, ⟨4, 3, 175, by decide +kernel⟩, ⟨0, 6, 87, by decide +kernel⟩, ⟨2, 5, 9, by decide +kernel⟩, ⟨5, 3, 60, by decide +kernel⟩, ⟨2, 5, 11, by decide +kernel⟩]

private theorem cases991 (i : ℕ) (lo : 991 ≤ i) (hi : i ≤ 1000) : Row i := by
  interval_cases i
  exacts [⟨2, 5, 12, by decide +kernel⟩, ⟨5, 3, 47, by decide +kernel⟩, ⟨2, 5, 14, by decide +kernel⟩, ⟨2, 5, 13, by decide +kernel⟩, ⟨0, 6, 91, by decide +kernel⟩, ⟨5, 3, 49, by decide +kernel⟩, ⟨6, 2, 146, by decide +kernel⟩, ⟨2, 5, 15, by decide +kernel⟩, ⟨2, 5, 16, by decide +kernel⟩, ⟨5, 3, 51, by decide +kernel⟩]

set_option maxHeartbeats 4000000 in
private theorem allCases (i : ℕ) (lo : 501 ≤ i) (hi : i ≤ 1000) : Row i := by
  by_cases hb501 : i ≤ 510
  · exact cases501 i (by omega) hb501
  by_cases hb511 : i ≤ 520
  · exact cases511 i (by omega) hb511
  by_cases hb521 : i ≤ 530
  · exact cases521 i (by omega) hb521
  by_cases hb531 : i ≤ 540
  · exact cases531 i (by omega) hb531
  by_cases hb541 : i ≤ 550
  · exact cases541 i (by omega) hb541
  by_cases hb551 : i ≤ 560
  · exact cases551 i (by omega) hb551
  by_cases hb561 : i ≤ 570
  · exact cases561 i (by omega) hb561
  by_cases hb571 : i ≤ 580
  · exact cases571 i (by omega) hb571
  by_cases hb581 : i ≤ 590
  · exact cases581 i (by omega) hb581
  by_cases hb591 : i ≤ 600
  · exact cases591 i (by omega) hb591
  by_cases hb601 : i ≤ 610
  · exact cases601 i (by omega) hb601
  by_cases hb611 : i ≤ 620
  · exact cases611 i (by omega) hb611
  by_cases hb621 : i ≤ 630
  · exact cases621 i (by omega) hb621
  by_cases hb631 : i ≤ 640
  · exact cases631 i (by omega) hb631
  by_cases hb641 : i ≤ 650
  · exact cases641 i (by omega) hb641
  by_cases hb651 : i ≤ 660
  · exact cases651 i (by omega) hb651
  by_cases hb661 : i ≤ 670
  · exact cases661 i (by omega) hb661
  by_cases hb671 : i ≤ 680
  · exact cases671 i (by omega) hb671
  by_cases hb681 : i ≤ 690
  · exact cases681 i (by omega) hb681
  by_cases hb691 : i ≤ 700
  · exact cases691 i (by omega) hb691
  by_cases hb701 : i ≤ 710
  · exact cases701 i (by omega) hb701
  by_cases hb711 : i ≤ 720
  · exact cases711 i (by omega) hb711
  by_cases hb721 : i ≤ 730
  · exact cases721 i (by omega) hb721
  by_cases hb731 : i ≤ 740
  · exact cases731 i (by omega) hb731
  by_cases hb741 : i ≤ 750
  · exact cases741 i (by omega) hb741
  by_cases hb751 : i ≤ 760
  · exact cases751 i (by omega) hb751
  by_cases hb761 : i ≤ 770
  · exact cases761 i (by omega) hb761
  by_cases hb771 : i ≤ 780
  · exact cases771 i (by omega) hb771
  by_cases hb781 : i ≤ 790
  · exact cases781 i (by omega) hb781
  by_cases hb791 : i ≤ 800
  · exact cases791 i (by omega) hb791
  by_cases hb801 : i ≤ 810
  · exact cases801 i (by omega) hb801
  by_cases hb811 : i ≤ 820
  · exact cases811 i (by omega) hb811
  by_cases hb821 : i ≤ 830
  · exact cases821 i (by omega) hb821
  by_cases hb831 : i ≤ 840
  · exact cases831 i (by omega) hb831
  by_cases hb841 : i ≤ 850
  · exact cases841 i (by omega) hb841
  by_cases hb851 : i ≤ 860
  · exact cases851 i (by omega) hb851
  by_cases hb861 : i ≤ 870
  · exact cases861 i (by omega) hb861
  by_cases hb871 : i ≤ 880
  · exact cases871 i (by omega) hb871
  by_cases hb881 : i ≤ 890
  · exact cases881 i (by omega) hb881
  by_cases hb891 : i ≤ 900
  · exact cases891 i (by omega) hb891
  by_cases hb901 : i ≤ 910
  · exact cases901 i (by omega) hb901
  by_cases hb911 : i ≤ 920
  · exact cases911 i (by omega) hb911
  by_cases hb921 : i ≤ 930
  · exact cases921 i (by omega) hb921
  by_cases hb931 : i ≤ 940
  · exact cases931 i (by omega) hb931
  by_cases hb941 : i ≤ 950
  · exact cases941 i (by omega) hb941
  by_cases hb951 : i ≤ 960
  · exact cases951 i (by omega) hb951
  by_cases hb961 : i ≤ 970
  · exact cases961 i (by omega) hb961
  by_cases hb971 : i ≤ 980
  · exact cases971 i (by omega) hb971
  by_cases hb981 : i ≤ 990
  · exact cases981 i (by omega) hb981
  exact cases991 i (by omega) hi
theorem OMA.solution : OMA.R_oeis_a308411_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu
  obtain ⟨i,j,k,hk,hb,h⟩ := allCases n (by omega) hu
  exact ⟨i,j,k,hk,by rw [agrees _ hb]; exact h⟩
