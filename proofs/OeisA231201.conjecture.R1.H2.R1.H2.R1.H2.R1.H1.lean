import OMAReductions.R_OeisA231201_conjecture_R1_H2_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality
-- Parts of this file are adapted from proofs/OeisA231201.conjecture.R1.H2.R1.H2.R1.H1.lean
-- by @wholien: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA231201.conjecture.R1.H2.R1.H2.R1.H1.lean

/-!
For 329 < m <= 658 the index k is read from a packed table, j and e are
determined by m - k = 3 * j + e with e < 2, and the resulting candidate
4 ^ (k + 1) + (6 * j + 1 + 2 * e) is prime. Small primes are checked by
trial division and the remaining ones by Lucas certificates.
-/

open ZMod (val)
open List (all_eq_true mem_cons not_mem_nil range')

-- Binary powering and Lucas criterion from the merged A155860 reduction
-- oeis-a155860.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.
private lemma pow_bits (p a n : ℕ) :
    ((n.bits.foldr (fun b v => (if b then v * v * a else v * v) % p) 1 : ℕ) : ZMod p) = (a : ZMod p) ^ n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, List.foldr_cons, ZMod.natCast_mod]
    cases b <;> simp [Nat.bit_val, Nat.cast_mul, ih, two_mul, pow_add]

private lemma lucas_prime (p a : ℕ) (factors : List ℕ) 
    (hp : ∀ q ∈ factors, q.Prime)
    (hc : let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
      v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true) (h1 : 1 < p := by decide) (hf : factors.prod = p - 1 := by decide) : p.Prime := by
  let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
  change v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true at hc
  have hpow (n : ℕ) : (v n : ZMod p) = (a : ZMod p) ^ n := pow_bits p a n
  have hlt (n : ℕ) : v n < p := by
    cases hb : n.bits with
    | nil => dsimp only [v]; rw [hb]; exact h1
    | cons b bs =>
      dsimp only [v]; rw [hb, List.foldr_cons]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · rw [← hpow, hc.1, Nat.cast_one]
  · intro q hq hd
    have hmem : q ∈ factors := mem_list_primes_of_dvd_prod (Nat.prime_iff.1 hq)
      (fun b hb => Nat.prime_iff.1 (hp b hb)) (hf ▸ hd)
    have hv : v ((p - 1) / q) ≠ 1 := of_decide_eq_true (all_eq_true.mp hc.2 q hmem)
    rw [← hpow]
    intro heq
    have : Fact (1 < p) := ⟨h1⟩
    have := congr_arg val heq
    rw [ZMod.val_natCast_of_lt (hlt _), ZMod.val_one] at this
    exact hv this

private theorem prime0 : Nat.Prime 5051 := by
  apply lucas_prime _ 2 [2, 5, 5, 101]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime1 : Nat.Prime 5107 := by
  apply lucas_prime _ 2 [2, 3, 23, 37]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime2 : Nat.Prime 5147 := by
  apply lucas_prime _ 2 [2, 31, 83]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime3 : Nat.Prime 5153 := by
  apply lucas_prime _ 5 [2, 2, 2, 2, 2, 7, 23]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime4 : Nat.Prime 5167 := by
  apply lucas_prime _ 6 [2, 3, 3, 7, 41]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime5 : Nat.Prime 5171 := by
  apply lucas_prime _ 2 [2, 5, 11, 47]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime6 : Nat.Prime 5237 := by
  apply lucas_prime _ 3 [2, 2, 7, 11, 17]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime7 : Nat.Prime 5261 := by
  apply lucas_prime _ 2 [2, 2, 5, 263]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime8 : Nat.Prime 5279 := by
  apply lucas_prime _ 7 [2, 7, 13, 29]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime9 : Nat.Prime 5281 := by
  apply lucas_prime _ 7 [2, 2, 2, 2, 2, 3, 5, 11]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime10 : Nat.Prime 5297 := by
  apply lucas_prime _ 3 [2, 2, 2, 2, 331]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime11 : Nat.Prime 6133 := by
  apply lucas_prime _ 5 [2, 2, 3, 7, 73]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime12 : Nat.Prime 6389 := by
  apply lucas_prime _ 2 [2, 2, 1597]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime13 : Nat.Prime 7207 := by
  apply lucas_prime _ 3 [2, 3, 1201]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime14 : Nat.Prime 7639 := by
  apply lucas_prime _ 7 [2, 3, 19, 67]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime15 : Nat.Prime 7951 := by
  apply lucas_prime _ 6 [2, 3, 5, 5, 53]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime16 : Nat.Prime 8521 := by
  apply lucas_prime _ 13 [2, 2, 2, 3, 5, 71]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime17 : Nat.Prime 8663 := by
  apply lucas_prime _ 5 [2, 61, 71]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime18 : Nat.Prime 9733 := by
  apply lucas_prime _ 2 [2, 2, 3, 811]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime19 : Nat.Prime 9829 := by
  apply lucas_prime _ 10 [2, 2, 3, 3, 3, 7, 13]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime20 : Nat.Prime 9851 := by
  apply lucas_prime _ 2 [2, 5, 5, 197]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime21 : Nat.Prime 10331 := by
  apply lucas_prime _ 2 [2, 5, 1033]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime22 : Nat.Prime 11959 := by
  apply lucas_prime _ 3 [2, 3, 1993]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime23 : Nat.Prime 12959 := by
  apply lucas_prime _ 7 [2, 11, 19, 31]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime24 : Nat.Prime 16657 := by
  apply lucas_prime _ 5 [2, 2, 2, 2, 3, 347]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime25 : Nat.Prime 17047 := by
  apply lucas_prime _ 3 [2, 3, 3, 947]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime26 : Nat.Prime 17159 := by
  apply lucas_prime _ 7 [2, 23, 373]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime27 : Nat.Prime 17291 := by
  apply lucas_prime _ 6 [2, 5, 7, 13, 19]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime28 : Nat.Prime 17317 := by
  apply lucas_prime _ 2 [2, 2, 3, 3, 13, 37]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime29 : Nat.Prime 17327 := by
  apply lucas_prime _ 5 [2, 8663]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl)
    · norm_num
    · exact prime17
  · decide +kernel

private theorem prime30 : Nat.Prime 17579 := by
  apply lucas_prime _ 2 [2, 11, 17, 47]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime31 : Nat.Prime 17683 := by
  apply lucas_prime _ 5 [2, 3, 7, 421]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime32 : Nat.Prime 25919 := by
  apply lucas_prime _ 11 [2, 12959]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl)
    · norm_num
    · exact prime23
  · decide +kernel

private theorem prime33 : Nat.Prime 33679 := by
  apply lucas_prime _ 3 [2, 3, 3, 1871]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime34 : Nat.Prime 44797 := by
  apply lucas_prime _ 2 [2, 2, 3, 3733]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime35 : Nat.Prime 56681 := by
  apply lucas_prime _ 3 [2, 2, 2, 5, 13, 109]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime36 : Nat.Prime 61681 := by
  apply lucas_prime _ 29 [2, 2, 2, 2, 3, 5, 257]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime37 : Nat.Prime 66221 := by
  apply lucas_prime _ 2 [2, 2, 5, 7, 11, 43]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime38 : Nat.Prime 66431 := by
  apply lucas_prime _ 7 [2, 5, 7, 13, 73]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime39 : Nat.Prime 66463 := by
  apply lucas_prime _ 10 [2, 3, 11, 19, 53]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime40 : Nat.Prime 66629 := by
  apply lucas_prime _ 2 [2, 2, 16657]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl)
    · norm_num
    · norm_num
    · exact prime24
  · decide +kernel

private theorem prime41 : Nat.Prime 66683 := by
  apply lucas_prime _ 5 [2, 7, 11, 433]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime42 : Nat.Prime 89381 := by
  apply lucas_prime _ 2 [2, 2, 5, 41, 109]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime43 : Nat.Prime 108457 := by
  apply lucas_prime _ 5 [2, 2, 2, 3, 4519]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime44 : Nat.Prime 112363 := by
  apply lucas_prime _ 2 [2, 3, 61, 307]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime45 : Nat.Prime 131231 := by
  apply lucas_prime _ 7 [2, 5, 11, 1193]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime46 : Nat.Prime 174799 := by
  apply lucas_prime _ 6 [2, 3, 3, 3, 3, 13, 83]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime47 : Nat.Prime 177319 := by
  apply lucas_prime _ 3 [2, 3, 3, 9851]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · exact prime20
  · decide +kernel

private theorem prime48 : Nat.Prime 262957 := by
  apply lucas_prime _ 2 [2, 2, 3, 17, 1289]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime49 : Nat.Prime 263023 := by
  apply lucas_prime _ 3 [2, 3, 59, 743]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime50 : Nat.Prime 263257 := by
  apply lucas_prime _ 5 [2, 2, 2, 3, 7, 1567]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime51 : Nat.Prime 263293 := by
  apply lucas_prime _ 2 [2, 2, 3, 37, 593]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime52 : Nat.Prime 372833 := by
  apply lucas_prime _ 3 [2, 2, 2, 2, 2, 61, 191]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime53 : Nat.Prime 382961 := by
  apply lucas_prime _ 3 [2, 2, 2, 2, 5, 4787]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime54 : Nat.Prime 498343 := by
  apply lucas_prime _ 3 [2, 3, 13, 6389]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · exact prime12
  · decide +kernel

private theorem prime55 : Nat.Prime 699197 := by
  apply lucas_prime _ 2 [2, 2, 174799]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl)
    · norm_num
    · norm_num
    · exact prime46
  · decide +kernel

private theorem prime56 : Nat.Prime 917729 := by
  apply lucas_prime _ 3 [2, 2, 2, 2, 2, 7, 17, 241]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime57 : Nat.Prime 1049533 := by
  apply lucas_prime _ 2 [2, 2, 3, 11, 7951]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime15
  · decide +kernel

private theorem prime58 : Nat.Prime 1049849 := by
  apply lucas_prime _ 3 [2, 2, 2, 131231]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · exact prime45
  · decide +kernel

private theorem prime59 : Nat.Prime 1177681 := by
  apply lucas_prime _ 11 [2, 2, 2, 2, 3, 5, 7, 701]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime60 : Nat.Prime 1859281 := by
  apply lucas_prime _ 11 [2, 2, 2, 2, 3, 5, 61, 127]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime61 : Nat.Prime 2494553 := by
  apply lucas_prime _ 3 [2, 2, 2, 163, 1913]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime62 : Nat.Prime 4194973 := by
  apply lucas_prime _ 6 [2, 2, 3, 3, 19, 6133]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime11
  · decide +kernel

private theorem prime63 : Nat.Prime 4195183 := by
  apply lucas_prime _ 3 [2, 3, 699197]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl)
    · norm_num
    · norm_num
    · exact prime55
  · decide +kernel

private theorem prime64 : Nat.Prime 4195231 := by
  apply lucas_prime _ 3 [2, 3, 5, 13, 31, 347]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime65 : Nat.Prime 6525373 := by
  apply lucas_prime _ 2 [2, 2, 3, 7, 131, 593]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime66 : Nat.Prime 8044291 := by
  apply lucas_prime _ 2 [2, 3, 3, 5, 89381]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime42
  · decide +kernel

private theorem prime67 : Nat.Prime 8389061 := by
  apply lucas_prime _ 2 [2, 2, 5, 101, 4153]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime68 : Nat.Prime 16778123 := by
  apply lucas_prime _ 2 [2, 8389061]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl)
    · norm_num
    · exact prime67
  · decide +kernel

private theorem prime69 : Nat.Prime 23262331 := by
  apply lucas_prime _ 7 [2, 3, 5, 7, 13, 8521]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime16
  · decide +kernel

private theorem prime70 : Nat.Prime 25275427 := by
  apply lucas_prime _ 3 [2, 3, 11, 382961]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · exact prime53
  · decide +kernel

private theorem prime71 : Nat.Prime 48265747 := by
  apply lucas_prime _ 5 [2, 3, 8044291]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl)
    · norm_num
    · norm_num
    · exact prime66
  · decide +kernel

private theorem prime72 : Nat.Prime 67109941 := by
  apply lucas_prime _ 7 [2, 2, 3, 3, 5, 372833]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime52
  · decide +kernel

private theorem prime73 : Nat.Prime 77741509 := by
  apply lucas_prime _ 2 [2, 2, 3, 13, 498343]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime54
  · decide +kernel

private theorem prime74 : Nat.Prime 163921301 := by
  apply lucas_prime _ 2 [2, 2, 5, 5, 397, 4129]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime75 : Nat.Prime 260227841 := by
  apply lucas_prime _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 5, 17, 11959]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime22
  · decide +kernel

private theorem prime76 : Nat.Prime 268436141 := by
  apply lucas_prime _ 10 [2, 2, 5, 7, 197, 9733]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime18
  · decide +kernel

private theorem prime77 : Nat.Prime 885222599 := by
  apply lucas_prime _ 7 [2, 13, 4457, 7639]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · exact prime14
  · decide +kernel

private theorem prime78 : Nat.Prime 1073742671 := by
  apply lucas_prime _ 7 [2, 5, 7, 11, 13, 67, 1601]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel

private theorem prime79 : Nat.Prime 1073742931 := by
  apply lucas_prime _ 2 [2, 3, 3, 5, 13, 917729]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime56
  · decide +kernel

private theorem prime80 : Nat.Prime 1574487853 := by
  apply lucas_prime _ 2 [2, 2, 3, 7, 1907, 9829]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime19
  · decide +kernel

private theorem prime81 : Nat.Prime 3122734093 := by
  apply lucas_prime _ 2 [2, 2, 3, 260227841]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · exact prime75
  · decide +kernel

private theorem prime82 : Nat.Prime 4294968409 := by
  apply lucas_prime _ 22 [2, 2, 2, 3, 3, 3, 31, 89, 7207]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime13
  · decide +kernel

private theorem prime83 : Nat.Prime 25089534271 := by
  apply lucas_prime _ 3 [2, 3, 3, 3, 5, 827, 112363]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime44
  · decide +kernel

private theorem prime84 : Nat.Prime 53230049263 := by
  apply lucas_prime _ 3 [2, 3, 3, 3, 3, 13, 25275427]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime70
  · decide +kernel

private theorem prime85 : Nat.Prime 68719477591 := by
  apply lucas_prime _ 7 [2, 3, 3, 5, 19, 709, 56681]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime35
  · decide +kernel

private theorem prime86 : Nat.Prime 203186330957 := by
  apply lucas_prime _ 2 [2, 2, 7, 2909, 2494553]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime61
  · decide +kernel

private theorem prime87 : Nat.Prime 549219466753 := by
  apply lucas_prime _ 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 11, 17, 31, 61681]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime36
  · decide +kernel

private theorem prime88 : Nat.Prime 4622632411979 := by
  apply lucas_prime _ 2 [2, 7, 373, 885222599]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · exact prime77
  · decide +kernel

private theorem prime89 : Nat.Prime 37529996894791 := by
  apply lucas_prime _ 7 [2, 3, 5, 25919, 48265747]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · exact prime32
    · exact prime71
  · decide +kernel

private theorem prime90 : Nat.Prime 281474976711281 := by
  apply lucas_prime _ 3 [2, 2, 2, 2, 5, 11, 43, 359, 4021, 5153]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime3
  · decide +kernel

private theorem prime91 : Nat.Prime 609551520889163 := by
  apply lucas_prime _ 2 [2, 1859281, 163921301]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl)
    · norm_num
    · exact prime60
    · exact prime74
  · decide +kernel

private theorem prime92 : Nat.Prime 1125899906843651 := by
  apply lucas_prime _ 2 [2, 5, 5, 41, 549219466753]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime87
  · decide +kernel

private theorem prime93 : Nat.Prime 1125899906843731 := by
  apply lucas_prime _ 10 [2, 3, 5, 37529996894791]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · exact prime89
  · decide +kernel

private theorem prime94 : Nat.Prime 3657309125334979 := by
  apply lucas_prime _ 2 [2, 3, 609551520889163]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl)
    · norm_num
    · norm_num
    · exact prime91
  · decide +kernel

private theorem prime95 : Nat.Prime 12009599006321443 := by
  apply lucas_prime _ 2 [2, 3, 433, 4622632411979]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · exact prime88
  · decide +kernel

private theorem prime96 : Nat.Prime 18014398509482917 := by
  apply lucas_prime _ 5 [2, 2, 3, 113, 3637, 33679, 108457]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime33
    · exact prime43
  · decide +kernel

private theorem prime97 : Nat.Prime 72057594037928567 := by
  apply lucas_prime _ 5 [2, 177319, 203186330957]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl)
    · norm_num
    · exact prime47
    · exact prime86
  · decide +kernel

private theorem prime98 : Nat.Prime 72057594037928659 := by
  apply lucas_prime _ 2 [2, 3, 12009599006321443]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl)
    · norm_num
    · norm_num
    · exact prime95
  · decide +kernel

private theorem prime99 : Nat.Prime 72057594037928879 := by
  apply lucas_prime _ 7 [2, 139, 10331, 25089534271]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · exact prime21
    · exact prime83
  · decide +kernel

private theorem prime100 : Nat.Prime 5833077664869592771156373 := by
  apply lucas_prime _ 2 [2, 2, 1177681, 23262331, 53230049263]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · exact prime59
    · exact prime69
    · exact prime84
  · decide +kernel

private theorem prime101 : Nat.Prime 2720833558686950581471128671921143 := by
  apply lucas_prime _ 3 [2, 3, 77741509, 5833077664869592771156373]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · exact prime73
    · exact prime100
  · decide +kernel

private theorem prime102 : Nat.Prime 941408411305684901189010520484715479 := by
  apply lucas_prime _ 7 [2, 173, 2720833558686950581471128671921143]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl)
    · norm_num
    · norm_num
    · exact prime101
  · decide +kernel

private theorem prime103 : Nat.Prime 87112285931760246646623899502532662133787 := by
  apply lucas_prime _ 2 [2, 13, 3559, 941408411305684901189010520484715479]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · exact prime102
  · decide +kernel

private theorem prime104 : Nat.Prime 766247770432944429179173513575154591809369561091801589 := by
  apply lucas_prime _ 2 [2, 2, 7, 7, 7, 11, 13, 743, 44797, 6525373, 1574487853, 3122734093, 3657309125334979]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime34
    · exact prime65
    · exact prime80
    · exact prime81
    · exact prime94
  · decide +kernel

private theorem prime105 : Nat.Prime 1532495540865888858358347027150309183618739122183603179 := by
  apply lucas_prime _ 2 [2, 766247770432944429179173513575154591809369561091801589]
  · simp only [mem_cons, not_mem_nil, or_false]
    rintro q (rfl | rfl)
    · norm_num
    · exact prime104
  · decide +kernel

private def large : List ℕ := [5051,
  5107,
  5147,
  5167,
  5171,
  5237,
  5261,
  5279,
  5281,
  5297,
  17047,
  17159,
  17291,
  17317,
  17327,
  17579,
  17683,
  66221,
  66431,
  66463,
  66629,
  66683,
  262957,
  263023,
  263257,
  263293,
  1049533,
  1049849,
  4194973,
  4195183,
  4195231,
  16778123,
  67109941,
  268436141,
  1073742671,
  1073742931,
  4294968409,
  68719477591,
  281474976711281,
  1125899906843651,
  1125899906843731,
  18014398509482917,
  72057594037928567,
  72057594037928659,
  72057594037928879,
  87112285931760246646623899502532662133787,
  1532495540865888858358347027150309183618739122183603179]

private theorem large_prime : ∀ p ∈ large, Nat.Prime p := by
  simp only [large, mem_cons, not_mem_nil, or_false]
  rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  exacts [prime0, prime1, prime2, prime4, prime5, prime6, prime7, prime8, prime9, prime10, prime25, prime26, prime27, prime28, prime29, prime30, prime31, prime37, prime38, prime39, prime40, prime41, prime48, prime49, prime50, prime51, prime57, prime58, prime62, prime63, prime64, prime68, prime72, prime76, prime78, prime79, prime82, prime85, prime90, prime92, prime93, prime96, prime97, prime98, prime99, prime103, prime105]

private def packed : ℕ := 934159613742280728242859510865790731568518826714875487866932063231225579973495103451115134847889218740396458581327297245874014787006969055430918876538385545846230369153899172165974699906723837789665146054824183334302636273122754388043387812835913495320067032284408248591101205407126835751595232543334613351526424948831247099591276378378179446363977535639556789390915644876464875466146994488190422412177964123768200271670286271060890278705500799488440671661231573556459464084214861389411642459549367961592436834836623081133516997449972266785626937068309582335123780864528009287307422797608549788642515993834650222176271268319436906374575274929573006280840885385540376959213940916076232835

private def trial (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p ≤ 5000) && (range' 2 69).all (fun d => decide (p ≤ d ∨ p % d ≠ 0))

private theorem trial_prime {p : ℕ} (h : trial p = true) : p.Prime := by
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hlo, hhi⟩, hall⟩ := h
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
  have hmin := (Nat.minFac_prime (by omega : p ≠ 1)).two_le
  have hb : p.minFac < 71 := by nlinarith
  have hm : p.minFac < p := by nlinarith
  have hd := all_eq_true.mp hall p.minFac (by rw [List.mem_range'_1]; omega)
  exact (of_decide_eq_true hd).resolve_left (not_le.2 hm) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))

private def check (m : ℕ) : Bool :=
  let k := (packed >>> (7 * (m - 330))) % 128
  let j := (m - k) / 3
  let e := (m - k) % 3
  let p := 4 ^ (k + 1) + (6 * j + 1 + 2 * e)
  decide (m = k + 3 * j + e ∧ e < 2 ∧ (p ∈ large ∨ trial p = true))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem verified : (range' 330 329).all check = true := by decide +kernel

theorem OMA.solution : OMA.R_OeisA231201_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m hlo hhi
  have h := all_eq_true.mp verified m (by rw [List.mem_range'_1]; omega)
  simp only [check, decide_eq_true_eq] at h
  obtain ⟨heq, he, hp⟩ := h
  let k := (packed >>> (7 * (m - 330))) % 128
  refine ⟨k, (m - k) / 3, ⟨(m - k) % 3, he⟩, heq, ?_⟩
  exact hp.elim (large_prime _) trial_prime
