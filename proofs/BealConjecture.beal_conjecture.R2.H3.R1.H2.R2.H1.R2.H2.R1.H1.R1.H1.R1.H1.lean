import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H1_R2_H2_R1_H1_R1_H1_R1

/-!
Modulo `331`, `31` and `11`: `a % 6 = 1` and `1 < a ≤ 75` leave twelve values of `a`, and
`64^5 = 1` leaves five values of `k % 5`.  For each of the 60 pairs, one of the three primes
has `64^(k % 5) - a^3` which is not a fifth power, checked by one small kernel computation.
This contradicts `a^3 + b^5 = (4^k)^3` after casting to `ZMod q`, since the 66-th (or 6-th or
2-nd) power of a fifth power is `0` or `1`.
-/

namespace Aux

/-- For prime `q` with `q - 1 = 5 * e`, checks that `64^r - (6m+1)^3` is neither `0` nor `1`
after raising to the `e`-th power in `ZMod q`. -/
def badQ (q e m r : ℕ) : Bool :=
  decide ((((64 : ZMod q) ^ r - ((6 * m + 1 : ℕ) : ZMod q) ^ 3) ^ e ≠ 0)) &&
    decide ((((64 : ZMod q) ^ r - ((6 * m + 1 : ℕ) : ZMod q) ^ 3) ^ e ≠ 1))

theorem badQ_spec (q e m r : ℕ) (h : badQ q e m r = true) :
    (((64 : ZMod q) ^ r - ((6 * m + 1 : ℕ) : ZMod q) ^ 3) ^ e ≠ 0) ∧
    (((64 : ZMod q) ^ r - ((6 * m + 1 : ℕ) : ZMod q) ^ 3) ^ e ≠ 1) := by
  simp only [badQ, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

set_option maxHeartbeats 4000000 in
theorem cover_ok :
    (List.range 12).all (fun i =>
      (List.range 5).all (fun r =>
        badQ 11 2 (i + 1) r || badQ 31 6 (i + 1) r || badQ 331 66 (i + 1) r)) = true := by
  decide +kernel

theorem pow_mod_five {q : ℕ} (h64 : (64 : ZMod q) ^ 5 = 1) (k : ℕ) :
    (64 : ZMod q) ^ k = (64 : ZMod q) ^ (k % 5) := by
  have hdecomp : k = 5 * (k / 5) + k % 5 := by
    have h := Nat.div_add_mod k 5
    omega
  have h1 : (64 : ZMod q) ^ k = (64 : ZMod q) ^ (5 * (k / 5) + k % 5) :=
    congrArg (fun t => (64 : ZMod q) ^ t) hdecomp
  rw [h1, pow_add, pow_mul, h64, one_pow, one_mul]

theorem mod_contra (q e : ℕ) [Fact q.Prime] (he : 0 < e) (hqe : q - 1 = 5 * e)
    (h64 : (64 : ZMod q) ^ 5 = 1) (a b k m r : ℕ)
    (heq : a ^ 3 + b ^ 5 = (4 ^ k) ^ 3) (ham : a = 6 * m + 1) (hr : k % 5 = r)
    (hbad : badQ q e m r = true) : False := by
  have hb := badQ_spec q e m r hbad
  have hZ : (a : ZMod q) ^ 3 + (b : ZMod q) ^ 5 = (64 : ZMod q) ^ r := by
    have h := congrArg (fun t : ℕ => (t : ZMod q)) heq
    push_cast at h
    have hrhs : ((4 : ZMod q) ^ k) ^ 3 = (64 : ZMod q) ^ r := by
      have h43 : ((4 : ZMod q) ^ 3) = (64 : ZMod q) := by norm_num
      rw [← pow_mul, mul_comm k 3, pow_mul, h43, pow_mod_five h64, hr]
    rw [hrhs] at h
    exact h
  have hx : (64 : ZMod q) ^ r - ((6 * m + 1 : ℕ) : ZMod q) ^ 3 =
      (b : ZMod q) ^ 5 := by
    calc (64 : ZMod q) ^ r - ((6 * m + 1 : ℕ) : ZMod q) ^ 3
        = ((a : ZMod q) ^ 3 + (b : ZMod q) ^ 5) - (a : ZMod q) ^ 3 := by
          rw [hZ, ← ham]
      _ = (b : ZMod q) ^ 5 := by ring
  have hpow : ((b : ZMod q) ^ 5) ^ e = 0 ∨ ((b : ZMod q) ^ 5) ^ e = 1 := by
    have h1 : ((b : ZMod q) ^ 5) ^ e = (b : ZMod q) ^ (q - 1) := by
      rw [← pow_mul, hqe]
    rw [h1, ZMod.pow_card_sub_one]
    by_cases hb0 : (b : ZMod q) = 0
    · simp [hb0]
    · simp [hb0]
  rcases hpow with h0 | h1
  · rw [hx] at hb
    exact hb.1 h0
  · rw [hx] at hb
    exact hb.2 h1

end Aux

open Aux

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H1_R2_H2_R1_H1_R1_H1_R1.H1 := by
  intro a b k ha_le ha1 hb1 haodd hbodd hgcd hk ha8 hsum3 ha3 hb3 hb243 h1024 h4194 hmod5 heq
  exfalso
  have ha6 : a % 6 = 1 := by omega
  let m := a / 6
  have ham : a = 6 * m + 1 := by
    have h := Nat.div_add_mod a 6
    dsimp [m]
    omega
  have hm1 : 1 ≤ m := by omega
  have hm12 : m ≤ 12 := by omega
  let r := k % 5
  have hr : k % 5 = r := rfl
  have hrlt : r < 5 := Nat.mod_lt k (by norm_num)
  have hmemm : m - 1 ∈ List.range 12 := List.mem_range.mpr (by omega)
  have hrow := List.all_eq_true.mp cover_ok (m - 1) hmemm
  have hmemr : r ∈ List.range 5 := List.mem_range.mpr hrlt
  have hcell := List.all_eq_true.mp hrow r hmemr
  have hmpos : m - 1 + 1 = m := by omega
  rw [hmpos] at hcell
  simp only [Bool.or_eq_true] at hcell
  rcases hcell with (h11 | h31) | h331
  · haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    have h64 : (64 : ZMod 11) ^ 5 = 1 := by
      change (((64 : ℕ) : ZMod 11) ^ 5 = ((1 : ℕ) : ZMod 11))
      rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff']
      norm_num
    exact mod_contra 11 2 (by norm_num) (by norm_num) h64 a b k m r heq ham hr h11
  · haveI : Fact (Nat.Prime 31) := ⟨by norm_num⟩
    have h64 : (64 : ZMod 31) ^ 5 = 1 := by
      change (((64 : ℕ) : ZMod 31) ^ 5 = ((1 : ℕ) : ZMod 31))
      rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff']
      norm_num
    exact mod_contra 31 6 (by norm_num) (by norm_num) h64 a b k m r heq ham hr h31
  · haveI : Fact (Nat.Prime 331) := ⟨by norm_num⟩
    have h64 : (64 : ZMod 331) ^ 5 = 1 := by
      change (((64 : ℕ) : ZMod 331) ^ 5 = ((1 : ℕ) : ZMod 331))
      rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff']
      norm_num
    exact mod_contra 331 66 (by norm_num) (by norm_num) h64 a b k m r heq ham hr h331
