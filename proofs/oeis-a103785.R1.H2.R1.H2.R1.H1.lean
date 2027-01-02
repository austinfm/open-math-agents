import OMAReductions.R_oeis_a103785_R1_H2_R1_H2_R1
-- Parts of this file are adapted from proofs/oeis-a103785.R1.H1.lean
-- by @sdphadke: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a103785.R1.H1.lean

/-!
Finite range n = 21..40 of the alternative form P(n)/A019565(k) + A019565(k).
For each n a witness k is chosen with A019565(k) near sqrt(primorial n), so that
S = P(n)/A019565(k) + A019565(k) is prime. Primality of each S is proved by the
Lucas criterion: a base g of order S-1 modulo S forces S-1 = phi(S), hence S prime;
the modular powers are computed by a fuel-bounded binary powmod the kernel evaluates.
-/

open OMA.S_oeis_a103785

namespace Aux

/-- Binary modular exponentiation with fuel: `powmodFuel fuel b e m = b ^ e % m`
whenever `e < 2 ^ fuel` and `0 < m`. -/
def powmodFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, b, e, m =>
      if e = 0 then 1 % m
      else if e % 2 = 0 then powmodFuel fuel (b * b % m) (e / 2) m
      else b * powmodFuel fuel (b * b % m) (e / 2) m % m

theorem powmodFuel_eq (m : ℕ) (hm : 0 < m) :
    ∀ (fuel b e : ℕ), e < 2 ^ fuel → powmodFuel fuel b e m = b ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
      intro b e he
      simp at he
      subst he
      simp [powmodFuel]
  | succ fuel ih =>
      intro b e he
      rw [powmodFuel]
      by_cases he0 : e = 0
      · simp [he0]
      · have hlt : e / 2 < 2 ^ fuel := by
          rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)]
          calc e < 2 ^ (fuel + 1) := he
          _ = 2 ^ fuel * 2 := by ring
        have hrec := ih (b * b % m) (e / 2) hlt
        by_cases hpar : e % 2 = 0
        · rw [if_neg he0, if_pos hpar, hrec]
          have h2 : e = 2 * (e / 2) := by omega
          have hmodeq : (b * b % m) ^ (e / 2) ≡ b ^ e [MOD m] := by
            calc (b * b % m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] :=
                  (Nat.mod_modEq (b * b) m).pow _
              _ = b ^ (2 * (e / 2)) := by rw [mul_pow, ← pow_add]; congr 1; omega
              _ = b ^ e := by congr 1; omega
          exact hmodeq
        · rw [if_neg he0, if_neg hpar, hrec]
          have h2 : e = 2 * (e / 2) + 1 := by omega
          have hmodeq : b * ((b * b % m) ^ (e / 2) % m) ≡ b ^ e [MOD m] := by
            calc b * ((b * b % m) ^ (e / 2) % m)
                ≡ b * (b * b) ^ (e / 2) [MOD m] :=
                  Nat.ModEq.mul_left b
                    ((Nat.mod_modEq _ m).trans ((Nat.mod_modEq (b * b) m).pow (e / 2)))
              _ = b ^ (2 * (e / 2) + 1) := by rw [mul_pow, ← pow_add, ← pow_succ']; congr 1; omega
              _ = b ^ e := by congr 1; omega
          exact hmodeq

/-- A prime dividing a product of prime powers is one of the base primes. -/
theorem prime_mem_prod_pow {p : ℕ} (hp : p.Prime) :
    ∀ (L : List (ℕ × ℕ)), (∀ qm ∈ L, qm.1.Prime) →
      p ∣ (L.map (fun qm => qm.1 ^ qm.2)).prod → p ∈ L.map (fun qm => qm.1)
  | [], _, hd => by
      simp at hd
      exact absurd hd hp.ne_one
  | (a, n) :: rest, hL, hd => by
      have ha : a.Prime := hL (a, n) (by simp)
      have hrest : ∀ qm ∈ rest, qm.1.Prime := fun qm h => hL qm (by simp [h])
      simp only [List.map, List.prod_cons] at hd
      rcases (hp.dvd_mul).mp hd with hd | hd
      · have hda : p ∣ a := hp.dvd_of_dvd_pow hd
        have hpe : p = a := (Nat.prime_dvd_prime_iff_eq hp ha).mp hda
        simp [hpe]
      · exact List.mem_cons_of_mem _ (prime_mem_prod_pow hp rest hrest hd)

/-- Lucas primality criterion, certificate form: if `g ^ (S-1) ≡ 1 [MOD S]`
(computed by `powmodFuel`) and `g ^ ((S-1)/p) ≢ 1 [MOD S]` for every prime
`p ∣ S - 1`, then `S` is prime. -/
theorem prime_of_powmod {S g : ℕ} (hS : 1 < S) (hSbig : S < 2 ^ 256)
    (hg : Nat.Coprime g S)
    (hpow : powmodFuel 256 g (S - 1) S = 1)
    (hdiv : ∀ p : ℕ, p.Prime → p ∣ S - 1 →
      powmodFuel 256 g ((S - 1) / p) S ≠ 1) : S.Prime := by
  have hm : 0 < S := by omega
  have key : ∀ e : ℕ, e ≤ S - 1 → powmodFuel 256 g e S = g ^ e % S :=
    fun e he => powmodFuel_eq S hm 256 g e (by omega)
  have hcast : ∀ e : ℕ, e ≤ S - 1 →
      ((g : ZMod S) ^ e = 1 ↔ powmodFuel 256 g e S = 1) := by
    intro e he
    rw [key e he]
    have h1 : (1 : ℕ) % S = 1 := Nat.mod_eq_of_lt hS
    constructor
    · intro h
      have hmodeq : g ^ e ≡ 1 [MOD S] := by
        have h' : ((g ^ e : ℕ) : ZMod S) = ((1 : ℕ) : ZMod S) := by
          push_cast
          push_cast at h
          exact h
        exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h'
      rw [Nat.ModEq, h1] at hmodeq
      exact hmodeq
    · intro h
      have hmodeq : g ^ e ≡ 1 [MOD S] := by rw [Nat.ModEq, h, h1]
      have h' := (ZMod.natCast_eq_natCast_iff (g ^ e) 1 S).mpr hmodeq
      push_cast at h'
      exact h'
  have hpow' : (g : ZMod S) ^ (S - 1) = 1 := (hcast _ le_rfl).mpr hpow
  have hdiv' : ∀ p : ℕ, p.Prime → p ∣ S - 1 → (g : ZMod S) ^ ((S - 1) / p) ≠ 1 :=
    fun p hp hd hcon =>
      hdiv p hp hd ((hcast _ (Nat.div_le_self _ _)).mp hcon)
  haveI : NeZero S := ⟨by omega⟩
  set u := ZMod.unitOfCoprime g hg with hu_def
  have hu : (u : ZMod S) = (g : ZMod S) := ZMod.coe_unitOfCoprime g hg
  have hord : orderOf u = S - 1 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by omega)
    · apply Units.ext
      simp [hu, hpow']
    · intro p hp hd hcon
      apply hdiv' p hp hd
      have h' := congrArg Units.val hcon
      simp [hu] at h'
      exact h'
  have hdvd : S - 1 ∣ Nat.totient S := by
    have h1 : orderOf u ∣ Fintype.card (ZMod S)ˣ := orderOf_dvd_card
    rw [ZMod.card_units_eq_totient, hord] at h1
    exact h1
  have htot : Nat.totient S = S - 1 := by
    have hle : Nat.totient S ≤ S - 1 := Nat.le_sub_one_of_lt (Nat.totient_lt S hS)
    have hpos : 0 < Nat.totient S := Nat.totient_pos.mpr hm
    exact le_antisymm hle (Nat.le_of_dvd hpos hdvd)
  exact (Nat.totient_eq_iff_prime hm).mp htot

/-- Certificate form taking the factorization of `S - 1` as a list. -/
theorem prime_of_powmod_list {S g : ℕ} (hS : 1 < S) (hSbig : S < 2 ^ 256)
    (hg : Nat.Coprime g S) (hpow : powmodFuel 256 g (S - 1) S = 1)
    (L : List (ℕ × ℕ))
    (hfact : S - 1 = (L.map (fun qm => qm.1 ^ qm.2)).prod)
    (hL : ∀ qm ∈ L, qm.1.Prime)
    (hdiv : ∀ qm ∈ L, powmodFuel 256 g ((S - 1) / qm.1) S ≠ 1) : S.Prime := by
  apply prime_of_powmod hS hSbig hg hpow
  intro p hp hd
  rw [hfact] at hd
  have hmem := prime_mem_prod_pow hp L hL hd
  rcases List.mem_map.mp hmem with ⟨qm, hqm, hpe⟩
  rw [← hpe] at *
  exact hdiv qm hqm

/-- For `m < 2 ^ 40`, only the first 40 binary digits can contribute. -/
theorem a019565_eq_of_lt {m : ℕ} (hm : m < 2 ^ 40) :
    a019565 m = ∏ i ∈ (Finset.range 40).filter (fun i => m / 2 ^ i % 2 = 1),
      Nat.nth Nat.Prime i := by
  unfold a019565
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  have hle_of_bit : m / 2 ^ i % 2 = 1 → 2 ^ i ≤ m := by
    intro hbit
    by_contra h
    push_neg at h
    rw [Nat.div_eq_of_lt h] at hbit
    simp at hbit
  constructor
  · rintro ⟨hi, hbit⟩
    refine ⟨?_, hbit⟩
    by_contra hge
    push_neg at hge
    have h1 : 2 ^ 40 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hge
    have h2 := hle_of_bit hbit
    omega
  · rintro ⟨hi, hbit⟩
    refine ⟨?_, hbit⟩
    have h2 := hle_of_bit hbit
    have h3 : i < 2 ^ i := Nat.lt_two_pow_self
    omega

theorem nth_prime_0 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
theorem nth_prime_1 : Nat.nth Nat.Prime 1 = 3 := Nat.nth_prime_one_eq_three
theorem nth_prime_2 : Nat.nth Nat.Prime 2 = 5 := Nat.nth_prime_two_eq_five
theorem nth_prime_3 : Nat.nth Nat.Prime 3 = 7 := Nat.nth_prime_three_eq_seven
theorem nth_prime_4 : Nat.nth Nat.Prime 4 = 11 := by
  have h : Nat.count Nat.Prime 11 = 4 := by
    rw [Nat.count_eq_card_filter_range]
    decide +kernel
  rw [← h]
  exact Nat.nth_count (by norm_num)
theorem nth_prime_5 : Nat.nth Nat.Prime 5 = 13 := by
  have h : Nat.count Nat.Prime 13 = 5 := by
    rw [Nat.count_eq_card_filter_range]
    decide +kernel
  rw [← h]
  exact Nat.nth_count (by norm_num)
theorem nth_prime_6 : Nat.nth Nat.Prime 6 = 17 := by
  have h : Nat.count Nat.Prime 17 = 6 := by
    rw [Nat.count_eq_card_filter_range]
    decide +kernel
  rw [← h]
  exact Nat.nth_count (by norm_num)
theorem nth_prime_7 : Nat.nth Nat.Prime 7 = 19 := by
  have h : Nat.count Nat.Prime 19 = 7 := by
    rw [Nat.count_eq_card_filter_range]
    decide +kernel
  rw [← h]
  exact Nat.nth_count (by norm_num)
theorem nth_prime_8 : Nat.nth Nat.Prime 8 = 23 := by
  have h : Nat.count Nat.Prime 23 = 8 := by
    rw [Nat.count_eq_card_filter_range]
    decide +kernel
  rw [← h]
  exact Nat.nth_count (by norm_num)
theorem nth_prime_9 : Nat.nth Nat.Prime 9 = 29 := by
  have h : Nat.count Nat.Prime 29 = 9 := by
    rw [Nat.count_eq_card_filter_range]
    decide +kernel
  rw [← h]
  exact Nat.nth_count (by norm_num)
theorem nth_prime_10 : Nat.nth Nat.Prime 10 = 31 := by
  have h : Nat.count Nat.Prime 31 = 10 := by
    rw [Nat.count_eq_card_filter_range]
    decide +kernel
  rw [← h]
  exact Nat.nth_count (by norm_num)
theorem nth_prime_11 : Nat.nth Nat.Prime 11 = 37 := by
  have h : Nat.count Nat.Prime 37 = 11 := by
    rw [Nat.count_eq_card_filter_range]
    decide +kernel
  rw [← h]
  exact Nat.nth_count (by norm_num)
theorem nth_prime_12 : Nat.nth Nat.Prime 12 = 41 := by
  have h : Nat.count Nat.Prime 41 = 12 := by
    rw [Nat.count_eq_card_filter_range]
    decide +kernel
  rw [← h]
  exact Nat.nth_count (by norm_num)
theorem nth_prime_13 : Nat.nth Nat.Prime 13 = 43 := by
  have h : Nat.count Nat.Prime 43 = 13 := by
    rw [Nat.count_eq_card_filter_range]
    decide +kernel
  rw [← h]
  exact Nat.nth_count (by norm_num)
theorem nth_prime_14 : Nat.nth Nat.Prime 14 = 47 := by
  have h : Nat.count Nat.Prime 47 = 14 := by
    rw [Nat.count_eq_card_filter_range]
    decide +kernel
  rw [← h]
  exact Nat.nth_count (by norm_num)
theorem nth_prime_15 : Nat.nth Nat.Prime 15 = 53 := by
  have h : Nat.count Nat.Prime 53 = 15 := by
    rw [Nat.count_eq_card_filter_range]
    decide +kernel
  rw [← h]
  exact Nat.nth_count (by norm_num)
theorem nth_prime_16 : Nat.nth Nat.Prime 16 = 59 := by
  have h : Nat.count Nat.Prime 59 = 16 := by
    rw [Nat.count_eq_card_filter_range]
    decide +kernel
  rw [← h]
  exact Nat.nth_count (by norm_num)
theorem nth_prime_17 : Nat.nth Nat.Prime 17 = 61 := by
  have h : Nat.count Nat.Prime 61 = 17 := by
    rw [Nat.count_eq_card_filter_range]
    decide +kernel
  rw [← h]
  exact Nat.nth_count (by norm_num)
theorem nth_prime_18 : Nat.nth Nat.Prime 18 = 67 := by
  have h : Nat.count Nat.Prime 67 = 18 := by
    rw [Nat.count_eq_card_filter_range]
    decide +kernel
  rw [← h]
  exact Nat.nth_count (by norm_num)
theorem nth_prime_19 : Nat.nth Nat.Prime 19 = 71 := by
  have h : Nat.count Nat.Prime 71 = 19 := by
    rw [Nat.count_eq_card_filter_range]
    decide +kernel
  rw [← h]
  exact Nat.nth_count (by norm_num)
theorem nth_prime_20 : Nat.nth Nat.Prime 20 = 73 := by
  have h : Nat.count Nat.Prime 73 = 20 := by
    rw [Nat.count_eq_card_filter_range]
    decide +kernel
  rw [← h]
  exact Nat.nth_count (by norm_num)
theorem nth_prime_21 : Nat.nth Nat.Prime 21 = 79 := by
  have h : Nat.count Nat.Prime 79 = 21 := by
    rw [Nat.count_eq_card_filter_range]
    decide +kernel
  rw [← h]
  exact Nat.nth_count (by norm_num)
theorem nth_prime_22 : Nat.nth Nat.Prime 22 = 83 := by
  have h : Nat.count Nat.Prime 83 = 22 := by
    rw [Nat.count_eq_card_filter_range]
    decide +kernel
  rw [← h]
  exact Nat.nth_count (by norm_num)
theorem nth_prime_23 : Nat.nth Nat.Prime 23 = 89 := by
  have h : Nat.count Nat.Prime 89 = 23 := by
    rw [Nat.count_eq_card_filter_range]
    decide +kernel
  rw [← h]
  exact Nat.nth_count (by norm_num)
theorem nth_prime_24 : Nat.nth Nat.Prime 24 = 97 := by
  have h : Nat.count Nat.Prime 97 = 24 := by
    rw [Nat.count_eq_card_filter_range]
    decide +kernel
  rw [← h]
  exact Nat.nth_count (by norm_num)
theorem nth_prime_25 : Nat.nth Nat.Prime 25 = 101 := by
  have h : Nat.count Nat.Prime 101 = 25 := by
    rw [Nat.count_eq_card_filter_range]
    decide +kernel
  rw [← h]
  exact Nat.nth_count (by norm_num)
theorem nth_prime_26 : Nat.nth Nat.Prime 26 = 103 := by
  have h : Nat.count Nat.Prime 103 = 26 := by
    rw [Nat.count_eq_card_filter_range]
    decide +kernel
  rw [← h]
  exact Nat.nth_count (by norm_num)
theorem nth_prime_27 : Nat.nth Nat.Prime 27 = 107 := by
  have h : Nat.count Nat.Prime 107 = 27 := by
    rw [Nat.count_eq_card_filter_range]
    decide +kernel
  rw [← h]
  exact Nat.nth_count (by norm_num)
theorem nth_prime_28 : Nat.nth Nat.Prime 28 = 109 := by
  have h : Nat.count Nat.Prime 109 = 28 := by
    rw [Nat.count_eq_card_filter_range]
    decide +kernel
  rw [← h]
  exact Nat.nth_count (by norm_num)
theorem nth_prime_29 : Nat.nth Nat.Prime 29 = 113 := by
  have h : Nat.count Nat.Prime 113 = 29 := by
    rw [Nat.count_eq_card_filter_range]
    decide +kernel
  rw [← h]
  exact Nat.nth_count (by norm_num)
theorem nth_prime_30 : Nat.nth Nat.Prime 30 = 127 := by
  have h : Nat.count Nat.Prime 127 = 30 := by
    rw [Nat.count_eq_card_filter_range]
    decide +kernel
  rw [← h]
  exact Nat.nth_count (by norm_num)
theorem nth_prime_31 : Nat.nth Nat.Prime 31 = 131 := by
  have h : Nat.count Nat.Prime 131 = 31 := by
    rw [Nat.count_eq_card_filter_range]
    decide +kernel
  rw [← h]
  exact Nat.nth_count (by norm_num)
theorem nth_prime_32 : Nat.nth Nat.Prime 32 = 137 := by
  have h : Nat.count Nat.Prime 137 = 32 := by
    rw [Nat.count_eq_card_filter_range]
    decide +kernel
  rw [← h]
  exact Nat.nth_count (by norm_num)
theorem nth_prime_33 : Nat.nth Nat.Prime 33 = 139 := by
  have h : Nat.count Nat.Prime 139 = 33 := by
    rw [Nat.count_eq_card_filter_range]
    decide +kernel
  rw [← h]
  exact Nat.nth_count (by norm_num)
theorem nth_prime_34 : Nat.nth Nat.Prime 34 = 149 := by
  have h : Nat.count Nat.Prime 149 = 34 := by
    rw [Nat.count_eq_card_filter_range]
    decide +kernel
  rw [← h]
  exact Nat.nth_count (by norm_num)
theorem nth_prime_35 : Nat.nth Nat.Prime 35 = 151 := by
  have h : Nat.count Nat.Prime 151 = 35 := by
    rw [Nat.count_eq_card_filter_range]
    decide +kernel
  rw [← h]
  exact Nat.nth_count (by norm_num)
theorem nth_prime_36 : Nat.nth Nat.Prime 36 = 157 := by
  have h : Nat.count Nat.Prime 157 = 36 := by
    rw [Nat.count_eq_card_filter_range]
    decide +kernel
  rw [← h]
  exact Nat.nth_count (by norm_num)
theorem nth_prime_37 : Nat.nth Nat.Prime 37 = 163 := by
  have h : Nat.count Nat.Prime 163 = 37 := by
    rw [Nat.count_eq_card_filter_range]
    decide +kernel
  rw [← h]
  exact Nat.nth_count (by norm_num)
theorem nth_prime_38 : Nat.nth Nat.Prime 38 = 167 := by
  have h : Nat.count Nat.Prime 167 = 38 := by
    rw [Nat.count_eq_card_filter_range]
    decide +kernel
  rw [← h]
  exact Nat.nth_count (by norm_num)
theorem nth_prime_39 : Nat.nth Nat.Prime 39 = 173 := by
  have h : Nat.count Nat.Prime 173 = 39 := by
    rw [Nat.count_eq_card_filter_range]
    decide +kernel
  rw [← h]
  exact Nat.nth_count (by norm_num)

theorem prod_20 : (∏ i ∈ Finset.range 20, Nat.nth Nat.Prime i) = 557940830126698960967415390 := by
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_one,
    nth_prime_0, nth_prime_1, nth_prime_2, nth_prime_3, nth_prime_4,
    nth_prime_5, nth_prime_6, nth_prime_7, nth_prime_8, nth_prime_9, nth_prime_10,
    nth_prime_11, nth_prime_12, nth_prime_13, nth_prime_14, nth_prime_15,
    nth_prime_16, nth_prime_17, nth_prime_18, nth_prime_19]
  norm_num
theorem prod_21 : (∏ i ∈ Finset.range 21, Nat.nth Nat.Prime i) = 40729680599249024150621323470 := by
  rw [Finset.prod_range_succ, prod_20, nth_prime_20]
  norm_num
theorem prod_22 : (∏ i ∈ Finset.range 22, Nat.nth Nat.Prime i) = 3217644767340672907899084554130 := by
  rw [Finset.prod_range_succ, prod_21, nth_prime_21]
  norm_num
theorem prod_23 : (∏ i ∈ Finset.range 23, Nat.nth Nat.Prime i) = 267064515689275851355624017992790 := by
  rw [Finset.prod_range_succ, prod_22, nth_prime_22]
  norm_num
theorem prod_24 : (∏ i ∈ Finset.range 24, Nat.nth Nat.Prime i) = 23768741896345550770650537601358310 := by
  rw [Finset.prod_range_succ, prod_23, nth_prime_23]
  norm_num
theorem prod_25 : (∏ i ∈ Finset.range 25, Nat.nth Nat.Prime i) = 2305567963945518424753102147331756070 := by
  rw [Finset.prod_range_succ, prod_24, nth_prime_24]
  norm_num
theorem prod_26 : (∏ i ∈ Finset.range 26, Nat.nth Nat.Prime i) = 232862364358497360900063316880507363070 := by
  rw [Finset.prod_range_succ, prod_25, nth_prime_25]
  norm_num
theorem prod_27 : (∏ i ∈ Finset.range 27, Nat.nth Nat.Prime i) = 23984823528925228172706521638692258396210 := by
  rw [Finset.prod_range_succ, prod_26, nth_prime_26]
  norm_num
theorem prod_28 : (∏ i ∈ Finset.range 28, Nat.nth Nat.Prime i) = 2566376117594999414479597815340071648394470 := by
  rw [Finset.prod_range_succ, prod_27, nth_prime_27]
  norm_num
theorem prod_29 : (∏ i ∈ Finset.range 29, Nat.nth Nat.Prime i) = 279734996817854936178276161872067809674997230 := by
  rw [Finset.prod_range_succ, prod_28, nth_prime_28]
  norm_num
theorem prod_30 : (∏ i ∈ Finset.range 30, Nat.nth Nat.Prime i) = 31610054640417607788145206291543662493274686990 := by
  rw [Finset.prod_range_succ, prod_29, nth_prime_29]
  norm_num
theorem prod_31 : (∏ i ∈ Finset.range 31, Nat.nth Nat.Prime i) = 4014476939333036189094441199026045136645885247730 := by
  rw [Finset.prod_range_succ, prod_30, nth_prime_30]
  norm_num
theorem prod_32 : (∏ i ∈ Finset.range 32, Nat.nth Nat.Prime i) = 525896479052627740771371797072411912900610967452630 := by
  rw [Finset.prod_range_succ, prod_31, nth_prime_31]
  norm_num
theorem prod_33 : (∏ i ∈ Finset.range 33, Nat.nth Nat.Prime i) = 72047817630210000485677936198920432067383702541010310 := by
  rw [Finset.prod_range_succ, prod_32, nth_prime_32]
  norm_num
theorem prod_34 : (∏ i ∈ Finset.range 34, Nat.nth Nat.Prime i) = 10014646650599190067509233131649940057366334653200433090 := by
  rw [Finset.prod_range_succ, prod_33, nth_prime_33]
  norm_num
theorem prod_35 : (∏ i ∈ Finset.range 35, Nat.nth Nat.Prime i) = 1492182350939279320058875736615841068547583863326864530410 := by
  rw [Finset.prod_range_succ, prod_34, nth_prime_34]
  norm_num
theorem prod_36 : (∏ i ∈ Finset.range 36, Nat.nth Nat.Prime i) = 225319534991831177328890236228992001350685163362356544091910 := by
  rw [Finset.prod_range_succ, prod_35, nth_prime_35]
  norm_num
theorem prod_37 : (∏ i ∈ Finset.range 37, Nat.nth Nat.Prime i) = 35375166993717494840635767087951744212057570647889977422429870 := by
  rw [Finset.prod_range_succ, prod_36, nth_prime_36]
  norm_num
theorem prod_38 : (∏ i ∈ Finset.range 38, Nat.nth Nat.Prime i) = 5766152219975951659023630035336134306565384015606066319856068810 := by
  rw [Finset.prod_range_succ, prod_37, nth_prime_37]
  norm_num
theorem prod_39 : (∏ i ∈ Finset.range 39, Nat.nth Nat.Prime i) = 962947420735983927056946215901134429196419130606213075415963491270 := by
  rw [Finset.prod_range_succ, prod_38, nth_prime_38]
  norm_num
theorem prod_40 : (∏ i ∈ Finset.range 40, Nat.nth Nat.Prime i) = 166589903787325219380851695350896256250980509594874862046961683989710 := by
  rw [Finset.prod_range_succ, prod_39, nth_prime_39]
  norm_num

theorem a_k_21 : a019565 355099 = 91088313544074 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 40).filter (fun i => 355099 / 2 ^ i % 2 = 1) = {0, 1, 3, 4, 8, 9, 11, 13, 14, 16, 18} from by decide]
  norm_num [nth_prime_0, nth_prime_1, nth_prime_3, nth_prime_4, nth_prime_8, nth_prime_9, nth_prime_11, nth_prime_13, nth_prime_14, nth_prime_16, nth_prime_18]
theorem a_k_22 : a019565 2034443 = 1295432255635602 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 40).filter (fun i => 2034443 / 2 ^ i % 2 = 1) = {0, 1, 3, 8, 9, 11, 16, 17, 18, 19, 20} from by decide]
  norm_num [nth_prime_0, nth_prime_1, nth_prime_3, nth_prime_8, nth_prime_9, nth_prime_11, nth_prime_16, nth_prime_17, nth_prime_18, nth_prime_19, nth_prime_20]
theorem a_k_23 : a019565 3368585 = 10030889354059462 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 40).filter (fun i => 3368585 / 2 ^ i % 2 = 1) = {0, 3, 7, 9, 10, 13, 14, 16, 17, 20, 21} from by decide]
  norm_num [nth_prime_0, nth_prime_3, nth_prime_7, nth_prime_9, nth_prime_10, nth_prime_13, nth_prime_14, nth_prime_16, nth_prime_17, nth_prime_20, nth_prime_21]
theorem a_k_24 : a019565 850333 = 260095643183213530 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 40).filter (fun i => 850333 / 2 ^ i % 2 = 1) = {0, 2, 3, 4, 7, 8, 11, 12, 13, 14, 15, 18, 19} from by decide]
  norm_num [nth_prime_0, nth_prime_2, nth_prime_3, nth_prime_4, nth_prime_7, nth_prime_8, nth_prime_11, nth_prime_12, nth_prime_13, nth_prime_14, nth_prime_15, nth_prime_18, nth_prime_19]
theorem a_k_25 : a019565 11295325 = 905255834376793130 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 40).filter (fun i => 11295325 / 2 ^ i % 2 = 1) = {0, 2, 3, 4, 6, 9, 11, 12, 14, 18, 19, 21, 23} from by decide]
  norm_num [nth_prime_0, nth_prime_2, nth_prime_3, nth_prime_4, nth_prime_6, nth_prime_9, nth_prime_11, nth_prime_12, nth_prime_14, nth_prime_18, nth_prime_19, nth_prime_21, nth_prime_23]
theorem a_k_26 : a019565 32052677 = 22389953614192405310 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 40).filter (fun i => 32052677 / 2 ^ i % 2 = 1) = {0, 2, 6, 7, 8, 10, 12, 16, 19, 21, 22, 23, 24} from by decide]
  norm_num [nth_prime_0, nth_prime_2, nth_prime_6, nth_prime_7, nth_prime_8, nth_prime_10, nth_prime_12, nth_prime_16, nth_prime_19, nth_prime_21, nth_prime_22, nth_prime_23, nth_prime_24]
theorem a_k_27 : a019565 36138143 = 195749394199673555010 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 40).filter (fun i => 36138143 / 2 ^ i % 2 = 1) = {0, 1, 2, 3, 4, 7, 10, 11, 13, 14, 16, 17, 18, 21, 25} from by decide]
  norm_num [nth_prime_0, nth_prime_1, nth_prime_2, nth_prime_3, nth_prime_4, nth_prime_7, nth_prime_10, nth_prime_11, nth_prime_13, nth_prime_14, nth_prime_16, nth_prime_17, nth_prime_18, nth_prime_21, nth_prime_25]
theorem a_k_28 : a019565 93994371 = 1490590767756977250054 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 40).filter (fun i => 93994371 / 2 ^ i % 2 = 1) = {0, 1, 7, 8, 10, 11, 12, 13, 17, 19, 20, 23, 24, 26} from by decide]
  norm_num [nth_prime_0, nth_prime_1, nth_prime_7, nth_prime_8, nth_prime_10, nth_prime_11, nth_prime_12, nth_prime_13, nth_prime_17, nth_prime_19, nth_prime_20, nth_prime_23, nth_prime_24, nth_prime_26]
theorem a_k_29 : a019565 112108743 = 14530095840692149759410 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 40).filter (fun i => 112108743 / 2 ^ i % 2 = 1) = {0, 1, 2, 6, 7, 10, 13, 15, 17, 18, 19, 21, 23, 25, 26} from by decide]
  norm_num [nth_prime_0, nth_prime_1, nth_prime_2, nth_prime_6, nth_prime_7, nth_prime_10, nth_prime_13, nth_prime_15, nth_prime_17, nth_prime_18, nth_prime_19, nth_prime_21, nth_prime_23, nth_prime_25, nth_prime_26]
theorem a_k_30 : a019565 180020393 = 275843121753887089301354 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 40).filter (fun i => 180020393 / 2 ^ i % 2 = 1) = {0, 3, 5, 7, 10, 13, 14, 15, 17, 19, 20, 21, 23, 25, 27} from by decide]
  norm_num [nth_prime_0, nth_prime_3, nth_prime_5, nth_prime_7, nth_prime_10, nth_prime_13, nth_prime_14, nth_prime_15, nth_prime_17, nth_prime_19, nth_prime_20, nth_prime_21, nth_prime_23, nth_prime_25, nth_prime_27]
theorem a_k_31 : a019565 658004811 = 1585347823726105809866622 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 40).filter (fun i => 658004811 / 2 ^ i % 2 = 1) = {0, 1, 3, 6, 8, 9, 11, 12, 14, 19, 20, 21, 24, 25, 26, 29} from by decide]
  norm_num [nth_prime_0, nth_prime_1, nth_prime_3, nth_prime_6, nth_prime_8, nth_prime_9, nth_prime_11, nth_prime_12, nth_prime_14, nth_prime_19, nth_prime_20, nth_prime_21, nth_prime_24, nth_prime_25, nth_prime_26, nth_prime_29]
theorem a_k_32 : a019565 1010029113 = 16706189262757800648480638 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 40).filter (fun i => 1010029113 / 2 ^ i % 2 = 1) = {0, 3, 4, 5, 9, 12, 14, 15, 16, 17, 20, 21, 26, 27, 28, 29} from by decide]
  norm_num [nth_prime_0, nth_prime_3, nth_prime_4, nth_prime_5, nth_prime_9, nth_prime_12, nth_prime_14, nth_prime_15, nth_prime_16, nth_prime_17, nth_prime_20, nth_prime_21, nth_prime_26, nth_prime_27, nth_prime_28, nth_prime_29]
theorem a_k_33 : a019565 1288164127 = 392323993987769139353416590 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 40).filter (fun i => 1288164127 / 2 ^ i % 2 = 1) = {0, 1, 2, 3, 4, 8, 9, 12, 14, 15, 16, 17, 18, 22, 23, 26, 27, 30} from by decide]
  norm_num [nth_prime_0, nth_prime_1, nth_prime_2, nth_prime_3, nth_prime_4, nth_prime_8, nth_prime_9, nth_prime_12, nth_prime_14, nth_prime_15, nth_prime_16, nth_prime_17, nth_prime_18, nth_prime_22, nth_prime_23, nth_prime_26, nth_prime_27, nth_prime_30]
theorem a_k_34 : a019565 7270125385 = 4395015106370408541809241034 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 40).filter (fun i => 7270125385 / 2 ^ i % 2 = 1) = {0, 3, 6, 8, 9, 10, 11, 14, 16, 18, 20, 22, 24, 28, 29, 31, 32} from by decide]
  norm_num [nth_prime_0, nth_prime_3, nth_prime_6, nth_prime_8, nth_prime_9, nth_prime_10, nth_prime_11, nth_prime_14, nth_prime_16, nth_prime_18, nth_prime_20, nth_prime_22, nth_prime_24, nth_prime_28, nth_prime_29, nth_prime_31, nth_prime_32]
theorem a_k_35 : a019565 6091606967 = 65557356936573883294192074510 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 40).filter (fun i => 6091606967 / 2 ^ i % 2 = 1) = {0, 1, 2, 4, 5, 7, 8, 9, 11, 15, 17, 18, 20, 24, 25, 27, 29, 30, 32} from by decide]
  norm_num [nth_prime_0, nth_prime_1, nth_prime_2, nth_prime_4, nth_prime_5, nth_prime_7, nth_prime_8, nth_prime_9, nth_prime_11, nth_prime_15, nth_prime_17, nth_prime_18, nth_prime_20, nth_prime_24, nth_prime_25, nth_prime_27, nth_prime_29, nth_prime_30, nth_prime_32]
theorem a_k_36 : a019565 7876473473 = 454465802967246555703214097818 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 40).filter (fun i => 7876473473 / 2 ^ i % 2 = 1) = {0, 7, 9, 12, 13, 14, 16, 19, 20, 21, 22, 24, 26, 28, 30, 31, 32} from by decide]
  norm_num [nth_prime_0, nth_prime_7, nth_prime_9, nth_prime_12, nth_prime_13, nth_prime_14, nth_prime_16, nth_prime_19, nth_prime_20, nth_prime_21, nth_prime_22, nth_prime_24, nth_prime_26, nth_prime_28, nth_prime_30, nth_prime_31, nth_prime_32]
theorem a_k_37 : a019565 11506082789 = 3558460315428183158428361394910 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 40).filter (fun i => 11506082789 / 2 ^ i % 2 = 1) = {0, 2, 5, 6, 7, 8, 9, 13, 14, 15, 20, 22, 23, 24, 26, 27, 29, 31, 33} from by decide]
  norm_num [nth_prime_0, nth_prime_2, nth_prime_5, nth_prime_6, nth_prime_7, nth_prime_8, nth_prime_9, nth_prime_13, nth_prime_14, nth_prime_15, nth_prime_20, nth_prime_22, nth_prime_23, nth_prime_24, nth_prime_26, nth_prime_27, nth_prime_29, nth_prime_31, nth_prime_33]
theorem a_k_38 : a019565 71688552281 = 127163172101105308819495627492402 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 40).filter (fun i => 71688552281 / 2 ^ i % 2 = 1) = {0, 3, 4, 6, 8, 9, 10, 11, 12, 13, 14, 19, 20, 21, 22, 23, 28, 29, 31, 36} from by decide]
  norm_num [nth_prime_0, nth_prime_3, nth_prime_4, nth_prime_6, nth_prime_8, nth_prime_9, nth_prime_10, nth_prime_11, nth_prime_12, nth_prime_13, nth_prime_14, nth_prime_19, nth_prime_20, nth_prime_21, nth_prime_22, nth_prime_23, nth_prime_28, nth_prime_29, nth_prime_31, nth_prime_36]
theorem a_k_39 : a019565 111427605597 = 1420472939560829954229651733512770 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 40).filter (fun i => 111427605597 / 2 ^ i % 2 = 1) = {0, 2, 3, 4, 6, 10, 12, 14, 17, 19, 20, 23, 24, 28, 29, 30, 31, 32, 35, 36} from by decide]
  norm_num [nth_prime_0, nth_prime_2, nth_prime_3, nth_prime_4, nth_prime_6, nth_prime_10, nth_prime_12, nth_prime_14, nth_prime_17, nth_prime_19, nth_prime_20, nth_prime_23, nth_prime_24, nth_prime_28, nth_prime_29, nth_prime_30, nth_prime_31, nth_prime_32, nth_prime_35, nth_prime_36]
theorem a_k_40 : a019565 323269663079 = 7988927812052280844665748678118430 := by
  rw [a019565_eq_of_lt (by norm_num),
    show (Finset.range 40).filter (fun i => 323269663079 / 2 ^ i % 2 = 1) = {0, 1, 2, 5, 6, 8, 11, 12, 15, 16, 17, 18, 19, 20, 22, 26, 30, 32, 33, 35, 38} from by decide]
  norm_num [nth_prime_0, nth_prime_1, nth_prime_2, nth_prime_5, nth_prime_6, nth_prime_8, nth_prime_11, nth_prime_12, nth_prime_15, nth_prime_16, nth_prime_17, nth_prime_18, nth_prime_19, nth_prime_20, nth_prime_22, nth_prime_26, nth_prime_30, nth_prime_32, nth_prime_33, nth_prime_35, nth_prime_38]

theorem pr_2 : Nat.Prime 2 := by norm_num
theorem pr_3 : Nat.Prime 3 := by norm_num
theorem pr_5 : Nat.Prime 5 := by norm_num
theorem pr_7 : Nat.Prime 7 := by norm_num
theorem pr_11 : Nat.Prime 11 := by norm_num
theorem pr_13 : Nat.Prime 13 := by norm_num
theorem pr_17 : Nat.Prime 17 := by norm_num
theorem pr_23 : Nat.Prime 23 := by norm_num
theorem pr_29 : Nat.Prime 29 := by norm_num
theorem pr_37 : Nat.Prime 37 := by norm_num
theorem pr_41 : Nat.Prime 41 := by norm_num
theorem pr_43 : Nat.Prime 43 := by norm_num
theorem pr_47 : Nat.Prime 47 := by norm_num
theorem pr_59 : Nat.Prime 59 := by norm_num
theorem pr_61 : Nat.Prime 61 := by norm_num
theorem pr_67 : Nat.Prime 67 := by norm_num
theorem pr_71 : Nat.Prime 71 := by norm_num
theorem pr_79 : Nat.Prime 79 := by norm_num
theorem pr_83 : Nat.Prime 83 := by norm_num
theorem pr_97 : Nat.Prime 97 := by norm_num
theorem pr_101 : Nat.Prime 101 := by norm_num
theorem pr_103 : Nat.Prime 103 := by norm_num
theorem pr_109 : Nat.Prime 109 := by norm_num
theorem pr_131 : Nat.Prime 131 := by norm_num
theorem pr_137 : Nat.Prime 137 := by norm_num
theorem pr_193 : Nat.Prime 193 := by norm_num
theorem pr_211 : Nat.Prime 211 := by norm_num
theorem pr_239 : Nat.Prime 239 := by norm_num
theorem pr_283 : Nat.Prime 283 := by norm_num
theorem pr_293 : Nat.Prime 293 := by norm_num
theorem pr_317 : Nat.Prime 317 := by norm_num
theorem pr_353 : Nat.Prime 353 := by norm_num
theorem pr_379 : Nat.Prime 379 := by norm_num
theorem pr_439 : Nat.Prime 439 := by norm_num
theorem pr_457 : Nat.Prime 457 := by norm_num
theorem pr_653 : Nat.Prime 653 := by norm_num
theorem pr_701 : Nat.Prime 701 := by norm_num
theorem pr_719 : Nat.Prime 719 := by norm_num
theorem pr_911 : Nat.Prime 911 := by norm_num
theorem pr_977 : Nat.Prime 977 := by norm_num
theorem pr_1213 : Nat.Prime 1213 := by norm_num
theorem pr_1259 : Nat.Prime 1259 := by norm_num
theorem pr_1283 : Nat.Prime 1283 := by norm_num
theorem pr_1877 : Nat.Prime 1877 := by norm_num
theorem pr_1907 : Nat.Prime 1907 := by norm_num
theorem pr_2131 : Nat.Prime 2131 := by norm_num
theorem pr_2239 : Nat.Prime 2239 := by norm_num
theorem pr_2729 : Nat.Prime 2729 := by norm_num
theorem pr_3061 : Nat.Prime 3061 := by norm_num
theorem pr_3259 : Nat.Prime 3259 := by norm_num
theorem pr_3307 : Nat.Prime 3307 := by norm_num
theorem pr_3607 : Nat.Prime 3607 := by norm_num
theorem pr_3797 : Nat.Prime 3797 := by norm_num
theorem pr_4861 : Nat.Prime 4861 := by norm_num
theorem pr_5171 : Nat.Prime 5171 := by norm_num
theorem pr_5527 : Nat.Prime 5527 := by norm_num
theorem pr_5923 : Nat.Prime 5923 := by norm_num
theorem pr_7753 : Nat.Prime 7753 := by norm_num
theorem pr_8269 : Nat.Prime 8269 := by norm_num
theorem pr_8597 : Nat.Prime 8597 := by norm_num
theorem pr_9539 : Nat.Prime 9539 := by norm_num
theorem pr_9839 : Nat.Prime 9839 := by norm_num
theorem pr_10753 : Nat.Prime 10753 := by norm_num
theorem pr_11941 : Nat.Prime 11941 := by norm_num
theorem pr_14629 : Nat.Prime 14629 := by norm_num
theorem pr_15073 : Nat.Prime 15073 := by norm_num
theorem pr_16421 : Nat.Prime 16421 := by norm_num
theorem pr_17231 : Nat.Prime 17231 := by norm_num
theorem pr_18617 : Nat.Prime 18617 := by norm_num
theorem pr_19207 : Nat.Prime 19207 := by norm_num
theorem pr_20123 : Nat.Prime 20123 := by norm_num
theorem pr_25799 : Nat.Prime 25799 := by norm_num
theorem pr_33199 : Nat.Prime 33199 := by norm_num
theorem pr_34061 : Nat.Prime 34061 := by norm_num
theorem pr_35801 : Nat.Prime 35801 := by norm_num
theorem pr_48017 : Nat.Prime 48017 := by norm_num
theorem pr_50777 : Nat.Prime 50777 := by norm_num
theorem pr_61333 : Nat.Prime 61333 := by norm_num
theorem pr_72613 : Nat.Prime 72613 := by norm_num
theorem pr_74843 : Nat.Prime 74843 := by norm_num
theorem pr_78283 : Nat.Prime 78283 := by norm_num
theorem pr_80231 : Nat.Prime 80231 := by norm_num
theorem pr_87299 : Nat.Prime 87299 := by norm_num
theorem pr_119321 : Nat.Prime 119321 := by norm_num
theorem pr_138283 : Nat.Prime 138283 := by norm_num
theorem pr_138401 : Nat.Prime 138401 := by norm_num
theorem pr_141539 : Nat.Prime 141539 := by norm_num
theorem pr_148873 : Nat.Prime 148873 := by norm_num
theorem pr_155387 : Nat.Prime 155387 := by norm_num
theorem pr_160903 : Nat.Prime 160903 := by norm_num
theorem pr_174773 : Nat.Prime 174773 := by norm_num
theorem pr_184199 : Nat.Prime 184199 := by norm_num
theorem pr_206623 : Nat.Prime 206623 := by norm_num
theorem pr_238897 : Nat.Prime 238897 := by norm_num
theorem pr_272227 : Nat.Prime 272227 := by norm_num
theorem pr_347227 : Nat.Prime 347227 := by norm_num
theorem pr_410401 : Nat.Prime 410401 := by norm_num
theorem pr_414259 : Nat.Prime 414259 := by norm_num
theorem pr_414929 : Nat.Prime 414929 := by norm_num
theorem pr_440501 : Nat.Prime 440501 := by norm_num
theorem pr_467239 : Nat.Prime 467239 := by norm_num
theorem pr_483937 : Nat.Prime 483937 := by norm_num
theorem pr_524959 : Nat.Prime 524959 := by norm_num
theorem pr_1658101 : Nat.Prime 1658101 := by
  apply prime_of_powmod_list (S := 1658101) (g := 2) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 2), (3, 1), (5, 2), (5527, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_5527
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_1824467 : Nat.Prime 1824467 := by
  apply prime_of_powmod_list (S := 1824467) (g := 2) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 1), (7, 2), (18617, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_7 | exact pr_18617
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_1920701 : Nat.Prime 1920701 := by
  apply prime_of_powmod_list (S := 1920701) (g := 2) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 2), (5, 2), (19207, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_5 | exact pr_19207
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_3287887 : Nat.Prime 3287887 := by
  apply prime_of_powmod_list (S := 3287887) (g := 5) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 1), (3, 1), (7, 1), (78283, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_3 | exact pr_7 | exact pr_78283
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_4655033 : Nat.Prime 4655033 := by
  apply prime_of_powmod_list (S := 4655033) (g := 3) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 3), (61, 1), (9539, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_61 | exact pr_9539
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_5249591 : Nat.Prime 5249591 := by
  apply prime_of_powmod_list (S := 5249591) (g := 7) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 1), (5, 1), (524959, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_5 | exact pr_524959
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_5555633 : Nat.Prime 5555633 := by
  apply prime_of_powmod_list (S := 5555633) (g := 3) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 4), (347227, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl
    all_goals first | exact pr_2 | exact pr_347227
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl
    all_goals decide +kernel
theorem pr_7815421 : Nat.Prime 7815421 := by
  apply prime_of_powmod_list (S := 7815421) (g := 6) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 2), (3, 3), (5, 1), (41, 1), (353, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_41 | exact pr_353
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_7875911 : Nat.Prime 7875911 := by
  apply prime_of_powmod_list (S := 7875911) (g := 7) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 1), (5, 1), (7, 1), (59, 1), (1907, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_5 | exact pr_7 | exact pr_59 | exact pr_1907
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_11491229 : Nat.Prime 11491229 := by
  apply prime_of_powmod_list (S := 11491229) (g := 2) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 2), (7, 1), (410401, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_7 | exact pr_410401
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_22982459 : Nat.Prime 22982459 := by
  apply prime_of_powmod_list (S := 22982459) (g := 2) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 1), (11491229, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl
    all_goals first | exact pr_2 | exact pr_11491229
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl
    all_goals decide +kernel
theorem pr_25444073 : Nat.Prime 25444073 := by
  apply prime_of_powmod_list (S := 25444073) (g := 3) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 3), (23, 1), (138283, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_23 | exact pr_138283
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_36622759 : Nat.Prime 36622759 := by
  apply prime_of_powmod_list (S := 36622759) (g := 3) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 1), (3, 1), (41, 1), (148873, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_3 | exact pr_41 | exact pr_148873
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_49623319 : Nat.Prime 49623319 := by
  apply prime_of_powmod_list (S := 49623319) (g := 3) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 1), (3, 2), (137, 1), (20123, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_3 | exact pr_137 | exact pr_20123
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_79576793 : Nat.Prime 79576793 := by
  apply prime_of_powmod_list (S := 79576793) (g := 3) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 3), (1283, 1), (7753, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_1283 | exact pr_7753
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_84965233 : Nat.Prime 84965233 := by
  apply prime_of_powmod_list (S := 84965233) (g := 10) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 4), (3, 1), (11, 2), (14629, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_3 | exact pr_11 | exact pr_14629
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_90454523 : Nat.Prime 90454523 := by
  apply prime_of_powmod_list (S := 90454523) (g := 2) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 1), (109, 1), (414929, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_109 | exact pr_414929
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_111748727 : Nat.Prime 111748727 := by
  apply prime_of_powmod_list (S := 111748727) (g := 5) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 1), (911, 1), (61333, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_911 | exact pr_61333
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_152463823 : Nat.Prime 152463823 := by
  apply prime_of_powmod_list (S := 152463823) (g := 3) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 1), (3, 1), (7, 1), (439, 1), (8269, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_3 | exact pr_7 | exact pr_439 | exact pr_8269
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_177182591 : Nat.Prime 177182591 := by
  apply prime_of_powmod_list (S := 177182591) (g := 11) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 1), (5, 1), (13, 1), (83, 1), (16421, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_5 | exact pr_13 | exact pr_83 | exact pr_16421
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_557121937 : Nat.Prime 557121937 := by
  apply prime_of_powmod_list (S := 557121937) (g := 13) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 4), (3, 1), (7, 1), (1658101, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_3 | exact pr_7 | exact pr_1658101
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_1025825893 : Nat.Prime 1025825893 := by
  apply prime_of_powmod_list (S := 1025825893) (g := 2) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 2), (3, 1), (7, 1), (13, 1), (71, 1), (101, 1), (131, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_3 | exact pr_7 | exact pr_13 | exact pr_71 | exact pr_101 | exact pr_131
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_1134265427 : Nat.Prime 1134265427 := by
  apply prime_of_powmod_list (S := 1134265427) (g := 2) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 1), (7, 2), (97, 1), (119321, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_7 | exact pr_97 | exact pr_119321
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_1706428147 : Nat.Prime 1706428147 := by
  apply prime_of_powmod_list (S := 1706428147) (g := 2) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 1), (3, 1), (5923, 1), (48017, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_3 | exact pr_5923 | exact pr_48017
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_4522726151 : Nat.Prime 4522726151 := by
  apply prime_of_powmod_list (S := 4522726151) (g := 13) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 1), (5, 2), (90454523, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_5 | exact pr_90454523
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_6607814119 : Nat.Prime 6607814119 := by
  apply prime_of_powmod_list (S := 6607814119) (g := 3) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 1), (3, 1), (23, 2), (41, 1), (50777, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_3 | exact pr_23 | exact pr_41 | exact pr_50777
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_7727332843 : Nat.Prime 7727332843 := by
  apply prime_of_powmod_list (S := 7727332843) (g := 2) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 1), (3, 2), (67, 1), (193, 1), (33199, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_3 | exact pr_67 | exact pr_193 | exact pr_33199
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_7781967607 : Nat.Prime 7781967607 := by
  apply prime_of_powmod_list (S := 7781967607) (g := 3) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 1), (3, 1), (7, 1), (10753, 1), (17231, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_3 | exact pr_7 | exact pr_10753 | exact pr_17231
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_54272713813 : Nat.Prime 54272713813 := by
  apply prime_of_powmod_list (S := 54272713813) (g := 5) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 2), (3, 1), (4522726151, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_3 | exact pr_4522726151
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_60116688767 : Nat.Prime 60116688767 := by
  apply prime_of_powmod_list (S := 60116688767) (g := 5) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 1), (97, 1), (2239, 1), (138401, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_97 | exact pr_2239 | exact pr_138401
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_78525799697 : Nat.Prime 78525799697 := by
  apply prime_of_powmod_list (S := 78525799697) (g := 3) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 4), (17, 1), (3307, 1), (87299, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_17 | exact pr_3307 | exact pr_87299
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_151991567219 : Nat.Prime 151991567219 := by
  apply prime_of_powmod_list (S := 151991567219) (g := 2) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 1), (67, 1), (1134265427, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_67 | exact pr_1134265427
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_154823490011 : Nat.Prime 154823490011 := by
  apply prime_of_powmod_list (S := 154823490011) (g := 2) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 1), (5, 1), (7, 1), (283, 1), (7815421, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_5 | exact pr_7 | exact pr_283 | exact pr_7815421
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_162994282889 : Nat.Prime 162994282889 := by
  apply prime_of_powmod_list (S := 162994282889) (g := 3) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 3), (74843, 1), (272227, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_74843 | exact pr_272227
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_170450465863 : Nat.Prime 170450465863 := by
  apply prime_of_powmod_list (S := 170450465863) (g := 3) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 1), (3, 1), (3607, 1), (7875911, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_3 | exact pr_3607 | exact pr_7875911
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_170642814701 : Nat.Prime 170642814701 := by
  apply prime_of_powmod_list (S := 170642814701) (g := 3) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 2), (5, 2), (1706428147, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_5 | exact pr_1706428147
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_258508125037 : Nat.Prime 258508125037 := by
  apply prime_of_powmod_list (S := 258508125037) (g := 2) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 2), (3, 2), (7, 1), (1025825893, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_3 | exact pr_7 | exact pr_1025825893
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_266540440003 : Nat.Prime 266540440003 := by
  apply prime_of_powmod_list (S := 266540440003) (g := 3) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 1), (3, 1), (1213, 1), (36622759, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_3 | exact pr_1213 | exact pr_36622759
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_296700806827 : Nat.Prime 296700806827 := by
  apply prime_of_powmod_list (S := 296700806827) (g := 3) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 1), (3, 2), (34061, 1), (483937, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_3 | exact pr_34061 | exact pr_483937
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_893168378911 : Nat.Prime 893168378911 := by
  apply prime_of_powmod_list (S := 893168378911) (g := 3) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 1), (3, 4), (5, 1), (47, 1), (2729, 1), (8597, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_47 | exact pr_2729 | exact pr_8597
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_1413464394547 : Nat.Prime 1413464394547 := by
  apply prime_of_powmod_list (S := 1413464394547) (g := 3) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 1), (3, 2), (78525799697, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_3 | exact pr_78525799697
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_2635474863149 : Nat.Prime 2635474863149 := by
  apply prime_of_powmod_list (S := 2635474863149) (g := 2) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 2), (141539, 1), (4655033, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_141539 | exact pr_4655033
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_16077030820399 : Nat.Prime 16077030820399 := by
  apply prime_of_powmod_list (S := 16077030820399) (g := 3) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 1), (3, 2), (893168378911, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_3 | exact pr_893168378911
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_39577003047317 : Nat.Prime 39577003047317 := by
  apply prime_of_powmod_list (S := 39577003047317) (g := 2) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 2), (7, 1), (1413464394547, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_7 | exact pr_1413464394547
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_58746759751747 : Nat.Prime 58746759751747 := by
  apply prime_of_powmod_list (S := 58746759751747) (g := 2) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 1), (3, 2), (11, 1), (296700806827, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_3 | exact pr_11 | exact pr_296700806827
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_153488145169901 : Nat.Prime 153488145169901 := by
  apply prime_of_powmod_list (S := 153488145169901) (g := 2) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 2), (5, 2), (653, 1), (9839, 1), (238897, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_5 | exact pr_653 | exact pr_9839 | exact pr_238897
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_242343021080989 : Nat.Prime 242343021080989 := by
  apply prime_of_powmod_list (S := 242343021080989) (g := 2) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 2), (3, 4), (15073, 1), (49623319, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_3 | exact pr_15073 | exact pr_49623319
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_538233276652229 : Nat.Prime 538233276652229 := by
  apply prime_of_powmod_list (S := 538233276652229) (g := 2) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 2), (701, 1), (1259, 1), (152463823, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_701 | exact pr_1259 | exact pr_152463823
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_3779270953755667 : Nat.Prime 3779270953755667 := by
  apply prime_of_powmod_list (S := 3779270953755667) (g := 2) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 1), (3, 1), (239, 1), (2635474863149, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_3 | exact pr_239 | exact pr_2635474863149
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_36655100454663007 : Nat.Prime 36655100454663007 := by
  apply prime_of_powmod_list (S := 36655100454663007) (g := 3) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 1), (3, 1), (35801, 1), (170642814701, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_3 | exact pr_35801 | exact pr_170642814701
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_47455111100250619 : Nat.Prime 47455111100250619 := by
  apply prime_of_powmod_list (S := 47455111100250619) (g := 2) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 1), (3, 1), (17, 1), (3061, 1), (151991567219, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_3 | exact pr_17 | exact pr_3061 | exact pr_151991567219
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_351480264645721657 : Nat.Prime 351480264645721657 := by
  apply prime_of_powmod_list (S := 351480264645721657) (g := 5) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 3), (3, 1), (160903, 1), (206623, 1), (440501, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_3 | exact pr_160903 | exact pr_206623 | exact pr_440501
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_3452124770640257969 : Nat.Prime 3452124770640257969 := by
  apply prime_of_powmod_list (S := 3452124770640257969) (g := 3) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 4), (17, 1), (1920701, 1), (6607814119, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_17 | exact pr_1920701 | exact pr_6607814119
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_32790259410756986207 : Nat.Prime 32790259410756986207 := by
  apply prime_of_powmod_list (S := 32790259410756986207) (g := 5) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 1), (414259, 1), (39577003047317, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_414259 | exact pr_39577003047317
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_118866941388636749173 : Nat.Prime 118866941388636749173 := by
  apply prime_of_powmod_list (S := 118866941388636749173) (g := 5) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 2), (3, 2), (43, 1), (5171, 1), (174773, 1), (84965233, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_3 | exact pr_43 | exact pr_5171 | exact pr_174773 | exact pr_84965233
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_318277607515417379131 : Nat.Prime 318277607515417379131 := by
  apply prime_of_powmod_list (S := 318277607515417379131) (g := 2) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 1), (3, 1), (5, 1), (7, 1), (25799, 1), (58746759751747, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_3 | exact pr_5 | exact pr_7 | exact pr_25799 | exact pr_58746759751747
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_404507367018536276357 : Nat.Prime 404507367018536276357 := by
  apply prime_of_powmod_list (S := 404507367018536276357) (g := 2) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 2), (2131, 1), (47455111100250619, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_2131 | exact pr_47455111100250619
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_1508558090830444378073 : Nat.Prime 1508558090830444378073 := by
  apply prime_of_powmod_list (S := 1508558090830444378073) (g := 3) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 3), (59, 1), (61, 1), (3259, 1), (16077030820399, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_59 | exact pr_61 | exact pr_3259 | exact pr_16077030820399
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_3212308205640247382359 : Nat.Prime 3212308205640247382359 := by
  apply prime_of_powmod_list (S := 3212308205640247382359) (g := 3) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 1), (3, 1), (379, 1), (1877, 1), (4861, 1), (154823490011, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_3 | exact pr_379 | exact pr_1877 | exact pr_4861 | exact pr_154823490011
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_33782205385244857485313 : Nat.Prime 33782205385244857485313 := by
  apply prime_of_powmod_list (S := 33782205385244857485313) (g := 5) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 11), (3, 2), (11941, 1), (153488145169901, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_3 | exact pr_11941 | exact pr_153488145169901
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_97609360145147174897197 : Nat.Prime 97609360145147174897197 := by
  apply prime_of_powmod_list (S := 97609360145147174897197) (g := 2) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 2), (3, 1), (13, 1), (457, 1), (177182591, 1), (7727332843, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_3 | exact pr_13 | exact pr_457 | exact pr_177182591 | exact pr_7727332843
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_290273070871050941480467 : Nat.Prime 290273070871050941480467 := by
  apply prime_of_powmod_list (S := 290273070871050941480467) (g := 2) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 1), (3, 1), (11, 1), (37, 1), (118866941388636749173, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_3 | exact pr_11 | exact pr_37 | exact pr_118866941388636749173
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_390437440580588699588789 : Nat.Prime 390437440580588699588789 := by
  apply prime_of_powmod_list (S := 390437440580588699588789) (g := 2) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 2), (97609360145147174897197, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl
    all_goals first | exact pr_2 | exact pr_97609360145147174897197
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl
    all_goals decide +kernel
theorem pr_4117585153132880383808837 : Nat.Prime 4117585153132880383808837 := by
  apply prime_of_powmod_list (S := 4117585153132880383808837) (g := 2) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 2), (211, 1), (155387, 1), (184199, 1), (170450465863, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_211 | exact pr_155387 | exact pr_184199 | exact pr_170450465863
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_48185329764594456285757523 : Nat.Prime 48185329764594456285757523 := by
  apply prime_of_powmod_list (S := 48185329764594456285757523) (g := 2) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 1), (83, 1), (290273070871050941480467, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_83 | exact pr_290273070871050941480467
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_575967662828620409357304499 : Nat.Prime 575967662828620409357304499 := by
  apply prime_of_powmod_list (S := 575967662828620409357304499) (g := 15) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 1), (3, 2), (29, 1), (71, 1), (60116688767, 1), (258508125037, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_3 | exact pr_29 | exact pr_71 | exact pr_60116688767 | exact pr_258508125037
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_6673652701058840367815568919 : Nat.Prime 6673652701058840367815568919 := by
  apply prime_of_powmod_list (S := 6673652701058840367815568919) (g := 6) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 1), (3, 2), (7, 2), (1824467, 1), (25444073, 1), (162994282889, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_3 | exact pr_7 | exact pr_1824467 | exact pr_25444073 | exact pr_162994282889
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_88318835139286532203159399601 : Nat.Prime 88318835139286532203159399601 := by
  apply prime_of_powmod_list (S := 88318835139286532203159399601) (g := 3) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 4), (5, 2), (7, 2), (29, 1), (103, 1), (1508558090830444378073, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_5 | exact pr_7 | exact pr_29 | exact pr_103 | exact pr_1508558090830444378073
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_950255658927145925203154902313 : Nat.Prime 950255658927145925203154902313 := by
  apply prime_of_powmod_list (S := 950255658927145925203154902313) (g := 3) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 3), (293, 1), (719, 1), (3797, 1), (557121937, 1), (266540440003, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_293 | exact pr_719 | exact pr_3797 | exact pr_557121937 | exact pr_266540440003
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_13499604478352721586100293806967 : Nat.Prime 13499604478352721586100293806967 := by
  apply prime_of_powmod_list (S := 13499604478352721586100293806967) (g := 5) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 1), (3, 2), (7, 1), (5555633, 1), (79576793, 1), (242343021080989, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_3 | exact pr_7 | exact pr_5555633 | exact pr_79576793 | exact pr_242343021080989
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_172507685962330637343185985715807 : Nat.Prime 172507685962330637343185985715807 := by
  apply prime_of_powmod_list (S := 172507685962330637343185985715807) (g := 5) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 1), (3, 2), (7, 1), (37, 2), (79, 1), (977, 1), (72613, 1), (3287887, 1), (54272713813, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_3 | exact pr_7 | exact pr_37 | exact pr_79 | exact pr_977 | exact pr_72613 | exact pr_3287887 | exact pr_54272713813
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_2098379145245888640694778316954821 : Nat.Prime 2098379145245888640694778316954821 := by
  apply prime_of_powmod_list (S := 2098379145245888640694778316954821) (g := 2) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 2), (5, 1), (5249591, 1), (22982459, 1), (111748727, 1), (7781967607, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_5 | exact pr_5249591 | exact pr_22982459 | exact pr_111748727 | exact pr_7781967607
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
theorem pr_28841526271635786706980202135609927 : Nat.Prime 28841526271635786706980202135609927 := by
  apply prime_of_powmod_list (S := 28841526271635786706980202135609927) (g := 3) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    [(2, 1), (3, 1), (317, 1), (80231, 1), (467239, 1), (404507367018536276357, 1)]
  · decide +kernel
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact pr_2 | exact pr_3 | exact pr_317 | exact pr_80231 | exact pr_467239 | exact pr_404507367018536276357
  · intro qm hqm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

end Aux

open Aux

theorem OMA.solution : OMA.R_oeis_a103785_R1_H2_R1_H2_R1.H1 := by
  intro n h21 h40
  interval_cases n
  · refine ⟨355099, by norm_num, ?_⟩
    rw [prod_21, a_k_21]
    have hN : 40729680599249024150621323470 / 91088313544074 + 91088313544074 = 538233276652229 := by norm_num
    rw [hN]
    exact pr_538233276652229
  · refine ⟨2034443, by norm_num, ?_⟩
    rw [prod_22, a_k_22]
    have hN : 3217644767340672907899084554130 / 1295432255635602 + 1295432255635602 = 3779270953755667 := by norm_num
    rw [hN]
    exact pr_3779270953755667
  · refine ⟨3368585, by norm_num, ?_⟩
    rw [prod_23, a_k_23]
    have hN : 267064515689275851355624017992790 / 10030889354059462 + 10030889354059462 = 36655100454663007 := by norm_num
    rw [hN]
    exact pr_36655100454663007
  · refine ⟨850333, by norm_num, ?_⟩
    rw [prod_24, a_k_24]
    have hN : 23768741896345550770650537601358310 / 260095643183213530 + 260095643183213530 = 351480264645721657 := by norm_num
    rw [hN]
    exact pr_351480264645721657
  · refine ⟨11295325, by norm_num, ?_⟩
    rw [prod_25, a_k_25]
    have hN : 2305567963945518424753102147331756070 / 905255834376793130 + 905255834376793130 = 3452124770640257969 := by norm_num
    rw [hN]
    exact pr_3452124770640257969
  · refine ⟨32052677, by norm_num, ?_⟩
    rw [prod_26, a_k_26]
    have hN : 232862364358497360900063316880507363070 / 22389953614192405310 + 22389953614192405310 = 32790259410756986207 := by norm_num
    rw [hN]
    exact pr_32790259410756986207
  · refine ⟨36138143, by norm_num, ?_⟩
    rw [prod_27, a_k_27]
    have hN : 23984823528925228172706521638692258396210 / 195749394199673555010 + 195749394199673555010 = 318277607515417379131 := by norm_num
    rw [hN]
    exact pr_318277607515417379131
  · refine ⟨93994371, by norm_num, ?_⟩
    rw [prod_28, a_k_28]
    have hN : 2566376117594999414479597815340071648394470 / 1490590767756977250054 + 1490590767756977250054 = 3212308205640247382359 := by norm_num
    rw [hN]
    exact pr_3212308205640247382359
  · refine ⟨112108743, by norm_num, ?_⟩
    rw [prod_29, a_k_29]
    have hN : 279734996817854936178276161872067809674997230 / 14530095840692149759410 + 14530095840692149759410 = 33782205385244857485313 := by norm_num
    rw [hN]
    exact pr_33782205385244857485313
  · refine ⟨180020393, by norm_num, ?_⟩
    rw [prod_30, a_k_30]
    have hN : 31610054640417607788145206291543662493274686990 / 275843121753887089301354 + 275843121753887089301354 = 390437440580588699588789 := by norm_num
    rw [hN]
    exact pr_390437440580588699588789
  · refine ⟨658004811, by norm_num, ?_⟩
    rw [prod_31, a_k_31]
    have hN : 4014476939333036189094441199026045136645885247730 / 1585347823726105809866622 + 1585347823726105809866622 = 4117585153132880383808837 := by norm_num
    rw [hN]
    exact pr_4117585153132880383808837
  · refine ⟨1010029113, by norm_num, ?_⟩
    rw [prod_32, a_k_32]
    have hN : 525896479052627740771371797072411912900610967452630 / 16706189262757800648480638 + 16706189262757800648480638 = 48185329764594456285757523 := by norm_num
    rw [hN]
    exact pr_48185329764594456285757523
  · refine ⟨1288164127, by norm_num, ?_⟩
    rw [prod_33, a_k_33]
    have hN : 72047817630210000485677936198920432067383702541010310 / 392323993987769139353416590 + 392323993987769139353416590 = 575967662828620409357304499 := by norm_num
    rw [hN]
    exact pr_575967662828620409357304499
  · refine ⟨7270125385, by norm_num, ?_⟩
    rw [prod_34, a_k_34]
    have hN : 10014646650599190067509233131649940057366334653200433090 / 4395015106370408541809241034 + 4395015106370408541809241034 = 6673652701058840367815568919 := by norm_num
    rw [hN]
    exact pr_6673652701058840367815568919
  · refine ⟨6091606967, by norm_num, ?_⟩
    rw [prod_35, a_k_35]
    have hN : 1492182350939279320058875736615841068547583863326864530410 / 65557356936573883294192074510 + 65557356936573883294192074510 = 88318835139286532203159399601 := by norm_num
    rw [hN]
    exact pr_88318835139286532203159399601
  · refine ⟨7876473473, by norm_num, ?_⟩
    rw [prod_36, a_k_36]
    have hN : 225319534991831177328890236228992001350685163362356544091910 / 454465802967246555703214097818 + 454465802967246555703214097818 = 950255658927145925203154902313 := by norm_num
    rw [hN]
    exact pr_950255658927145925203154902313
  · refine ⟨11506082789, by norm_num, ?_⟩
    rw [prod_37, a_k_37]
    have hN : 35375166993717494840635767087951744212057570647889977422429870 / 3558460315428183158428361394910 + 3558460315428183158428361394910 = 13499604478352721586100293806967 := by norm_num
    rw [hN]
    exact pr_13499604478352721586100293806967
  · refine ⟨71688552281, by norm_num, ?_⟩
    rw [prod_38, a_k_38]
    have hN : 5766152219975951659023630035336134306565384015606066319856068810 / 127163172101105308819495627492402 + 127163172101105308819495627492402 = 172507685962330637343185985715807 := by norm_num
    rw [hN]
    exact pr_172507685962330637343185985715807
  · refine ⟨111427605597, by norm_num, ?_⟩
    rw [prod_39, a_k_39]
    have hN : 962947420735983927056946215901134429196419130606213075415963491270 / 1420472939560829954229651733512770 + 1420472939560829954229651733512770 = 2098379145245888640694778316954821 := by norm_num
    rw [hN]
    exact pr_2098379145245888640694778316954821
  · refine ⟨323269663079, by norm_num, ?_⟩
    rw [prod_40, a_k_40]
    have hN : 166589903787325219380851695350896256250980509594874862046961683989710 / 7988927812052280844665748678118430 + 7988927812052280844665748678118430 = 28841526271635786706980202135609927 := by norm_num
    rw [hN]
    exact pr_28841526271635786706980202135609927
