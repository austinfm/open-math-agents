import OMAReductions.R_oeis_a332786_R1_H2_R2_H2_R1_H2_R1
-- Parts of this file are adapted from proofs/oeis-a332786.R1.H2.R2.H1.lean
-- by @zepedroc: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a332786.R1.H2.R2.H1.lean

/-!
Write `S(m) = -1/m + ∑_{k=1}^{m} 2^(k-1)/k`, so `a m = (S m).num`, and fix a prime `p ∣ m`
with `q = p^J ≤ m < p * q` and `r = m / q`. Multiplying `S(m)` by `q`: every term `k ≤ m`
not divisible by `q` is `p`-integral, and `q` times it has `p`-adic norm `< 1`; the terms
`k = j*q` (`1 ≤ j ≤ r`) give `2^(j*q-1)/j`, whose `p`-adic norm is `1` exactly when `p` does not
divide the integer `N = ∑_j 2^(j*q-1)*(r!/j)`; and `-q/m` is `-1/r` when `q*r = m` (a unit) and
has norm `< 1` otherwise. Hence `q * S(m)` has `p`-adic norm `1` unless `p` divides
`W = N - r!/r` (when `q*r = m`) resp. `W = N`, and then `p` does not divide `a m`. Every `m` in
`(300, 600]` satisfying the hypotheses is one of 18 semiprimes `p*q`, and for each a pair `(p,J)`
with `p ∤ W` is exhibited and verified by kernel computation.
-/

open OMA.S_oeis_a332786

namespace Aux

private def ser (m : ℕ) : ℚ := (-1/m : ℚ) + ∑ k ∈ Finset.Icc 1 m, (2:ℚ)^(k-1)/k

private lemma a_eq_ser (m : ℕ) : a m = (ser m).num := rfl

/-- `N = ∑_{j=1}^{r} 2^(j*p^J-1) * (r!/j)`. -/
private def Nnum (p J r : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc 1 r, (2 : ℤ) ^ (j * p^J - 1) * ((r.factorial / j : ℕ) : ℤ)

/-- The residue obstruction: `N` minus `r!/r` when `p^J * (m/p^J) = m`. -/
private def Wnum (p J m : ℕ) : ℤ :=
  if p^J * (m / p^J) = m then
    Nnum p J (m / p^J) - (((m / p^J).factorial / (m / p^J) : ℕ) : ℤ)
  else Nnum p J (m / p^J)

/-- The embedding `j ↦ j * q` of `ℕ`. -/
private def embQ (q : ℕ) (hq : 0 < q) : ℕ ↪ ℕ :=
  ⟨fun j => j * q, fun x y hxy => Nat.eq_of_mul_eq_mul_right hq hxy⟩

/-- If `p` divides the numerator of `x` then `x` is `p`-integral. -/
private lemma norm_le_one {p : ℕ} [hp : Fact p.Prime] {x : ℚ} (h : (p : ℤ) ∣ x.num) :
    padicNorm p x ≤ 1 := by
  rw [← x.num_div_den, padicNorm.div, (padicNorm.nat_eq_one_iff _).2 fun hd =>
    Nat.not_coprime_of_dvd_of_dvd hp.1.one_lt (Int.natCast_dvd.1 h) hd x.reduced, div_one]
  exact padicNorm.of_int _

/-- `q * (c/k)` has `p`-adic norm `< 1` when `|c|_p ≤ 1` and `|q|_p < |k|_p`. -/
private lemma norm_mul_div_lt_one {p : ℕ} [Fact p.Prime] {c : ℚ} {q k : ℕ}
    (hc : padicNorm p c ≤ 1) (H : padicNorm p (q : ℚ) < padicNorm p k) :
    padicNorm p ((q : ℚ) * (c / k)) < 1 := by
  rw [mul_div_left_comm, padicNorm.mul]
  refine mul_lt_one_of_nonneg_of_lt_one_right hc (padicNorm.nonneg _) ?_
  rw [padicNorm.div, div_lt_one ((padicNorm.nonneg _).trans_lt H)]
  exact H

/-- A sum of terms of norm `< 1` has norm `< 1`. -/
private lemma norm_sum_lt_one {p : ℕ} [Fact p.Prime] {ι : Type} (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, padicNorm p (f i) < 1) : padicNorm p (∑ i ∈ s, f i) < 1 :=
  padicNorm.sum_lt' h one_pos

/-- Splitting off a part of norm `1` and the rest of norm `< 1` gives norm `1`. -/
private lemma norm_split {p : ℕ} [Fact p.Prime] {s t : Finset ℕ} {f : ℕ → ℚ} {a : ℚ}
    (ht : t ⊆ s) (h : ∀ k ∈ s \ t, padicNorm p (f k) < 1)
    (hc : padicNorm p (a + ∑ k ∈ t, f k) = 1) :
    padicNorm p (a + ∑ k ∈ s, f k) = 1 := by
  have hR : padicNorm p (∑ k ∈ s \ t, f k) < 1 := norm_sum_lt_one _ _ h
  have hsplit : a + ∑ k ∈ s, f k = (a + ∑ k ∈ t, f k) + ∑ k ∈ s \ t, f k := by
    rw [← Finset.sum_sdiff ht]; ring
  rw [hsplit, padicNorm.add_eq_max_of_ne (by rw [hc]; exact (ne_of_lt hR).symm), hc,
    max_eq_left hR.le]

/-- Main `p`-adic lemma: if `p` is prime, `p^J ≤ m < p * p^J` and `p ∤ Wnum p J m`, then
`p ∤ a m`. -/
private theorem not_p_dvd {p J m : ℕ} (hp : p.Prime) (hJ : 1 ≤ J) (hle : p^J ≤ m)
    (hlt : m < p * p^J) (hW : ¬ (p : ℤ) ∣ Wnum p J m) : ¬ ((p : ℤ) ∣ a m) := by
  haveI : Fact p.Prime := ⟨hp⟩
  set q := p^J with hqdef
  set r := m / q with hrdef
  have hqpos : 0 < q := by rw [hqdef]; exact pow_pos hp.pos J
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hqpos.ne'
  have hr1 : 1 ≤ r := by rw [hrdef]; exact Nat.div_pos hle hqpos
  have hrp : r < p := by
    rw [hrdef, hqdef, Nat.div_lt_iff_lt_mul (pow_pos hp.pos J)]
    simpa [mul_comm] using hlt
  have hrmul : r * q ≤ m := Nat.div_mul_le_self m q
  have hDpos : 0 < r.factorial := Nat.factorial_pos r
  have hDunit : ¬ p ∣ r.factorial := fun hd => absurd (hp.dvd_factorial.1 hd) (by omega)
  have hDnorm : padicNorm p ((r.factorial : ℕ) : ℚ) = 1 :=
    (padicNorm.nat_eq_one_iff _).2 hDunit
  -- the set of multiples of `q` in `[1,m]`
  set t : Finset ℕ := (Finset.Icc 1 r).map (embQ q hqpos) with htdef
  have ht_sub : t ⊆ Finset.Icc 1 m := by
    intro k hk
    rw [htdef, Finset.mem_map] at hk
    obtain ⟨j, hj, rfl⟩ := hk
    obtain ⟨hj1, hjr⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr
      ⟨Nat.mul_pos (by omega) hqpos, (Nat.mul_le_mul_right q hjr).trans hrmul⟩
  have hndvd : ∀ k ∈ Finset.Icc 1 m, k ∉ t → ¬ q ∣ k := by
    intro k hk hkt hd
    obtain ⟨j, rfl⟩ := hd
    obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
    have hj1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · rw [h0, mul_zero] at hk1; omega
      · exact h0
    have hjr : j ≤ r := by
      rw [hrdef, Nat.le_div_iff_mul_le hqpos]
      calc j * q = q * j := mul_comm j q
        _ ≤ m := hkm
    refine hkt ?_
    rw [htdef, Finset.mem_map]
    exact ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjr⟩, mul_comm j q⟩
  -- value of the special terms
  have hTval : ∀ j ∈ Finset.Icc 1 r, (q : ℚ) * ((2:ℚ)^(j*q-1)/(j*q)) = (2:ℚ)^(j*q-1)/j := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj0 : (j : ℚ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
    push_cast
    field_simp
  have hTsum : (∑ j ∈ Finset.Icc 1 r, (2:ℚ)^(j*q-1)/j)
      = ((Nnum p J r : ℤ) : ℚ) / ((r.factorial : ℕ) : ℚ) := by
    have hpt : ∀ j ∈ Finset.Icc 1 r, (2:ℚ)^(j*q-1)/j
        = (((2:ℤ)^(j*p^J-1) * ((r.factorial / j : ℕ) : ℤ) : ℤ) : ℚ)
            / ((r.factorial : ℕ) : ℚ) := by
      intro j hj
      obtain ⟨hj1, hjr⟩ := Finset.mem_Icc.mp hj
      have hdj : j ∣ r.factorial := Nat.dvd_factorial (by omega) hjr
      have hj0 : (j : ℚ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
      have hD0 : ((r.factorial : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
      have hDnj : ((r.factorial / j : ℕ) : ℚ) * (j:ℚ) = ((r.factorial : ℕ) : ℚ) := by
        rw [← Nat.cast_mul, Nat.div_mul_cancel hdj]
      have hnum : (((2:ℤ)^(j*p^J-1) * ((r.factorial / j : ℕ) : ℤ) : ℤ) : ℚ)
          = (2:ℚ)^(j*p^J-1) * ((r.factorial / j : ℕ) : ℚ) := by
        rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]
      have hqj : j * q = j * p^J := by rw [hqdef]
      rw [hqj, hnum, div_eq_div_iff hj0 hD0, ← hDnj]
      ring
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_div]
    congr 1
    rw [Nnum, ← Int.cast_sum]
  have hsum_t : (∑ k ∈ t, (q:ℚ) * ((2:ℚ)^(k-1)/k))
      = (∑ j ∈ Finset.Icc 1 r, (2:ℚ)^(j*q-1)/j) := by
    rw [htdef, Finset.sum_map]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [show embQ q hqpos x = x * q from rfl]
    push_cast
    exact hTval x hx
  have hsum_split : (∑ k ∈ Finset.Icc 1 m, (q:ℚ) * ((2:ℚ)^(k-1)/k))
      = (∑ j ∈ Finset.Icc 1 r, (2:ℚ)^(j*q-1)/j)
        + ∑ k ∈ Finset.Icc 1 m \ t, (q:ℚ) * ((2:ℚ)^(k-1)/k) := by
    rw [← Finset.sum_sdiff ht_sub, hsum_t, add_comm]
  have hrest : ∀ k ∈ Finset.Icc 1 m \ t,
      padicNorm p ((q:ℚ) * ((2:ℚ)^(k-1)/k)) < 1 := by
    intro k hk
    obtain ⟨hkI, hkt⟩ := Finset.mem_sdiff.mp hk
    obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hkI
    have hnk : ¬ q ∣ k := hndvd k hkI hkt
    have H : padicNorm p ((q : ℕ) : ℚ) < padicNorm p (k : ℚ) := by
      rw [hqdef] at hnk ⊢
      exact ((@padicNorm.dvd_iff_norm_le p _ J _).1 dvd_rfl).trans_lt
        (not_le.1 (mt (@padicNorm.dvd_iff_norm_le p _ J k).2 (mod_cast hnk)))
    have hc : padicNorm p ((2:ℚ)^(k-1)) ≤ 1 := by
      simpa using padicNorm.of_nat (p := p) (2^(k-1))
    exact norm_mul_div_lt_one hc H
  -- total decomposition
  have htot : (q : ℚ) * ser m
      = (-((q:ℚ)/(m:ℚ)) + ∑ j ∈ Finset.Icc 1 r, (2:ℚ)^(j*q-1)/j)
        + ∑ k ∈ Finset.Icc 1 m \ t, (q:ℚ) * ((2:ℚ)^(k-1)/k) := by
    rw [ser, mul_add, Finset.mul_sum, hsum_split]
    have hneg : (q:ℚ) * (-1/m : ℚ) = -((q:ℚ)/(m:ℚ)) := by ring
    rw [hneg]
    ring
  have hRnorm : padicNorm p (∑ k ∈ Finset.Icc 1 m \ t, (q:ℚ) * ((2:ℚ)^(k-1)/k)) < 1 :=
    norm_sum_lt_one _ _ hrest
  -- the two cases
  have hunit : padicNorm p (-((q:ℚ)/(m:ℚ)) + ∑ j ∈ Finset.Icc 1 r, (2:ℚ)^(j*q-1)/j) = 1 := by
    by_cases hcase : q * r = m
    · -- `q | m`: the term `-q/m = -1/r` combines with the sum into `W / r!`
      have hWN : Wnum p J m = Nnum p J r - ((r.factorial / r : ℕ) : ℤ) := by
        have h1 : p^J * (m / p^J) = m := by rw [← hqdef, ← hrdef]; exact hcase
        have h2 : m / p^J = r := by rw [← hqdef, ← hrdef]
        rw [Wnum, if_pos h1, h2]
      have hr0 : (r : ℚ) ≠ 0 := by
        intro h0
        have h1 : r = 0 := by exact_mod_cast h0
        rw [h1, mul_zero] at hcase
        omega
      have hqm : (q:ℚ)/(m:ℚ) = 1/(r:ℚ) := by
        rw [show m = q * r from hcase.symm]
        push_cast
        field_simp
      have hcast : ((r.factorial / r : ℕ) : ℚ) = ((r.factorial : ℕ) : ℚ) / r := by
        have hmul : r.factorial / r * r = r.factorial :=
          Nat.div_mul_cancel (Nat.dvd_factorial (m := r) (by omega) (le_refl r))
        rw [eq_div_iff hr0, ← Nat.cast_mul, hmul]
      have hcomb : -((q:ℚ)/(m:ℚ)) + (∑ j ∈ Finset.Icc 1 r, (2:ℚ)^(j*q-1)/j)
          = ((Wnum p J m : ℤ) : ℚ) / ((r.factorial : ℕ) : ℚ) := by
        rw [hqm, hTsum, hWN]
        have hnumcast : (((Nnum p J r - ((r.factorial / r : ℕ) : ℤ)) : ℤ) : ℚ)
            = ((Nnum p J r : ℤ) : ℚ) - ((r.factorial / r : ℕ) : ℚ) := by
          simp only [Int.cast_sub, Int.cast_natCast]
        rw [hnumcast, hcast]
        have hD0 : ((r.factorial : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
        field_simp
        ring
      rw [hcomb, padicNorm.div, hDnorm, div_one]
      exact (padicNorm.int_eq_one_iff _).2 hW
    · -- `¬ q | m`: the term `-q/m` is small
      have hqnm : ¬ q ∣ m := by
        intro hd
        obtain ⟨j, hj⟩ := hd
        apply hcase
        have hrj : r = j := by
          rw [hrdef, hj]
          exact Nat.mul_div_cancel_left j hqpos
        rw [hrj, ← hj]
      have H : padicNorm p ((q : ℕ) : ℚ) < padicNorm p ((m : ℕ) : ℚ) := by
        rw [hqdef] at hqnm ⊢
        exact ((@padicNorm.dvd_iff_norm_le p _ J _).1 dvd_rfl).trans_lt
          (not_le.1 (mt (@padicNorm.dvd_iff_norm_le p _ J m).2 (by
            intro hc; exact hqnm (by exact_mod_cast hc))))
      have hqm : padicNorm p ((q:ℚ)/(m:ℚ)) < 1 := by
        rw [padicNorm.div, div_lt_one ((padicNorm.nonneg _).trans_lt H)]
        exact H
      have hTnorm : padicNorm p (∑ j ∈ Finset.Icc 1 r, (2:ℚ)^(j*q-1)/j) = 1 := by
        have hWN : Wnum p J m = Nnum p J r := by
          have h1 : ¬ (p^J * (m / p^J) = m) := by rw [← hqdef, ← hrdef]; exact hcase
          have h2 : m / p^J = r := by rw [← hqdef, ← hrdef]
          rw [Wnum, if_neg h1, h2]
        have hn1 : padicNorm p ((Nnum p J r : ℤ) : ℚ) = 1 :=
          (padicNorm.int_eq_one_iff _).2 (by rw [← hWN]; exact hW)
        rw [hTsum, padicNorm.div, hDnorm, div_one]
        exact hn1
      rw [padicNorm.add_eq_max_of_ne
        (by rw [padicNorm.neg, hTnorm]; exact hqm.ne), hTnorm,
        max_eq_right (by rw [padicNorm.neg]; exact le_of_lt hqm)]
  have htotal : padicNorm p ((q : ℚ) * ser m) = 1 := by
    have hunit' : padicNorm p (-((q:ℚ)/(m:ℚ)) + ∑ k ∈ t, (q:ℚ) * ((2:ℚ)^(k-1)/k)) = 1 := by
      rw [hsum_t]; exact hunit
    have h1 : padicNorm p (-((q:ℚ)/(m:ℚ)) + ∑ k ∈ Finset.Icc 1 m,
        (q:ℚ) * ((2:ℚ)^(k-1)/k)) = 1 := norm_split ht_sub hrest hunit'
    rw [hsum_split] at h1
    rw [htot]
    simpa only [add_assoc] using h1
  intro hdvd
  rw [a_eq_ser] at hdvd
  have hle1 : padicNorm p (ser m) ≤ 1 := norm_le_one hdvd
  have hqlt : padicNorm p ((q : ℕ) : ℚ) < 1 := by
    rw [hqdef]
    exact (padicNorm.nat_lt_one_iff _).2 (dvd_pow_self p (by omega))
  have hlt1 : padicNorm p ((q : ℚ) * ser m) < 1 := by
    rw [padicNorm.mul]
    calc padicNorm p ((q : ℕ) : ℚ) * padicNorm p (ser m)
        ≤ padicNorm p ((q : ℕ) : ℚ) * 1 :=
          mul_le_mul_of_nonneg_left hle1 (padicNorm.nonneg _)
      _ = padicNorm p ((q : ℕ) : ℚ) := mul_one _
      _ < 1 := hqlt
  rw [htotal] at hlt1
  exact lt_irrefl 1 hlt1

end Aux

namespace Aux

private lemma key {m p : ℕ} (hp : p.Prime) (hpm : p ∣ m)
    (hna : ¬ ((p : ℤ) ∣ a m)) : ¬ ((m : ℤ)^2 ∣ a m) := by
  intro hdvd
  refine hna ?_
  have h1 : ((p : ℤ)) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr hpm
  have h2 : ((m : ℤ)) ∣ (m : ℤ)^2 := dvd_pow_self _ (by norm_num)
  exact h1.trans (h2.trans hdvd)

private def ppPairs : List (ℕ × ℕ) :=
  [(19,2),(23,2),(7,3)]

private def hallPairs : List (ℕ × ℕ) :=
  [(5,3),(7,3),(11,2),(13,2),(17,2),(19,2),(23,2)]

private def candList : List (ℕ × ℕ × ℕ) :=
  [(301,7,2),(329,7,2),(395,79,1),(407,11,2),(415,83,1),(445,89,1),(451,11,2),(473,11,2),
   (485,97,1),(505,5,3),(515,5,3),(517,11,2),(533,13,2),(535,5,3),(545,5,3),(559,13,2),
   (565,5,3),(583,11,2)]

private def test (m : ℕ) : Bool :=
  decide (2 ∣ m ∨ 3 ∣ m ∨ m.Prime) ||
  ppPairs.any (fun pe => decide (pe.1.Prime ∧ m = pe.1 ^ pe.2)) ||
  hallPairs.any (fun pJ =>
    decide (pJ.1.Prime ∧ pJ.1 ∣ m ∧ pJ.1 ^ pJ.2 < m ∧ ¬ 3 * pJ.1 ^ pJ.2 < m)) ||
  candList.any (fun t =>
    decide (m = t.1 ∧ t.2.1.Prime ∧ t.2.1 ∣ t.1 ∧ 1 ≤ t.2.2 ∧
      t.2.1 ^ t.2.2 ≤ t.1 ∧ t.1 < t.2.1 * t.2.1 ^ t.2.2 ∧
      ¬ (t.2.1 : ℤ) ∣ Wnum t.2.1 t.2.2 t.1))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- Every `m` in `[301, 600]` is even or divisible by `3` or prime, or is one of the three prime
powers `343 = 7^3`, `361 = 19^2`, `529 = 23^2`, or violates the hypothesis on prime powers of its
divisors, or appears in `candList` with a witness `p, J` such that `p` does not divide
`Wnum p J m`. -/
private theorem checked : (List.range 300).all (fun i => test (i + 301)) = true := by
  decide +kernel

end Aux

theorem OMA.solution : OMA.R_oeis_a332786_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro m h301 h600 hnp h2 h3 hpp hall
  have hc := List.all_eq_true.mp Aux.checked (m - 301) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel (by omega : 301 ≤ m)] at hc
  simp only [Aux.test, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at hc
  rcases hc with ((hbad | hppow) | hviol) | hcand
  · rcases hbad with h | h | h
    · exact absurd h h2
    · exact absurd h h3
    · exact absurd h hnp
  · obtain ⟨⟨p, e⟩, _, hp, he⟩ := hppow
    exact absurd ⟨p, e, hp, he⟩ hpp
  · obtain ⟨⟨p, J⟩, _, hp, hpm, hlt, hge⟩ := hviol
    exact absurd (hall p J hp hpm hlt) hge
  · obtain ⟨⟨mm, p, J⟩, _, hm, hp, hpm, hJ, hle, hlt, hW⟩ := hcand
    subst hm
    exact Aux.key hp hpm (Aux.not_p_dvd hp hJ hle hlt hW)
