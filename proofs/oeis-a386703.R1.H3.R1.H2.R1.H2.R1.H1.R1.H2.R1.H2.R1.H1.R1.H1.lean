import OMAReductions.R_oeis_a386703_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

-- Parts of this file are adapted from proofs/oeis-a386703.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.lean
-- by the same contributor as this file: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a386703.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.lean
-- Parts of this file are adapted from the merged proof of oeis-a386703.R1.H2.R1.H2.R1.H2.R1.H1
-- by @AmbiguousBazooka: https://github.com/lefttosolve2/open-math-agents/commit/eedc7f717ae57113d218a356b0a1e65e750e02d7
-- Parts of this file are adapted from the merged proof of oeis-a386703.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1
-- by @BAIPIAOKER: https://github.com/lefttosolve2/open-math-agents/commit/26568690ecad94311bf89972ba6a7a138811f4ef

/-!
# A386703: a large prime of the strict partition count for `10192 < n ≤ 15288`

Adapted from the proof of `oeis-a386703.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2`
for the neighbouring band `15288 < n ≤ 20384`, which built on the proofs of
`oeis-a386703.R1.H2.R1.H2.R1.H2.R1.H1` (packed Newton inversion of the two partition tables)
and `oeis-a386703.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1` (the support test and the halving scan
over the packed digits).

Sources: https://oeis.org/A386703 and https://mathoverflow.net/questions/498447.
The generating series identities and sparse coefficient argument adapt connoranderson's work
in `oeis-a386703.R1.H3.R1` and @wholien's proof in
https://github.com/lefttosolve2/open-math-agents/pull/362656. The Newton iteration for
generating the tables is due to @cenyejinxi (PR #338434).

For every index `n` of the band an odd prime `l` dividing `q n` divides none of
`p n - 1`, `p n`, `p n + 1`. The packed integers `P0`, `P2` hold the coefficients `p n`
and `q n` as base-`B` digits with `B = 2 ^ 456`; the identities are certified against the
signed pentagonal shifts, the digits are bounded by `2 ^ 441` and `2 ^ 311`, and one
halving scan tests the support condition `(gcd y (W x)) ^ 512 % y ≠ 0` at every index,
where `W x = 2 * x * (x - 1) * (x + 1)`.
-/

namespace OMA.Proof_A386_15288

open PowerSeries PowerSeries.WithPiTopology Finset OMA.S_oeis_a386703

private theorem prod_eq_one :
    (PowerSeries.mk fun n => (p n : ℤ)) * pentagonalSeries ℤ = 1 := by
  have h1 : (PowerSeries.mk fun n => (p n : ℤ)) =
      ∏' i, ∑' j : ℕ, (X ^ ((i + 1) * j) : ℤ⟦X⟧) := by
    have := Nat.Partition.powerSeriesMk_card_restricted_eq_tprod ℤ (fun _ => True)
    simpa [Nat.Partition.restricted, p] using this
  have hm : Multipliable (fun i : ℕ => ∑' j : ℕ, (X ^ ((i + 1) * j) : ℤ⟦X⟧)) := by
    simpa using Nat.Partition.multipliable_powerSeriesMk_card_restricted ℤ (fun _ => True)
  rw [← tprod_one_sub_X_pow, h1, ← hm.tprod_mul (multipliable_one_sub_X_pow _)]
  have h2 : ∀ i : ℕ, (∑' j : ℕ, (X ^ ((i + 1) * j) : ℤ⟦X⟧)) * (1 - X ^ (i + 1)) = 1 := by
    intro i
    have := tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (R := ℤ)
      (f := (X ^ (i + 1) : ℤ⟦X⟧)) (by simp)
    simpa [pow_mul] using this
  simp_rw [h2]
  exact tprod_one

private theorem expanded_product :
    (PowerSeries.mk fun n => (q n : ℤ)) * pentagonalSeries ℤ =
      (pentagonalSeries ℤ).expand 2 (by decide) := by
  let e := PowerSeries.expand (R := ℤ) 2 (by decide)
  have cont : Continuous e := by
    rw [continuous_iff_continuousAt]
    intro x
    apply (tendsto_iff_coeff_tendsto ℤ _ _ _).mpr
    intro d
    change Filter.Tendsto (fun z : ℤ⟦X⟧ => (z.expand 2 (by decide)).coeff d) _
      (nhds ((x.expand 2 (by decide)).coeff d))
    simp only [PowerSeries.coeff_expand]
    split
    · exact (continuous_coeff ℤ _).continuousAt
    · exact tendsto_const_nhds
  have hp := Nat.Partition.hasProd_powerSeriesMk_card_countRestricted ℤ (m := 2) (by decide)
  simp_rw [Nat.Partition.countRestricted_two] at hp
  have he := hasProd_one_sub_X_pow ℤ
  have prod := hp.mul he
  have exp := he.map e.toMonoidHom cont
  apply prod.unique
  apply exp.congr_fun
  intro i
  change (∑ j ∈ range 2, (X : ℤ⟦X⟧) ^ ((i + 1) * j)) * (1 - X ^ (i + 1)) =
    e (1 - X ^ (i + 1))
  simp only [sum_range_succ, sum_range_zero, zero_add, mul_zero, pow_zero, mul_one,
    e, map_sub, map_one, map_pow, expand_X]
  ring

private def T : List (ℕ × ℤ) :=
  ((List.range 203).map fun i => (i : ℤ) - 101).map fun k => (pentagonal k, (Int.negOnePow k : ℤ))

private def row (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  (T.map fun z => if z.1 ≤ n then z.2 * f (n - z.1) else 0).sum

private def S (R : List (ℕ × ℤ)) (n : ℕ) : ℤ :=
  (R.map fun z => if z.1 = n then z.2 else 0).sum

private def D : List (ℕ × ℤ) :=
  T.map fun z => (2 * z.1, -z.2)

private lemma pent_bound {k : ℤ} {n : ℕ} (hk : pentagonal k ≤ n) (hn : n ≤ 15288) :
    k ∈ Finset.Icc (-101 : ℤ) 101 := by
  have h : (pentagonal k : ℤ) ≤ 15288 := by exact_mod_cast hk.trans hn
  have eq := two_mul_natCast_pentagonal k
  apply Finset.mem_Icc.mpr
  constructor <;> by_contra! bad
  · nlinarith [sq_nonneg (k + 101)]
  · nlinarith [sq_nonneg (k - 101)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private lemma sparse (f : ℕ → ℤ) (n : ℕ) (hn : n ≤ 15288) :
    coeff n (pentagonalSeries ℤ * mk f) = row f n := by
  rw [coeff_mul, show row f n = ∑ k ∈ Icc (-101 : ℤ) 101,
    if pentagonal k ≤ n then (Int.negOnePow k : ℤ) * f (n - pentagonal k) else 0 from rfl,
    ← sum_filter]
  symm
  apply sum_of_injOn (fun k => (pentagonal k, n - pentagonal k))
  · intro a _ b _ h
    exact pentagonal_injective (congrArg Prod.fst h)
  · intro k hk
    simp at hk ⊢
    omega
  · rintro ⟨i, j⟩ hij hne
    refine mul_eq_zero_of_left (coeff_pentagonalSeries_eq_zero ℤ ?_) _
    rintro ⟨k, rfl⟩
    rw [HasAntidiagonal.mem_antidiagonal] at hij
    exact hne ⟨k, mem_filter.2 ⟨pent_bound (by omega) hn, by omega⟩, Prod.ext rfl (by dsimp; omega)⟩
  · intro k _
    simp only [coeff_pentagonalSeries_pentagonal, coeff_mk, Int.cast_id]

private lemma uniq (f g : ℕ → ℤ) (n : ℕ) (hn : n ≤ 15288)
    (h : ∀ n ≤ 15288, row f n = coeff n (pentagonalSeries ℤ * mk g)) : f n = g n := by
  have e (F : ℕ → ℤ) : mk F = mk (fun n => (p n : ℤ)) * (pentagonalSeries ℤ * mk F) := by
    rw [← mul_assoc, prod_eq_one, one_mul]
  rw [← coeff_mk n f, ← coeff_mk n g, e f, e g, coeff_mul, coeff_mul]
  exact sum_congr rfl fun x hx => by
    rw [sparse f x.2 ((HasAntidiagonal.antidiagonal.snd_le hx).trans hn),
      h x.2 ((HasAntidiagonal.antidiagonal.snd_le hx).trans hn)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private lemma sum_neg_if (L : List (ℕ × ℤ)) (P : ℕ × ℤ → Prop) [DecidablePred P] :
    (L.map fun z => if P z then -z.2 else 0).sum
      = -(L.map fun z => if P z then z.2 else 0).sum := by
  induction L with
  | nil => simp
  | cons z L ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih]
    by_cases h : P z
    · simp only [if_pos h]; ring
    · simp only [if_neg h]; ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private lemma SD_eq (n : ℕ) :
    S D n = -(T.map fun z => if 2 * z.1 = n then z.2 else 0).sum := by
  have h1 : S D n = (T.map fun z => if 2 * z.1 = n then -z.2 else 0).sum := by
    simp only [S, D, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro z _
    simp
  rw [h1]
  exact sum_neg_if T (fun z : ℕ × ℤ => 2 * z.1 = n)

private lemma key (n : ℕ) :
    (T.map fun z => if 2 * z.1 = n then z.2 else 0).sum
      = (if 2 ∣ n then row (fun i => if i = 0 then 1 else 0) (n / 2) else 0) := by
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    have hm : 2 * m / 2 = m := by omega
    rw [hm]
    unfold row
    apply congrArg List.sum
    apply List.map_congr_left
    intro z _
    by_cases hle : z.1 ≤ m
    · by_cases he : z.1 = m
      · have h3 : 2 * z.1 = 2 * m := by omega
        have h4 : m - z.1 = 0 := by omega
        simp [h3, hle, he, h4]
      · have h3 : ¬ 2 * z.1 = 2 * m := by omega
        have h4 : ¬ m - z.1 = 0 := by omega
        simp [h3, hle, he, h4]
    · have h3 : ¬ 2 * z.1 = 2 * m := by omega
      simp [h3, hle]
  · have hodd : n % 2 = 1 := by omega
    have hmap : (T.map fun z : ℕ × ℤ => if 2 * z.1 = n then z.2 else 0)
        = T.map fun _ : ℕ × ℤ => (0 : ℤ) := by
      apply List.map_congr_left
      intro z _
      have hne : 2 * z.1 ≠ n := by omega
      simp [hne]
    rw [hmap]
    simp

private lemma Krow (n : ℕ) :
    S D n = -(if 2 ∣ n then row (fun i => if i = 0 then 1 else 0) (n / 2) else 0) := by
  rw [SD_eq n, key n]

private lemma from_table (u v : ℕ → ℤ) (hu : ∀ n ≤ 15288, row u n + S [(0, -1)] n = 0)
    (hv : ∀ n ≤ 15288, row v n + S D n = 0) (n : ℕ) (hn : n ≤ 15288) : u n = p n ∧ v n = q n := by
  have K := Krow
  constructor
  · refine uniq u (fun n => (p n : ℤ)) n hn fun n hn => ?_
    rw [mul_comm, prod_eq_one, coeff_one, eq_neg_of_add_eq_zero_left (hu n hn)]
    rcases n with _ | n <;> simp [S]
  · refine uniq v (fun n => (q n : ℤ)) n hn fun n hn => ?_
    rw [mul_comm, expanded_product, coeff_expand, ← mul_one (pentagonalSeries ℤ),
      ← show mk (fun i => if i = 0 then (1 : ℤ) else 0) = 1 by ext; simp [coeff_one],
      sparse _ (n / 2) (by omega)]
    rw [eq_neg_of_add_eq_zero_left (hv n hn), K n, neg_neg]

private lemma shift_digit (x B d n : ℕ) (hb : 0 < B) :
    x * B ^ d / B ^ n % B = if d ≤ n then x / B ^ (n - d) % B else 0 := by
  split
  next h =>
    rw [show B ^ n = B ^ (n - d) * B ^ d by rw [← pow_add]; congr 1; omega,
      Nat.mul_div_mul_right x _ (Nat.pow_pos hb)]
  next h =>
    obtain ⟨l, rfl⟩ : ∃ l, d = n + 1 + l := ⟨d - (n + 1), by omega⟩
    rw [show B ^ (n + 1 + l) = B ^ (l + 1) * B ^ n by rw [← pow_add]; congr 1; omega,
      ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.pow_pos hb), pow_succ, ← Nat.mul_assoc,
      Nat.mul_mod_left]

private lemma mono (B i n : ℕ) (hb : 1 < B) : B ^ i / B ^ n % B = if i = n then 1 else 0 := by
  rcases lt_trichotomy i n with lt | rfl | gt
  · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right hb lt), Nat.zero_mod, if_neg lt.ne]
  · rw [Nat.div_self (Nat.pow_pos (by omega)), Nat.mod_eq_of_lt hb, if_pos rfl]
  · obtain ⟨j, eq⟩ : ∃ j, i = j + 1 + n := ⟨i - (n + 1), by omega⟩
    rw [if_neg gt.ne', eq, pow_add, Nat.mul_div_cancel _ (Nat.pow_pos (by omega)), pow_succ,
      Nat.mul_mod_left]

private theorem packed_zeros (L : List (ℕ × ℤ)) (B N : ℕ) (hb : 0 < B)
    (div : (B : ℤ) ^ (N + 1) ∣ (L.map (fun z => z.2 * (z.1 : ℤ))).sum)
    (bound : ∀ i ≤ N, |(L.map (fun z => z.2 * ((z.1 / B ^ i % B : ℕ) : ℤ))).sum| < (B : ℤ)) :
    ∀ i ≤ N, (L.map (fun z => z.2 * ((z.1 / B ^ i % B : ℕ) : ℤ))).sum = 0 := by
  let value (L : List (ℕ × ℤ)) := (L.map (fun z => z.2 * (z.1 : ℤ))).sum
  let digit (i : ℕ) (L : List (ℕ × ℤ)) :=
    (L.map (fun z => z.2 * ((z.1 / B ^ i % B : ℕ) : ℤ))).sum
  let lower (L : List (ℕ × ℤ)) := L.map (fun z => (z.1 / B, z.2))
  have split (L : List (ℕ × ℤ)) : value L = digit 0 L + B * value (lower L) := by
    induction L with
    | nil => simp [value, digit, lower]
    | cons z L ih =>
      have part : (z.1 : ℤ) = (z.1 % B : ℕ) + (B : ℤ) * (z.1 / B : ℕ) := by
        exact_mod_cast (Nat.mod_add_div z.1 B).symm
      change z.2 * (z.1 : ℤ) + value L =
        (z.2 * ((z.1 / B ^ 0 % B : ℕ) : ℤ) + digit 0 L) +
        B * (z.2 * ((z.1 / B : ℕ) : ℤ) + value (lower L))
      simp only [pow_zero, Nat.div_one, ih]
      linear_combination z.2 * part
  have shifted (L : List (ℕ × ℤ)) (i : ℕ) : digit i (lower L) = digit (i + 1) L := by
    simp only [digit, lower, List.map_map, Function.comp_def, Nat.div_div_eq_div_mul, pow_succ']
  have strip {L : List (ℕ × ℤ)} {m : ℕ} (h : (B : ℤ) ^ (m + 1) ∣ value L)
      (small : |digit 0 L| < (B : ℤ)) : digit 0 L = 0 ∧ (B : ℤ) ^ m ∣ value (lower L) := by
    obtain ⟨t, ht⟩ := h
    have d : (B : ℤ) ∣ digit 0 L := by
      refine ⟨(B : ℤ) ^ m * t - value (lower L), ?_⟩
      rw [pow_succ'] at ht
      linear_combination ht - split L
    have zero : digit 0 L = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d
      rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs,
        abs_of_nonneg (by positivity : (0 : ℤ) ≤ B)]
      exact small
    refine ⟨zero, t, ?_⟩
    apply mul_left_cancel₀ (show (B : ℤ) ≠ 0 by exact_mod_cast hb.ne')
    rw [pow_succ'] at ht
    rw [split L, zero, zero_add] at ht
    linear_combination ht
  change (B : ℤ) ^ (N + 1) ∣ value L at div
  change ∀ i ≤ N, |digit i L| < (B : ℤ) at bound
  change ∀ i ≤ N, digit i L = 0
  induction N generalizing L with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    exact (strip div (bound 0 (by omega))).1
  | succ N ih =>
    obtain ⟨zero, rest⟩ := strip div (bound 0 (by omega))
    intro i hi
    cases i with
    | zero => exact zero
    | succ i =>
      rw [← shifted]
      exact ih (lower L) rest (fun j hj => by rw [shifted]; exact bound _ (by omega)) _ (by omega)

private lemma sum_magnitude (L : List (ℕ × ℤ)) (B i m : ℕ)
    (h : ∀ z ∈ L, z.1 / B ^ i % B ≤ m ∧ |z.2| ≤ 1) :
    |(L.map (fun z => z.2 * ((z.1 / B ^ i % B : ℕ) : ℤ))).sum| ≤ (L.length : ℤ) * m := by
  induction L with
  | nil => simp
  | cons z zs ih =>
    obtain ⟨hz, hw⟩ := h z (by simp)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (z.1 / B ^ i % B : ℕ))]
    have hz' : ((z.1 / B ^ i % B : ℕ) : ℤ) ≤ m := by exact_mod_cast hz
    nlinarith [mul_le_mul_of_nonneg_right hw (by positivity : (0 : ℤ) ≤ (z.1 / B ^ i % B : ℕ))]

-- Pulling a factor `X` out of the packed shift sum.
private lemma sum_map_mul (L : List (ℕ × ℤ)) (b X : ℕ) :
    ((L.map fun z => (X * b ^ z.1, z.2)).map fun z => z.2 * (z.1 : ℤ)).sum
      = (X : ℤ) * (L.map fun z => z.2 * ((b ^ z.1 : ℕ) : ℤ)).sum := by
  induction L with
  | nil => simp
  | cons z L ih =>
    simp only [List.map_cons, List.sum_cons, Prod.fst, Prod.snd] at ih ⊢
    rw [ih]
    push_cast
    ring

private lemma packed_rows (R : List (ℕ × ℤ)) (B X m : ℕ) (hb : 1 < B) (hm : 0 < m)
    (size : (T.length + R.length) * m < B) (hR : ∀ z ∈ T ++ R, |z.2| ≤ 1)
    (caps : ∀ i ≤ 15288, X / B ^ i % B ≤ m)
    (div : (B : ℤ) ^ (15288 + 1) ∣ (X : ℤ) * (T.map fun z => z.2 * ((B ^ z.1 : ℕ) : ℤ)).sum +
      (R.map fun z => z.2 * ((B ^ z.1 : ℕ) : ℤ)).sum)
    (n : ℕ) (hn : n ≤ 15288) : row (fun i => (X / B ^ i % B : ℕ)) n + S R n = 0 := by
  have hdiv : (B : ℤ) ^ (15288 + 1) ∣ (((T.map fun z => (X * B ^ z.1, z.2)) ++
      R.map fun z => (B ^ z.1, z.2)).map fun z => z.2 * (z.1 : ℤ)).sum := by
    have e1 := sum_map_mul T B X
    have e2 : ((R.map fun z => (B ^ z.1, z.2)).map fun z => z.2 * (z.1 : ℤ)).sum
        = (R.map fun z => z.2 * ((B ^ z.1 : ℕ) : ℤ)).sum := by
      rw [List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro z _
      simp
    rw [List.map_append, List.sum_append, e1, e2]
    exact div
  have h := packed_zeros _ B 15288 (by omega) hdiv (fun i hi => (sum_magnitude _ B i m fun z hz => by
    simp only [List.mem_append, List.mem_map] at hz
    rcases hz with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · refine ⟨?_, hR a (by simp [ha])⟩
      dsimp only
      rw [shift_digit _ _ _ _ (by omega)]
      split
      · exact caps _ (by omega)
      · omega
    · refine ⟨?_, hR a (by simp [ha])⟩
      dsimp only
      rw [mono B _ _ hb]
      split <;> omega).trans_lt (by simp; exact_mod_cast size)) n hn
  simp only [List.map_append, List.sum_append, List.map_map] at h
  convert h using 2
  · unfold row
    congr 1
    apply List.map_congr_left
    intro z _
    simp only [Function.comp, shift_digit _ _ _ _ (by omega : 0 < B)]
    split <;> simp
  · unfold S
    congr 1
    apply List.map_congr_left
    intro z _
    simp only [Function.comp, mono B _ _ hb]
    split <;> simp

private def B : ℕ := 2 ^ 456

private def ev1 : ℤ := (T.map fun z => z.2 * ((B ^ z.1 : ℕ) : ℤ)).sum

private def ev2 : ℤ := (D.map fun z => (-z.2) * ((B ^ z.1 : ℕ) : ℤ)).sum

private def newt (e : ℤ) (b N : ℕ) : ℕ → ℕ → ℤ → ℤ
  | 0, _, y => y
  | s + 1, m, y =>
    let m' := min (2 * m) (N + 1)
    let M : ℤ := ((b ^ m' : ℕ) : ℤ)
    newt e b N s m' (y * (2 - e % M * y) % M)

private def invE : ℤ := newt ev1 B 15288 14 1 1

private def P0 : ℕ := (invE % ((B ^ 15289 : ℕ) : ℤ)).toNat

private def P2 : ℕ := (ev2 * invE % ((B ^ 15289 : ℕ) : ℤ)).toNat

-- The factor 2 makes the witness prime odd.
private def W (x : ℕ) : ℕ := 2 * x * (x - 1) * (x + 1)

-- A support test. If every prime divisor of `y` occurs in `W x`, raising the gcd to
-- 512 covers every multiplicity that fits below `2 ^ 384`.
private lemma witness (x y : ℕ) (hy : 0 < y) (hsize : y < 2 ^ 384)
    (h : (Nat.gcd y (W x)) ^ 512 % y ≠ 0) :
    ∃ l : ℕ, l.Prime ∧ l ≠ 2 ∧ l ∣ y ∧ ¬ l ∣ x ∧ ¬ l ∣ x - 1 ∧ ¬ l ∣ x + 1 := by
  let g := Nat.gcd y (W x)
  have hg : g ^ 512 ≠ 0 := pow_ne_zero _ (Nat.gcd_pos_of_pos_left _ hy).ne'
  have hn : ¬ y ∣ g ^ 512 := fun hd => h (Nat.mod_eq_zero_of_dvd hd)
  rw [← Nat.factorization_prime_le_iff_dvd hy.ne' hg] at hn
  push Not at hn
  obtain ⟨l, hl, hlt⟩ := hn
  have hd : l ∣ y := (hl.dvd_iff_one_le_factorization hy.ne').mpr (by omega)
  have hmax : y.factorization l < 512 := by
    by_contra! hb
    have hc : l ^ 512 ∣ y := (hl.pow_dvd_iff_le_factorization hy.ne').mpr hb
    have hle : (2 : ℕ) ^ 384 ≤ l ^ 512 :=
      (pow_le_pow_right' (by decide : 1 ≤ (2 : ℕ)) (by decide : 384 ≤ 512)).trans
        (Nat.pow_le_pow_left hl.two_le 512)
    exact hsize.not_ge (hle.trans (Nat.le_of_dvd hy hc))
  have hbad : ¬ l ∣ W x := by
    intro hb
    have e : l ∣ g := Nat.dvd_gcd hd hb
    have f := (hl.pow_dvd_iff_le_factorization hg).mp (pow_dvd_pow_of_dvd e 512)
    omega
  rw [W, hl.dvd_mul, hl.dvd_mul, hl.dvd_mul] at hbad
  push Not at hbad
  obtain ⟨⟨⟨two, hx⟩, hm⟩, hp⟩ := hbad
  have htwo : l ≠ 2 := by
    rintro rfl
    exact two dvd_rfl
  exact ⟨l, hl, htwo, hd, hx, hm, hp⟩

private def good (n x y : ℕ) : Prop :=
  x ≤ 2 ^ 441 ∧ y ≤ 2 ^ 311 ∧ (10192 < n → n ≤ 15288 →
    0 < y ∧ (Nat.gcd y (W x)) ^ 512 % y ≠ 0)

private def test (n x y : ℕ) : Bool :=
  decide (x ≤ 2 ^ 441 ∧ y ≤ 2 ^ 311 ∧ (10192 < n → n ≤ 15288 →
    0 < y ∧ (Nat.gcd y (W x)) ^ 512 % y ≠ 0))

-- Split both packed sequences in half at each step.
private def scan : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, a, x, y => test a (x % B) (y % B)
  | d + 1, a, x, y =>
    let m := B ^ (2 ^ d)
    scan d a (x % m) (y % m) && scan d (a + 2 ^ d) (x / m) (y / m)

private def digit (x i : ℕ) : ℕ := x / B ^ i % B

private lemma low (x i k : ℕ) (h : i < k) : digit (x % B ^ k) i = digit x i := by
  unfold digit
  have he : B ^ k = B ^ i * B ^ (k - i) := by
    rw [← pow_add, Nat.add_sub_cancel' h.le]
  rw [he, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self B (by omega))

private lemma high (x i k : ℕ) (h : k ≤ i) : digit (x / B ^ k) (i - k) = digit x i := by
  unfold digit
  rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' h]

private lemma sound (d a x y : ℕ) (h : scan d a x y = true)
    (i : ℕ) (hi : i < 2 ^ d) : good (a + i) (digit x i) (digit y i) := by
  induction d generalizing a x y i with
  | zero =>
    rw [pow_zero] at hi
    have h0 : i = 0 := by omega
    rw [h0, Nat.add_zero]
    simp only [digit, pow_zero, Nat.div_one]
    rw [scan, test] at h
    unfold good
    exact of_decide_eq_true h
  | succ d ih =>
    rw [scan, Bool.and_eq_true] at h
    rw [pow_succ] at hi
    by_cases small : i < 2 ^ d
    · have t := ih _ _ _ h.1 i small
      rw [low _ _ _ small, low _ _ _ small] at t
      exact t
    · have t := ih _ _ _ h.2 (i - 2 ^ d) (by omega)
      rw [high _ _ _ (le_of_not_gt small), high _ _ _ (le_of_not_gt small),
        add_assoc, Nat.add_sub_cancel' (le_of_not_gt small)] at t
      exact t

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem cert :
    scan 14 0 P0 P2 = true ∧
    ((B : ℤ) ^ (15288 + 1) ∣ (P0 : ℤ) * ev1 +
      (([(0, -1)] : List (ℕ × ℤ)).map fun z => z.2 * ((B ^ z.1 : ℕ) : ℤ)).sum) ∧
    ((B : ℤ) ^ (15288 + 1) ∣ (P2 : ℤ) * ev1 +
      (D.map fun z => z.2 * ((B ^ z.1 : ℕ) : ℤ)).sum) := by
  decide +kernel

private theorem checked : scan 14 0 P0 P2 = true := cert.1

private lemma checked_at (n : ℕ) (hn : n ≤ 15288) :
    good n (digit P0 n) (digit P2 n) := by
  have ht := sound 14 0 P0 P2 checked n (by norm_num; omega)
  rwa [Nat.zero_add] at ht

private lemma div0_ok :
    (B : ℤ) ^ (15288 + 1) ∣ (P0 : ℤ) * ev1 +
      (([(0, -1)] : List (ℕ × ℤ)).map fun z => z.2 * ((B ^ z.1 : ℕ) : ℤ)).sum := cert.2.1

private lemma div2_ok :
    (B : ℤ) ^ (15288 + 1) ∣ (P2 : ℤ) * ev1 +
      (D.map fun z => z.2 * ((B ^ z.1 : ℕ) : ℤ)).sum := cert.2.2

private lemma tables (n : ℕ) (hn : n ≤ 15288) :
    P0 / B ^ n % B = p n ∧ P2 / B ^ n % B = q n := by
  have hc0 : ∀ i ≤ 15288, P0 / B ^ i % B ≤ 2 ^ 441 := fun i hi => (checked_at i hi).1
  have hc2 : ∀ i ≤ 15288, P2 / B ^ i % B ≤ 2 ^ 311 := fun i hi => (checked_at i hi).2.1
  obtain ⟨h1, h2⟩ := from_table _ _
    (packed_rows [(0, -1)] B P0 (2 ^ 441) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hc0 div0_ok)
    (packed_rows D B P2 (2 ^ 311) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hc2 div2_ok) n hn
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- For each index of the band an odd prime divides `q n` and avoids
`p n - 1`, `p n` and `p n + 1`. -/
theorem large_prime (n : ℕ) (lo : 10192 < n) (hi : n ≤ 15288) :
    ∃ l : ℕ, l.Prime ∧ l ≠ 2 ∧ l ∣ q n ∧ ¬ l ∣ p n ∧ ¬ l ∣ p n - 1 ∧ ¬ l ∣ p n + 1 := by
  have hcp := checked_at n hi
  obtain ⟨hy, hmod⟩ := hcp.2.2 lo hi
  obtain ⟨l, hl, hlarge, hd, hzero, hminus, hplus⟩ :=
    witness (digit P0 n) (digit P2 n) hy (lt_of_le_of_lt hcp.2.1 (by decide +kernel)) hmod
  rw [← (tables n hi).1, ← (tables n hi).2]
  exact ⟨l, hl, hlarge, hd, hzero, hminus, hplus⟩

end OMA.Proof_A386_15288

open OMA.S_oeis_a386703

theorem OMA.solution :
    OMA.R_oeis_a386703_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n hlo hhi _ _ _ _
  obtain ⟨l, hl, hlarge, hd, hzero, hminus, _⟩ :=
    OMA.Proof_A386_15288.large_prime n (by omega) hhi
  refine ⟨l, hl, hlarge, hd, ?_⟩
  intro he
  have hp : 1 ≤ p n := Nat.pos_of_ne_zero (fun e => hzero (e.symm ▸ dvd_zero _))
  exact hminus ((Nat.modEq_iff_dvd' hp).mp he.symm)