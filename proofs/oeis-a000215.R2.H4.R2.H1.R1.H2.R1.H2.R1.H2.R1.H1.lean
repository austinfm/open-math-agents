import OMAReductions.R_oeis_a000215_R2_H4_R2_H1_R1_H2_R1_H2_R1_H2_R1

-- Parts of this file are adapted from proofs/oeis-a000215.R2.H4.R2.H1.R1.H2.R1.H2.R1.H1.lean
-- by @AmbiguousBazooka: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a000215.R2.H4.R2.H1.R1.H2.R1.H2.R1.H1.lean

/-!
The step asks that `(4*s*p)^4 - 1` does not divide `2^(4*s*p) - 1` for the finitely many
`s` with `1200 < s ≤ 2400`, `p` prime, `p ≤ s` and every prime factor of `4*s*p` at most `p`.
A pair with `p > 64` is settled either by a single `Nat.gcd` with the product of the small primes
`r ≤ 1000` whose order of `2` is at most 63 and does not divide `4*s`, or, when that gcd is 1, by
computing `2^(4*s*p)` modulo `4*s*p - 1` (or `4*s*p + 1`, `(4*s*p)^2 + 1`); a pair with `p ≤ 64`
is settled by sixteen small-prime divisibility tests or by the same modular computation.
All the values are checked by kernel reduction.
-/

namespace OMA.P_oeis_a000215_s2400

private def isPrimeAux (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else isPrimeAux n (d + 1) fuel

private def isPrimeB (n : ℕ) : Bool :=
  if n < 2 then false else isPrimeAux n 2 n

private theorem isPrimeAux_iff (n : ℕ) : ∀ fuel d, 2 ≤ d → n ≤ d + fuel →
    (isPrimeAux n d fuel = true ↔ ∀ k, d ≤ k → k * k ≤ n → ¬ k ∣ n)
  | 0, d, hd, hle => by
    simp only [isPrimeAux, true_iff]
    intro k hk hkk _
    have : d * d ≤ k * k := Nat.mul_le_mul hk hk
    nlinarith
  | fuel + 1, d, hd, hle => by
    simp only [isPrimeAux]
    by_cases hgt : d * d > n
    · simp only [hgt, ↓reduceIte, true_iff]
      intro k hk hkk _
      have : d * d ≤ k * k := Nat.mul_le_mul hk hk
      omega
    · simp only [hgt, ↓reduceIte]
      by_cases hdvd : n % d = 0
      · simp only [hdvd, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, false_iff]
        intro hall
        exact hall d le_rfl (by omega) (Nat.dvd_of_mod_eq_zero hdvd)
      · have hbeq : (n % d == 0) = false := beq_false_of_ne hdvd
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        rw [isPrimeAux_iff n fuel (d + 1) (by omega) (by omega)]
        constructor
        · intro h k hk hkk hkd
          rcases eq_or_lt_of_le hk with rfl | hlt
          · exact hdvd (Nat.mod_eq_zero_of_dvd hkd)
          · exact h k (by omega) hkk hkd
        · intro h k hk hkk hkd
          exact h k (by omega) hkk hkd

private theorem isPrimeB_iff (n : ℕ) : isPrimeB n = true ↔ n.Prime := by
  unfold isPrimeB
  by_cases h2 : n < 2
  · simp only [h2, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro hp
    have := hp.two_le
    omega
  · simp only [h2, ↓reduceIte]
    rw [isPrimeAux_iff n n 2 (by omega) (by omega)]
    rw [Nat.prime_def_lt']
    constructor
    · intro h
      refine ⟨by omega, fun m hm hlt hdvd => ?_⟩
      rcases hdvd with ⟨r, hr⟩
      by_cases hmm : m * m ≤ n
      · exact h m hm hmm ⟨r, hr⟩
      · have hrm : r < m := by nlinarith
        have hr2 : 2 ≤ r := by nlinarith
        have hrr : r * r ≤ n := by nlinarith
        exact h r hr2 hrr ⟨m, by linarith⟩
    · rintro ⟨_, h⟩ k hk hkk hdvd
      have hlt : k < n := by nlinarith
      exact h k hk hlt hdvd

private def pow2Mod (e m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | fuel + 1 =>
    if e == 0 then 1 % m
    else
      let half := pow2Mod (e / 2) m fuel
      let sq := (half * half) % m
      if e % 2 == 1 then (sq * 2) % m else sq

private theorem pow2Mod_eq (m : ℕ) : ∀ fuel e, e < 2 ^ fuel → pow2Mod e m fuel = 2 ^ e % m
  | 0, e, he => by
    have he0 : e = 0 := by omega
    subst he0
    simp [pow2Mod]
  | fuel + 1, e, he => by
    simp only [pow2Mod]
    by_cases he0 : e = 0
    · subst he0; simp
    · have hbeq0 : (e == 0) = false := beq_false_of_ne he0
      simp only [hbeq0, Bool.false_eq_true, ↓reduceIte]
      have hhalf_lt : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at he
        omega
      rw [pow2Mod_eq m fuel (e / 2) hhalf_lt]
      have hsq : (2 ^ (e / 2) % m * (2 ^ (e / 2) % m)) % m = 2 ^ (2 * (e / 2)) % m := by
        rw [← Nat.mul_mod, ← pow_add, two_mul]
      rw [hsq]
      by_cases hodd : e % 2 = 1
      · simp only [hodd, beq_self_eq_true, ↓reduceIte]
        rw [Nat.mod_mul_mod, ← pow_succ]
        have hexp : 2 * (e / 2) + 1 = e := by omega
        rw [hexp]
      · have hbeq1 : (e % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hbeq1, Bool.false_eq_true, ↓reduceIte]
        have hexp : 2 * (e / 2) = e := by omega
        rw [hexp]

private def pow2Mod16 (e m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | fuel + 1 =>
    if e == 0 then 1 % m
    else
      let q := pow2Mod16 (e / 16) m fuel
      let q2 := (q * q) % m
      let q4 := (q2 * q2) % m
      let q8 := (q4 * q4) % m
      let q16 := (q8 * q8) % m
      (q16 * (1 <<< (e % 16))) % m

private theorem pow2Mod16_eq (m : ℕ) : ∀ fuel e, e < 16 ^ fuel → pow2Mod16 e m fuel = 2 ^ e % m
  | 0, e, he => by
    have he0 : e = 0 := by simp at he; omega
    subst he0
    simp [pow2Mod16]
  | fuel + 1, e, he => by
    simp only [pow2Mod16]
    by_cases he0 : e = 0
    · subst he0; simp
    · have hbeq0 : (e == 0) = false := beq_false_of_ne he0
      simp only [hbeq0, Bool.false_eq_true, ↓reduceIte]
      have hq_lt : e / 16 < 16 ^ fuel := by
        rw [pow_succ] at he
        omega
      rw [pow2Mod16_eq m fuel (e / 16) hq_lt]
      have h2 : (2 ^ (e / 16) % m * (2 ^ (e / 16) % m)) % m = 2 ^ (2 * (e / 16)) % m := by
        rw [← Nat.mul_mod, ← pow_add, two_mul]
      have h4 : (2 ^ (2 * (e / 16)) % m * (2 ^ (2 * (e / 16)) % m)) % m = 2 ^ (4 * (e / 16)) % m := by
        rw [← Nat.mul_mod, ← pow_add]
        congr 2; ring
      have h8 : (2 ^ (4 * (e / 16)) % m * (2 ^ (4 * (e / 16)) % m)) % m = 2 ^ (8 * (e / 16)) % m := by
        rw [← Nat.mul_mod, ← pow_add]
        congr 2; ring
      have h16 : (2 ^ (8 * (e / 16)) % m * (2 ^ (8 * (e / 16)) % m)) % m = 2 ^ (16 * (e / 16)) % m := by
        rw [← Nat.mul_mod, ← pow_add]
        congr 2; ring
      rw [h2, h4, h8, h16, Nat.shiftLeft_eq, one_mul, Nat.mod_mul_mod, ← pow_add]
      have hexp : 16 * (e / 16) + e % 16 = e := Nat.div_add_mod e 16
      rw [hexp]

private theorem dvd_mod_eq_one (n m : ℕ) (hm : 1 < m) (hdvd : m ∣ 2 ^ n - 1) :
    2 ^ n % m = 1 := by
  rcases hdvd with ⟨t, ht⟩
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have heq : 2 ^ n = m * t + 1 := by omega
  rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]

private theorem not_dvd_of_pow2Mod16 (n : ℕ) (hn3 : 3 ≤ n) (hnlt : n < 16 ^ 7)
    (hbad : pow2Mod16 n (n - 1) 7 ≠ 1 ∨ pow2Mod16 n (n + 1) 7 ≠ 1 ∨
      pow2Mod16 n (n * n + 1) 7 ≠ 1) : ¬ n ^ 4 - 1 ∣ 2 ^ n - 1 := by
  intro hdvd
  have hn1 : 1 ≤ n := by omega
  have hn4 : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n (by omega)
  have hsub : (n - 1) * (n + 1) * (n * n + 1) = n ^ 4 - 1 := by
    zify [hn1, hn4]
    ring
  rcases hbad with h1 | h2 | h3
  · apply h1
    rw [pow2Mod16_eq (n - 1) 7 n hnlt]
    apply dvd_mod_eq_one n (n - 1) (by omega)
    refine dvd_trans ?_ hdvd
    exact ⟨(n + 1) * (n * n + 1), by rw [← hsub]; ring⟩
  · apply h2
    rw [pow2Mod16_eq (n + 1) 7 n hnlt]
    apply dvd_mod_eq_one n (n + 1) (by omega)
    refine dvd_trans ?_ hdvd
    exact ⟨(n - 1) * (n * n + 1), by rw [← hsub]; ring⟩
  · apply h3
    rw [pow2Mod16_eq (n * n + 1) 7 n hnlt]
    apply dvd_mod_eq_one n (n * n + 1) (by nlinarith)
    refine dvd_trans ?_ hdvd
    exact ⟨(n - 1) * (n + 1), by rw [← hsub]; ring⟩

private def smallPrimeKill (n r d : ℕ) : Bool :=
  let x := n % r
  let x2 := (x * x) % r
  (x2 * x2) % r == 1 && n % d != 0

private def checkOrdAux (r : ℕ) : ℕ → Bool
  | 0 => true
  | 1 => true
  | k + 1 => pow2Mod k r 6 != 1 && checkOrdAux r k

private theorem checkOrdAux_sound (r : ℕ) : ∀ d, d ≤ 64 → checkOrdAux r d = true →
    ∀ k, k < d → k ≠ 0 → 2 ^ k % r ≠ 1
  | 0, _, _, _, hk, _ => by omega
  | 1, _, _, _, hk, hk0 => by omega
  | m + 2, hd, h, k, hk, hk0 => by
    simp only [checkOrdAux, Bool.and_eq_true, bne_iff_ne] at h
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hlt
    · rw [← pow2Mod_eq r 6 (m + 1) (by omega)]
      exact h.1
    · exact checkOrdAux_sound r (m + 1) (by omega) h.2 k hlt hk0

private def validSmallPair (p : ℕ × ℕ) : Bool :=
  decide (1 < p.1) && decide (0 < p.2) && decide (p.2 < 64) &&
    (pow2Mod p.2 p.1 6 == 1) && checkOrdAux p.1 p.2

private theorem not_dvd_of_smallPrimeKill (n r d : ℕ) (hn1 : 1 ≤ n)
    (hvp : validSmallPair (r, d) = true) (hkill : smallPrimeKill n r d = true) :
    ¬ n ^ 4 - 1 ∣ 2 ^ n - 1 := by
  unfold validSmallPair at hvp
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvp
  rcases hvp with ⟨⟨⟨⟨hr, hd⟩, hd64⟩, hordp⟩, hminp⟩
  have hord : 2 ^ d % r = 1 := by
    rw [← pow2Mod_eq r 6 d (by omega)]
    exact hordp
  have hmin : ∀ k < d, k ≠ 0 → 2 ^ k % r ≠ 1 := checkOrdAux_sound r d (by omega) hminp
  intro hdvd
  unfold smallPrimeKill at hkill
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hkill
  rcases hkill with ⟨h4, hnd⟩
  have hn4mod : n ^ 4 % r = 1 := by
    have h1 : n ^ 4 = (n * n) * (n * n) := by ring
    rw [h1, Nat.mul_mod]
    have h2 : (n * n) % r = ((n % r) * (n % r)) % r := Nat.mul_mod n n r
    rw [h2]
    exact h4
  have hr_dvd4 : r ∣ n ^ 4 - 1 := by
    have hpos4 : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n (by omega)
    have hdiv : n ^ 4 = r * (n ^ 4 / r) + n ^ 4 % r := (Nat.div_add_mod (n ^ 4) r).symm
    exact ⟨n ^ 4 / r, by omega⟩
  have h2n : 2 ^ n % r = 1 := dvd_mod_eq_one n r hr (dvd_trans hr_dvd4 hdvd)
  have h2rem : 2 ^ (n % d) % r = 1 := by
    have hsplit : n = d * (n / d) + n % d := (Nat.div_add_mod n d).symm
    rw [hsplit, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, hord, one_pow,
      Nat.mod_eq_of_lt hr, one_mul, Nat.mod_mod] at h2n
    exact h2n
  exact hmin (n % d) (Nat.mod_lt n hd) hnd h2rem

private def smallPrimes : List (ℕ × ℕ) :=
  [(13, 12), (7, 3), (17, 8), (11, 10), (29, 28), (37, 36), (19, 18), (41, 20),
   (23, 11), (53, 52), (61, 60), (31, 5), (73, 9), (43, 14), (89, 11), (47, 23)]

private theorem h_smallPrimes_ok : smallPrimes.all validSmallPair = true := by decide

private def anySmallKill (n : ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | p :: ps => if (smallPrimeKill n p.1 p.2) = true then true else anySmallKill n ps

private theorem anySmallKill_sound (n : ℕ) (hn1 : 1 ≤ n) : ∀ ps,
    ps.all validSmallPair = true → anySmallKill n ps = true → ¬ n ^ 4 - 1 ∣ 2 ^ n - 1
  | [], _, h => by simp [anySmallKill] at h
  | p :: ps, hall, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp only [anySmallKill] at h
    by_cases hk : (smallPrimeKill n p.1 p.2) = true
    · rw [if_pos hk] at h
      exact not_dvd_of_smallPrimeKill n p.1 p.2 hn1 hall.1 hk
    · rw [if_neg hk] at h
      exact anySmallKill_sound n hn1 ps hall.2 h

private def badN (n : ℕ) : Bool :=
  if anySmallKill n smallPrimes then true
  else if (pow2Mod16 n (n - 1) 7 != 1) = true then true
  else if (pow2Mod16 n (n + 1) 7 != 1) = true then true
  else (pow2Mod16 n (n * n + 1) 7 != 1) = true

private theorem badN_sound (n : ℕ) (hn3 : 3 ≤ n) (hnlt : n < 16 ^ 7) (hbad : badN n = true) :
    ¬ n ^ 4 - 1 ∣ 2 ^ n - 1 := by
  unfold badN at hbad
  by_cases h1 : anySmallKill n smallPrimes = true
  · exact anySmallKill_sound n (by omega) smallPrimes h_smallPrimes_ok h1
  · rw [if_neg h1] at hbad
    by_cases h2 : (pow2Mod16 n (n - 1) 7 != 1) = true
    · rw [if_pos h2] at hbad
      exact not_dvd_of_pow2Mod16 n hn3 hnlt (Or.inl (by simpa using h2))
    · rw [if_neg h2] at hbad
      by_cases h3 : (pow2Mod16 n (n + 1) 7 != 1) = true
      · rw [if_pos h3] at hbad
        exact not_dvd_of_pow2Mod16 n hn3 hnlt (Or.inr (Or.inl (by simpa using h3)))
      · rw [if_neg h3] at hbad
        exact not_dvd_of_pow2Mod16 n hn3 hnlt (Or.inr (Or.inr (by simpa using hbad)))

private def primeMask : ℕ :=
  150701863416407546765133867633518624695019021515016794752607796712268106779423271152167711924191766041116014461433102442781531656711038096987485724475732626532961803648989802994548292673935308967416009091445824137551245306482414280678527669845599309115080639472134541217494446124805112623229324799679782962462368522487098146755486401349422688339567536560860264621094259335065146105677325204226195787221558247908746421670510447506036395370484402729436452809303378086440922577777413052394903076296681940391302411264029684341302905000670993291625597403563938868858640072779119241066653485385798865117129497928566279444227336410444354170367683726497678200908641616817362419519218186940654259160513698801943478278502307227904172

private def checkMaskTree (hi lo : ℕ) : ℕ → Bool
  | 0 => if lo > hi then true else if lo != 2 && isPrimeB lo then primeMask.testBit lo else true
  | d + 1 =>
    if lo > hi then true
    else checkMaskTree hi lo d && checkMaskTree hi (lo + 2 ^ d) d

private theorem checkMaskTree_sound (hi : ℕ) : ∀ d lo, checkMaskTree hi lo d = true →
    ∀ p, lo ≤ p → p < lo + 2 ^ d → p ≤ hi → p.Prime → p ≠ 2 → primeMask.testBit p = true
  | 0, lo, h, p, hlo, hhi, hphi, hp, hp2 => by
    have : p = lo := by omega
    subst this
    have hnotgt : ¬ p > hi := by omega
    have hpb : isPrimeB p = true := (isPrimeB_iff p).mpr hp
    have hne : (p != 2) = true := bne_iff_ne.mpr hp2
    simpa [checkMaskTree, hnotgt, hpb, hne] using h
  | d + 1, lo, h, p, hlo, hhi, hphi, hp, hp2 => by
    simp only [checkMaskTree] at h
    have hnotgt : ¬ lo > hi := by omega
    simp only [hnotgt, ↓reduceIte, Bool.and_eq_true] at h
    by_cases hlt : p < lo + 2 ^ d
    · exact checkMaskTree_sound hi d lo h.1 p hlo hlt hphi hp hp2
    · exact checkMaskTree_sound hi d (lo + 2 ^ d) h.2 p (by omega)
        (by rw [pow_succ] at hhi; omega) hphi hp hp2

private theorem h_mask : checkMaskTree 2400 0 12 = true := by decide

private def bigPrimeFacAux (n d : ℕ) : ℕ → ℕ
  | 0 => n
  | fuel + 1 =>
    if d * d > n then n
    else if n % d == 0 then bigPrimeFacAux (n / d) d fuel
    else bigPrimeFacAux n (d + 1) fuel

private def bigPrimeFac (s : ℕ) : ℕ :=
  bigPrimeFacAux s 2 60


/-! ### Screening: one gcd against the product of the small primes whose order does not divide 4 s -/

/-- Primes `r <= 1000` with `ord_r(2) = d <= 63`, pairs `(r, d)`. -/
private def killList : List (ℕ × ℕ) :=
  [(5, 4), (7, 3), (11, 10), (13, 12), (17, 8), (19, 18), (23, 11), (29, 28), (31, 5),
   (37, 36), (41, 20), (43, 14), (47, 23), (53, 52), (59, 58), (61, 60), (71, 35), (73, 9),
   (79, 39), (89, 11), (97, 48), (103, 51), (109, 36), (113, 28), (127, 7), (151, 15),
   (157, 52), (223, 37), (233, 29), (241, 24), (251, 50), (257, 16), (331, 30), (337, 21),
   (397, 44), (431, 43), (601, 25), (631, 45), (673, 48), (683, 22), (881, 55)]

private def validKill (t : ℕ × ℕ) : Bool := validSmallPair t && isPrimeB t.1

private theorem h_killList_ok : killList.all validKill = true := by decide

private theorem validKill_facts {r d : ℕ} (h : validKill (r, d) = true) :
    1 < r ∧ 0 < d ∧ d < 64 ∧ 2 ^ d % r = 1 ∧
      (∀ k, k < d → k ≠ 0 → 2 ^ k % r ≠ 1) ∧ r.Prime := by
  unfold validKill validSmallPair at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hr, hd⟩, hd64⟩, hordp⟩, hminp⟩, hrp⟩
  refine ⟨hr, hd, hd64, ?_, ?_, (isPrimeB_iff r).mp hrp⟩
  · rw [← pow2Mod_eq r 6 d (by omega)]
    exact hordp
  · intro k hk hk0
    exact checkOrdAux_sound r d (by omega) hminp k hk hk0

/-- Product of the table entries whose order `d` does not divide `4 s`. -/
private def usableProd (s : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (r, d) :: rest => (if (4 * s) % d == 0 then 1 else r) * usableProd s rest

private def remProd (s : ℕ) : ℕ := usableProd s killList

private theorem table_of_dvd_usableProd (s q : ℕ) (hq : q.Prime) :
    ∀ L : List (ℕ × ℕ), L.all validKill = true → q ∣ usableProd s L →
      ∃ d, (q, d) ∈ L ∧ (4 * s) % d ≠ 0 ∧ 0 < d ∧ d < 64 ∧
        2 ^ d % q = 1 ∧ (∀ k, k < d → k ≠ 0 → 2 ^ k % q ≠ 1) := by
  intro L
  induction L with
  | nil =>
    intro _ h
    simp only [usableProd] at h
    exact absurd h hq.not_dvd_one
  | cons hd tl ih =>
    intro hall h
    obtain ⟨r, d⟩ := hd
    simp only [List.all_cons, Bool.and_eq_true] at hall
    have hfac := validKill_facts hall.1
    simp only [usableProd] at h
    by_cases hd0 : (4 * s) % d = 0
    · have hbeq : ((4 * s) % d == 0) = true := beq_iff_eq.mpr hd0
      simp only [hbeq, ↓reduceIte, one_mul] at h
      obtain ⟨d', hd', _⟩ := ih hall.2 h
      exact ⟨d', List.mem_cons_of_mem _ hd', by tauto⟩
    · have hbeq : ((4 * s) % d == 0) = false := beq_false_of_ne hd0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
      rcases (Nat.Prime.dvd_mul hq).mp h with hqr | hqt
      · have hqr' : q = r := (Nat.prime_dvd_prime_iff_eq hq hfac.2.2.2.2.2).mp hqr
        subst hqr'
        exact ⟨d, List.mem_cons_self .., hd0, hfac.2.1, hfac.2.2.1, hfac.2.2.2.1, hfac.2.2.2.2.1⟩
      · obtain ⟨d', hd', _⟩ := ih hall.2 hqt
        exact ⟨d', List.mem_cons_of_mem _ hd', by tauto⟩

/-- A divisor of `a * p`, `p` prime and larger than `d`, already divides `a`. -/
private theorem dvd_of_dvd_mul_prime (p : ℕ) (hp : p.Prime) :
    ∀ d a : ℕ, 0 < d → d < p → d ∣ a * p → d ∣ a := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro a hd hlt h
    rcases eq_or_lt_of_le (show 1 ≤ d by omega) with h1 | hgt
    · rw [← h1]
      exact one_dvd a
    · obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
      have hq0 : 0 < q := hq.pos
      have hq2 : 2 ≤ q := hq.two_le
      rcases (Nat.Prime.dvd_mul hq).mp (dvd_trans hqd h) with hqa | hqp
      · obtain ⟨a1, ha1⟩ := hqa
        obtain ⟨k, hk⟩ := hqd
        have hkd : k < d := by nlinarith
        have hk0 : 0 < k := by nlinarith
        have hdiv : k ∣ a1 * p := by
          have h2 : d ∣ q * (a1 * p) := by
            rw [← mul_assoc, ← ha1]
            exact h
          rw [hk] at h2
          exact (Nat.mul_dvd_mul_iff_left hq0).mp h2
        obtain ⟨c, hc⟩ := ih k hkd a1 hk0 (by omega) hdiv
        refine ⟨c, ?_⟩
        rw [ha1, hc, hk]
        ring
      · have hqp' : q = p := by
          rcases (Nat.dvd_prime hp).mp hqp with h1 | h1
          · exact absurd h1 hq.ne_one
          · exact h1
        exfalso
        have hpd : p ∣ d := hqp' ▸ hqd
        have := Nat.le_of_dvd hd hpd
        omega

private def gcdTest (s R p : ℕ) : Bool :=
  let n := 4 * s * p
  Nat.gcd (n ^ 4 - 1) R != 1

set_option maxHeartbeats 1000000 in
private theorem not_dvd_of_gcdTest (s R p : ℕ) (hs : 1 ≤ s) (hp : p.Prime) (hp64 : 64 ≤ p)
    (hR : R = remProd s) (hgcd : gcdTest s R p = true) :
    ¬ (4 * s * p) ^ 4 - 1 ∣ 2 ^ (4 * s * p) - 1 := by
  intro hdvd
  unfold gcdTest at hgcd
  simp only [bne_iff_ne, ne_eq] at hgcd
  have hn1 : 1 ≤ 4 * s * p := by nlinarith [hs, hp.pos]
  have hn4 : 1 ≤ (4 * s * p) ^ 4 := Nat.one_le_pow 4 _ hn1
  obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd hgcd
  have hqR : q ∣ R := dvd_trans hqg (Nat.gcd_dvd_right _ _)
  rw [hR] at hqR
  have hqn : q ∣ (4 * s * p) ^ 4 - 1 := dvd_trans hqg (Nat.gcd_dvd_left _ _)
  obtain ⟨d, hdmem, husable, hdpos, hd64, hord, hmin⟩ :=
    table_of_dvd_usableProd s q hq killList h_killList_ok hqR
  have hdlt : d < p := by omega
  have hdndvd : ¬ d ∣ 4 * s * p := by
    intro hcon
    have h1 : d ∣ 4 * s := dvd_of_dvd_mul_prime p hp d (4 * s) hdpos hdlt hcon
    exact husable (Nat.mod_eq_zero_of_dvd h1)
  have h2n : 2 ^ (4 * s * p) % q = 1 := dvd_mod_eq_one _ q hq.one_lt (dvd_trans hqn hdvd)
  have h2rem : 2 ^ ((4 * s * p) % d) % q = 1 := by
    have hsplit : 4 * s * p = d * ((4 * s * p) / d) + (4 * s * p) % d :=
      (Nat.div_add_mod _ _).symm
    rw [hsplit, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, hord, one_pow,
      Nat.mod_eq_of_lt hq.one_lt, one_mul, Nat.mod_mod] at h2n
    exact h2n
  exact hmin _ (Nat.mod_lt _ hdpos) (fun h0 => hdndvd (Nat.dvd_of_mod_eq_zero h0)) h2rem

private def powTest (n : ℕ) : Bool :=
  if (pow2Mod16 n (n - 1) 7 != 1) = true then true
  else if (pow2Mod16 n (n + 1) 7 != 1) = true then true
  else (pow2Mod16 n (n * n + 1) 7 != 1) = true

private theorem powTest_sound (n : ℕ) (hn3 : 3 ≤ n) (hnlt : n < 16 ^ 7) (h : powTest n = true) :
    ¬ n ^ 4 - 1 ∣ 2 ^ n - 1 := by
  unfold powTest at h
  by_cases h1 : (pow2Mod16 n (n - 1) 7 != 1) = true
  · rw [if_pos h1] at h
    exact not_dvd_of_pow2Mod16 n hn3 hnlt (Or.inl (by simpa using h1))
  · rw [if_neg h1] at h
    by_cases h2 : (pow2Mod16 n (n + 1) 7 != 1) = true
    · rw [if_pos h2] at h
      exact not_dvd_of_pow2Mod16 n hn3 hnlt (Or.inr (Or.inl (by simpa using h2)))
    · rw [if_neg h2] at h
      exact not_dvd_of_pow2Mod16 n hn3 hnlt (Or.inr (Or.inr (by simpa using h)))

private def pairOK (s R p : ℕ) : Bool :=
  if p ≤ 64 then badN (4 * s * p)
  else if gcdTest s R p then true
  else powTest (4 * s * p)

private theorem pairOK_sound (s R p : ℕ) (hs : 1 ≤ s) (hhi : s ≤ 2400) (hps : p ≤ s)
    (hp : p.Prime) (hR : R = remProd s) (h : pairOK s R p = true) :
    ¬ (4 * s * p) ^ 4 - 1 ∣ 2 ^ (4 * s * p) - 1 := by
  unfold pairOK at h
  by_cases h64 : p ≤ 64
  · rw [if_pos h64] at h
    exact badN_sound (4 * s * p) (by nlinarith [hs, hp.two_le])
      (by nlinarith [hs, hp.two_le, hhi, hps]) h
  · rw [if_neg h64] at h
    by_cases hg : gcdTest s R p = true
    · exact not_dvd_of_gcdTest s R p hs hp (by omega) hR hg
    · rw [if_neg hg] at h
      exact powTest_sound (4 * s * p) (by nlinarith [hs, hp.two_le])
        (by nlinarith [hs, hp.two_le, hhi, hps]) h

private def checkP (s R : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, p, rem => if p > s then true
      else (if (rem &&& 1) == 1 then pairOK s R p else true) &&
        checkP s R k (p + 2) (rem >>> 2)

private theorem and_one_eq (m : ℕ) : (m &&& 1) = m % 2 := Nat.and_one_is_mod m

private theorem shift_step (m p : ℕ) : ((m >>> p) >>> 2) = m >>> (p + 2) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul, ← pow_add]

private theorem bit_shift (m p : ℕ) : (((m >>> p) &&& 1) == 1) = m.testBit p := by
  have e : m.testBit p = decide ((m / 2 ^ p) % 2 = 1) := by
    have h := Nat.testBit_div_two_pow (x := m) (i := 0) (n := p)
    rw [Nat.zero_add, Nat.testBit_zero] at h
    exact h.symm
  rw [and_one_eq, Nat.shiftRight_eq_div_pow, e]
  by_cases hh : (m / 2 ^ p) % 2 = 1 <;> simp [hh]

private theorem checkP_sound (s R : ℕ) (hhi : s ≤ 2400) :
    ∀ k p rem, rem = primeMask >>> p → checkP s R k p rem = true →
      ∀ j, p ≤ j → j < p + 2 * k → j ≤ s → j.Prime → j ≠ 2 → (j - p) % 2 = 0 →
        pairOK s R j = true := by
  intro k
  induction k with
  | zero =>
    intro p rem _ _ j hpj hlt
    omega
  | succ k ih =>
    intro p rem hrem h j hpj hlt hjs hj hj2 hpar
    simp only [checkP] at h
    by_cases hgt : p > s
    · omega
    · simp only [hgt, ↓reduceIte, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      by_cases hlt2 : p < j
      · have hsh : rem >>> 2 = primeMask >>> (p + 2) := by rw [hrem, shift_step]
        have hlt3 : j < (p + 2) + 2 * k := by omega
        have hpar3 : (j - (p + 2)) % 2 = 0 := by omega
        have hpj3 : p + 2 ≤ j := by omega
        have hrec := ih (p + 2) (rem >>> 2) hsh h2
        exact hrec j hpj3 hlt3 hjs hj hj2 hpar3
      · have hEq : p = j := by omega
        have hbit : primeMask.testBit p = true := by
          rw [hEq]
          exact checkMaskTree_sound 2400 12 0 h_mask j (Nat.zero_le _) (by omega) (by omega) hj hj2
        have hb : ((rem &&& 1) == 1) = true := by
          rw [hrem, bit_shift]
          exact hbit
        rw [if_pos hb] at h1
        rwa [hEq] at h1

private def checkS (s : ℕ) : Bool :=
  let q := bigPrimeFac s
  isPrimeB q && (s % q == 0) && checkP s (remProd s) 1200 (if q ≤ 3 then 3 else q) (primeMask >>> (if q ≤ 3 then 3 else q))

private theorem checkS_sound (s p : ℕ) (hhi : s ≤ 2400) (hp : p.Prime) (hp2 : p ≠ 2)
    (hps : p ≤ s) (hmax : ∀ q : ℕ, q.Prime → q ∣ 4 * s * p → q ≤ p)
    (hchk : checkS s = true) : ¬ (4 * s * p) ^ 4 - 1 ∣ 2 ^ (4 * s * p) - 1 := by
  unfold checkS at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨hqpb, hqmod⟩, hcp⟩
  set q := bigPrimeFac s
  have hs : 1 ≤ s := by have := hp.two_le; omega
  have hqp : q.Prime := (isPrimeB_iff q).mp hqpb
  have hqdvd : q ∣ 4 * s * p := by
    have hqs : q ∣ s := Nat.dvd_of_mod_eq_zero hqmod
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqs 4) p
  have hqp_le : q ≤ p := hmax q hqp hqdvd
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | hodd
    · exact absurd h2 hp2
    · exact hodd
  have hq_odd : q = 2 ∨ q % 2 = 1 := hqp.eq_two_or_odd
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp0le : (if q ≤ 3 then 3 else q) ≤ p := by
    split_ifs with h3
    · exact hp3
    · exact hqp_le
  have hp0lt : p < (if q ≤ 3 then 3 else q) + 2 * 1200 := by
    split_ifs with h3 <;> omega
  have hpar : (p - (if q ≤ 3 then 3 else q)) % 2 = 0 := by
    split_ifs with h3
    · omega
    · rcases hq_odd with h2 | hodd
      · rw [h2] at h3
        omega
      · omega
  have hres : pairOK s (remProd s) p = true :=
    checkP_sound s (remProd s) hhi 1200 (if q ≤ 3 then 3 else q)
      (primeMask >>> (if q ≤ 3 then 3 else q)) rfl hcp p hp0le hp0lt hps hp hp2 hpar
  exact pairOK_sound s (remProd s) p hs hhi hps hp rfl hres

private def checkSTree (hi lo : ℕ) : ℕ → Bool
  | 0 => if lo > hi then true else checkS lo
  | d + 1 =>
    if lo > hi then true
    else checkSTree hi lo d && checkSTree hi (lo + 2 ^ d) d

private theorem checkSTree_sound (hi : ℕ) : ∀ d lo, checkSTree hi lo d = true →
    ∀ s, lo ≤ s → s < lo + 2 ^ d → s ≤ hi → checkS s = true
  | 0, lo, h, s, hlo, hhi, hshi => by
    have : s = lo := by omega
    subst this
    have hnotgt : ¬ s > hi := by omega
    simpa [checkSTree, hnotgt] using h
  | d + 1, lo, h, s, hlo, hhi, hshi => by
    simp only [checkSTree] at h
    have hnotgt : ¬ lo > hi := by omega
    simp only [hnotgt, ↓reduceIte, Bool.and_eq_true] at h
    by_cases hlt : s < lo + 2 ^ d
    · exact checkSTree_sound hi d lo h.1 s hlo hlt hshi
    · exact checkSTree_sound hi d (lo + 2 ^ d) h.2 s (by omega)
        (by rw [pow_succ] at hhi; omega) hshi

private theorem h_chk01 : checkSTree 2400 1201 4 = true := by decide +kernel
private theorem h_chk02 : checkSTree 2400 1217 4 = true := by decide +kernel
private theorem h_chk03 : checkSTree 2400 1233 4 = true := by decide +kernel
private theorem h_chk04 : checkSTree 2400 1249 4 = true := by decide +kernel
private theorem h_chk05 : checkSTree 2400 1265 4 = true := by decide +kernel
private theorem h_chk06 : checkSTree 2400 1281 4 = true := by decide +kernel
private theorem h_chk07 : checkSTree 2400 1297 4 = true := by decide +kernel
private theorem h_chk08 : checkSTree 2400 1313 4 = true := by decide +kernel
private theorem h_chk09 : checkSTree 2400 1329 4 = true := by decide +kernel
private theorem h_chk10 : checkSTree 2400 1345 4 = true := by decide +kernel
private theorem h_chk11 : checkSTree 2400 1361 4 = true := by decide +kernel
private theorem h_chk12 : checkSTree 2400 1377 4 = true := by decide +kernel
private theorem h_chk13 : checkSTree 2400 1393 4 = true := by decide +kernel
private theorem h_chk14 : checkSTree 2400 1409 4 = true := by decide +kernel
private theorem h_chk15 : checkSTree 2400 1425 4 = true := by decide +kernel
private theorem h_chk16 : checkSTree 2400 1441 4 = true := by decide +kernel
private theorem h_chk17 : checkSTree 2400 1457 4 = true := by decide +kernel
private theorem h_chk18 : checkSTree 2400 1473 4 = true := by decide +kernel
private theorem h_chk19 : checkSTree 2400 1489 4 = true := by decide +kernel
private theorem h_chk20 : checkSTree 2400 1505 4 = true := by decide +kernel
private theorem h_chk21 : checkSTree 2400 1521 4 = true := by decide +kernel
private theorem h_chk22 : checkSTree 2400 1537 4 = true := by decide +kernel
private theorem h_chk23 : checkSTree 2400 1553 4 = true := by decide +kernel
private theorem h_chk24 : checkSTree 2400 1569 4 = true := by decide +kernel
private theorem h_chk25 : checkSTree 2400 1585 4 = true := by decide +kernel
private theorem h_chk26 : checkSTree 2400 1601 4 = true := by decide +kernel
private theorem h_chk27 : checkSTree 2400 1617 4 = true := by decide +kernel
private theorem h_chk28 : checkSTree 2400 1633 4 = true := by decide +kernel
private theorem h_chk29 : checkSTree 2400 1649 4 = true := by decide +kernel
private theorem h_chk30 : checkSTree 2400 1665 4 = true := by decide +kernel
private theorem h_chk31 : checkSTree 2400 1681 4 = true := by decide +kernel
private theorem h_chk32 : checkSTree 2400 1697 4 = true := by decide +kernel
private theorem h_chk33 : checkSTree 2400 1713 4 = true := by decide +kernel
private theorem h_chk34 : checkSTree 2400 1729 4 = true := by decide +kernel
private theorem h_chk35 : checkSTree 2400 1745 4 = true := by decide +kernel
private theorem h_chk36 : checkSTree 2400 1761 4 = true := by decide +kernel
private theorem h_chk37 : checkSTree 2400 1777 4 = true := by decide +kernel
private theorem h_chk38 : checkSTree 2400 1793 4 = true := by decide +kernel
private theorem h_chk39 : checkSTree 2400 1809 4 = true := by decide +kernel
private theorem h_chk40 : checkSTree 2400 1825 4 = true := by decide +kernel
private theorem h_chk41 : checkSTree 2400 1841 4 = true := by decide +kernel
private theorem h_chk42 : checkSTree 2400 1857 4 = true := by decide +kernel
private theorem h_chk43 : checkSTree 2400 1873 4 = true := by decide +kernel
private theorem h_chk44 : checkSTree 2400 1889 4 = true := by decide +kernel
private theorem h_chk45 : checkSTree 2400 1905 4 = true := by decide +kernel
private theorem h_chk46 : checkSTree 2400 1921 4 = true := by decide +kernel
private theorem h_chk47 : checkSTree 2400 1937 4 = true := by decide +kernel
private theorem h_chk48 : checkSTree 2400 1953 4 = true := by decide +kernel
private theorem h_chk49 : checkSTree 2400 1969 4 = true := by decide +kernel
private theorem h_chk50 : checkSTree 2400 1985 4 = true := by decide +kernel
private theorem h_chk51 : checkSTree 2400 2001 4 = true := by decide +kernel
private theorem h_chk52 : checkSTree 2400 2017 4 = true := by decide +kernel
private theorem h_chk53 : checkSTree 2400 2033 4 = true := by decide +kernel
private theorem h_chk54 : checkSTree 2400 2049 4 = true := by decide +kernel
private theorem h_chk55 : checkSTree 2400 2065 4 = true := by decide +kernel
private theorem h_chk56 : checkSTree 2400 2081 4 = true := by decide +kernel
private theorem h_chk57 : checkSTree 2400 2097 4 = true := by decide +kernel
private theorem h_chk58 : checkSTree 2400 2113 4 = true := by decide +kernel
private theorem h_chk59 : checkSTree 2400 2129 4 = true := by decide +kernel
private theorem h_chk60 : checkSTree 2400 2145 4 = true := by decide +kernel
private theorem h_chk61 : checkSTree 2400 2161 4 = true := by decide +kernel
private theorem h_chk62 : checkSTree 2400 2177 4 = true := by decide +kernel
private theorem h_chk63 : checkSTree 2400 2193 4 = true := by decide +kernel
private theorem h_chk64 : checkSTree 2400 2209 4 = true := by decide +kernel
private theorem h_chk65 : checkSTree 2400 2225 4 = true := by decide +kernel
private theorem h_chk66 : checkSTree 2400 2241 4 = true := by decide +kernel
private theorem h_chk67 : checkSTree 2400 2257 4 = true := by decide +kernel
private theorem h_chk68 : checkSTree 2400 2273 4 = true := by decide +kernel
private theorem h_chk69 : checkSTree 2400 2289 4 = true := by decide +kernel
private theorem h_chk70 : checkSTree 2400 2305 4 = true := by decide +kernel
private theorem h_chk71 : checkSTree 2400 2321 4 = true := by decide +kernel
private theorem h_chk72 : checkSTree 2400 2337 4 = true := by decide +kernel
private theorem h_chk73 : checkSTree 2400 2353 4 = true := by decide +kernel
private theorem h_chk74 : checkSTree 2400 2369 4 = true := by decide +kernel
private theorem h_chk75 : checkSTree 2400 2385 4 = true := by decide +kernel

private theorem checkS_1201_1504 (s : ℕ) (hlo : 1201 ≤ s) (hhi : s ≤ 1504) : checkS s = true := by
  by_cases h1 : s < 1217
  · exact checkSTree_sound 2400 4 1201 h_chk01 s hlo h1 (by omega)
  · by_cases h2 : s < 1233
    · exact checkSTree_sound 2400 4 1217 h_chk02 s (by omega) h2 (by omega)
    · by_cases h3 : s < 1249
      · exact checkSTree_sound 2400 4 1233 h_chk03 s (by omega) h3 (by omega)
      · by_cases h4 : s < 1265
        · exact checkSTree_sound 2400 4 1249 h_chk04 s (by omega) h4 (by omega)
        · by_cases h5 : s < 1281
          · exact checkSTree_sound 2400 4 1265 h_chk05 s (by omega) h5 (by omega)
          · by_cases h6 : s < 1297
            · exact checkSTree_sound 2400 4 1281 h_chk06 s (by omega) h6 (by omega)
            · by_cases h7 : s < 1313
              · exact checkSTree_sound 2400 4 1297 h_chk07 s (by omega) h7 (by omega)
              · by_cases h8 : s < 1329
                · exact checkSTree_sound 2400 4 1313 h_chk08 s (by omega) h8 (by omega)
                · by_cases h9 : s < 1345
                  · exact checkSTree_sound 2400 4 1329 h_chk09 s (by omega) h9 (by omega)
                  · by_cases h10 : s < 1361
                    · exact checkSTree_sound 2400 4 1345 h_chk10 s (by omega) h10 (by omega)
                    · by_cases h11 : s < 1377
                      · exact checkSTree_sound 2400 4 1361 h_chk11 s (by omega) h11 (by omega)
                      · by_cases h12 : s < 1393
                        · exact checkSTree_sound 2400 4 1377 h_chk12 s (by omega) h12 (by omega)
                        · by_cases h13 : s < 1409
                          · exact checkSTree_sound 2400 4 1393 h_chk13 s (by omega) h13 (by omega)
                          · by_cases h14 : s < 1425
                            · exact checkSTree_sound 2400 4 1409 h_chk14 s (by omega) h14 (by omega)
                            · by_cases h15 : s < 1441
                              · exact checkSTree_sound 2400 4 1425 h_chk15 s (by omega) h15 (by omega)
                              · by_cases h16 : s < 1457
                                · exact checkSTree_sound 2400 4 1441 h_chk16 s (by omega) h16 (by omega)
                                · by_cases h17 : s < 1473
                                  · exact checkSTree_sound 2400 4 1457 h_chk17 s (by omega) h17 (by omega)
                                  · by_cases h18 : s < 1489
                                    · exact checkSTree_sound 2400 4 1473 h_chk18 s (by omega) h18 (by omega)
                                    · by_cases h19 : s < 1505
                                      · exact checkSTree_sound 2400 4 1489 h_chk19 s (by omega) h19 (by omega)
                                      · exact checkSTree_sound 2400 4 1489 h_chk19 s (by omega) (by omega) (by omega)

private theorem checkS_1505_1808 (s : ℕ) (hlo : 1505 ≤ s) (hhi : s ≤ 1808) : checkS s = true := by
  by_cases h20 : s < 1521
  · exact checkSTree_sound 2400 4 1505 h_chk20 s hlo h20 (by omega)
  · by_cases h21 : s < 1537
    · exact checkSTree_sound 2400 4 1521 h_chk21 s (by omega) h21 (by omega)
    · by_cases h22 : s < 1553
      · exact checkSTree_sound 2400 4 1537 h_chk22 s (by omega) h22 (by omega)
      · by_cases h23 : s < 1569
        · exact checkSTree_sound 2400 4 1553 h_chk23 s (by omega) h23 (by omega)
        · by_cases h24 : s < 1585
          · exact checkSTree_sound 2400 4 1569 h_chk24 s (by omega) h24 (by omega)
          · by_cases h25 : s < 1601
            · exact checkSTree_sound 2400 4 1585 h_chk25 s (by omega) h25 (by omega)
            · by_cases h26 : s < 1617
              · exact checkSTree_sound 2400 4 1601 h_chk26 s (by omega) h26 (by omega)
              · by_cases h27 : s < 1633
                · exact checkSTree_sound 2400 4 1617 h_chk27 s (by omega) h27 (by omega)
                · by_cases h28 : s < 1649
                  · exact checkSTree_sound 2400 4 1633 h_chk28 s (by omega) h28 (by omega)
                  · by_cases h29 : s < 1665
                    · exact checkSTree_sound 2400 4 1649 h_chk29 s (by omega) h29 (by omega)
                    · by_cases h30 : s < 1681
                      · exact checkSTree_sound 2400 4 1665 h_chk30 s (by omega) h30 (by omega)
                      · by_cases h31 : s < 1697
                        · exact checkSTree_sound 2400 4 1681 h_chk31 s (by omega) h31 (by omega)
                        · by_cases h32 : s < 1713
                          · exact checkSTree_sound 2400 4 1697 h_chk32 s (by omega) h32 (by omega)
                          · by_cases h33 : s < 1729
                            · exact checkSTree_sound 2400 4 1713 h_chk33 s (by omega) h33 (by omega)
                            · by_cases h34 : s < 1745
                              · exact checkSTree_sound 2400 4 1729 h_chk34 s (by omega) h34 (by omega)
                              · by_cases h35 : s < 1761
                                · exact checkSTree_sound 2400 4 1745 h_chk35 s (by omega) h35 (by omega)
                                · by_cases h36 : s < 1777
                                  · exact checkSTree_sound 2400 4 1761 h_chk36 s (by omega) h36 (by omega)
                                  · by_cases h37 : s < 1793
                                    · exact checkSTree_sound 2400 4 1777 h_chk37 s (by omega) h37 (by omega)
                                    · by_cases h38 : s < 1809
                                      · exact checkSTree_sound 2400 4 1793 h_chk38 s (by omega) h38 (by omega)
                                      · exact checkSTree_sound 2400 4 1793 h_chk38 s (by omega) (by omega) (by omega)

private theorem checkS_1809_2112 (s : ℕ) (hlo : 1809 ≤ s) (hhi : s ≤ 2112) : checkS s = true := by
  by_cases h39 : s < 1825
  · exact checkSTree_sound 2400 4 1809 h_chk39 s hlo h39 (by omega)
  · by_cases h40 : s < 1841
    · exact checkSTree_sound 2400 4 1825 h_chk40 s (by omega) h40 (by omega)
    · by_cases h41 : s < 1857
      · exact checkSTree_sound 2400 4 1841 h_chk41 s (by omega) h41 (by omega)
      · by_cases h42 : s < 1873
        · exact checkSTree_sound 2400 4 1857 h_chk42 s (by omega) h42 (by omega)
        · by_cases h43 : s < 1889
          · exact checkSTree_sound 2400 4 1873 h_chk43 s (by omega) h43 (by omega)
          · by_cases h44 : s < 1905
            · exact checkSTree_sound 2400 4 1889 h_chk44 s (by omega) h44 (by omega)
            · by_cases h45 : s < 1921
              · exact checkSTree_sound 2400 4 1905 h_chk45 s (by omega) h45 (by omega)
              · by_cases h46 : s < 1937
                · exact checkSTree_sound 2400 4 1921 h_chk46 s (by omega) h46 (by omega)
                · by_cases h47 : s < 1953
                  · exact checkSTree_sound 2400 4 1937 h_chk47 s (by omega) h47 (by omega)
                  · by_cases h48 : s < 1969
                    · exact checkSTree_sound 2400 4 1953 h_chk48 s (by omega) h48 (by omega)
                    · by_cases h49 : s < 1985
                      · exact checkSTree_sound 2400 4 1969 h_chk49 s (by omega) h49 (by omega)
                      · by_cases h50 : s < 2001
                        · exact checkSTree_sound 2400 4 1985 h_chk50 s (by omega) h50 (by omega)
                        · by_cases h51 : s < 2017
                          · exact checkSTree_sound 2400 4 2001 h_chk51 s (by omega) h51 (by omega)
                          · by_cases h52 : s < 2033
                            · exact checkSTree_sound 2400 4 2017 h_chk52 s (by omega) h52 (by omega)
                            · by_cases h53 : s < 2049
                              · exact checkSTree_sound 2400 4 2033 h_chk53 s (by omega) h53 (by omega)
                              · by_cases h54 : s < 2065
                                · exact checkSTree_sound 2400 4 2049 h_chk54 s (by omega) h54 (by omega)
                                · by_cases h55 : s < 2081
                                  · exact checkSTree_sound 2400 4 2065 h_chk55 s (by omega) h55 (by omega)
                                  · by_cases h56 : s < 2097
                                    · exact checkSTree_sound 2400 4 2081 h_chk56 s (by omega) h56 (by omega)
                                    · by_cases h57 : s < 2113
                                      · exact checkSTree_sound 2400 4 2097 h_chk57 s (by omega) h57 (by omega)
                                      · exact checkSTree_sound 2400 4 2097 h_chk57 s (by omega) (by omega) (by omega)

private theorem checkS_2113_2400 (s : ℕ) (hlo : 2113 ≤ s) (hhi : s ≤ 2400) : checkS s = true := by
  by_cases h58 : s < 2129
  · exact checkSTree_sound 2400 4 2113 h_chk58 s hlo h58 (by omega)
  · by_cases h59 : s < 2145
    · exact checkSTree_sound 2400 4 2129 h_chk59 s (by omega) h59 (by omega)
    · by_cases h60 : s < 2161
      · exact checkSTree_sound 2400 4 2145 h_chk60 s (by omega) h60 (by omega)
      · by_cases h61 : s < 2177
        · exact checkSTree_sound 2400 4 2161 h_chk61 s (by omega) h61 (by omega)
        · by_cases h62 : s < 2193
          · exact checkSTree_sound 2400 4 2177 h_chk62 s (by omega) h62 (by omega)
          · by_cases h63 : s < 2209
            · exact checkSTree_sound 2400 4 2193 h_chk63 s (by omega) h63 (by omega)
            · by_cases h64 : s < 2225
              · exact checkSTree_sound 2400 4 2209 h_chk64 s (by omega) h64 (by omega)
              · by_cases h65 : s < 2241
                · exact checkSTree_sound 2400 4 2225 h_chk65 s (by omega) h65 (by omega)
                · by_cases h66 : s < 2257
                  · exact checkSTree_sound 2400 4 2241 h_chk66 s (by omega) h66 (by omega)
                  · by_cases h67 : s < 2273
                    · exact checkSTree_sound 2400 4 2257 h_chk67 s (by omega) h67 (by omega)
                    · by_cases h68 : s < 2289
                      · exact checkSTree_sound 2400 4 2273 h_chk68 s (by omega) h68 (by omega)
                      · by_cases h69 : s < 2305
                        · exact checkSTree_sound 2400 4 2289 h_chk69 s (by omega) h69 (by omega)
                        · by_cases h70 : s < 2321
                          · exact checkSTree_sound 2400 4 2305 h_chk70 s (by omega) h70 (by omega)
                          · by_cases h71 : s < 2337
                            · exact checkSTree_sound 2400 4 2321 h_chk71 s (by omega) h71 (by omega)
                            · by_cases h72 : s < 2353
                              · exact checkSTree_sound 2400 4 2337 h_chk72 s (by omega) h72 (by omega)
                              · by_cases h73 : s < 2369
                                · exact checkSTree_sound 2400 4 2353 h_chk73 s (by omega) h73 (by omega)
                                · by_cases h74 : s < 2385
                                  · exact checkSTree_sound 2400 4 2369 h_chk74 s (by omega) h74 (by omega)
                                  · by_cases h75 : s < 2401
                                    · exact checkSTree_sound 2400 4 2385 h_chk75 s (by omega) h75 (by omega)
                                    · exact checkSTree_sound 2400 4 2385 h_chk75 s (by omega) (by omega) (by omega)

theorem solve : OMA.R_oeis_a000215_R2_H4_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro s p hlo hhi _ hp hp2 hps hmax
  have hcs : checkS s = true := by
    by_cases h : s ≤ 1504
    · exact checkS_1201_1504 s (by omega) h
    · by_cases h2 : s ≤ 1808
      · exact checkS_1505_1808 s (by omega) h2
      · by_cases h3 : s ≤ 2112
        · exact checkS_1809_2112 s (by omega) h3
        · exact checkS_2113_2400 s (by omega) hhi
  exact checkS_sound s p hhi hp hp2 hps hmax hcs

end OMA.P_oeis_a000215_s2400

theorem OMA.solution : OMA.R_oeis_a000215_R2_H4_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.P_oeis_a000215_s2400.solve
