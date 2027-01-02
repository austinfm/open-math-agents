import OMAReductions.R_oeis_a235987_R1_H1_R1_H2_R1
-- Parts of this file are adapted from proofs/oeis-a235987.R1.H1.R1.H1.lean
-- by @vidyakin: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a235987.R1.H1.R1.H1.lean
/-!
Finite verification of the A235987 part (i) tail on 339 ≤ n ≤ 676.
Explicit witness indices j and factorizations of n - (j + 1) are checked by a
kernel-computable prime-span checker up to 1949, together with modular-order
certificates for the Sophie Germain primes with primitive root 2 that occur.
-/


private def isPrimeOdd (n d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => decide (n < d * d)
  | fuel + 1 =>
    if n < d * d then true
    else if n % d == 0 then false
    else isPrimeOdd n (d + 2) fuel

private lemma not_dvd_of_isPrimeOdd {n d fuel : ℕ} (h : isPrimeOdd n d fuel = true) :
    ∀ k, d ≤ k → k * k ≤ n → k % 2 = d % 2 → ¬ k ∣ n := by
  induction fuel generalizing d with
  | zero =>
    simp only [isPrimeOdd, decide_eq_true_eq] at h
    intro k hk hksq _ _
    have := Nat.mul_le_mul hk hk
    omega
  | succ fuel ih =>
    simp only [isPrimeOdd] at h
    by_cases hlt : n < d * d
    · intro k hk hksq _ _
      have := Nat.mul_le_mul hk hk
      omega
    · rw [if_neg hlt] at h
      by_cases hmod : n % d = 0
      · simp [hmod] at h
      · have hmodb : (n % d == 0) = false := beq_false_of_ne hmod
        rw [hmodb] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        intro k hk hksq hpar hdvd
        by_cases hkeq : k = d
        · subst hkeq
          exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih h k (by omega) hksq (by omega) hdvd

private def isPrimeCheck (n : ℕ) : Bool :=
  decide (2 ≤ n) && ((n == 2 || n % 2 == 1) && isPrimeOdd n 3 40)

private lemma prime_of_isPrimeCheck {n : ℕ} (h : isPrimeCheck n = true) : n.Prime := by
  simp only [isPrimeCheck, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨hn, hodd, hchk⟩
  rcases hodd with rfl | h2
  · exact Nat.prime_two
  · rw [Nat.prime_def_lt]
    refine ⟨hn, fun m hmlt hdvd => ?_⟩
    by_contra hm1
    have hm2 : 2 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · rw [zero_dvd_iff] at hdvd; omega
      · omega
    obtain ⟨q, hq⟩ := hdvd
    have hq2 : 2 ≤ q := by
      rcases q with _ | _ | q
      · simp at hq; omega
      · simp at hq; omega
      · omega
    by_cases hmq : m ≤ q
    · have hmsq : m * m ≤ n := by rw [hq]; exact Nat.mul_le_mul_left m hmq
      have hm_dvd : m ∣ n := ⟨q, hq⟩
      have hm_odd : m % 2 = 1 := by
        by_contra hne
        have : 2 ∣ n := dvd_trans (Nat.dvd_of_mod_eq_zero (by omega)) hm_dvd
        have := Nat.mod_eq_zero_of_dvd this
        omega
      exact not_dvd_of_isPrimeOdd hchk m (by omega) hmsq hm_odd hm_dvd
    · have hqsq : q * q ≤ n := by rw [hq]; exact Nat.mul_le_mul_right q (by omega)
      have hq_dvd : q ∣ n := ⟨m, by rw [hq, mul_comm]⟩
      have hq_odd : q % 2 = 1 := by
        by_contra hne
        have : 2 ∣ n := dvd_trans (Nat.dvd_of_mod_eq_zero (by omega)) hq_dvd
        have := Nat.mod_eq_zero_of_dvd this
        omega
      exact not_dvd_of_isPrimeOdd hchk q (by omega) hqsq hq_odd hq_dvd

private def hasDivFrom (n d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    if decide (d < n) && (n % d == 0) then true
    else hasDivFrom n (d + 1) fuel

private lemma not_prime_of_hasDiv {n d fuel : ℕ} (h : hasDivFrom n d fuel = true)
    (hd : 2 ≤ d) : ¬ n.Prime := by
  induction fuel generalizing d with
  | zero => cases h
  | succ fuel ih =>
    simp only [hasDivFrom] at h
    split_ifs at h with hcond
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      intro hp
      rw [Nat.prime_def_lt] at hp
      have := hp.2 d hcond.1 (Nat.dvd_of_mod_eq_zero hcond.2)
      omega
    · exact ih h (by omega)

private def isNotPrimeCheck (n : ℕ) : Bool :=
  decide (n < 2) || hasDivFrom n 2 50

private lemma not_prime_of_check {n : ℕ} (h : isNotPrimeCheck n = true) : ¬ n.Prime := by
  simp only [isNotPrimeCheck, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with hlt | hdiv
  · intro hp; have := hp.two_le; omega
  · exact not_prime_of_hasDiv hdiv (by omega)

private def checkSpan (cur fuel : ℕ) (ps : List ℕ) : Bool :=
  match fuel with
  | 0 => ps.isEmpty
  | fuel + 1 =>
    match ps with
    | [] => isNotPrimeCheck cur && checkSpan (cur + 1) fuel []
    | p :: rest =>
      if cur == p then isPrimeCheck p && checkSpan (cur + 1) fuel rest
      else isNotPrimeCheck cur && checkSpan (cur + 1) fuel (p :: rest)

private lemma checkSpan_sound {cur idx fuel : ℕ} {ps : List ℕ}
    (h : checkSpan cur fuel ps = true)
    (hcnt : Nat.count Nat.Prime cur = idx) :
    Nat.count Nat.Prime (cur + fuel) = idx + ps.length ∧
    ∀ (k : ℕ) (hk : k < ps.length), Nat.nth Nat.Prime (idx + k) = ps[k] := by
  induction fuel generalizing cur idx ps with
  | zero =>
    cases ps with
    | nil => simp [hcnt]
    | cons p rest => simp [checkSpan] at h
  | succ fuel ih =>
    cases ps with
    | nil =>
      simp only [checkSpan, Bool.and_eq_true] at h
      have hnp : ¬ cur.Prime := not_prime_of_check h.1
      have hnext : Nat.count Nat.Prime (cur + 1) = idx := by
        rw [Nat.count_succ, if_neg hnp, Nat.add_zero, hcnt]
      have ⟨hc, _⟩ := ih h.2 hnext
      refine ⟨?_, fun k hk => absurd hk (by simp)⟩
      have heq : cur + (fuel + 1) = (cur + 1) + fuel := by omega
      rw [heq, hc]
    | cons p rest =>
      simp only [checkSpan] at h
      split_ifs at h with heq
      · simp only [beq_iff_eq] at heq
        subst heq
        simp only [Bool.and_eq_true] at h
        have hp : cur.Prime := prime_of_isPrimeCheck h.1
        have hnext : Nat.count Nat.Prime (cur + 1) = idx + 1 := by
          rw [Nat.count_succ, if_pos hp, hcnt]
        have ⟨hc, hnth⟩ := ih h.2 hnext
        refine ⟨?_, ?_⟩
        · have heq2 : cur + (fuel + 1) = (cur + 1) + fuel := by omega
          rw [heq2, hc]; simp; omega
        · intro k hk
          cases k with
          | zero =>
            simp only [Nat.add_zero, List.getElem_cons_zero]
            rw [← hcnt]
            exact Nat.nth_count hp
          | succ k' =>
            have hk' : k' < rest.length := by simp at hk; omega
            have hidx : idx + (k' + 1) = (idx + 1) + k' := by omega
            rw [hidx]
            simpa using hnth k' hk'
      · simp only [Bool.and_eq_true] at h
        have hnp : ¬ cur.Prime := not_prime_of_check h.1
        have hnext : Nat.count Nat.Prime (cur + 1) = idx := by
          rw [Nat.count_succ, if_neg hnp, Nat.add_zero, hcnt]
        have ⟨hc, hnth⟩ := ih h.2 hnext
        refine ⟨?_, hnth⟩
        have heq2 : cur + (fuel + 1) = (cur + 1) + fuel := by omega
        rw [heq2, hc]

private lemma checkSpan_next {c1 c2 n1 n2 f : ℕ} {ps1 ps2 : List ℕ}
    (h1 : Nat.count Nat.Prime c1 = n1 ∧
          ∀ (k : ℕ) (hk : k < ps1.length), Nat.nth Nat.Prime k = ps1[k])
    (hlen : ps1.length = n1)
    (h2 : checkSpan c1 f ps2 = true)
    (hc : c1 + f = c2)
    (hn : n1 + ps2.length = n2) :
    Nat.count Nat.Prime c2 = n2 ∧
    ∀ (k : ℕ) (hk : k < (ps1 ++ ps2).length), Nat.nth Nat.Prime k = (ps1 ++ ps2)[k] := by
  have ⟨hc2, hn2⟩ := checkSpan_sound h2 h1.1
  rw [hc, hn] at hc2
  refine ⟨hc2, fun k hk => ?_⟩
  by_cases hlt : k < ps1.length
  · rw [List.getElem_append_left hlt]; exact h1.2 k hlt
  · have hk2 : k - ps1.length < ps2.length := by rw [List.length_append] at hk; omega
    rw [List.getElem_append_right (by omega)]
    have hidx : n1 + (k - ps1.length) = k := by omega
    simpa [hidx] using hn2 (k - ps1.length) hk2


private def q0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]
private def q1 : List ℕ := [101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199]
private def q2 : List ℕ := [211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293]
private def q3 : List ℕ := [307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397]
private def q4 : List ℕ := [401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499]
private def q5 : List ℕ := [503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599]
private def q6 : List ℕ := [601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691]
private def q7 : List ℕ := [701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797]
private def q8 : List ℕ := [809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887]
private def q9 : List ℕ := [907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997]
private def q10 : List ℕ := [1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097]
private def q11 : List ℕ := [1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193]
private def q12 : List ℕ := [1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297]
private def q13 : List ℕ := [1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399]
private def q14 : List ℕ := [1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499]
private def q15 : List ℕ := [1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597]
private def q16 : List ℕ := [1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699]
private def q17 : List ℕ := [1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789]
private def q18 : List ℕ := [1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889]
private def q19 : List ℕ := [1901, 1907, 1913, 1931, 1933, 1949]

private def allPrimes : List ℕ :=
  (((((((((((((((((((q0 ++ q1) ++ q2) ++ q3) ++ q4) ++ q5) ++ q6) ++ q7) ++ q8) ++ q9) ++ q10) ++ q11) ++ q12) ++ q13) ++ q14) ++ q15) ++ q16) ++ q17) ++ q18) ++ q19)

set_option maxRecDepth 4096 in
private lemma allPrimes_spec :
    ∀ (j : ℕ) (hj : j < allPrimes.length), Nat.nth Nat.Prime j = allPrimes[j] := by
  have s0 : Nat.count Nat.Prime 100 = 25 ∧
      ∀ k (hk : k < q0.length), Nat.nth Nat.Prime k = q0[k] := by
    have ⟨hc, hn⟩ := checkSpan_sound (show checkSpan 0 100 q0 = true from rfl) (Nat.count_zero Nat.Prime)
    exact ⟨hc, fun k hk => by simpa using hn k hk⟩
  have s1 := checkSpan_next s0 rfl (show checkSpan 100 100 q1 = true from rfl) rfl rfl
  have s2 := checkSpan_next s1 rfl (show checkSpan 200 100 q2 = true from rfl) rfl rfl
  have s3 := checkSpan_next s2 rfl (show checkSpan 300 100 q3 = true from rfl) rfl rfl
  have s4 := checkSpan_next s3 rfl (show checkSpan 400 100 q4 = true from rfl) rfl rfl
  have s5 := checkSpan_next s4 rfl (show checkSpan 500 100 q5 = true from rfl) rfl rfl
  have s6 := checkSpan_next s5 rfl (show checkSpan 600 100 q6 = true from rfl) rfl rfl
  have s7 := checkSpan_next s6 rfl (show checkSpan 700 100 q7 = true from rfl) rfl rfl
  have s8 := checkSpan_next s7 rfl (show checkSpan 800 100 q8 = true from rfl) rfl rfl
  have s9 := checkSpan_next s8 rfl (show checkSpan 900 100 q9 = true from rfl) rfl rfl
  have s10 := checkSpan_next s9 rfl (show checkSpan 1000 100 q10 = true from rfl) rfl rfl
  have s11 := checkSpan_next s10 rfl (show checkSpan 1100 100 q11 = true from rfl) rfl rfl
  have s12 := checkSpan_next s11 rfl (show checkSpan 1200 100 q12 = true from rfl) rfl rfl
  have s13 := checkSpan_next s12 rfl (show checkSpan 1300 100 q13 = true from rfl) rfl rfl
  have s14 := checkSpan_next s13 rfl (show checkSpan 1400 100 q14 = true from rfl) rfl rfl
  have s15 := checkSpan_next s14 rfl (show checkSpan 1500 100 q15 = true from rfl) rfl rfl
  have s16 := checkSpan_next s15 rfl (show checkSpan 1600 100 q16 = true from rfl) rfl rfl
  have s17 := checkSpan_next s16 rfl (show checkSpan 1700 100 q17 = true from rfl) rfl rfl
  have s18 := checkSpan_next s17 rfl (show checkSpan 1800 100 q18 = true from rfl) rfl rfl
  have s19 := checkSpan_next s18 rfl (show checkSpan 1900 50 q19 = true from rfl) rfl rfl
  exact s19.2

private def powModFuel (a e m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | fuel + 1 =>
    if e == 0 then 1 % m
    else
      let h := powModFuel a (e / 2) m fuel
      let sq := (h * h) % m
      if e % 2 == 0 then sq else (a * sq) % m

private lemma powModFuel_eq (a e m fuel : ℕ) (hfuel : e < 2 ^ fuel) :
    ((powModFuel a e m fuel : ℕ) : ZMod m) = ((a : ZMod m) ^ e) := by
  induction fuel generalizing e with
  | zero =>
    simp only [pow_zero] at hfuel
    have : e = 0 := by omega
    subst this
    simp [powModFuel, ZMod.natCast_mod]
  | succ fuel ih =>
    simp only [powModFuel]
    split_ifs with he0 hmod
    · simp only [beq_iff_eq] at he0
      subst he0
      simp [ZMod.natCast_mod]
    · simp only [beq_iff_eq] at hmod
      have hdiv : e / 2 < 2 ^ fuel := Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hfuel)
      have heq : e = e / 2 + e / 2 := by omega
      rw [ZMod.natCast_mod, Nat.cast_mul, ih (e / 2) hdiv, ← pow_add, ← heq]
    · have hdiv : e / 2 < 2 ^ fuel := Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hfuel)
      have hpar : e % 2 ≠ 0 := fun h => hmod (beq_iff_eq.mpr h)
      have heq : e = e / 2 + e / 2 + 1 := by omega
      rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul,
          ih (e / 2) hdiv, ← pow_add, ← pow_succ', ← heq]

private lemma zmod_ne_one_of_lt {p r : ℕ} (h1 : 1 < r) (hr : r < p) :
    (r : ZMod p) ≠ 1 := by
  intro heq
  rw [← Nat.cast_one] at heq
  have hval := congrArg ZMod.val heq
  rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt (by omega)] at hval
  omega

private lemma two_pow_eq_one_of_powMod {p e : ℕ} (he : e < 2 ^ 12)
    (h : powModFuel 2 e p 12 = 1) : (2 : ZMod p) ^ e = 1 := by
  have h1 := powModFuel_eq 2 e p 12 he
  rw [h, Nat.cast_one] at h1
  simpa using h1.symm

private lemma two_pow_ne_one_of_cert {p e : ℕ} (he : e < 2 ^ 12)
    (h : (decide (1 < powModFuel 2 e p 12) && decide (powModFuel 2 e p 12 < p)) = true) :
    (2 : ZMod p) ^ e ≠ 1 := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 := powModFuel_eq 2 e p 12 he
  simp only [Nat.cast_ofNat] at h1
  rw [← h1]
  exact zmod_ne_one_of_lt h.1 h.2

private lemma orderOf_eq_of_dvd_check {G : Type*} [Monoid G] {x : G} {n : ℕ}
    (hn : 0 < n) (hx : x ^ n = 1)
    (hd : ∀ q : ℕ, q.Prime → q ∣ n → x ^ (n / q) ≠ 1) :
    orderOf x = n := by
  have hdvd : orderOf x ∣ n := orderOf_dvd_of_pow_eq_one hx
  have hpos : 0 < orderOf x := Nat.pos_of_dvd_of_pos hdvd hn
  by_contra hne
  obtain ⟨k, hk⟩ := hdvd
  have hk1 : k ≠ 1 := by intro h; subst h; simp at hk; exact hne hk.symm
  have hk2 : 2 ≤ k := by
    rcases k with _ | _ | k
    · simp at hk; omega
    · exact absurd rfl hk1
    · omega
  obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
  have hqn : q ∣ n := dvd_trans hqk ⟨orderOf x, by rw [hk, mul_comm]⟩
  obtain ⟨m, hm⟩ := hqk
  have hdiv : n / q = orderOf x * m := by
    have : n = q * (orderOf x * m) := by rw [hk, hm]; ring
    rw [this, Nat.mul_div_cancel_left _ hq.pos]
  apply hd q hq hqn
  rw [hdiv, pow_mul, pow_orderOf_eq_one, one_pow]

private lemma good_of_two_factors {p q1 a1 q2 a2 : ℕ}
    (hp_chk : isPrimeCheck p = true) (h2p_chk : isPrimeCheck (2 * p + 1) = true)
    (hpos : 0 < p - 1) (hbound : p - 1 < 2 ^ 12)
    (hfermat : powModFuel 2 (p - 1) p 12 = 1) (hfac : p - 1 = q1 ^ a1 * q2 ^ a2)
    (hq1 : isPrimeCheck q1 = true) (hq2 : isPrimeCheck q2 = true)
    (hc1 : (decide (1 < powModFuel 2 ((p - 1) / q1) p 12) &&
            decide (powModFuel 2 ((p - 1) / q1) p 12 < p)) = true)
    (hc2 : (decide (1 < powModFuel 2 ((p - 1) / q2) p 12) &&
            decide (powModFuel 2 ((p - 1) / q2) p 12 < p)) = true) :
    OMA.S_oeis_a235987.PrimRootTwo p ∧ (2 * p + 1).Prime := by
  refine ⟨⟨prime_of_isPrimeCheck hp_chk,
    orderOf_eq_of_dvd_check hpos (two_pow_eq_one_of_powMod hbound hfermat) ?_⟩,
    prime_of_isPrimeCheck h2p_chk⟩
  intro q hq hdvd
  rw [hfac] at hdvd
  rcases hq.dvd_mul.mp hdvd with h1 | h2
  · have := (Nat.prime_dvd_prime_iff_eq hq (prime_of_isPrimeCheck hq1)).mp (hq.dvd_of_dvd_pow h1)
    subst this
    exact two_pow_ne_one_of_cert (lt_of_le_of_lt (Nat.div_le_self _ _) hbound) hc1
  · have := (Nat.prime_dvd_prime_iff_eq hq (prime_of_isPrimeCheck hq2)).mp (hq.dvd_of_dvd_pow h2)
    subst this
    exact two_pow_ne_one_of_cert (lt_of_le_of_lt (Nat.div_le_self _ _) hbound) hc2

private lemma good_of_three_factors {p q1 a1 q2 a2 q3 a3 : ℕ}
    (hp_chk : isPrimeCheck p = true) (h2p_chk : isPrimeCheck (2 * p + 1) = true)
    (hpos : 0 < p - 1) (hbound : p - 1 < 2 ^ 12)
    (hfermat : powModFuel 2 (p - 1) p 12 = 1)
    (hfac : p - 1 = q1 ^ a1 * (q2 ^ a2 * q3 ^ a3))
    (hq1 : isPrimeCheck q1 = true) (hq2 : isPrimeCheck q2 = true) (hq3 : isPrimeCheck q3 = true)
    (hc1 : (decide (1 < powModFuel 2 ((p - 1) / q1) p 12) &&
            decide (powModFuel 2 ((p - 1) / q1) p 12 < p)) = true)
    (hc2 : (decide (1 < powModFuel 2 ((p - 1) / q2) p 12) &&
            decide (powModFuel 2 ((p - 1) / q2) p 12 < p)) = true)
    (hc3 : (decide (1 < powModFuel 2 ((p - 1) / q3) p 12) &&
            decide (powModFuel 2 ((p - 1) / q3) p 12 < p)) = true) :
    OMA.S_oeis_a235987.PrimRootTwo p ∧ (2 * p + 1).Prime := by
  refine ⟨⟨prime_of_isPrimeCheck hp_chk,
    orderOf_eq_of_dvd_check hpos (two_pow_eq_one_of_powMod hbound hfermat) ?_⟩,
    prime_of_isPrimeCheck h2p_chk⟩
  intro q hq hdvd
  rw [hfac] at hdvd
  rcases hq.dvd_mul.mp hdvd with h1 | h23
  · have := (Nat.prime_dvd_prime_iff_eq hq (prime_of_isPrimeCheck hq1)).mp (hq.dvd_of_dvd_pow h1)
    subst this
    exact two_pow_ne_one_of_cert (lt_of_le_of_lt (Nat.div_le_self _ _) hbound) hc1
  · rcases hq.dvd_mul.mp h23 with h2 | h3
    · have := (Nat.prime_dvd_prime_iff_eq hq (prime_of_isPrimeCheck hq2)).mp (hq.dvd_of_dvd_pow h2)
      subst this
      exact two_pow_ne_one_of_cert (lt_of_le_of_lt (Nat.div_le_self _ _) hbound) hc2
    · have := (Nat.prime_dvd_prime_iff_eq hq (prime_of_isPrimeCheck hq3)).mp (hq.dvd_of_dvd_pow h3)
      subst this
      exact two_pow_ne_one_of_cert (lt_of_le_of_lt (Nat.div_le_self _ _) hbound) hc3


private def isGoodP (p : ℕ) : Bool :=
  p == 29 || (p == 53 || (p == 83 || (p == 131 || (p == 173 || (p == 179 || (p == 293 || (p == 419 || (p == 443 || (p == 491 || (p == 509 || (p == 653 || (p == 659 || (p == 1019 || (p == 1229 || (p == 1451 || (p == 1499 || (p == 1901 || (p == 2069))))))))))))))))))

private lemma goodP_of_bool {p : ℕ} (h : isGoodP p = true) :
    OMA.S_oeis_a235987.PrimRootTwo p ∧ (2 * p + 1).Prime := by
  simp only [isGoodP, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact good_of_two_factors (q1 := 2) (a1 := 2) (q2 := 7) (a2 := 1)
      rfl rfl (by omega) (by omega) rfl rfl rfl rfl rfl rfl
  · exact good_of_two_factors (q1 := 2) (a1 := 2) (q2 := 13) (a2 := 1)
      rfl rfl (by omega) (by omega) rfl rfl rfl rfl rfl rfl
  · exact good_of_two_factors (q1 := 2) (a1 := 1) (q2 := 41) (a2 := 1)
      rfl rfl (by omega) (by omega) rfl rfl rfl rfl rfl rfl
  · exact good_of_three_factors (q1 := 2) (a1 := 1) (q2 := 5) (a2 := 1) (q3 := 13) (a3 := 1)
      rfl rfl (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl
  · exact good_of_two_factors (q1 := 2) (a1 := 2) (q2 := 43) (a2 := 1)
      rfl rfl (by omega) (by omega) rfl rfl rfl rfl rfl rfl
  · exact good_of_two_factors (q1 := 2) (a1 := 1) (q2 := 89) (a2 := 1)
      rfl rfl (by omega) (by omega) rfl rfl rfl rfl rfl rfl
  · exact good_of_two_factors (q1 := 2) (a1 := 2) (q2 := 73) (a2 := 1)
      rfl rfl (by omega) (by omega) rfl rfl rfl rfl rfl rfl
  · exact good_of_three_factors (q1 := 2) (a1 := 1) (q2 := 11) (a2 := 1) (q3 := 19) (a3 := 1)
      rfl rfl (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl
  · exact good_of_three_factors (q1 := 2) (a1 := 1) (q2 := 13) (a2 := 1) (q3 := 17) (a3 := 1)
      rfl rfl (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl
  · exact good_of_three_factors (q1 := 2) (a1 := 1) (q2 := 5) (a2 := 1) (q3 := 7) (a3 := 2)
      rfl rfl (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl
  · exact good_of_two_factors (q1 := 2) (a1 := 2) (q2 := 127) (a2 := 1)
      rfl rfl (by omega) (by omega) rfl rfl rfl rfl rfl rfl
  · exact good_of_two_factors (q1 := 2) (a1 := 2) (q2 := 163) (a2 := 1)
      rfl rfl (by omega) (by omega) rfl rfl rfl rfl rfl rfl
  · exact good_of_three_factors (q1 := 2) (a1 := 1) (q2 := 7) (a2 := 1) (q3 := 47) (a3 := 1)
      rfl rfl (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl
  · exact good_of_two_factors (q1 := 2) (a1 := 1) (q2 := 509) (a2 := 1)
      rfl rfl (by omega) (by omega) rfl rfl rfl rfl rfl rfl
  · exact good_of_two_factors (q1 := 2) (a1 := 2) (q2 := 307) (a2 := 1)
      rfl rfl (by omega) (by omega) rfl rfl rfl rfl rfl rfl
  · exact good_of_three_factors (q1 := 2) (a1 := 1) (q2 := 5) (a2 := 2) (q3 := 29) (a3 := 1)
      rfl rfl (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl
  · exact good_of_three_factors (q1 := 2) (a1 := 1) (q2 := 7) (a2 := 1) (q3 := 107) (a3 := 1)
      rfl rfl (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl
  · exact good_of_three_factors (q1 := 2) (a1 := 2) (q2 := 5) (a2 := 2) (q3 := 19) (a3 := 1)
      rfl rfl (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl
  · exact good_of_three_factors (q1 := 2) (a1 := 2) (q2 := 11) (a2 := 1) (q3 := 47) (a3 := 1)
      rfl rfl (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl

private def prodPow : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ e * prodPow rest

private def evalPhi : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest =>
    (match e with
     | 0 => 1
     | e' + 1 => p ^ e' * (p - 1)) * evalPhi rest

private def allCoprime (p : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (q, _) :: rest => (p != q) && allCoprime p rest

private def validFact : List (ℕ × ℕ) → Bool
  | [] => true
  | (p, e) :: rest =>
    isPrimeCheck p && ((e != 0) && (allCoprime p rest && validFact rest))

private lemma coprime_of_allCoprime {p e : ℕ} {fs : List (ℕ × ℕ)}
    (hp : p.Prime) (hcp : allCoprime p fs = true) (hvf : validFact fs = true) :
    Nat.Coprime (p ^ e) (prodPow fs) := by
  induction fs with
  | nil => simp [prodPow]
  | cons hd rest ih =>
    rcases hd with ⟨q, f⟩
    simp only [allCoprime, Bool.and_eq_true, bne_iff_ne] at hcp
    simp only [validFact, Bool.and_eq_true, bne_iff_ne] at hvf
    rcases hvf with ⟨hq_chk, _, _, hrest⟩
    have hq : q.Prime := prime_of_isPrimeCheck hq_chk
    have hpq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hcp.1
    simp only [prodPow]
    exact (hpq.pow e f).mul_right (ih hcp.2 hrest)

private lemma totient_of_fact {m : ℕ} {fs : List (ℕ × ℕ)}
    (hprod : prodPow fs = m) (hvalid : validFact fs = true) :
    Nat.totient m = evalPhi fs := by
  subst hprod
  induction fs with
  | nil => simp [prodPow, evalPhi]
  | cons hd rest ih =>
    rcases hd with ⟨p, e⟩
    simp only [validFact, Bool.and_eq_true, bne_iff_ne] at hvalid
    rcases hvalid with ⟨hp_chk, he_ne, hcp, hrest⟩
    have hp : p.Prime := prime_of_isPrimeCheck hp_chk
    have hcop : Nat.Coprime (p ^ e) (prodPow rest) := coprime_of_allCoprime hp hcp hrest
    simp only [prodPow, evalPhi]
    rw [Nat.totient_mul hcop, ih hrest]
    cases e with
    | zero => exact absurd rfl he_ne
    | succ e' => rw [Nat.totient_prime_pow_succ hp]

private def nthOpt : List ℕ → ℕ → Option ℕ
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nthOpt xs n

private lemma eq_getElem_of_nthOpt {L : List ℕ} {i x : ℕ} (h : nthOpt L i = some x) :
    ∃ hi : i < L.length, L[i] = x := by
  induction L generalizing i with
  | nil => simp [nthOpt] at h
  | cons a as ih =>
    cases i with
    | zero => simp [nthOpt] at h; exact ⟨by simp, h⟩
    | succ i' =>
      simp only [nthOpt] at h
      obtain ⟨hi, heq⟩ := ih h
      exact ⟨by simp; omega, by simpa using heq⟩

private def checkEntry (n j : ℕ) (fs : List (ℕ × ℕ)) (p pj : ℕ) : Bool :=
  decide (j + 1 < n) &&
  ((prodPow fs == n - (j + 1)) &&
  (validFact fs &&
  ((pj + evalPhi fs == p) &&
  isGoodP p)))

private lemma checkEntry_sound {n j : ℕ} {fs : List (ℕ × ℕ)} {p pj : ℕ}
    (h : checkEntry n j fs p pj = true) :
    j + 1 < n ∧ Nat.totient (n - (j + 1)) = evalPhi fs ∧
    pj + evalPhi fs = p ∧ isGoodP p = true := by
  simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨hj, hprod, hvf, hsum, hgood⟩
  exact ⟨hj, totient_of_fact hprod hvf, hsum, hgood⟩

private def checkWitnesses (lo : ℕ) (ws : List (ℕ × List (ℕ × ℕ) × ℕ)) (ps : List ℕ) : Bool :=
  match ws with
  | [] => true
  | (j, fs, p) :: rest =>
    match nthOpt ps j with
    | none => false
    | some pj => checkEntry lo j fs p pj && checkWitnesses (lo + 1) rest ps

private lemma checkWitnesses_sound {lo : ℕ} {ws : List (ℕ × List (ℕ × ℕ) × ℕ)} {ps : List ℕ}
    (hnth : ∀ (j : ℕ) (hj : j < ps.length), Nat.nth Nat.Prime j = ps[j])
    (hchk : checkWitnesses lo ws ps = true) :
    ∀ n : ℕ, lo ≤ n → n < lo + ws.length →
      ∃ j : ℕ, j + 1 < n ∧
        OMA.S_oeis_a235987.PrimRootTwo (Nat.nth Nat.Prime j + Nat.totient (n - (j + 1))) ∧
        (2 * (Nat.nth Nat.Prime j + Nat.totient (n - (j + 1))) + 1).Prime := by
  induction ws generalizing lo with
  | nil => intro n h1 h2; simp at h2; omega
  | cons w rest ih =>
    rcases w with ⟨j, fs, p⟩
    simp only [checkWitnesses] at hchk
    cases hget : nthOpt ps j with
    | none => simp [hget] at hchk
    | some pj =>
      simp only [hget, Bool.and_eq_true] at hchk
      intro n hlo hhi
      by_cases hneq : n = lo
      · subst hneq
        obtain ⟨hjlt, hpj⟩ := eq_getElem_of_nthOpt hget
        have hnth_j : Nat.nth Nat.Prime j = pj := by rw [hnth j hjlt, hpj]
        obtain ⟨hj_lt, hphi, hsum, hgood⟩ := checkEntry_sound hchk.1
        refine ⟨j, hj_lt, ?_⟩
        rw [hnth_j, hphi, hsum]
        exact goodP_of_bool hgood
      · exact ih hchk.2 n (by omega) (by simp at hhi ⊢; omega)


private def chunk0 : List (ℕ × List (ℕ × ℕ) × ℕ) := [
  (34, [(2, 4), (19, 1)], 293), (5, [(2, 1), (167, 1)], 179), (15, [(5, 2), (13, 1)], 293), (1, [(2, 2), (5, 1), (17, 1)], 131), (63, [(3, 2), (31, 1)], 491),
  (19, [(2, 2), (3, 4)], 179), (6, [(2, 1), (13, 2)], 173), (40, [(5, 1), (61, 1)], 419), (1, [(3, 1), (5, 1), (23, 1)], 179), (30, [(317, 1)], 443),
  (4, [(2, 3), (43, 1)], 179), (3, [(2, 1), (173, 1)], 179), (8, [(2, 1), (3, 2), (19, 1)], 131), (227, [(2, 2), (31, 1)], 1499), (33, [(11, 1), (29, 1)], 419),
  (40, [(313, 1)], 491), (4, [(2, 1), (5, 2), (7, 1)], 131), (7, [(2, 2), (3, 1), (29, 1)], 131), (37, [(11, 1), (29, 1)], 443), (1, [(2, 2), (89, 1)], 179),
  (22, [(2, 4), (3, 1), (7, 1)], 179), (7, [(2, 5), (11, 1)], 179), (5, [(5, 1), (71, 1)], 293), (19, [(2, 1), (3, 2), (19, 1)], 179), (76, [(2, 1), (11, 1), (13, 1)], 509),
  (61, [(2, 1), (151, 1)], 443), (27, [(337, 1)], 443), (15, [(2, 1), (5, 2), (7, 1)], 173), (16, [(2, 1), (5, 2), (7, 1)], 179), (2, [(5, 1), (73, 1)], 293),
  (19, [(349, 1)], 419), (1, [(2, 4), (23, 1)], 179), (4, [(2, 1), (3, 1), (61, 1)], 131), (18, [(353, 1)], 419), (68, [(2, 4), (19, 1)], 491),
  (9, [(2, 2), (7, 1), (13, 1)], 173), (68, [(2, 1), (3, 2), (17, 1)], 443), (40, [(5, 1), (67, 1)], 443), (4, [(2, 2), (3, 1), (31, 1)], 131), (34, [(7, 3)], 443),
  (53, [(5, 2), (13, 1)], 491), (5, [(2, 1), (11, 1), (17, 1)], 173), (44, [(2, 4), (3, 1), (7, 1)], 293), (7, [(2, 1), (11, 1), (17, 1)], 179), (15, [(367, 1)], 419),
  (20, [(3, 1), (11, 2)], 293), (15, [(3, 2), (41, 1)], 293), (1, [(2, 7), (3, 1)], 131), (8, [(2, 1), (3, 3), (7, 1)], 131), (14, [(373, 1)], 419),
]

private def chunk1 : List (ℕ × List (ℕ × ℕ) × ℕ) := [
  (16, [(2, 2), (3, 1), (31, 1)], 179), (9, [(2, 2), (5, 1), (19, 1)], 173), (100, [(2, 1), (5, 1), (29, 1)], 659), (12, [(379, 1)], 419), (19, [(373, 1)], 443),
  (12, [(3, 1), (127, 1)], 293), (2, [(2, 3), (7, 2)], 173), (34, [(19, 2)], 491), (4, [(2, 3), (7, 2)], 179), (19, [(2, 1), (3, 3), (7, 1)], 179),
  (27, [(7, 1), (53, 1)], 419), (10, [(389, 1)], 419), (4, [(2, 2), (3, 2), (11, 1)], 131), (46, [(5, 1), (71, 1)], 491), (31, [(7, 1), (53, 1)], 443),
  (57, [(2, 1), (173, 1)], 443), (27, [(13, 1), (29, 1)], 443), (5, [(2, 4), (5, 2)], 173), (156, [(2, 1), (5, 3)], 1019), (7, [(2, 4), (5, 2)], 179),
  (2, [(2, 1), (7, 1), (29, 1)], 173), (1, [(2, 3), (3, 1), (17, 1)], 131), (4, [(2, 1), (7, 1), (29, 1)], 179), (14, [(397, 1)], 443), (16, [(2, 2), (3, 2), (11, 1)], 179),
  (4, [(409, 1)], 419), (12, [(2, 1), (3, 1), (67, 1)], 173), (5, [(2, 1), (5, 1), (41, 1)], 173), (14, [(2, 1), (3, 1), (67, 1)], 179), (7, [(2, 1), (5, 1), (41, 1)], 179),
  (24, [(2, 1), (197, 1)], 293), (16, [(13, 1), (31, 1)], 419), (57, [(3, 1), (11, 2)], 491), (69, [(2, 5), (11, 1)], 509), (27, [(5, 1), (79, 1)], 419),
  (6, [(3, 1), (139, 1)], 293), (33, [(17, 1), (23, 1)], 491), (22, [(13, 1), (31, 1)], 443), (12, [(2, 1), (3, 2), (23, 1)], 173), (36, [(17, 1), (23, 1)], 509),
  (14, [(2, 1), (3, 2), (23, 1)], 179), (6, [(3, 2), (47, 1)], 293), (160, [(2, 1), (3, 3), (5, 1)], 1019), (22, [(409, 1)], 491), (2, [(2, 1), (5, 1), (43, 1)], 173),
  (95, [(2, 1), (13, 2)], 659), (4, [(2, 1), (5, 1), (43, 1)], 179), (23, [(2, 2), (103, 1)], 293), (5, [(431, 1)], 443), (4, [(433, 1)], 443),
]

private def chunk2 : List (ℕ × List (ℕ × ℕ) × ℕ) := [
  (31, [(11, 1), (37, 1)], 491), (20, [(419, 1)], 491), (19, [(421, 1)], 491), (2, [(439, 1)], 443), (22, [(2, 2), (3, 1), (5, 1), (7, 1)], 179),
  (16, [(7, 1), (61, 1)], 419), (15, [(3, 1), (11, 1), (13, 1)], 293), (5, [(2, 3), (5, 1), (11, 1)], 173), (83, [(3, 1), (11, 2)], 653), (7, [(2, 3), (5, 1), (11, 1)], 179),
  (17, [(431, 1)], 491), (16, [(433, 1)], 491), (295, [(5, 1), (31, 1)], 2069), (14, [(19, 1), (23, 1)], 443), (21, [(431, 1)], 509),
  (9, [(2, 2), (3, 1), (37, 1)], 173), (4, [(2, 1), (3, 2), (5, 2)], 131), (38, [(3, 1), (139, 1)], 443), (41, [(5, 1), (83, 1)], 509), (2, [(5, 1), (7, 1), (13, 1)], 293),
  (7, [(11, 1), (41, 1)], 419), (53, [(2, 1), (7, 1), (29, 1)], 419), (60, [(2, 4), (5, 2)], 443), (1, [(2, 2), (5, 1), (23, 1)], 179), (13, [(449, 1)], 491),
  (18, [(5, 1), (89, 1)], 419), (13, [(11, 1), (41, 1)], 443), (9, [(2, 3), (3, 1), (19, 1)], 173), (4, [(2, 1), (3, 1), (7, 1), (11, 1)], 131), (25, [(2, 1), (13, 1), (17, 1)], 293),
  (61, [(11, 1), (37, 1)], 653), (40, [(3, 1), (11, 1), (13, 1)], 419), (46, [(2, 3), (53, 1)], 419), (10, [(461, 1)], 491), (9, [(463, 1)], 491),
  (25, [(2, 6), (7, 1)], 293), (88, [(2, 1), (193, 1)], 653), (153, [(2, 1), (7, 1), (23, 1)], 1019), (66, [(2, 1), (5, 1), (41, 1)], 491), (8, [(7, 1), (67, 1)], 419),
  (16, [(2, 1), (3, 1), (7, 1), (11, 1)], 179), (28, [(11, 1), (41, 1)], 509), (6, [(2, 1), (3, 1), (79, 1)], 173), (1, [(2, 5), (3, 1), (5, 1)], 131), (8, [(2, 1), (3, 1), (79, 1)], 179),
  (14, [(7, 1), (67, 1)], 443), (5, [(479, 1)], 491), (4, [(13, 1), (37, 1)], 443), (31, [(5, 1), (7, 1), (13, 1)], 419), (149, [(2, 1), (13, 2)], 1019),
]

private def chunk3 : List (ℕ × List (ℕ × ℕ) × ℕ) := [
  (61, [(7, 1), (61, 1)], 653), (2, [(487, 1)], 491), (4, [(2, 1), (3, 5)], 173), (16, [(5, 2), (19, 1)], 419), (2, [(2, 1), (5, 1), (7, 2)], 173),
  (185, [(2, 2), (7, 1), (11, 1)], 1229), (4, [(2, 1), (5, 1), (7, 2)], 179), (8, [(487, 1)], 509), (23, [(11, 1), (43, 1)], 509), (5, [(2, 2), (3, 1), (41, 1)], 173),
  (7, [(491, 1)], 509), (7, [(2, 2), (3, 1), (41, 1)], 179), (42, [(2, 1), (229, 1)], 419), (16, [(5, 1), (97, 1)], 443), (31, [(3, 1), (157, 1)], 443),
  (4, [(499, 1)], 509), (20, [(2, 2), (11, 2)], 293), (8, [(7, 1), (71, 1)], 443), (3, [(503, 1)], 509), (65, [(2, 1), (13, 1), (17, 1)], 509),
  (31, [(3, 2), (53, 1)], 443), (34, [(5, 2), (19, 1)], 509), (15, [(3, 2), (5, 1), (11, 1)], 293), (1, [(2, 1), (3, 1), (5, 1), (17, 1)], 131), (7, [(5, 1), (101, 1)], 419),
  (9, [(2, 3), (3, 2), (7, 1)], 173), (60, [(2, 1), (227, 1)], 509), (4, [(7, 1), (73, 1)], 443), (19, [(7, 1), (71, 1)], 491), (31, [(2, 1), (3, 5)], 293),
  (2, [(2, 2), (3, 1), (43, 1)], 173), (4, [(5, 1), (103, 1)], 419), (4, [(2, 2), (3, 1), (43, 1)], 179), (44, [(3, 2), (53, 1)], 509), (40, [(2, 1), (241, 1)], 419),
  (11, [(2, 9)], 293), (2, [(2, 1), (3, 2), (29, 1)], 173), (11, [(2, 1), (257, 1)], 293), (4, [(2, 1), (3, 2), (29, 1)], 179), (10, [(11, 1), (47, 1)], 491),
  (37, [(491, 1)], 653), (45, [(2, 2), (11, 2)], 419), (1, [(23, 2)], 509), (4, [(17, 1), (31, 1)], 491), (62, [(2, 1), (5, 1), (47, 1)], 491),
  (5, [(2, 4), (3, 1), (11, 1)], 173), (27, [(3, 1), (13, 2)], 419), (1, [(2, 1), (3, 1), (89, 1)], 179), (9, [(17, 1), (31, 1)], 509), (4, [(13, 1), (41, 1)], 491),
]

private def chunk4 : List (ℕ × List (ℕ × ℕ) × ℕ) := [
  (31, [(3, 1), (13, 2)], 443), (36, [(503, 1)], 659), (15, [(3, 1), (5, 2), (7, 1)], 293), (53, [(2, 3), (61, 1)], 491), (7, [(5, 1), (107, 1)], 443),
  (53, [(2, 1), (5, 1), (7, 2)], 419), (56, [(2, 3), (61, 1)], 509), (9, [(2, 3), (67, 1)], 293), (38, [(2, 2), (127, 1)], 419), (8, [(7, 2), (11, 1)], 443),
  (53, [(3, 2), (5, 1), (11, 1)], 491), (4, [(5, 1), (109, 1)], 443), (8, [(2, 1), (271, 1)], 293), (37, [(2, 1), (257, 1)], 419), (56, [(2, 4), (31, 1)], 509),
  (1, [(2, 3), (3, 1), (23, 1)], 179), (31, [(523, 1)], 653), (9, [(2, 1), (3, 1), (7, 1), (13, 1)], 173), (174, [(2, 1), (191, 1)], 1229), (2, [(3, 1), (5, 1), (37, 1)], 293),
  (19, [(7, 2), (11, 1)], 491), (16, [(3, 1), (181, 1)], 419), (6, [(2, 1), (277, 1)], 293), (2, [(13, 1), (43, 1)], 509), (6, [(2, 2), (139, 1)], 293),
  (57, [(2, 1), (11, 1), (23, 1)], 491), (88, [(2, 2), (7, 1), (17, 1)], 653), (12, [(7, 1), (79, 1)], 509), (39, [(17, 1), (31, 1)], 653), (5, [(2, 1), (281, 1)], 293),
  (48, [(2, 3), (5, 1), (13, 1)], 419), (53, [(2, 2), (3, 1), (43, 1)], 419), (4, [(2, 1), (283, 1)], 293), (22, [(3, 2), (61, 1)], 443), (39, [(13, 1), (41, 1)], 653),
  (5, [(2, 3), (71, 1)], 293), (27, [(547, 1)], 653), (49, [(2, 1), (263, 1)], 491), (1, [(5, 2), (23, 1)], 443), (34, [(3, 1), (181, 1)], 509),
  (13, [(5, 1), (113, 1)], 491), (9, [(2, 1), (3, 1), (5, 1), (19, 1)], 173), (31, [(3, 2), (61, 1)], 491), (24, [(557, 1)], 653), (17, [(5, 1), (113, 1)], 509),
  (34, [(3, 2), (61, 1)], 509), (48, [(2, 3), (67, 1)], 491), (25, [(2, 4), (5, 1), (7, 1)], 293), (2, [(2, 3), (73, 1)], 293), (2, [(3, 2), (5, 1), (13, 1)], 293),
]

private def chunk5 : List (ℕ × List (ℕ × ℕ) × ℕ) := [
  (60, [(2, 4), (3, 1), (11, 1)], 443), (15, [(2, 1), (7, 1), (41, 1)], 293), (2, [(2, 2), (3, 1), (7, 2)], 173), (77, [(2, 1), (257, 1)], 653), (4, [(2, 2), (3, 1), (7, 2)], 179),
  (22, [(571, 1)], 653), (2, [(2, 4), (37, 1)], 293), (16, [(3, 1), (193, 1)], 443), (97, [(499, 1)], 1019), (69, [(2, 4), (3, 1), (11, 1)], 509),
  (32, [(2, 1), (283, 1)], 419), (37, [(2, 1), (281, 1)], 443), (96, [(2, 3), (3, 2), (7, 1)], 653), (25, [(2, 6), (3, 2)], 293), (171, [(431, 1)], 1451),
  (77, [(2, 1), (263, 1)], 659), (34, [(2, 1), (3, 1), (5, 1), (19, 1)], 293), (5, [(2, 3), (3, 1), (5, 2)], 173), (1, [(5, 1), (11, 2)], 443), (7, [(2, 3), (3, 1), (5, 2)], 179),
  (46, [(2, 1), (281, 1)], 491), (51, [(2, 1), (3, 2), (31, 1)], 419), (2, [(2, 5), (19, 1)], 293), (8, [(3, 2), (67, 1)], 419), (40, [(2, 2), (11, 1), (13, 1)], 419),
  (53, [(2, 4), (5, 1), (7, 1)], 443), (12, [(2, 1), (7, 1), (43, 1)], 293), (31, [(2, 3), (73, 1)], 419), (15, [(601, 1)], 653), (14, [(3, 2), (67, 1)], 443),
  (29, [(19, 1), (31, 1)], 653), (38, [(7, 1), (83, 1)], 659), (204, [(2, 5), (13, 1)], 1451), (14, [(607, 1)], 653), (27, [(5, 1), (7, 1), (17, 1)], 491),
  (29, [(2, 1), (3, 3), (11, 1)], 293), (48, [(2, 6), (3, 2)], 419), (12, [(613, 1)], 653), (29, [(3, 1), (199, 1)], 509), (53, [(2, 1), (7, 1), (41, 1)], 491),
  (11, [(617, 1)], 653), (8, [(3, 3), (23, 1)], 419), (48, [(2, 1), (3, 1), (97, 1)], 419), (15, [(2, 3), (7, 1), (11, 1)], 293), (29, [(3, 2), (67, 1)], 509),
  (147, [(2, 1), (3, 5)], 1019), (243, [(17, 1), (23, 1)], 1901), (14, [(3, 3), (23, 1)], 443), (25, [(13, 1), (47, 1)], 653), (2, [(5, 1), (127, 1)], 509),
]

private def chunk6 : List (ℕ × List (ℕ × ℕ) × ℕ) := [
  (40, [(2, 1), (13, 1), (23, 1)], 443), (2, [(7, 2), (13, 1)], 509), (38, [(2, 1), (7, 1), (43, 1)], 419), (8, [(3, 1), (211, 1)], 443), (96, [(2, 1), (3, 1), (7, 1), (13, 1)], 653),
  (5, [(2, 1), (11, 1), (29, 1)], 293), (42, [(2, 1), (7, 1), (43, 1)], 443), (51, [(2, 1), (3, 3), (11, 1)], 419), (5, [(641, 1)], 653), (4, [(643, 1)], 653),
  (2, [(2, 1), (17, 1), (19, 1)], 293), (22, [(3, 1), (11, 1), (19, 1)], 443), (3, [(647, 1)], 653), (11, [(2, 7), (5, 1)], 293), (19, [(3, 1), (211, 1)], 491),
  (9, [(2, 2), (7, 1), (23, 1)], 293), (31, [(7, 1), (89, 1)], 659), (27, [(2, 2), (157, 1)], 419), (23, [(3, 1), (211, 1)], 509), (31, [(2, 1), (313, 1)], 443),
  (19, [(3, 2), (71, 1)], 491), (27, [(2, 3), (79, 1)], 419), (26, [(2, 1), (317, 1)], 419), (4, [(3, 2), (73, 1)], 443), (23, [(3, 2), (71, 1)], 509),
  (31, [(2, 3), (79, 1)], 443), (6, [(2, 1), (7, 1), (47, 1)], 293), (5, [(2, 2), (3, 1), (5, 1), (11, 1)], 173), (40, [(2, 1), (313, 1)], 491), (7, [(2, 2), (3, 1), (5, 1), (11, 1)], 179),
  (40, [(2, 2), (157, 1)], 491), (4, [(5, 1), (7, 1), (19, 1)], 443), (44, [(2, 1), (313, 1)], 509), (33, [(2, 1), (11, 1), (29, 1)], 419), (27, [(3, 1), (5, 1), (43, 1)], 443),
  (16, [(3, 2), (73, 1)], 491), (65, [(3, 1), (7, 1), (29, 1)], 653), (37, [(2, 1), (11, 1), (29, 1)], 443),
]

theorem OMA.solution : OMA.R_oeis_a235987_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi
  by_cases h0 : n < 389
  · exact checkWitnesses_sound allPrimes_spec
      (show checkWitnesses 339 chunk0 allPrimes = true from rfl) n hlo (by change n < 389; omega)
  · by_cases h1 : n < 439
    · exact checkWitnesses_sound allPrimes_spec
        (show checkWitnesses 389 chunk1 allPrimes = true from rfl) n (by omega) (by change n < 439; omega)
    · by_cases h2 : n < 489
      · exact checkWitnesses_sound allPrimes_spec
          (show checkWitnesses 439 chunk2 allPrimes = true from rfl) n (by omega) (by change n < 489; omega)
      · by_cases h3 : n < 539
        · exact checkWitnesses_sound allPrimes_spec
            (show checkWitnesses 489 chunk3 allPrimes = true from rfl) n (by omega) (by change n < 539; omega)
        · by_cases h4 : n < 589
          · exact checkWitnesses_sound allPrimes_spec
              (show checkWitnesses 539 chunk4 allPrimes = true from rfl) n (by omega) (by change n < 589; omega)
          · by_cases h5 : n < 639
            · exact checkWitnesses_sound allPrimes_spec
                (show checkWitnesses 589 chunk5 allPrimes = true from rfl) n (by omega) (by change n < 639; omega)
            · exact checkWitnesses_sound allPrimes_spec
                (show checkWitnesses 639 chunk6 allPrimes = true from rfl) n (by omega) (by change n < 677; omega)
