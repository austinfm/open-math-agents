import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Parts of this file are adapted from proofs/OeisA238585.conjecture_5.R1.H1.lean
-- by @fullstackzach: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA238585.conjecture_5.R1.H1.lean

/-! The band 450 < a <= 600 of the Beal descent: the hypotheses of the reduction force
a^i + b^j = c^j (from c^j - b^j = (c - b) * sum = (u v)^i), and they pin every variable into a
small box: j <= 299, u <= 3, v <= 600, c <= v, and for the ramified branch j <= 17, c <= 2v.
A kernel-checked boolean scan of that box, using the bound c^(j-1) <= v^i on c, shows that the
congruence conditions and a^i + b^j = c^j have no solution. -/

namespace OMA.BealB045

private def trialPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range (n.sqrt + 1)).all (fun d => decide (d < 2 ∨ n % d ≠ 0))

private theorem trialPrime_iff (n : ℕ) : trialPrime n = true ↔ n.Prime := by
  simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun d hd hs hdvd => ?_⟩
    rcases h d (by omega) with hl | hnd
    · omega
    · exact hnd (Nat.mod_eq_zero_of_dvd hdvd)
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun d hd => or_iff_not_imp_left.mpr (fun hl hmod => ?_)⟩
    exact h d (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hmod)

private def S (b c j : ℕ) : ℕ := ∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k)

private theorem S_ge {b c j : ℕ} (hj : 1 ≤ j) : c ^ (j - 1) ≤ S b c j := by
  unfold S
  have hmem : j - 1 ∈ Finset.range j := Finset.mem_range.mpr (by omega)
  have h := Finset.single_le_sum (f := fun k => c ^ k * b ^ (j - 1 - k))
      (fun i _ => Nat.zero_le _) hmem
  simpa using h

private theorem S_le {b c j : ℕ} (hbc : b < c) : S b c j ≤ j * c ^ (j - 1) := by
  unfold S
  have hterm : ∀ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k) ≤ c ^ (j - 1) := by
    intro k hk
    have hk' : k < j := Finset.mem_range.mp hk
    have hb : b ^ (j - 1 - k) ≤ c ^ (j - 1 - k) := pow_le_pow_left' (Nat.le_of_lt hbc) _
    calc c ^ k * b ^ (j - 1 - k) ≤ c ^ k * c ^ (j - 1 - k) := Nat.mul_le_mul_left _ hb
      _ = c ^ (j - 1) := by rw [← pow_add]; congr 1; omega
  calc S b c j = ∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k) := rfl
    _ ≤ ∑ k ∈ Finset.range j, c ^ (j - 1) := Finset.sum_le_sum hterm
    _ = j * c ^ (j - 1) := by simp

private theorem S_mul {b c j : ℕ} (hbc : b ≤ c) : S b c j * (c - b) = c ^ j - b ^ j :=
  geom_sum₂_mul_of_ge hbc j

private theorem two_pow_pred_gt : ∀ j : ℕ, 5 ≤ j → j < 2 ^ (j - 1) := by
  intro j hj
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 5 := ⟨j - 5, by omega⟩
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h1 : k + 5 < 2 ^ (k + 5 - 1) := ih (by omega)
    show k + 1 + 5 < 2 ^ (k + 1 + 5 - 1)
    have e : k + 1 + 5 - 1 = (k + 5 - 1) + 1 := by omega
    rw [e, pow_succ]
    have hpos : 0 < 2 ^ (k + 5 - 1) := by positivity
    omega

private def plist600 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599]

private theorem plist600_ok : plist600.all trialPrime = true := by decide +kernel

private theorem plist600_prime {q : ℕ} (hq : q ∈ plist600) : q.Prime :=
  (trialPrime_iff q).mp ((List.all_eq_true.mp plist600_ok) q hq)

private def pdok (v j : ℕ) : Bool :=
  plist600.all (fun q => !(Nat.beq (v % q) 0) || Nat.beq ((q - 1) % (2 * j)) 0)

private theorem pdok_of {v j : ℕ} (h : ∀ q : ℕ, q.Prime → q ∣ v → 2 * j ∣ q - 1) :
    pdok v j = true := by
  rw [pdok, List.all_eq_true]
  intro q hq
  have hqp := plist600_prime hq
  rw [Bool.or_eq_true]
  by_cases hd : q ∣ v
  · right
    have hm : (q - 1) % (2 * j) = 0 := Nat.mod_eq_zero_of_dvd (h q hqp hd)
    simp [hm]
  · left
    have hm : v % q ≠ 0 := fun h0 => hd (Nat.dvd_of_mod_eq_zero h0)
    have hb : Nat.beq (v % q) 0 = false := by
      rw [Bool.eq_false_iff]
      intro h
      exact hm (Nat.beq_eq.mp h)
    rw [hb]
    rfl

private def chiBox (v j i : ℕ) : ℕ :=
  if 2 * i ≤ j - 1 then 24 else v

private theorem chiBox_spec {v j i c : ℕ} (hj : 5 ≤ j) (hi : 1 ≤ i) (hij : i < j)
    (hv600 : v ≤ 600) :
    c ^ (j - 1) ≤ v ^ i → c ≤ v → c ≤ chiBox v j i := by
  intro hpow hcv
  unfold chiBox
  by_cases hc0 : c = 0
  · subst hc0
    omega
  · have hcpos : 0 < c := by omega
    split_ifs with h2i
    · have hpi : i ≠ 0 := by omega
      have h1 : (c ^ 2) ^ i ≤ v ^ i := by
        calc (c ^ 2) ^ i = c ^ (2 * i) := (pow_mul c 2 i).symm
          _ ≤ c ^ (j - 1) := Nat.pow_le_pow_right hcpos h2i
          _ ≤ v ^ i := hpow
      have h2 : c ^ 2 ≤ v := by
        by_contra hgt
        push_neg at hgt
        have := Nat.pow_lt_pow_left hgt hpi
        omega
      have h25 : c < 25 := by
        by_contra hge
        push_neg at hge
        have h3 : 25 * 25 ≤ c * c := Nat.mul_le_mul hge hge
        have h4 : c * c = c ^ 2 := (Nat.pow_two c).symm
        omega
      omega
    · exact hcv

private def guardI (u v j i : ℕ) : Bool :=
  Nat.blt 2 i && Nat.beq (i % 2) 1 && Nat.blt (u ^ i) v && trialPrime i

private def guardJ (u v j : ℕ) : Bool :=
  Nat.blt 4 j && Nat.beq (v % (2 * j)) 1 && Nat.beq (j % 2) 1 && trialPrime j && pdok v j

private def guardV (u v : ℕ) : Bool :=
  Nat.blt 450 (u * v) && Nat.ble (u * v) 600 && Nat.beq (v % 2) 1

private def consistent1 (a ai b c j : ℕ) : Bool :=
  ((Nat.beq (a % 2) 0 && Nat.beq (b % 2) 1 && Nat.beq (c % 2) 1) ||
    (Nat.beq (a % 2) 1 && Nat.beq (b % 2) 0 && Nat.beq (c % 2) 1) ||
    (Nat.beq (a % 2) 1 && Nat.beq (b % 2) 1 && Nat.beq (c % 2) 0)) &&
  (if Nat.beq (a % 2) 0 then Nat.beq (b % 8) (c % 8) else true) &&
  (if Nat.beq (c % 2) 0 then Nat.beq ((a + b) % 8) 0 else true) &&
  Nat.beq ((a + b) % 3) (c % 3) &&
  Nat.beq (Nat.gcd a b) 1 && Nat.beq (Nat.gcd a c) 1 && Nat.beq (Nat.gcd b c) 1 &&
  (if Nat.beq (b % 2) 0 then
      (Nat.beq (a % 8) (c % 8) && Nat.beq (ai % 32) (c ^ j % 32)) else true) &&
  Nat.beq (ai + b ^ j) (c ^ j)

private def refuted1 (e a ai c j : ℕ) : Bool :=
  !(Nat.blt e c && consistent1 a ai (c - e) c j)

private def chkC (e a ai j : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => chkC e a ai j k && refuted1 e a ai (k + 1) j

private def chkI (u v j : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => chkI u v j k &&
      (if guardI u v j (k + 1) then
        chkC (u ^ (k + 1)) (u * v) ((u * v) ^ (k + 1)) j (chiBox v j (k + 1)) else true)

private def chkJ (u v : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => chkJ u v k &&
      (if guardJ u v (k + 5) then chkI u v (k + 5) (k + 4) else true)

private def chkV (u : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => chkV u k &&
      (if guardV u (k + 1) then chkJ u (k + 1) 295 else true)

private def chkU : ℕ → Bool
  | 0 => true
  | k + 1 => chkU k && chkV (k + 1) 600

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chkU_all : chkU 3 = true := by decide +kernel

private theorem chkC_sound (e a ai j : ℕ) :
    ∀ (m c : ℕ), chkC e a ai j m = true → 1 ≤ c → c ≤ m → Nat.blt e c = true →
      consistent1 a ai (c - e) c j = false := by
  intro m
  induction m with
  | zero => intro c _ h1 h2 h3; omega
  | succ m ih =>
    intro c h h1 h2 h3
    simp only [chkC, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h2 with he | hlt
    · subst he
      have hh := h.2
      simp only [refuted1] at hh
      rw [h3, Bool.true_and] at hh
      simpa using hh
    · exact ih c h.1 h1 (by omega) h3

private theorem chkI_sound (u v j : ℕ) :
    ∀ (len i : ℕ), chkI u v j len = true → 1 ≤ i → i ≤ len → guardI u v j i = true →
      ∀ c, 1 ≤ c → c ≤ chiBox v j i → Nat.blt (u ^ i) c = true →
        consistent1 (u * v) ((u * v) ^ i) (c - u ^ i) c j = false := by
  intro len
  induction len with
  | zero => intro i _ h1 h2; omega
  | succ len ih =>
    intro i h h1 h2 hg c hc1 hcchi hblt
    simp only [chkI, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h2 with he | hlt
    · subst he
      have h2' := h.2
      simp only [hg] at h2'
      exact chkC_sound (u ^ (len + 1)) (u * v) ((u * v) ^ (len + 1)) j
        (chiBox v j (len + 1)) c h2' hc1 hcchi hblt
    · exact ih i h.1 h1 (by omega) hg c hc1 hcchi hblt

private theorem chkJ_sound (u v : ℕ) :
    ∀ (len j : ℕ), chkJ u v len = true → 5 ≤ j → j ≤ len + 4 → guardJ u v j = true →
      ∀ i, 1 ≤ i → i ≤ j - 1 → guardI u v j i = true →
      ∀ c, 1 ≤ c → c ≤ chiBox v j i → Nat.blt (u ^ i) c = true →
        consistent1 (u * v) ((u * v) ^ i) (c - u ^ i) c j = false := by
  intro len
  induction len with
  | zero => intro j _ h5 hle; omega
  | succ len ih =>
    intro j h h5 hle hg i hi1 hij hgi c hc1 hcchi hblt
    simp only [chkJ, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hle with he | hlt
    · obtain rfl : j = len + 5 := by omega
      have h2' := h.2
      simp only [hg] at h2'
      exact chkI_sound u v (len + 5) (len + 4) i h2' hi1 (by omega) hgi c hc1 hcchi hblt
    · exact ih j h.1 h5 (by omega) hg i hi1 hij hgi c hc1 hcchi hblt

private theorem chkV_sound (u : ℕ) :
    ∀ (len v : ℕ), chkV u len = true → 1 ≤ v → v ≤ len → guardV u v = true →
      ∀ j, 5 ≤ j → j ≤ 299 → guardJ u v j = true →
      ∀ i, 1 ≤ i → i ≤ j - 1 → guardI u v j i = true →
      ∀ c, 1 ≤ c → c ≤ chiBox v j i → Nat.blt (u ^ i) c = true →
        consistent1 (u * v) ((u * v) ^ i) (c - u ^ i) c j = false := by
  intro len
  induction len with
  | zero => intro v _ h1 h2; omega
  | succ len ih =>
    intro v h h1 h2 hg j hj5 hj299 hgj i hi1 hij hgi c hc1 hcchi hblt
    simp only [chkV, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h2 with he | hlt
    · obtain rfl : v = len + 1 := by omega
      have h2' := h.2
      simp only [hg] at h2'
      exact chkJ_sound u (len + 1) 295 j h2' hj5 (by omega) hgj i hi1 hij hgi c hc1 hcchi hblt
    · exact ih v h.1 h1 (by omega) hg j hj5 hj299 hgj i hi1 hij hgi c hc1 hcchi hblt

private theorem chkU_sound :
    ∀ (len u : ℕ), chkU len = true → 1 ≤ u → u ≤ len →
      ∀ v, 1 ≤ v → v ≤ 600 → guardV u v = true →
      ∀ j, 5 ≤ j → j ≤ 299 → guardJ u v j = true →
      ∀ i, 1 ≤ i → i ≤ j - 1 → guardI u v j i = true →
      ∀ c, 1 ≤ c → c ≤ chiBox v j i → Nat.blt (u ^ i) c = true →
        consistent1 (u * v) ((u * v) ^ i) (c - u ^ i) c j = false := by
  intro len
  induction len with
  | zero => intro u _ h1 h2; omega
  | succ len ih =>
    intro u h h1 h2 v hv1 hv600 hgv j hj5 hj299 hgj i hi1 hij hgi c hc1 hcchi hblt
    simp only [chkU, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h2 with he | hlt
    · obtain rfl : u = len + 1 := by omega
      exact chkV_sound (len + 1) 600 v h.2 hv1 (by omega) hgv j hj5 hj299 hgj i hi1 hij hgi c hc1 hcchi hblt
    · exact ih u h.1 h1 (by omega) v hv1 hv600 hgv j hj5 hj299 hgj i hi1 hij hgi c hc1 hcchi hblt

private theorem even_mod {n : ℕ} (h : Even n) : n % 2 = 0 := by rcases h with ⟨k, hk⟩; omega
private theorem odd_mod {n : ℕ} (h : Odd n) : n % 2 = 1 := by rcases h with ⟨k, hk⟩; omega
private theorem even_of_mod {n : ℕ} (h : n % 2 = 0) : Even n := by
  have := Nat.div_add_mod n 2; exact ⟨n / 2, by omega⟩
private theorem odd_of_mod {n : ℕ} (h : n % 2 = 1) : Odd n := by
  have := Nat.div_add_mod n 2; exact ⟨n / 2, by omega⟩

private theorem beqT {a b : ℕ} (h : a = b) : Nat.beq a b = true := Nat.beq_eq.mpr h
private theorem bltT {a b : ℕ} (h : a < b) : Nat.blt a b = true := Nat.blt_eq.mpr h

private theorem consistent1_of {a ai b c j : ℕ}
    (hpar : (Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c))
    (h8a : Even a → b % 8 = c % 8)
    (h8b : Even b → a % 8 = c % 8 ∧ ai % 32 = c ^ j % 32)
    (h8c : Even c → (a + b) % 8 = 0)
    (h3 : (a + b) % 3 = c % 3)
    (hg1 : Nat.gcd a b = 1) (hg2 : Nat.gcd a c = 1) (hg3 : Nat.gcd b c = 1)
    (heq : ai + b ^ j = c ^ j)
    : consistent1 a ai b c j = true := by
  have h2a : ((Nat.beq (a % 2) 0 && Nat.beq (b % 2) 1 && Nat.beq (c % 2) 1) ||
      (Nat.beq (a % 2) 1 && Nat.beq (b % 2) 0 && Nat.beq (c % 2) 1) ||
      (Nat.beq (a % 2) 1 && Nat.beq (b % 2) 1 && Nat.beq (c % 2) 0)) = true := by
    rcases hpar with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rw [even_mod h1, odd_mod h2, odd_mod h3]; decide
    · rw [odd_mod h1, even_mod h2, odd_mod h3]; decide
    · rw [odd_mod h1, odd_mod h2, even_mod h3]; decide
  have h2b : (if Nat.beq (a % 2) 0 then Nat.beq (b % 8) (c % 8) else true) = true := by
    by_cases h : Nat.beq (a % 2) 0 = true
    · rw [if_pos h, beqT (h8a (even_of_mod (Nat.beq_eq.mp h)))]
    · rw [if_neg h]
  have h2d : (if Nat.beq (c % 2) 0 then Nat.beq ((a + b) % 8) 0 else true) = true := by
    by_cases h : Nat.beq (c % 2) 0 = true
    · rw [if_pos h, beqT (h8c (even_of_mod (Nat.beq_eq.mp h)))]
    · rw [if_neg h]
  have h2c : (if Nat.beq (b % 2) 0 then
      (Nat.beq (a % 8) (c % 8) && Nat.beq (ai % 32) (c ^ j % 32)) else true) = true := by
    by_cases h : Nat.beq (b % 2) 0 = true
    · rw [if_pos h]
      obtain ⟨e1, e2⟩ := h8b (even_of_mod (Nat.beq_eq.mp h))
      rw [beqT e1, beqT e2]
      rfl
    · rw [if_neg h]
  unfold consistent1
  rw [h2a, h2b, h2d, beqT h3, beqT hg1, beqT hg2, beqT hg3, h2c, beqT heq]
  rfl

private def chiBox2 (v j i : ℕ) : ℕ :=
  if 2 * i ≤ j - 1 then 45 else 2 * v

private theorem chiBox2_spec {v j i c : ℕ} (hj : 5 ≤ j) (hi : 1 ≤ i) (hij : i < j)
    (hj17 : j ≤ 17) (hv120 : v ≤ 120) :
    c ^ (j - 1) ≤ j * v ^ i → c ≤ 2 * v → c ≤ chiBox2 v j i := by
  intro hpow hcv
  unfold chiBox2
  by_cases hc0 : c = 0
  · subst hc0
    omega
  · have hcpos : 0 < c := by omega
    have hjpos : 0 < j := by omega
    split_ifs with h2i
    · have hpi : i ≠ 0 := by omega
      have hjj : j ≤ j ^ i := by
        calc j = j ^ 1 := (pow_one j).symm
          _ ≤ j ^ i := Nat.pow_le_pow_right hjpos (by omega)
      have h1 : (c ^ 2) ^ i ≤ (j * v) ^ i := by
        calc (c ^ 2) ^ i = c ^ (2 * i) := (pow_mul c 2 i).symm
          _ ≤ c ^ (j - 1) := Nat.pow_le_pow_right hcpos h2i
          _ ≤ j * v ^ i := hpow
          _ ≤ j ^ i * v ^ i := Nat.mul_le_mul_right (v ^ i) hjj
          _ = (j * v) ^ i := by rw [mul_pow]
      have h2 : c ^ 2 ≤ j * v := by
        by_contra hgt
        push_neg at hgt
        have := Nat.pow_lt_pow_left hgt hpi
        omega
      have hjv : j * v ≤ 2040 := by
        have h := Nat.mul_le_mul hj17 hv120
        norm_num at h
        exact h
      have h45 : c < 46 := by
        by_contra hge
        push_neg at hge
        have h3 : 46 * 46 ≤ c * c := Nat.mul_le_mul hge hge
        have h4 : c * c = c ^ 2 := (Nat.pow_two c).symm
        omega
      omega
    · exact hcv

private def guardJ2 (j : ℕ) : Bool :=
  Nat.blt 4 j && Nat.blt j 18 && Nat.beq (j % 2) 1 && trialPrime j

private def guardV2 (j u v : ℕ) : Bool :=
  Nat.blt 450 (j * u * v) && Nat.ble (j * u * v) 600 && Nat.beq (v % 2) 1 &&
    pdok v j && Nat.beq (v % (2 * j)) 1

private def guardI2 (j i : ℕ) : Bool :=
  Nat.blt 2 i && Nat.beq (i % 2) 1 && trialPrime i

private def consistent2 (a ai b c j : ℕ) : Bool :=
  ((Nat.beq (a % 2) 0 && Nat.beq (b % 2) 1 && Nat.beq (c % 2) 1) ||
    (Nat.beq (a % 2) 1 && Nat.beq (b % 2) 0 && Nat.beq (c % 2) 1) ||
    (Nat.beq (a % 2) 1 && Nat.beq (b % 2) 1 && Nat.beq (c % 2) 0)) &&
  (if Nat.beq (a % 2) 0 then Nat.beq (b % 8) (c % 8) else true) &&
  (if Nat.beq (c % 2) 0 then Nat.beq ((a + b) % 8) 0 else true) &&
  Nat.beq ((a + b) % 3) (c % 3) &&
  Nat.beq (Nat.gcd a b) 1 && Nat.beq (Nat.gcd a c) 1 && Nat.beq (Nat.gcd b c) 1 &&
  (if Nat.beq (b % 2) 0 then
      (Nat.beq (a % 8) (c % 8) && Nat.beq (ai % 32) (c ^ j % 32)) else true) &&
  Nat.beq (ai + b ^ j) (c ^ j)

private def refuted2 (e a ai c j : ℕ) : Bool :=
  !(Nat.blt e c && consistent2 a ai (c - e) c j)

private def chkC2 (e a ai j : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => chkC2 e a ai j k && refuted2 e a ai (k + 1) j

private def chkI2 (u v j : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => chkI2 u v j k &&
      (if guardI2 j (k + 1) then
        chkC2 (j ^ (k + 1 - 1) * u ^ (k + 1)) (j * u * v) ((j * u * v) ^ (k + 1)) j
          (chiBox2 v j (k + 1)) else true)

private def chkV2 (u j : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => chkV2 u j k &&
      (if guardV2 j u (k + 1) then chkI2 u (k + 1) j (j - 1) else true)

private def chkJ2 (u : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => chkJ2 u k &&
      (if guardJ2 (k + 5) then chkV2 u (k + 5) 120 else true)

private def chkU2 : ℕ → Bool
  | 0 => true
  | k + 1 => chkU2 k && chkJ2 (k + 1) 13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chkU2_all : chkU2 10 = true := by decide +kernel

private theorem chkC2_sound (e a ai j : ℕ) :
    ∀ (m c : ℕ), chkC2 e a ai j m = true → 1 ≤ c → c ≤ m → Nat.blt e c = true →
      consistent2 a ai (c - e) c j = false := by
  intro m
  induction m with
  | zero => intro c _ h1 h2 h3; omega
  | succ m ih =>
    intro c h h1 h2 h3
    simp only [chkC2, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h2 with he | hlt
    · subst he
      have hh := h.2
      simp only [refuted2] at hh
      rw [h3, Bool.true_and] at hh
      simpa using hh
    · exact ih c h.1 h1 (by omega) h3

private theorem chkI2_sound (u v j : ℕ) :
    ∀ (len i : ℕ), chkI2 u v j len = true → 1 ≤ i → i ≤ len → guardI2 j i = true →
      ∀ c, 1 ≤ c → c ≤ chiBox2 v j i → Nat.blt (j ^ (i - 1) * u ^ i) c = true →
        consistent2 (j * u * v) ((j * u * v) ^ i) (c - j ^ (i - 1) * u ^ i) c j = false := by
  intro len
  induction len with
  | zero => intro i _ h1 h2; omega
  | succ len ih =>
    intro i h h1 h2 hg c hc1 hcchi hblt
    simp only [chkI2, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h2 with he | hlt
    · subst he
      have h2' := h.2
      simp only [hg] at h2'
      exact chkC2_sound (j ^ (len + 1 - 1) * u ^ (len + 1)) (j * u * v) ((j * u * v) ^ (len + 1)) j
        (chiBox2 v j (len + 1)) c h2' hc1 hcchi hblt
    · exact ih i h.1 h1 (by omega) hg c hc1 hcchi hblt

private theorem chkV2_sound (u j : ℕ) :
    ∀ (len v : ℕ), chkV2 u j len = true → 1 ≤ v → v ≤ len → guardV2 j u v = true →
      ∀ i, 1 ≤ i → i ≤ j - 1 → guardI2 j i = true →
      ∀ c, 1 ≤ c → c ≤ chiBox2 v j i → Nat.blt (j ^ (i - 1) * u ^ i) c = true →
        consistent2 (j * u * v) ((j * u * v) ^ i) (c - j ^ (i - 1) * u ^ i) c j = false := by
  intro len
  induction len with
  | zero => intro v _ h1 h2; omega
  | succ len ih =>
    intro v h h1 h2 hg i hi1 hij hgi c hc1 hcchi hblt
    simp only [chkV2, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h2 with he | hlt
    · obtain rfl : v = len + 1 := by omega
      have h2' := h.2
      simp only [hg] at h2'
      exact chkI2_sound u (len + 1) j (j - 1) i h2' hi1 hij hgi c hc1 hcchi hblt
    · exact ih v h.1 h1 (by omega) hg i hi1 hij hgi c hc1 hcchi hblt

private theorem chkJ2_sound (u : ℕ) :
    ∀ (len j : ℕ), chkJ2 u len = true → 5 ≤ j → j ≤ len + 4 → guardJ2 j = true →
      ∀ v, 1 ≤ v → v ≤ 120 → guardV2 j u v = true →
      ∀ i, 1 ≤ i → i ≤ j - 1 → guardI2 j i = true →
      ∀ c, 1 ≤ c → c ≤ chiBox2 v j i → Nat.blt (j ^ (i - 1) * u ^ i) c = true →
        consistent2 (j * u * v) ((j * u * v) ^ i) (c - j ^ (i - 1) * u ^ i) c j = false := by
  intro len
  induction len with
  | zero => intro j _ h5 hle; omega
  | succ len ih =>
    intro j h h5 hle hg v hv1 hv120 hgv i hi1 hij hgi c hc1 hcchi hblt
    simp only [chkJ2, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hle with he | hlt
    · obtain rfl : j = len + 5 := by omega
      have h2' := h.2
      simp only [hg] at h2'
      exact chkV2_sound u (len + 5) 120 v h2' hv1 hv120 hgv i hi1 hij hgi c hc1 hcchi hblt
    · exact ih j h.1 h5 (by omega) hg v hv1 hv120 hgv i hi1 hij hgi c hc1 hcchi hblt

private theorem chkU2_sound :
    ∀ (len u : ℕ), chkU2 len = true → 1 ≤ u → u ≤ len →
      ∀ j, 5 ≤ j → j ≤ 17 → guardJ2 j = true →
      ∀ v, 1 ≤ v → v ≤ 120 → guardV2 j u v = true →
      ∀ i, 1 ≤ i → i ≤ j - 1 → guardI2 j i = true →
      ∀ c, 1 ≤ c → c ≤ chiBox2 v j i → Nat.blt (j ^ (i - 1) * u ^ i) c = true →
        consistent2 (j * u * v) ((j * u * v) ^ i) (c - j ^ (i - 1) * u ^ i) c j = false := by
  intro len
  induction len with
  | zero => intro u _ h1 h2; omega
  | succ len ih =>
    intro u h h1 h2 j hj5 hj17 hgj v hv1 hv120 hgv i hi1 hij hgi c hc1 hcchi hblt
    simp only [chkU2, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h2 with he | hlt
    · obtain rfl : u = len + 1 := by omega
      exact chkJ2_sound (len + 1) 13 j h.2 hj5 (by omega) hgj v hv1 hv120 hgv i hi1 hij hgi c hc1 hcchi hblt
    · exact ih u h.1 h1 (by omega) j hj5 hj17 hgj v hv1 hv120 hgv i hi1 hij hgi c hc1 hcchi hblt

private theorem consistent2_of {a ai b c j : ℕ}
    (hpar : (Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c))
    (h8a : Even a → b % 8 = c % 8)
    (h8b : Even b → a % 8 = c % 8 ∧ ai % 32 = c ^ j % 32)
    (h8c : Even c → (a + b) % 8 = 0)
    (h3 : (a + b) % 3 = c % 3)
    (hg1 : Nat.gcd a b = 1) (hg2 : Nat.gcd a c = 1) (hg3 : Nat.gcd b c = 1)
    (heq : ai + b ^ j = c ^ j)
    : consistent2 a ai b c j = true := by
  have h2a : ((Nat.beq (a % 2) 0 && Nat.beq (b % 2) 1 && Nat.beq (c % 2) 1) ||
      (Nat.beq (a % 2) 1 && Nat.beq (b % 2) 0 && Nat.beq (c % 2) 1) ||
      (Nat.beq (a % 2) 1 && Nat.beq (b % 2) 1 && Nat.beq (c % 2) 0)) = true := by
    rcases hpar with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rw [even_mod h1, odd_mod h2, odd_mod h3]; decide
    · rw [odd_mod h1, even_mod h2, odd_mod h3]; decide
    · rw [odd_mod h1, odd_mod h2, even_mod h3]; decide
  have h2b : (if Nat.beq (a % 2) 0 then Nat.beq (b % 8) (c % 8) else true) = true := by
    by_cases h : Nat.beq (a % 2) 0 = true
    · rw [if_pos h, beqT (h8a (even_of_mod (Nat.beq_eq.mp h)))]
    · rw [if_neg h]
  have h2d : (if Nat.beq (c % 2) 0 then Nat.beq ((a + b) % 8) 0 else true) = true := by
    by_cases h : Nat.beq (c % 2) 0 = true
    · rw [if_pos h, beqT (h8c (even_of_mod (Nat.beq_eq.mp h)))]
    · rw [if_neg h]
  have h2c : (if Nat.beq (b % 2) 0 then
      (Nat.beq (a % 8) (c % 8) && Nat.beq (ai % 32) (c ^ j % 32)) else true) = true := by
    by_cases h : Nat.beq (b % 2) 0 = true
    · rw [if_pos h]
      obtain ⟨e1, e2⟩ := h8b (even_of_mod (Nat.beq_eq.mp h))
      rw [beqT e1, beqT e2]
      rfl
    · rw [if_neg h]
  unfold consistent2
  rw [h2a, h2b, h2d, beqT h3, beqT hg1, beqT hg2, beqT hg3, h2c, beqT heq]
  rfl

private theorem no_case1
    (a b c i j u v : ℕ)
    (ha0 : 450 < a) (ha1 : a ≤ 600) (hb : 0 < b) (hbc : b < c) (hc : 0 < c)
    (h_i : i.Prime ∧ Odd i ∧ 3 ≤ i) (h_j : j.Prime ∧ Odd j ∧ 5 ≤ j) (hij : i < j)
    (hpar : (Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c))
    (h8a : Even a → b % 8 = c % 8)
    (h8b : Even b → a % 8 = c % 8 ∧ a ^ i % 32 = c ^ j % 32)
    (h8c : Even c → 8 ∣ a + b)
    (h3 : (a + b) % 3 = c % 3)
    (h_ab : a.Coprime b) (h_ac : a.Coprime c) (h_bc : b.Coprime c)
    (hc2 : 2 ≤ c) (hu : 0 < u) (hv : 0 < v)
    (hqv : ∀ q : ℕ, q.Prime → q ∣ v → 2 * j ∣ q - 1) (hvmod : v % (2 * j) = 1)
    (ha : a = u * v) (hcbu : c - b = u ^ i) (hS : S b c j = v ^ i)
    : False := by
  have hj1 : 1 ≤ j := by omega
  have hdm := Nat.div_add_mod v (2 * j)
  rw [hvmod] at hdm
  have hassoc : 2 * j * (v / (2 * j)) = 2 * (j * (v / (2 * j))) := by ring
  have hdec : v = 2 * (j * (v / (2 * j))) + 1 := by
    calc v = 2 * j * (v / (2 * j)) + 1 := hdm.symm
      _ = 2 * (j * (v / (2 * j))) + 1 := by rw [hassoc]
  have hv2 : v % 2 = 1 := by omega
  have h1 : c ^ (j - 1) ≤ v ^ i := by
    have := S_ge (b := b) (c := c) (j := j) hj1
    rw [hS] at this
    exact this
  have hqpos : 1 ≤ v / (2 * j) := by
    by_contra hq
    have hq' : v / (2 * j) < 1 := Nat.lt_of_not_le hq
    have hq0 : v / (2 * j) = 0 := Nat.lt_one_iff.mp hq'
    have hv1 : v = 1 := by
      rw [hq0] at hdec
      simpa using hdec
    rw [hv1] at h1
    simp at h1
    have h2 : 16 ≤ c ^ (j - 1) := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ c ^ 4 := Nat.pow_le_pow_left hc2 4
        _ ≤ c ^ (j - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hvge : 2 * j + 1 ≤ v := by
    have hmul : j * 1 ≤ j * (v / (2 * j)) := Nat.mul_le_mul_left j hqpos
    simp only [mul_one] at hmul
    omega
  have hvle600 : v ≤ 600 := by
    rw [ha] at ha1
    exact le_trans (Nat.le_mul_of_pos_left v hu) ha1
  have hj299 : j ≤ 299 := by omega
  have hc_le_v : c ≤ v := by
    have h2 : v ^ i ≤ v ^ (j - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : c ^ (j - 1) ≤ v ^ (j - 1) := le_trans h1 h2
    by_contra hgt
    push_neg at hgt
    have := Nat.pow_lt_pow_left hgt (show j - 1 ≠ 0 by omega)
    omega
  have hc_eq : c = b + u ^ i := by omega
  have hci : u ^ i < c := by omega
  have hu3 : u ≤ 3 := by
    have ha1' : (u ^ i) ^ (j - 1) ≤ c ^ (j - 1) := pow_le_pow_left' (by omega) _
    have h3 : u ^ (i * (j - 1)) ≤ v ^ i := by
      calc u ^ (i * (j - 1)) = (u ^ i) ^ (j - 1) := pow_mul u i (j - 1)
        _ ≤ c ^ (j - 1) := ha1'
        _ ≤ v ^ i := h1
    have h4 : (u ^ (j - 1)) ^ i ≤ v ^ i := by
      rw [← pow_mul]
      rw [mul_comm ((j - 1)) i]
      exact h3
    have h5 : u ^ (j - 1) ≤ v := by
      by_contra hgt
      push_neg at hgt
      have := Nat.pow_lt_pow_left hgt (show i ≠ 0 by omega)
      omega
    have h6 : u ^ j ≤ a := by
      calc u ^ j = u ^ ((j - 1) + 1) := by rw [show (j - 1) + 1 = j by omega]
        _ = u ^ (j - 1) * u := pow_succ u (j - 1)
        _ = u * u ^ (j - 1) := Nat.mul_comm _ _
        _ ≤ u * v := Nat.mul_le_mul_left u h5
        _ = a := ha.symm
    by_contra hgt
    push_neg at hgt
    have h7 : 4 ^ 5 ≤ u ^ j := by
      calc 4 ^ 5 ≤ 4 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ u ^ j := Nat.pow_le_pow_left hgt j
    have h45 : (4 : ℕ) ^ 5 = 1024 := by norm_num
    omega
  have heq : a ^ i + b ^ j = c ^ j := by
    have h1' : S b c j * (c - b) = c ^ j - b ^ j := S_mul (Nat.le_of_lt hbc)
    rw [hS, hcbu] at h1'
    have h2' : v ^ i * u ^ i = a ^ i := by
      rw [ha, mul_pow]
      ring
    rw [h2'] at h1'
    have hbj : b ^ j ≤ c ^ j := pow_le_pow_left' (Nat.le_of_lt hbc) j
    omega
  have hb_eq : c - u ^ i = b := by omega
  have hgi : guardI u v j i = true := by
    simp only [guardI, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq]
    exact ⟨⟨⟨by omega, odd_mod h_i.2.1⟩, by omega⟩, (trialPrime_iff i).mpr h_i.1⟩
  have hgj : guardJ u v j = true := by
    simp only [guardJ, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq]
    exact ⟨⟨⟨⟨by omega, hvmod⟩, odd_mod h_j.2.1⟩, (trialPrime_iff j).mpr h_j.1⟩, pdok_of hqv⟩
  have hgv : guardV u v = true := by
    simp only [guardV, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq]
    rw [ha] at ha0 ha1
    exact ⟨⟨by omega, by omega⟩, hv2⟩
  have hchi : c ≤ chiBox v j i := chiBox_spec h_j.2.2 (by omega) hij hvle600 h1 hc_le_v
  have hblt : Nat.blt (u ^ i) c = true := bltT hci
  have hfn : consistent1 (u * v) ((u * v) ^ i) (c - u ^ i) c j = false :=
    chkU_sound 3 u chkU_all (by omega) hu3 v (by omega) hvle600 hgv
      j (by omega) hj299 hgj i (by omega) (by omega) hgi c
      (by have := Nat.one_le_pow i u hu; omega) hchi hblt
  have hpar' : (Even (u * v) ∧ Odd (c - u ^ i) ∧ Odd c) ∨
      (Odd (u * v) ∧ Even (c - u ^ i) ∧ Odd c) ∨
      (Odd (u * v) ∧ Odd (c - u ^ i) ∧ Even c) := by
    rw [← ha, hb_eq]
    exact hpar
  have h8a' : Even (u * v) → (c - u ^ i) % 8 = c % 8 := by
    intro he
    rw [hb_eq]
    exact h8a (by rw [ha]; exact he)
  have h8b' : Even (c - u ^ i) →
      (u * v) % 8 = c % 8 ∧ (u * v) ^ i % 32 = c ^ j % 32 := by
    intro he
    rw [hb_eq] at he
    obtain ⟨e1, e2⟩ := h8b he
    rw [← ha]
    exact ⟨e1, e2⟩
  have h8c' : Even c → ((u * v) + (c - u ^ i)) % 8 = 0 := by
    intro he
    have hsum : (u * v) + (c - u ^ i) = a + b := by rw [ha, hb_eq]
    rw [hsum]
    exact Nat.mod_eq_zero_of_dvd (h8c he)
  have h3' : ((u * v) + (c - u ^ i)) % 3 = c % 3 := by
    have hsum : (u * v) + (c - u ^ i) = a + b := by rw [ha, hb_eq]
    rw [hsum]
    exact h3
  have hg1 : Nat.gcd (u * v) (c - u ^ i) = 1 := by rw [← ha, hb_eq]; exact h_ab
  have hg2 : Nat.gcd (u * v) c = 1 := by rw [← ha]; exact h_ac
  have hg3 : Nat.gcd (c - u ^ i) c = 1 := by rw [hb_eq]; exact h_bc
  have heq' : (u * v) ^ i + (c - u ^ i) ^ j = c ^ j := by rw [← ha, hb_eq]; exact heq
  rw [consistent1_of hpar' h8a' h8b' h8c' h3' hg1 hg2 hg3 heq'] at hfn
  exact Bool.noConfusion hfn

private theorem no_case2
    (a b c i j u v : ℕ)
    (ha0 : 450 < a) (ha1 : a ≤ 600) (hb : 0 < b) (hbc : b < c) (hc : 0 < c)
    (h_i : i.Prime ∧ Odd i ∧ 3 ≤ i) (h_j : j.Prime ∧ Odd j ∧ 5 ≤ j) (hij : i < j)
    (hpar : (Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c))
    (h8a : Even a → b % 8 = c % 8)
    (h8b : Even b → a % 8 = c % 8 ∧ a ^ i % 32 = c ^ j % 32)
    (h8c : Even c → 8 ∣ a + b)
    (h3 : (a + b) % 3 = c % 3)
    (h_ab : a.Coprime b) (h_ac : a.Coprime c) (h_bc : b.Coprime c)
    (hc2 : 2 ≤ c) (hu : 0 < u) (hv : 0 < v)
    (hqv : ∀ q : ℕ, q.Prime → q ∣ v → 2 * j ∣ q - 1) (hvmod : v % (2 * j) = 1)
    (ha : a = j * u * v) (hcbu : c - b = j ^ (i - 1) * u ^ i) (hS : S b c j = j * v ^ i)
    : False := by
  have hj1 : 1 ≤ j := by omega
  have hji : i ≤ j - 1 := by omega
  have hdm := Nat.div_add_mod v (2 * j)
  rw [hvmod] at hdm
  have hassoc : 2 * j * (v / (2 * j)) = 2 * (j * (v / (2 * j))) := by ring
  have hdec : v = 2 * (j * (v / (2 * j))) + 1 := by
    calc v = 2 * j * (v / (2 * j)) + 1 := hdm.symm
      _ = 2 * (j * (v / (2 * j))) + 1 := by rw [hassoc]
  have hv2 : v % 2 = 1 := by omega
  have hcg : c ^ (j - 1) ≤ S b c j := S_ge (b := b) (c := c) (j := j) hj1
  rw [hS] at hcg
  have hqpos : 1 ≤ v / (2 * j) := by
    by_contra hq
    have hq' : v / (2 * j) < 1 := Nat.lt_of_not_le hq
    have hq0 : v / (2 * j) = 0 := Nat.lt_one_iff.mp hq'
    have hv1 : v = 1 := by
      rw [hq0] at hdec
      simpa using hdec
    rw [hv1] at hcg
    simp at hcg
    have h2 : 16 ≤ c ^ (j - 1) := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ c ^ 4 := Nat.pow_le_pow_left hc2 4
        _ ≤ c ^ (j - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : j < 2 ^ (j - 1) := two_pow_pred_gt j (by omega)
    have h4 : 2 ^ (j - 1) ≤ c ^ (j - 1) := Nat.pow_le_pow_left hc2 (j - 1)
    omega
  have hvge : 2 * j + 1 ≤ v := by
    have hmul : j * 1 ≤ j * (v / (2 * j)) := Nat.mul_le_mul_left j hqpos
    simp only [mul_one] at hmul
    omega
  have hj17 : j ≤ 17 := by
    by_contra hgt
    push_neg at hgt
    have h2 : 18 * 37 ≤ j * (2 * j + 1) := by
      have := Nat.mul_le_mul hgt (show 37 ≤ 2 * j + 1 by omega)
      norm_num at this
      exact this
    have h3 : j * (2 * j + 1) ≤ a := by
      rw [ha]
      have h1 : 2 * j + 1 ≤ v := hvge
      have h4 : j * (2 * j + 1) ≤ j * v := Nat.mul_le_mul_left j h1
      have h5 : j * v ≤ j * u * v := by
        have : v ≤ u * v := Nat.le_mul_of_pos_left v hu
        calc j * v ≤ j * (u * v) := Nat.mul_le_mul_left j this
          _ = j * u * v := by ring
      exact le_trans h4 h5
    omega
  have hv120 : v ≤ 120 := by
    have h1 : 5 * v ≤ j * u * v := by
      have h2 : 5 ≤ j * u := by
        have := Nat.mul_le_mul (show 5 ≤ j by omega) (show 1 ≤ u by omega)
        simpa using this
      calc 5 * v ≤ (j * u) * v := Nat.mul_le_mul_right v h2
        _ = j * u * v := by ring
    omega
  have hu10 : u ≤ 10 := by
    have h1 : 55 * u ≤ j * u * v := by
      have h2 : 55 ≤ j * v := by
        have := Nat.mul_le_mul (show 5 ≤ j by omega) hvge
        norm_num at this
        omega
      calc 55 * u ≤ (j * v) * u := Nat.mul_le_mul_right u h2
        _ = j * u * v := by ring
    omega
  have hc_le : c ≤ 2 * v := by
    have hle : j * v ^ i ≤ j * v ^ (j - 1) :=
      Nat.mul_le_mul_left j (Nat.pow_le_pow_right (by omega) hji)
    have hS2 : c ^ (j - 1) ≤ j * v ^ (j - 1) := le_trans hcg hle
    by_contra hgt
    push_neg at hgt
    have h2 : (2 * v) ^ (j - 1) ≤ c ^ (j - 1) :=
      pow_le_pow_left' (by omega) (j - 1)
    have h3 : 2 ^ (j - 1) * v ^ (j - 1) = (2 * v) ^ (j - 1) := by rw [mul_pow]
    have h4 : j < 2 ^ (j - 1) := two_pow_pred_gt j (by omega)
    have hpos : 0 < v ^ (j - 1) := by positivity
    have h5 : j * v ^ (j - 1) < (2 * v) ^ (j - 1) := by
      rw [← h3]
      exact Nat.mul_lt_mul_of_pos_right h4 hpos
    omega
  have he_eq : c = b + j ^ (i - 1) * u ^ i := by omega
  have hci : j ^ (i - 1) * u ^ i < c := by omega
  have hvpos : 0 < v := by omega
  have heq : a ^ i + b ^ j = c ^ j := by
    have h1 : S b c j * (c - b) = c ^ j - b ^ j := S_mul (Nat.le_of_lt hbc)
    rw [hS, hcbu] at h1
    have h2 : j * v ^ i * (j ^ (i - 1) * u ^ i) = a ^ i := by
      rw [ha]
      have hji1 : j ^ (i - 1) * j = j ^ i := by
        calc j ^ (i - 1) * j = j ^ ((i - 1) + 1) := (pow_succ j (i - 1)).symm
          _ = j ^ i := by rw [show (i - 1) + 1 = i by omega]
      calc j * v ^ i * (j ^ (i - 1) * u ^ i)
          = (j ^ (i - 1) * j) * (u ^ i * v ^ i) := by ring
        _ = j ^ i * (u ^ i * v ^ i) := by rw [hji1]
        _ = (j * u * v) ^ i := by rw [mul_pow, mul_pow, mul_comm (u ^ i) (v ^ i)]; ring
    rw [h2] at h1
    have hbj : b ^ j ≤ c ^ j := pow_le_pow_left' (Nat.le_of_lt hbc) j
    omega
  have hb_eq : c - j ^ (i - 1) * u ^ i = b := by omega
  have hgi : guardI2 j i = true := by
    simp only [guardI2, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq]
    exact ⟨⟨by omega, odd_mod h_i.2.1⟩, (trialPrime_iff i).mpr h_i.1⟩
  have hgj : guardJ2 j = true := by
    simp only [guardJ2, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq]
    exact ⟨⟨⟨by omega, by omega⟩, odd_mod h_j.2.1⟩, (trialPrime_iff j).mpr h_j.1⟩
  have hgv : guardV2 j u v = true := by
    simp only [guardV2, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq]
    rw [ha] at ha0 ha1
    exact ⟨⟨⟨⟨by omega, by omega⟩, hv2⟩, pdok_of hqv⟩, hvmod⟩
  have hchi : c ≤ chiBox2 v j i := chiBox2_spec h_j.2.2 (by omega) hij hj17 hv120 hcg hc_le
  have hblt : Nat.blt (j ^ (i - 1) * u ^ i) c = true := bltT hci
  have hcle : 1 ≤ c := by
    have h1' : 1 ≤ u ^ i := Nat.one_le_pow i u hu
    have h2' : 1 ≤ j ^ (i - 1) := Nat.one_le_pow (i - 1) j (by omega)
    have h3' : 1 ≤ j ^ (i - 1) * u ^ i := Nat.mul_le_mul h2' h1'
    omega
  have hfn : consistent2 (j * u * v) ((j * u * v) ^ i) (c - j ^ (i - 1) * u ^ i) c j = false :=
    chkU2_sound 10 u chkU2_all (by omega) hu10 j (by omega) hj17 hgj
      v (by omega) hv120 hgv i (by omega) hji hgi c hcle hchi hblt
  have hpar' : (Even (j * u * v) ∧ Odd (c - j ^ (i - 1) * u ^ i) ∧ Odd c) ∨
      (Odd (j * u * v) ∧ Even (c - j ^ (i - 1) * u ^ i) ∧ Odd c) ∨
      (Odd (j * u * v) ∧ Odd (c - j ^ (i - 1) * u ^ i) ∧ Even c) := by
    rw [← ha, hb_eq]
    exact hpar
  have h8a' : Even (j * u * v) → (c - j ^ (i - 1) * u ^ i) % 8 = c % 8 := by
    intro he
    rw [hb_eq]
    exact h8a (by rw [ha]; exact he)
  have h8b' : Even (c - j ^ (i - 1) * u ^ i) →
      (j * u * v) % 8 = c % 8 ∧ (j * u * v) ^ i % 32 = c ^ j % 32 := by
    intro he
    rw [hb_eq] at he
    obtain ⟨e1, e2⟩ := h8b he
    rw [← ha]
    exact ⟨e1, e2⟩
  have h8c' : Even c → ((j * u * v) + (c - j ^ (i - 1) * u ^ i)) % 8 = 0 := by
    intro he
    have hsum : (j * u * v) + (c - j ^ (i - 1) * u ^ i) = a + b := by rw [ha, hb_eq]
    rw [hsum]
    exact Nat.mod_eq_zero_of_dvd (h8c he)
  have h3' : ((j * u * v) + (c - j ^ (i - 1) * u ^ i)) % 3 = c % 3 := by
    have hsum : (j * u * v) + (c - j ^ (i - 1) * u ^ i) = a + b := by rw [ha, hb_eq]
    rw [hsum]
    exact h3
  have hg1 : Nat.gcd (j * u * v) (c - j ^ (i - 1) * u ^ i) = 1 := by
    rw [← ha, hb_eq]; exact h_ab
  have hg2 : Nat.gcd (j * u * v) c = 1 := by rw [← ha]; exact h_ac
  have hg3 : Nat.gcd (c - j ^ (i - 1) * u ^ i) c = 1 := by rw [hb_eq]; exact h_bc
  have heq' : (j * u * v) ^ i + (c - j ^ (i - 1) * u ^ i) ^ j = c ^ j := by
    rw [← ha, hb_eq]; exact heq
  rw [consistent2_of hpar' h8a' h8b' h8c' h3' hg1 hg2 hg3 heq'] at hfn
  exact Bool.noConfusion hfn

end OMA.BealB045

open OMA.BealB045 in
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro a b c i j u v ha0 ha1 ha hb hc hbc hab h_i h_j hij hac hc2 hpar h8a h8b h8c h3
    hu hv huv hnjv hqv hvmod hdisj heq
  exfalso
  rcases hdisj with ⟨_, hauv, _, hcbu, hS⟩ | ⟨_, hajuv, hcbu, hS⟩
  · exact no_case1 a b c i j u v ha0 ha1 hb hbc hc h_i h_j hij hpar h8a h8b h8c h3
      hab hac.1 hac.2 hc2.1 hu hv hqv hvmod hauv hcbu hS
  · exact no_case2 a b c i j u v ha0 ha1 hb hbc hc h_i h_j hij hpar h8a h8b h8c h3
      hab hac.1 hac.2 hc2.1 hu hv hqv hvmod hajuv hcbu hS

