import OMAReductions.R_mo_374173_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-!
For `305 < k <= 610` all hypotheses are decided: 161 values have no base-5 digit `1`, 121 more
fail the bound `p < P(p,k) + 2` at an explicit prime `p <= k`, and the remaining 23 have a
listed pair `(p, r)` with `p <= 109` and `r` outside the finite set of products
`prod_i C(m_i, k / p^i % p) mod p` over all `0 <= m_i < p`.  That set is computed as `reachN`;
the single kernel check `masterCheck` covers all 305 values of `k`.
-/

namespace Aux

open Finset

def bad1L : List ℕ := [1, 2, 3, 4, 5, 9, 11, 17, 29]

def bad2L : List ℕ := [7, 13, 25, 59, 61, 71, 191, 193]

def primesL : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607]

def table : List (ℕ × ℕ × ℕ) := [(306, 19, 11), (307, 19, 5), (311, 19, 9), (330, 19, 3), (361, 11, 2), (383, 23, 5), (384, 23, 4), (396, 31, 2), (400, 31, 2), (408, 23, 3), (418, 11, 3), (419, 23, 5), (420, 23, 8), (421, 23, 11), (431, 23, 2), (432, 23, 2), (441, 23, 4), (461, 29, 6), (539, 109, 28), (541, 109, 7), (561, 47, 7), (571, 29, 13), (576, 29, 4)]

/-- Witness `(p, r)` for the step bound `k` (`(0, 0)` for the other `k`). -/
def cand (k : ℕ) : ℕ × ℕ :=
  ((table.find? (fun t => t.1 == k)).map (fun t => (t.2.1, t.2.2))).getD (0, 0)

/-- The product `P(p, k)` of the hypothesis, as a fold over `range (1 + log_p k)`. -/
def Pprod (p k : ℕ) : ℕ :=
  (List.range (1 + Nat.log p k)).foldr
    (fun i acc => (if k / p ^ i % p = 0 then 1 else p - k / p ^ i % p) * acc) 1

/-- Decides all hypotheses of the step for `k`. -/
def hypOK (k : ℕ) : Bool :=
  !(decide (k ∈ bad1L)) && !(decide (k ∈ bad2L)) &&
    (List.range (1 + Nat.log 5 k)).any (fun i => k / 5 ^ i % 5 == 1) &&
    primesL.all (fun p => if p ≤ k then decide (p < Pprod p k + 2) else true)

/-- Values `m.choose d % p` for `0 ≤ m < p`, with `0` first when `d ≥ 1`. -/
def A (p d : ℕ) : List ℕ :=
  if d = 0 then [1 % p]
  else 0 :: ((List.range (p - d)).map (fun j => ((j + d).choose d) % p))

/-- Products of residues, folded over the first `n` base-`p` digits of `k`. -/
def reachN (p k : ℕ) : ℕ → List ℕ
  | 0 => [1 % p]
  | n + 1 => (reachN p k n).flatMap (fun a => (A p (k / p ^ n % p)).map (fun c => a * c % p))

/-- Trial division: true when `n` has no divisor `d` with `2 ≤ d < n`. -/
def isPrimeB (n : ℕ) : Bool :=
  decide (2 ≤ n) && !((List.range n).any (fun d => decide (2 ≤ d) && (n % d == 0)))

/-- Decides that `(p, r)` is a valid witness for `k`. -/
def candidateOK (k p r : ℕ) : Bool :=
  isPrimeB p && decide (p ≤ k) && decide (r < p) && !(r == 0) &&
    (reachN p k (1 + Nat.log p k)).all (fun x => x != r)

set_option maxHeartbeats 40000000 in
theorem masterCheck :
    (List.range 305).all (fun j =>
      if hypOK (j + 306) then
        candidateOK (j + 306) (cand (j + 306)).1 (cand (j + 306)).2
      else true) = true := by
  decide +kernel

theorem foldr_map_range (n : ℕ) (f : ℕ → ℕ) :
    ∀ acc : ℕ, (List.range n).foldr (fun i a => f i * a) acc
      = (∏ i ∈ range n, f i) * acc := by
  induction n with
  | zero => intro acc; simp
  | succ n ih =>
    intro acc
    rw [List.range_succ, List.foldr_append]
    simp only [List.foldr_cons, List.foldr_nil]
    rw [Finset.prod_range_succ, ih]
    ring

theorem Pprod_eq (p k : ℕ) :
    Pprod p k = ∏ i ∈ range (1 + Nat.log p k),
      (if k / p ^ i % p = 0 then 1 else p - k / p ^ i % p) := by
  unfold Pprod
  rw [foldr_map_range]
  simp

theorem bad1L_mem (k : ℕ) :
    k ∈ bad1L ↔ k ∈ ({1, 2, 3, 4, 5, 9, 11, 17, 29} : Finset ℕ) := by
  simp [bad1L, Finset.mem_insert, Finset.mem_singleton]

theorem bad2L_mem (k : ℕ) :
    k ∈ bad2L ↔ k ∈ ({7, 13, 25, 59, 61, 71, 191, 193} : Finset ℕ) := by
  simp [bad2L, Finset.mem_insert, Finset.mem_singleton]

theorem isPrimeB_spec (n : ℕ) (h : isPrimeB n = true) : n.Prime := by
  unfold isPrimeB at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h2, hno⟩ := h
  rw [decide_eq_true_eq] at h2
  simp only [Bool.not_eq_true'] at hno
  refine Nat.prime_def_lt.mpr ⟨h2, fun m hm hmd => ?_⟩
  by_contra hne
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hmd (by omega)
  have hm2 : 2 ≤ m := by omega
  have hmod : n % m = 0 := Nat.mod_eq_zero_of_dvd hmd
  have htrue : (List.range n).any (fun d => decide (2 ≤ d) && (n % d == 0)) = true := by
    refine List.any_eq_true.mpr ⟨m, List.mem_range.mpr hm, ?_⟩
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true hm2, beq_iff_eq.mpr hmod⟩
  rw [htrue] at hno
  exact Bool.false_ne_true hno.symm

set_option maxRecDepth 100000 in
theorem primesL_ok : primesL.all isPrimeB = true := by decide +kernel

theorem primesL_prime (p : ℕ) (h : p ∈ primesL) : p.Prime :=
  isPrimeB_spec p (List.all_eq_true.mp primesL_ok p h)

theorem mem_A (p d m : ℕ) (hp : 1 ≤ p) (hm : m < p) : (m.choose d) % p ∈ A p d := by
  unfold A
  by_cases hd : d = 0
  · subst hd; simp
  · simp only [hd, if_false]
    by_cases hmd : m < d
    · have h0 : m.choose d = 0 := Nat.choose_eq_zero_of_lt hmd
      simp [h0]
    · have hmd' : d ≤ m := Nat.le_of_not_lt hmd
      simp only [List.mem_cons, List.mem_map, List.mem_range]
      right
      refine ⟨m - d, by omega, ?_⟩
      rw [show m - d + d = m by omega]

theorem reachN_mem (p k : ℕ) :
    ∀ (n : ℕ) (g : ℕ → ℕ), (∀ i < n, g i % p ∈ A p (k / p ^ i % p)) →
      (∏ i ∈ range n, g i) % p ∈ reachN p k n := by
  intro n
  induction n with
  | zero =>
    intro g _
    simp [reachN]
  | succ n ih =>
    intro g hg
    have h1 : (∏ i ∈ range (n + 1), g i) % p
        = ((∏ i ∈ range n, g i) % p * (g n % p)) % p := by
      rw [Finset.prod_range_succ, Nat.mul_mod]
    rw [h1]
    have ih' := ih g (fun i hi => hg i (by omega))
    have hgn : g n % p ∈ A p (k / p ^ n % p) := hg n (by omega)
    have hR : reachN p k (n + 1)
        = (reachN p k n).flatMap (fun a => (A p (k / p ^ n % p)).map (fun c => a * c % p)) := by
      rw [reachN]
    rw [hR]
    refine List.mem_flatMap.mpr ⟨_, ih', ?_⟩
    exact List.mem_map.mpr ⟨g n % p, hgn, rfl⟩

theorem hypOK_true (k : ℕ)
    (hb1 : k ∉ ({1, 2, 3, 4, 5, 9, 11, 17, 29} : Finset ℕ))
    (hb2 : k ∉ ({7, 13, 25, 59, 61, 71, 191, 193} : Finset ℕ))
    (hp : ∀ p : ℕ, p.Prime → p ≤ k →
      p < (∏ i ∈ range (1 + Nat.log p k),
        (if k / p ^ i % p = 0 then 1 else p - k / p ^ i % p)) + 2)
    (h5 : ∃ i ∈ range (1 + Nat.log 5 k), k / 5 ^ i % 5 = 1) :
    hypOK k = true := by
  have h1 : decide (k ∈ bad1L) = false := by
    rw [decide_eq_false_iff_not]
    exact fun h => hb1 ((bad1L_mem k).mp h)
  have h2 : decide (k ∈ bad2L) = false := by
    rw [decide_eq_false_iff_not]
    exact fun h => hb2 ((bad2L_mem k).mp h)
  have h3 : (List.range (1 + Nat.log 5 k)).any (fun i => k / 5 ^ i % 5 == 1) = true := by
    obtain ⟨i, hi, he⟩ := h5
    refine List.any_eq_true.mpr ⟨i, List.mem_range.mpr (Finset.mem_range.mp hi), ?_⟩
    simpa using he
  have h4 : primesL.all (fun p => if p ≤ k then decide (p < Pprod p k + 2) else true) = true := by
    refine List.all_eq_true.mpr (fun p hpL => ?_)
    have hpp : p.Prime := primesL_prime p hpL
    by_cases hpk : p ≤ k
    · rw [if_pos hpk, decide_eq_true_iff, Pprod_eq]
      exact hp p hpp hpk
    · rw [if_neg hpk]
  simp only [hypOK, h1, h2, h3, h4, Bool.not_false, Bool.and_true, Bool.true_and]

theorem candidate_spec (k p r : ℕ) (h : candidateOK k p r = true) :
    p.Prime ∧ p ≤ k ∧ r < p ∧ r ≠ 0 ∧ ∀ x ∈ reachN p k (1 + Nat.log p k), x ≠ r := by
  simp only [candidateOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', beq_eq_false_iff_ne, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨isPrimeB_spec p h1, h2, h3, h4, h5⟩

theorem avoid (p k r : ℕ) (hr : r < p)
    (hnot : ∀ x ∈ reachN p k (1 + Nat.log p k), x ≠ r)
    (f : ℕ → ℕ) (hf : ∀ i, f i < p) :
    ¬ Nat.ModEq p (∏ i ∈ range (1 + Nat.log p k), (f i).choose (k / p ^ i % p)) r := by
  intro h
  have hmem := reachN_mem p k (1 + Nat.log p k)
    (fun i => (f i).choose (k / p ^ i % p))
    (fun i _ => mem_A p (k / p ^ i % p) (f i) (by omega) (hf i))
  have hmod : (∏ i ∈ range (1 + Nat.log p k), (f i).choose (k / p ^ i % p)) % p = r % p := h
  have hrp : r % p = r := Nat.mod_eq_of_lt hr
  rw [hmod, hrp] at hmem
  exact hnot r hmem rfl

end Aux

open Aux

theorem OMA.solution : OMA.R_mo_374173_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro k hk1 hk2 hb1 hb2 hp h5
  have hOK : hypOK k = true := hypOK_true k hb1 hb2 hp h5
  have hlt : k - 306 < 305 := by omega
  have hrow := List.all_eq_true.mp masterCheck (k - 306) (List.mem_range.mpr hlt)
  have hval : k - 306 + 306 = k := by omega
  rw [hval, hOK] at hrow
  simp only [if_true] at hrow
  have hs := candidate_spec k (cand k).1 (cand k).2 hrow
  exact ⟨(cand k).1, (cand k).2, hs.1, hs.2.1, hs.2.2.1,
    fun f hf => avoid (cand k).1 k (cand k).2 hs.2.2.1 hs.2.2.2.2 f hf⟩
