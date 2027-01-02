import OMAReductions.R_oeis_a219960_R1_H2_R1_H2_R1

/-!
For 10 < m ≤ 20 and 3m < 2r ≤ 4m - 4, the value m^2 - r lies in the interval
[101, 400]. Of these 300 numbers every one except 366 reaches 0 in at most 16
iterations of g, while g^[41] 366 = g^[3] 366; so each orbit is bounded, being
finite up to the first repetition. The finite verification is done by kernel
evaluation of a step function proven equal to g.
-/

namespace Aux

open OMA.S_oeis_a219960

lemma csqrt_spec (x : ℕ) : x ≤ csqrt x ^ 2 ∧ ∀ d : ℕ, d < csqrt x → d ^ 2 < x := by
  have h1 : Nat.sqrt x * Nat.sqrt x ≤ x := Nat.sqrt_le x
  have h2 : x < (Nat.sqrt x + 1) * (Nat.sqrt x + 1) := Nat.lt_succ_sqrt x
  unfold csqrt
  by_cases hs : Nat.sqrt x * Nat.sqrt x = x
  · rw [if_pos hs]
    refine ⟨?_, fun d hd => ?_⟩
    · rw [Nat.pow_two]
      exact Nat.le_of_eq hs.symm
    · rw [Nat.pow_two, ← hs]
      exact Nat.mul_self_lt_mul_self_iff.mpr hd
  · rw [if_neg hs]
    refine ⟨le_of_lt (by simpa [Nat.pow_two] using h2), fun d hd => ?_⟩
    have hd' : d ≤ Nat.sqrt x := by omega
    have h3 : d * d ≤ Nat.sqrt x * Nat.sqrt x := Nat.mul_self_le_mul_self hd'
    have h4 : Nat.sqrt x * Nat.sqrt x < x := lt_of_le_of_ne h1 hs
    rw [Nat.pow_two]
    exact lt_of_le_of_lt h3 h4

def csLoop : ℕ → ℕ → ℕ → ℕ
  | 0, c, _ => c
  | f + 1, c, x => if x ≤ c * c then c else csLoop f (c + 1) x

lemma csLoop_spec : ∀ (f c x : ℕ), x ≤ (c + f) ^ 2 →
    c ≤ csLoop f c x ∧ x ≤ csLoop f c x ^ 2 ∧
      ∀ d : ℕ, c ≤ d → d < csLoop f c x → d ^ 2 < x
  | 0, c, x, h => by
      simp only [csLoop]
      refine ⟨le_rfl, ?_, fun d _ hd => by omega⟩
      simpa using h
  | f + 1, c, x, h => by
      simp only [csLoop]
      split_ifs with hle
      · exact ⟨le_rfl, by simpa [Nat.pow_two] using hle, fun d _ hd => by omega⟩
      · have h' : x ≤ (c + 1 + f) ^ 2 := by
          have hc : c + 1 + f = c + (f + 1) := by omega
          rw [hc]
          exact h
        obtain ⟨h1, h2, h3⟩ := csLoop_spec f (c + 1) x h'
        refine ⟨by omega, h2, fun d hd1 hd2 => ?_⟩
        rcases Nat.eq_or_lt_of_le hd1 with rfl | hlt
        · have : c * c < x := Nat.lt_of_not_le hle
          simpa [Nat.pow_two] using this
        · exact h3 d (by omega) hd2

lemma csF_eq (x : ℕ) : csLoop (x + 1) 0 x = csqrt x := by
  obtain ⟨_, h2, h3⟩ := csLoop_spec (x + 1) 0 x
    (by rw [Nat.zero_add, Nat.pow_two]; exact Nat.le_trans (Nat.le_succ x) (Nat.le_mul_self (x + 1)))
  obtain ⟨k1, k2⟩ := csqrt_spec x
  apply le_antisymm
  · by_contra hlt
    push_neg at hlt
    have h := h3 (csqrt x) (Nat.zero_le _) hlt
    omega
  · by_contra hlt
    push_neg at hlt
    have h := k2 (csLoop (x + 1) 0 x) hlt
    omega

def gF (x : ℕ) : ℕ := csLoop (x + 1) 0 x * (csLoop (x + 1) 0 x ^ 2 - x)

lemma gF_eq (x : ℕ) : gF x = g x := by
  simp only [gF, g, csF_eq]

lemma g_zero : g 0 = 0 := by
  rw [← gF_eq 0]
  decide

lemma g_iter_zero (k : ℕ) : g^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, g_zero]

lemma prefix_bound (n t : ℕ) : ∃ C : ℕ, ∀ i < t, g^[i] n ≤ C := by
  induction t with
  | zero => exact ⟨0, fun i hi => by omega⟩
  | succ t ih =>
      obtain ⟨C, hC⟩ := ih
      refine ⟨max C (g^[t] n), fun i hi => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
      · exact le_trans (hC i hlt) (le_max_left _ _)
      · exact le_max_right _ _

lemma bound_of_zero (n t : ℕ) (h : g^[t] n = 0) : ∃ B : ℕ, ∀ k : ℕ, g^[k] n ≤ B := by
  obtain ⟨C, hC⟩ := prefix_bound n t
  refine ⟨C, fun k => ?_⟩
  by_cases hk : k < t
  · exact hC k hk
  · have hzero : g^[k] n = 0 := by
      have hk' : k = (k - t) + t := by omega
      rw [hk', Function.iterate_add_apply, h, g_iter_zero]
    rw [hzero]
    exact Nat.zero_le C

lemma bound_of_cycle (n s t : ℕ) (hst : s < t) (h : g^[t] n = g^[s] n) :
    ∃ B : ℕ, ∀ k : ℕ, g^[k] n ≤ B := by
  obtain ⟨C, hC⟩ := prefix_bound n t
  refine ⟨C, fun k => ?_⟩
  have key : ∀ k : ℕ, ∃ i < t, g^[k] n = g^[i] n := by
    intro k
    induction k with
    | zero => exact ⟨0, by omega, rfl⟩
    | succ k ih =>
        obtain ⟨i, hi, he⟩ := ih
        by_cases hle : i + 1 < t
        · refine ⟨i + 1, hle, ?_⟩
          rw [Function.iterate_succ_apply' g, he, ← Function.iterate_succ_apply' g]
        · have hit : i.succ = t := by omega
          refine ⟨s, hst, ?_⟩
          rw [Function.iterate_succ_apply' g, he, ← Function.iterate_succ_apply' g, hit, h]
  obtain ⟨i, hi, he⟩ := key k
  rw [he]
  exact hC i hi

lemma iter_eq (k x : ℕ) : gF^[k] x = g^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply' gF, Function.iterate_succ_apply' g, ih x, gF_eq]

lemma cycleF : gF^[41] 366 = gF^[3] 366 := by decide +kernel

lemma cycle_g : g^[41] 366 = g^[3] 366 := by
  rw [← iter_eq, ← iter_eq]
  exact cycleF

def toZero : ℕ → ℕ → Bool
  | 0, x => decide (x = 0)
  | f + 1, x => if x = 0 then true else toZero f (gF x)

lemma toZero_sound : ∀ (f x : ℕ), toZero f x = true → ∃ t : ℕ, t ≤ f ∧ g^[t] x = 0
  | 0, x, h => by
      simp only [toZero, decide_eq_true_eq] at h
      exact ⟨0, le_rfl, by rw [h]; rfl⟩
  | f + 1, x, h => by
      simp only [toZero] at h
      by_cases hx : x = 0
      · refine ⟨0, Nat.zero_le _, ?_⟩
        rw [Function.iterate_zero_apply]
        exact hx
      · rw [if_neg hx] at h
        obtain ⟨t, ht, hg⟩ := toZero_sound f (gF x) h
        refine ⟨t + 1, Nat.succ_le_succ ht, ?_⟩
        rw [Function.iterate_succ_apply, ← gF_eq x]
        exact hg

lemma bound_any (n : ℕ) (h : toZero 42 n = true ∨ n = 366) :
    ∃ B : ℕ, ∀ k : ℕ, g^[k] n ≤ B := by
  rcases h with h | h
  · obtain ⟨t, _, ht⟩ := toZero_sound 42 n h
    exact bound_of_zero n t ht
  · rw [h]
    exact bound_of_cycle 366 3 41 (by decide) cycle_g

def check : ℕ → Bool
  | 0 => true
  | k + 1 => (toZero 42 (k + 101) || decide (k + 101 = 366)) && check k

lemma check_sound : ∀ (k : ℕ), check k = true →
    ∀ n : ℕ, 101 ≤ n → n ≤ 100 + k → ∃ B : ℕ, ∀ i : ℕ, g^[i] n ≤ B
  | 0, _, n, hlo, hhi => by omega
  | k + 1, h, n, hlo, hhi => by
      simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      by_cases hn : n = k + 101
      · rw [hn]
        exact bound_any (k + 101) h.1
      · have hle : n ≤ 100 + k := by omega
        exact check_sound k h.2 n hlo hle

lemma check_all : check 300 = true := by decide +kernel

end Aux

theorem OMA.solution : OMA.R_oeis_a219960_R1_H2_R1_H2_R1.H1 := by
  intro m r h1 h2 h3 h4
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 11 := ⟨m - 11, by omega⟩
  have hk9 : k ≤ 9 := by omega
  have hrl : r ≤ 2 * k + 20 := by omega
  have hnlo : 101 ≤ (k + 11) ^ 2 - r := by
    have hstep := Nat.sub_le_sub_left hrl ((k + 11) ^ 2)
    have heq : (k + 11) ^ 2 - (2 * k + 20) = k ^ 2 + 20 * k + 101 := by
      have h : (k + 11) ^ 2 = k ^ 2 + 20 * k + 101 + (2 * k + 20) := by ring
      omega
    omega
  have hnhi : (k + 11) ^ 2 - r ≤ 400 := by
    have hle : (k + 11) ^ 2 - r ≤ (k + 11) ^ 2 := Nat.sub_le _ _
    have hk11 : k + 11 ≤ 20 := by omega
    have hsq : (k + 11) ^ 2 ≤ 20 ^ 2 := Nat.pow_le_pow_left hk11 2
    omega
  exact Aux.check_sound 300 Aux.check_all ((k + 11) ^ 2 - r) hnlo (by omega)
