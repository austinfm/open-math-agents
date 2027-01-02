import OMAReductions.R_OeisA181391_conjecture_R2_H1_R1_H2_R1
-- Parts of this file are adapted from proofs/OeisA181391.conjecture.R2.H1.R1.H1.R1.H2.lean
-- by @AmbiguousBazooka: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA181391.conjecture.R2.H1.R1.H1.R1.H2.lean

/-!
Every even value from 302 to 600 occurs in Van Eck's sequence (OEIS A181391).

The proof is a kernel simulation of the recurrence over its first 27716 steps. The state keeps
a packed last-seen table (16 bits per value, slot j+1 for the last index j) and a 150-bit mask
whose bit i records that the even value 2*i+302 has appeared. An induction on the fuel links
this state to (state n) of the sequence, and the final mask is 2^150 - 1.
-/

namespace OMA.P_OeisA181391_R2_H1_R1_H2_R1_H1
open OeisA181391

def force {α : Sort u} (n : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k 0) (fun m _ => k (m + 1)) n

theorem force_eq {α : Sort u} (n : ℕ) (k : ℕ → α) : force n k = k n := by
  cases n <;> rfl

def msk (seen c : ℕ) : ℕ :=
  if 302 ≤ c ∧ c ≤ 600 ∧ c % 2 = 0 then seen ||| (1 <<< ((c - 302) / 2)) else seen

def loop : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, seen => seen
  | f + 1, n, cur, tbl, seen =>
    force ((tbl >>> (16 * cur)) % 65536) fun old =>
    force (bif Nat.beq old 0 then 0 else n + 1 - old) fun c =>
    force (tbl + (n + 1 - old) <<< (16 * cur)) fun t =>
    force (msk seen c) fun s =>
    force (n + 1) fun n' => loop f n' c t s

set_option maxRecDepth 20000000 in
theorem run : Nat.beq (loop 27716 0 0 0 0) (2 ^ 150 - 1) = true := by decide +kernel

def fld (tbl v : ℕ) : ℕ := (tbl >>> (16 * v)) % 65536

def enc : Option ℕ → ℕ
  | none => 0
  | some j => j + 1

theorem fld_add (tbl c d v : ℕ) (h : fld tbl c + d < 65536) :
    fld (tbl + d <<< (16 * c)) v = if v = c then fld tbl c + d else fld tbl v := by
  unfold fld at *
  simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq] at *
  rcases lt_trichotomy v c with hv | hv | hv
  · rw [if_neg (by omega)]
    obtain ⟨e, rfl⟩ : ∃ e, c = v + (e + 1) := ⟨c - v - 1, by omega⟩
    have h1 : d * 2 ^ (16 * (v + (e + 1))) = (d * 2 ^ (16 * e) * 65536) * 2 ^ (16 * v) := by
      rw [show 16 * (v + (e + 1)) = 16 * e + 16 + 16 * v by ring, pow_add, pow_add]; norm_num; ring
    rw [h1, Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_right]
  · subst hv
    rw [if_pos rfl, Nat.add_mul_div_right _ _ (by positivity)]
    omega
  · rw [if_neg (by omega)]
    obtain ⟨e, rfl⟩ : ∃ e, v = c + (e + 1) := ⟨v - c - 1, by omega⟩
    have h2 : (2 : ℕ) ^ (16 * (c + (e + 1))) = 2 ^ (16 * c) * (65536 * 2 ^ (16 * e)) := by
      rw [show 16 * (c + (e + 1)) = 16 * c + (16 + 16 * e) by ring, pow_add, pow_add]; norm_num
    rw [h2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by positivity)]
    have h3 : (tbl / 2 ^ (16 * c) + d) / 65536 = tbl / 2 ^ (16 * c) / 65536 := by omega
    rw [h3]

structure Inv (n cur tbl seen : ℕ) : Prop where
  hcur : cur = (state n).current
  htbl : ∀ v, fld tbl v = enc ((state n).lastSeen v)
  hlt : ∀ v j, (state n).lastSeen v = some j → j < n
  hseen : ∀ i, seen.testBit i = true → ∃ j, j ≤ n ∧ a j = (2 * i + 302)

theorem inv_zero : Inv 0 0 0 0 where
  hcur := rfl
  htbl := fun v => by simp [fld, state, enc]
  hlt := fun v j h => by simp [state] at h
  hseen := fun i h => by simp [Nat.zero_testBit] at h

theorem inv_step {n cur tbl seen : ℕ} (I : Inv n cur tbl seen) (hn : n + 1 < 65536) :
    Inv (n + 1) (bif Nat.beq (fld tbl cur) 0 then 0 else n + 1 - fld tbl cur)
      (tbl + (n + 1 - fld tbl cur) <<< (16 * cur))
      (msk seen (bif Nat.beq (fld tbl cur) 0 then 0 else n + 1 - fld tbl cur)) := by
  obtain ⟨hcur, htbl, hlt, hseen⟩ := I
  have hold : fld tbl cur = enc ((state n).lastSeen (state n).current) := by
    rw [htbl, hcur]
  have hle : fld tbl cur ≤ n + 1 := by
    rw [hold]
    cases hL : (state n).lastSeen (state n).current with
    | none => simp [enc]
    | some j => have := hlt _ _ hL; simp only [enc]; omega
  have hc : (bif Nat.beq (fld tbl cur) 0 then 0 else n + 1 - fld tbl cur) = (state (n + 1)).current := by
    show _ = (step n (state n)).current
    simp only [step]
    rw [hold]
    cases hL : (state n).lastSeen (state n).current with
    | none => simp [enc]
    | some j =>
      have := hlt _ _ hL
      have hb : Nat.beq (j + 1) 0 = false := rfl
      simp only [enc, hb, cond_false]
      omega
  have hc' : a (n + 1) = (bif Nat.beq (fld tbl cur) 0 then 0 else n + 1 - fld tbl cur) := hc.symm
  refine ⟨hc, ?_, ?_, ?_⟩
  · intro v
    rw [fld_add _ _ _ _ (by omega)]
    show _ = enc ((step n (state n)).lastSeen v)
    simp only [step, Function.update_apply, ← hcur]
    split_ifs with hv
    · simp only [enc]; omega
    · exact htbl v
  · intro v j h
    have h' : (step n (state n)).lastSeen v = some j := h
    simp only [step, Function.update_apply] at h'
    split_ifs at h' with hv
    · simp only [Option.some.injEq] at h'; omega
    · have := hlt v j h'; omega
  · intro i hi
    rw [← hc'] at hi
    unfold msk at hi
    by_cases hcond : 302 ≤ a (n + 1) ∧ a (n + 1) ≤ 600 ∧ a (n + 1) % 2 = 0
    · rw [if_pos hcond, Nat.testBit_or, Bool.or_eq_true] at hi
      rcases hi with hi | hi
      · obtain ⟨j, hj, e⟩ := hseen i hi
        exact ⟨j, by omega, e⟩
      · refine ⟨n + 1, le_rfl, ?_⟩
        rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow] at hi
        have h2 : (a (n + 1) - 302) / 2 = i := by simpa using hi
        omega
    · rw [if_neg hcond] at hi
      obtain ⟨j, hj, e⟩ := hseen i hi
      exact ⟨j, by omega, e⟩

theorem loop_sound : ∀ (f n cur tbl seen : ℕ), Inv n cur tbl seen → n + f < 65536 →
    ∀ i, (loop f n cur tbl seen).testBit i = true → ∃ j, j ≤ n + f ∧ a j = (2 * i + 302)
  | 0, n, cur, tbl, seen, I, _, i, hi => I.hseen i hi
  | f + 1, n, cur, tbl, seen, I, hb, i, hi => by
    simp only [loop, force_eq] at hi
    obtain ⟨j, hj, e⟩ := loop_sound f (n + 1) _ _ _ (inv_step I (by omega)) (by omega) i hi
    exact ⟨j, by omega, e⟩

end OMA.P_OeisA181391_R2_H1_R1_H2_R1_H1

open OMA.P_OeisA181391_R2_H1_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_OeisA181391_conjecture_R2_H1_R1_H2_R1.H1 := by
  intro m hm1 hm2 hm3
  obtain ⟨k, hk⟩ := hm3
  have hlt : (m - 302) / 2 < 150 := by omega
  have hrun := Nat.eq_of_beq_eq_true run
  have hbit : (loop 27716 0 0 0 0).testBit ((m - 302) / 2) = true := by
    rw [hrun, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hlt
  obtain ⟨j, _, e⟩ := loop_sound 27716 0 0 0 0 inv_zero (by norm_num) ((m - 302) / 2) hbit
  exact ⟨j, by omega⟩
