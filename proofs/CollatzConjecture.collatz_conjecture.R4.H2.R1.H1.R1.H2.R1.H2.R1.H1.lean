import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4_H2_R1_H1_R1_H2_R1_H2_R1

-- Parts of this file are adapted from proofs/CollatzConjecture.collatz_conjecture.R4.H2.R1.H1.R1.H2.R1.H1.lean
-- by @jacobtop-tcg: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/CollatzConjecture.collatz_conjecture.R4.H2.R1.H1.R1.H2.R1.H1.lean

-- Adapted from the upstream proof of step
-- CollatzConjecture.collatz_conjecture.R4.H2.R1.H1.R1.H2.R1.H1.
-- The finite trajectory check is extended from m < 302 to m < 604.

/-!
Take X = 604 and a = 1. Every m with 1 <= m < 604 reaches 1 under collatzStep
within 150 steps, as verified by kernel computation. Hence the filtered set is
empty, its weighted sum is 0, and the harmonic sum on [1, 604) is positive
(it contains 1). This holds for every N with 302 < N <= 604.
-/

namespace Aux

open CollatzConjecture

def cstep (m : ℕ) : ℕ :=
  if m % 2 = 0 then m / 2 else 3 * m + 1

lemma cstep_eq (m : ℕ) : cstep m = collatzStep m := by
  unfold cstep collatzStep
  by_cases h : Even m
  · rw [if_pos h, if_pos (Nat.even_iff.1 h)]
  · rw [if_neg h, if_neg (fun hm => h (Nat.even_iff.2 hm))]

def reachesOne : ℕ → ℕ → Bool
  | 0, m => decide (m = 1)
  | k + 1, m => if m = 1 then true else reachesOne k (cstep m)

lemma reachesOne_sound : ∀ k m, reachesOne k m = true → ∃ t : ℕ, collatzStep^[t] m = 1
  | 0, m, h => by
    simp only [reachesOne, decide_eq_true_eq] at h
    exact ⟨0, h⟩
  | k + 1, m, h => by
    simp only [reachesOne] at h
    by_cases h1 : m = 1
    · exact ⟨0, h1⟩
    · rw [if_neg h1] at h
      obtain ⟨t, ht⟩ := reachesOne_sound k (cstep m) h
      refine ⟨t + 1, ?_⟩
      rw [Function.iterate_succ_apply, ← cstep_eq]
      exact ht

lemma check_all :
    ((List.range 603).all (fun i => reachesOne 150 (i + 1))) = true := by
  decide +kernel

end Aux

open CollatzConjecture
open scoped Classical

theorem OMA.solution :
    OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro N hlo hle
  refine ⟨604, 1, hle, by omega, ?_⟩
  have hempty : ∀ m ∈ Finset.Ico (1 : ℕ) 604,
      ¬ (Odd m ∧ ¬ ∃ t k : ℕ, collatzStep^[t] m = 2 ^ k * 1) := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    rintro ⟨_, hno⟩
    have hr : Aux.reachesOne 150 m = true := by
      have h := List.all_eq_true.mp Aux.check_all (m - 1) (List.mem_range.mpr (by omega))
      rwa [Nat.sub_add_cancel hm.1] at h
    obtain ⟨t, ht⟩ := Aux.reachesOne_sound 150 m hr
    exact hno ⟨t, 0, by simpa using ht⟩
  rw [Finset.filter_eq_empty_iff.2 hempty, Finset.sum_empty, mul_zero]
  have h1mem : (1 : ℕ) ∈ Finset.Ico (1 : ℕ) 604 :=
    Finset.mem_Ico.2 ⟨le_refl 1, by omega⟩
  have hge : (1 : ℚ) / ((1 : ℕ) : ℚ) ≤
      ∑ n ∈ Finset.Ico (1 : ℕ) 604, (1 : ℚ) / (n : ℚ) :=
    Finset.single_le_sum (f := fun n : ℕ => (1 : ℚ) / (n : ℚ))
      (fun n _ => by positivity) h1mem
  have hpos : (0 : ℚ) < (1 : ℚ) / ((1 : ℕ) : ℚ) := by norm_num
  exact lt_of_lt_of_le hpos hge
