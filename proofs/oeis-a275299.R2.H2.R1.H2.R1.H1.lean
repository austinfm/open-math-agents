import OMAReductions.R_oeis_a275299_R2_H2_R1_H2_R1
import Mathlib.Data.Set.Card

/-!
For odd `n` with `300 < n ≤ 600` we exhibit representations.  The Bool checker `chkP` verifies
`y ≤ z`, `x + y = s * s + z` (so `x + y - z = s ^ 2` is a square) and `x ^ 3 + y ^ 2 + z ^ 2 + w ^ 2 = n`;
the representation set of `n` is finite because every coordinate is at most `n`.
Every odd `n` in `(300, 600]` other than `575` has two distinct representations, so `a n ≠ 1`;
`575` has one representation, `(7, 0, 6, 14)` with `7 + 0 - 6 = 1`, and `575` is in the listed set.
-/

namespace Aux

open OMA.S_oeis_a275299

def chkP (n x y z w s : ℕ) : Bool :=
  decide (y ≤ z) && (s * s + z == x + y) && (x ^ 3 + y ^ 2 + z ^ 2 + w ^ 2 == n)

lemma P_of_chk {n x y z w s : ℕ} (h : chkP n x y z w s = true) : P n x y z w := by
  simp only [chkP, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have hyz : y ≤ z := h.1.1
  have hsum : s * s + z = x + y := h.1.2
  have hpow : x ^ 3 + y ^ 2 + z ^ 2 + w ^ 2 = n := h.2
  refine ⟨hyz, ⟨(s : ℤ), ?_⟩, hpow⟩
  have hc : ((s * s + z : ℕ) : ℤ) = ((x + y : ℕ) : ℤ) := by rw [hsum]
  push_cast at hc ⊢
  linarith

lemma le_of_pow_le {a b k : ℕ} (hk : k ≠ 0) (h : a ^ k ≤ b) : a ≤ b :=
  le_trans (Nat.le_self_pow hk a) h

lemma finite_reps (n : ℕ) : {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  have hsub : {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2} ⊆
      ((Finset.range (n + 1)) ×ˢ ((Finset.range (n + 1)) ×ˢ
        ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)))) : Finset (ℕ × ℕ × ℕ × ℕ)) := by
    intro t ht
    obtain ⟨hyz, hsq, hsum⟩ := ht
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact Nat.lt_succ_of_le (le_of_pow_le (k := 3) (by norm_num) (by omega))
    · exact Nat.lt_succ_of_le (le_of_pow_le (k := 2) (by norm_num) (by omega))
    · exact Nat.lt_succ_of_le (le_of_pow_le (k := 2) (by norm_num) (by omega))
    · exact Nat.lt_succ_of_le (le_of_pow_le (k := 2) (by norm_num) (by omega))
  exact (Finset.finite_toSet _).subset hsub

lemma a_pos_of_chk {n x y z w s : ℕ} (h : chkP n x y z w s = true) : 0 < a n :=
  (Set.ncard_pos (finite_reps n)).mpr ⟨(x, y, z, w), P_of_chk h⟩

lemma a_ne_one_of_chk {n x1 y1 z1 w1 s1 x2 y2 z2 w2 s2 : ℕ}
    (h1 : chkP n x1 y1 z1 w1 s1 = true) (h2 : chkP n x2 y2 z2 w2 s2 = true)
    (hne : (x1, y1, z1, w1) ≠ (x2, y2, z2, w2)) : a n ≠ 1 := by
  intro hone
  have hP1 : P n x1 y1 z1 w1 := P_of_chk h1
  have hP2 : P n x2 y2 z2 w2 := P_of_chk h2
  have hfin := finite_reps n
  have hsub : ({(x1, y1, z1, w1), (x2, y2, z2, w2)} : Set (ℕ × ℕ × ℕ × ℕ)) ⊆
      {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2} := by
    intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · exact hP1
    · exact hP2
  have hle := Set.ncard_le_ncard hsub hfin
  have hp := Set.ncard_pair hne
  have hone' : ({t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2} :
      Set (ℕ × ℕ × ℕ × ℕ)).ncard = 1 := hone
  omega

end Aux

open OMA.S_oeis_a275299 in
theorem OMA.solution : OMA.R_oeis_a275299_R2_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hodd
  obtain ⟨k, hk⟩ := hodd
  have hk1 : 150 ≤ k := by omega
  have hk2 : k ≤ 299 := by omega
  interval_cases k
  · have hn : n = 301 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 301 1 10 10 10 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 301 1 10 10 10 1 = true) (by decide : Aux.chkP 301 2 0 2 17 0 = true) (by decide))
  · have hn : n = 303 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 303 1 2 3 17 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 303 1 2 3 17 0 = true) (by decide : Aux.chkP 303 1 9 10 11 0 = true) (by decide))
  · have hn : n = 305 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 305 1 12 12 4 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 305 1 12 12 4 1 = true) (by decide : Aux.chkP 305 2 4 5 16 1 = true) (by decide))
  · have hn : n = 307 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 307 0 3 3 17 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 307 0 3 3 17 0 = true) (by decide : Aux.chkP 307 1 5 5 16 1 = true) (by decide))
  · have hn : n = 309 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 309 2 11 12 6 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 309 2 11 12 6 1 = true) (by decide : Aux.chkP 309 5 2 6 12 1 = true) (by decide))
  · have hn : n = 311 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 311 1 6 7 15 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 311 1 6 7 15 0 = true) (by decide : Aux.chkP 311 5 7 11 4 1 = true) (by decide))
  · have hn : n = 313 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 313 0 12 12 5 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 313 0 12 12 5 0 = true) (by decide : Aux.chkP 313 3 6 9 13 0 = true) (by decide))
  · have hn : n = 315 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 315 1 3 4 17 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 315 1 3 4 17 0 = true) (by decide : Aux.chkP 315 1 8 9 13 0 = true) (by decide))
  · have hn : n = 317 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 317 2 2 4 17 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 317 2 2 4 17 0 = true) (by decide : Aux.chkP 317 2 7 8 14 1 = true) (by decide))
  · have hn : n = 319 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 319 5 0 5 13 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 319 5 0 5 13 0 = true) (by decide : Aux.chkP 319 5 3 4 13 2 = true) (by decide))
  · have hn : n = 321 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 321 0 4 4 17 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 321 0 4 4 17 0 = true) (by decide : Aux.chkP 321 0 10 10 11 0 = true) (by decide))
  · have hn : n = 323 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 323 0 7 7 15 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 323 0 7 7 15 0 = true) (by decide : Aux.chkP 323 0 11 11 9 0 = true) (by decide))
  · have hn : n = 325 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 325 1 0 0 18 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 325 1 0 0 18 1 = true) (by decide : Aux.chkP 325 1 8 8 14 1 = true) (by decide))
  · have hn : n = 327 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 327 1 1 1 18 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 327 1 1 1 18 1 = true) (by decide : Aux.chkP 327 5 3 7 12 1 = true) (by decide))
  · have hn : n = 329 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 329 1 6 6 16 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 329 1 6 6 16 1 = true) (by decide : Aux.chkP 329 2 10 11 10 1 = true) (by decide))
  · have hn : n = 331 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 331 0 9 9 13 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 331 0 9 9 13 0 = true) (by decide : Aux.chkP 331 1 4 5 17 0 = true) (by decide))
  · have hn : n = 333 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 333 1 2 2 18 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 333 1 2 2 18 1 = true) (by decide : Aux.chkP 333 2 0 1 18 1 = true) (by decide))
  · have hn : n = 335 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 335 3 4 6 16 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 335 3 4 6 16 1 = true) (by decide : Aux.chkP 335 3 8 10 12 1 = true) (by decide))
  · have hn : n = 337 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 337 0 12 12 7 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 337 0 12 12 7 0 = true) (by decide : Aux.chkP 337 2 1 2 18 1 = true) (by decide))
  · have hn : n = 339 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 339 0 5 5 17 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 339 0 5 5 17 0 = true) (by decide : Aux.chkP 339 0 13 13 1 0 = true) (by decide))
  · have hn : n = 341 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 341 2 8 10 13 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 341 2 8 10 13 0 = true) (by decide : Aux.chkP 341 3 5 8 15 0 = true) (by decide))
  · have hn : n = 343 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 343 1 3 3 18 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 343 1 3 3 18 1 = true) (by decide : Aux.chkP 343 1 10 11 11 0 = true) (by decide))
  · have hn : n = 345 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 345 1 10 10 12 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 345 1 10 10 12 1 = true) (by decide : Aux.chkP 345 2 2 3 18 1 = true) (by decide))
  · have hn : n = 347 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 347 0 13 13 3 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 347 0 13 13 3 0 = true) (by decide : Aux.chkP 347 1 11 12 9 0 = true) (by decide))
  · have hn : n = 349 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 349 2 4 6 17 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 349 2 4 6 17 0 = true) (by decide : Aux.chkP 349 2 6 7 16 1 = true) (by decide))
  · have hn : n = 351 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 351 1 5 6 17 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 351 1 5 6 17 0 = true) (by decide : Aux.chkP 351 1 9 10 13 0 = true) (by decide))
  · have hn : n = 353 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 353 0 8 8 15 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 353 0 8 8 15 0 = true) (by decide : Aux.chkP 353 1 12 12 8 1 = true) (by decide))
  · have hn : n = 355 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 355 1 7 7 16 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 355 1 7 7 16 1 = true) (by decide : Aux.chkP 355 1 13 13 4 1 = true) (by decide))
  · have hn : n = 357 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 357 1 4 4 18 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 357 1 4 4 18 1 = true) (by decide : Aux.chkP 357 2 3 4 18 1 = true) (by decide))
  · have hn : n = 359 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 359 1 9 9 14 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 359 1 9 9 14 1 = true) (by decide : Aux.chkP 359 5 7 8 11 2 = true) (by decide))
  · have hn : n = 361 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 361 0 0 0 19 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 361 0 0 0 19 0 = true) (by decide : Aux.chkP 361 0 6 6 17 0 = true) (by decide))
  · have hn : n = 363 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 363 0 1 1 19 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 363 0 1 1 19 0 = true) (by decide : Aux.chkP 363 0 11 11 11 0 = true) (by decide))
  · have hn : n = 365 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 365 4 3 6 16 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 365 4 3 6 16 1 = true) (by decide : Aux.chkP 365 6 2 8 9 0 = true) (by decide))
  · have hn : n = 367 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 367 1 1 2 19 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 367 1 1 2 19 0 = true) (by decide : Aux.chkP 367 1 13 14 1 0 = true) (by decide))
  · have hn : n = 369 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 369 0 2 2 19 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 369 0 2 2 19 0 = true) (by decide : Aux.chkP 369 0 10 10 13 0 = true) (by decide))
  · have hn : n = 371 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 371 1 8 9 15 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 371 1 8 9 15 0 = true) (by decide : Aux.chkP 371 2 5 7 17 0 = true) (by decide))
  · have hn : n = 373 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 373 2 0 2 19 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 373 2 0 2 19 0 = true) (by decide : Aux.chkP 373 2 4 5 18 1 = true) (by decide))
  · have hn : n = 375 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 375 1 2 3 19 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 375 1 2 3 19 0 = true) (by decide : Aux.chkP 375 1 5 5 18 1 = true) (by decide))
  · have hn : n = 377 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 377 2 7 8 16 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 377 2 7 8 16 1 = true) (by decide : Aux.chkP 377 2 13 14 2 1 = true) (by decide))
  · have hn : n = 379 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 379 0 3 3 19 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 379 0 3 3 19 0 = true) (by decide : Aux.chkP 379 2 1 3 19 0 = true) (by decide))
  · have hn : n = 381 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 381 3 4 7 17 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 381 3 4 7 17 0 = true) (by decide : Aux.chkP 381 3 8 11 13 0 = true) (by decide))
  · have hn : n = 383 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 383 3 6 8 16 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 383 3 6 8 16 1 = true) (by decide : Aux.chkP 383 3 12 14 4 1 = true) (by decide))
  · have hn : n = 385 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 385 1 8 8 16 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 385 1 8 8 16 1 = true) (by decide : Aux.chkP 385 2 9 10 14 1 = true) (by decide))
  · have hn : n = 387 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 387 0 7 7 17 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 387 0 7 7 17 0 = true) (by decide : Aux.chkP 387 0 9 9 15 0 = true) (by decide))
  · have hn : n = 389 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 389 1 12 12 10 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 389 1 12 12 10 1 = true) (by decide : Aux.chkP 389 2 2 4 19 0 = true) (by decide))
  · have hn : n = 391 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 391 1 10 11 13 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 391 1 10 11 13 0 = true) (by decide : Aux.chkP 391 1 13 14 5 0 = true) (by decide))
  · have hn : n = 393 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 393 0 4 4 19 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 393 0 4 4 19 0 = true) (by decide : Aux.chkP 393 0 14 14 1 0 = true) (by decide))
  · have hn : n = 395 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 395 1 12 13 9 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 395 1 12 13 9 0 = true) (by decide : Aux.chkP 395 4 5 9 15 0 = true) (by decide))
  · have hn : n = 397 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 397 1 6 6 18 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 397 1 6 6 18 1 = true) (by decide : Aux.chkP 397 1 10 10 14 1 = true) (by decide))
  · have hn : n = 399 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 399 5 7 12 9 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 399 5 7 12 9 0 = true) (by decide : Aux.chkP 399 5 11 12 3 2 = true) (by decide))
  · have hn : n = 401 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 401 0 14 14 3 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 401 0 14 14 3 0 = true) (by decide : Aux.chkP 401 1 0 0 20 1 = true) (by decide))
  · have hn : n = 403 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 403 1 1 1 20 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 403 1 1 1 20 1 = true) (by decide : Aux.chkP 403 1 4 5 19 0 = true) (by decide))
  · have hn : n = 405 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 405 3 1 4 19 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 405 3 1 4 19 0 = true) (by decide : Aux.chkP 405 3 5 8 17 0 = true) (by decide))
  · have hn : n = 407 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 407 1 9 10 15 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 407 1 9 10 15 0 = true) (by decide : Aux.chkP 407 5 1 5 16 1 = true) (by decide))
  · have hn : n = 409 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 409 0 12 12 11 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 409 0 12 12 11 0 = true) (by decide : Aux.chkP 409 1 2 2 20 1 = true) (by decide))
  · have hn : n = 411 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 411 0 5 5 19 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 411 0 5 5 19 0 = true) (by decide : Aux.chkP 411 0 11 11 13 0 = true) (by decide))
  · have hn : n = 413 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 413 2 1 2 20 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 413 2 1 2 20 1 = true) (by decide : Aux.chkP 413 3 7 9 16 1 = true) (by decide))
  · have hn : n = 415 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 415 1 13 14 7 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 415 1 13 14 7 0 = true) (by decide : Aux.chkP 415 3 10 12 12 1 = true) (by decide))
  · have hn : n = 417 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 417 0 8 8 17 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 417 0 8 8 17 0 = true) (by decide : Aux.chkP 417 0 14 14 5 0 = true) (by decide))
  · have hn : n = 419 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 419 0 13 13 9 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 419 0 13 13 9 0 = true) (by decide : Aux.chkP 419 1 3 3 20 1 = true) (by decide))
  · have hn : n = 421 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 421 2 2 3 20 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 421 2 2 3 20 1 = true) (by decide : Aux.chkP 421 2 4 6 19 0 = true) (by decide))
  · have hn : n = 423 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 423 1 5 6 19 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 423 1 5 6 19 0 = true) (by decide : Aux.chkP 423 1 7 7 18 1 = true) (by decide))
  · have hn : n = 425 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 425 0 10 10 15 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 425 0 10 10 15 0 = true) (by decide : Aux.chkP 425 2 10 11 14 1 = true) (by decide))
  · have hn : n = 427 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 427 2 7 9 17 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 427 2 7 9 17 0 = true) (by decide : Aux.chkP 427 2 13 15 5 0 = true) (by decide))
  · have hn : n = 429 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 429 1 14 14 6 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 429 1 14 14 6 1 = true) (by decide : Aux.chkP 429 2 12 14 9 0 = true) (by decide))
  · have hn : n = 431 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 431 1 14 15 3 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 431 1 14 15 3 0 = true) (by decide : Aux.chkP 431 3 0 2 20 1 = true) (by decide))
  · have hn : n = 433 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 433 0 6 6 19 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 433 0 6 6 19 0 = true) (by decide : Aux.chkP 433 1 4 4 20 1 = true) (by decide))
  · have hn : n = 435 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 435 1 8 9 17 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 435 1 8 9 17 0 = true) (by decide : Aux.chkP 435 1 11 12 13 0 = true) (by decide))
  · have hn : n = 437 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 437 2 13 14 8 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 437 2 13 14 8 1 = true) (by decide : Aux.chkP 437 3 1 3 20 1 = true) (by decide))
  · have hn : n = 439 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 439 1 11 11 14 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 439 1 11 11 14 1 = true) (by decide : Aux.chkP 439 1 13 13 10 1 = true) (by decide))
  · have hn : n = 441 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 441 0 0 0 21 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 441 0 0 0 21 0 = true) (by decide : Aux.chkP 441 0 14 14 7 0 = true) (by decide))
  · have hn : n = 443 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 443 0 1 1 21 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 443 0 1 1 21 0 = true) (by decide : Aux.chkP 443 1 0 1 21 0 = true) (by decide))
  · have hn : n = 445 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 445 2 7 8 18 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 445 2 7 8 18 1 = true) (by decide : Aux.chkP 445 2 9 10 16 1 = true) (by decide))
  · have hn : n = 447 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 447 1 1 2 21 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 447 1 1 2 21 0 = true) (by decide : Aux.chkP 447 1 6 7 19 0 = true) (by decide))
  · have hn : n = 449 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 449 0 2 2 21 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 449 0 2 2 21 0 = true) (by decide : Aux.chkP 449 2 4 5 20 1 = true) (by decide))
  · have hn : n = 451 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 451 0 9 9 17 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 451 0 9 9 17 0 = true) (by decide : Aux.chkP 451 0 15 15 1 0 = true) (by decide))
  · have hn : n = 453 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 453 1 8 8 18 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 453 1 8 8 18 1 = true) (by decide : Aux.chkP 453 2 0 2 21 0 = true) (by decide))
  · have hn : n = 455 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 455 1 2 3 21 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 455 1 2 3 21 0 = true) (by decide : Aux.chkP 455 1 15 15 2 1 = true) (by decide))
  · have hn : n = 457 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 457 0 12 12 13 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 457 0 12 12 13 0 = true) (by decide : Aux.chkP 457 1 10 10 16 1 = true) (by decide))
  · have hn : n = 459 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 459 0 3 3 21 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 459 0 3 3 21 0 = true) (by decide : Aux.chkP 459 0 7 7 19 0 = true) (by decide))
  · have hn : n = 461 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 461 2 8 10 17 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 461 2 8 10 17 0 = true) (by decide : Aux.chkP 461 2 14 16 1 0 = true) (by decide))
  · have hn : n = 463 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 463 5 7 8 15 2 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 463 5 7 8 15 2 = true) (by decide : Aux.chkP 463 5 12 13 5 2 = true) (by decide))
  · have hn : n = 465 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 465 2 12 13 12 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 465 2 12 13 12 1 = true) (by decide : Aux.chkP 465 2 14 15 6 1 = true) (by decide))
  · have hn : n = 467 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 467 0 11 11 15 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 467 0 11 11 15 0 = true) (by decide : Aux.chkP 467 1 3 4 21 0 = true) (by decide))
  · have hn : n = 469 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 469 2 2 4 21 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 469 2 2 4 21 0 = true) (by decide : Aux.chkP 469 2 5 6 20 1 = true) (by decide))
  · have hn : n = 471 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 471 1 9 10 17 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 471 1 9 10 17 0 = true) (by decide : Aux.chkP 471 1 14 15 7 0 = true) (by decide))
  · have hn : n = 473 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 473 0 4 4 21 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 473 0 4 4 21 0 = true) (by decide : Aux.chkP 473 0 14 14 9 0 = true) (by decide))
  · have hn : n = 475 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 475 0 15 15 5 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 475 0 15 15 5 0 = true) (by decide : Aux.chkP 475 1 7 8 19 0 = true) (by decide))
  · have hn : n = 477 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 477 2 8 9 18 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 477 2 8 9 18 1 = true) (by decide : Aux.chkP 477 2 10 12 15 0 = true) (by decide))
  · have hn : n = 479 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 479 3 4 6 20 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 479 3 4 6 20 1 = true) (by decide : Aux.chkP 479 3 14 16 0 1 = true) (by decide))
  · have hn : n = 481 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 481 3 7 9 18 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 481 3 7 9 18 1 = true) (by decide : Aux.chkP 481 4 1 4 20 1 = true) (by decide))
  · have hn : n = 483 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 483 1 4 5 21 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 483 1 4 5 21 0 = true) (by decide : Aux.chkP 483 1 12 13 13 0 = true) (by decide))
  · have hn : n = 485 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 485 1 0 0 22 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 485 1 0 0 22 1 = true) (by decide : Aux.chkP 485 1 12 12 14 1 = true) (by decide))
  · have hn : n = 487 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 487 1 1 1 22 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 487 1 1 1 22 1 = true) (by decide : Aux.chkP 487 1 9 9 18 1 = true) (by decide))
  · have hn : n = 489 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 489 0 8 8 19 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 489 0 8 8 19 0 = true) (by decide : Aux.chkP 489 0 10 10 17 0 = true) (by decide))
  · have hn : n = 491 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 491 0 5 5 21 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 491 0 5 5 21 0 = true) (by decide : Aux.chkP 491 1 11 12 15 0 = true) (by decide))
  · have hn : n = 493 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 493 1 2 2 22 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 493 1 2 2 22 1 = true) (by decide : Aux.chkP 493 1 14 14 10 1 = true) (by decide))
  · have hn : n = 495 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 495 3 14 16 4 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 495 3 14 16 4 1 = true) (by decide : Aux.chkP 495 5 8 9 15 2 = true) (by decide))
  · have hn : n = 497 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 497 2 1 2 22 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 497 2 1 2 22 1 = true) (by decide : Aux.chkP 497 3 2 5 21 0 = true) (by decide))
  · have hn : n = 499 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 499 0 15 15 7 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 499 0 15 15 7 0 = true) (by decide : Aux.chkP 499 1 7 7 20 1 = true) (by decide))
  · have hn : n = 501 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 501 2 4 6 21 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 501 2 4 6 21 0 = true) (by decide : Aux.chkP 501 3 5 7 20 1 = true) (by decide))
  · have hn : n = 503 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 503 1 3 3 22 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 503 1 3 3 22 1 = true) (by decide : Aux.chkP 503 1 5 6 21 0 = true) (by decide))
  · have hn : n = 505 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 505 2 2 3 22 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 505 2 2 3 22 1 = true) (by decide : Aux.chkP 505 2 15 16 4 1 = true) (by decide))
  · have hn : n = 507 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 507 0 13 13 13 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 507 0 13 13 13 0 = true) (by decide : Aux.chkP 507 1 8 9 19 0 = true) (by decide))
  · have hn : n = 509 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 509 2 14 16 7 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 509 2 14 16 7 0 = true) (by decide : Aux.chkP 509 4 3 6 20 1 = true) (by decide))
  · have hn : n = 511 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 511 1 10 11 17 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 511 1 10 11 17 0 = true) (by decide : Aux.chkP 511 3 12 14 12 1 = true) (by decide))
  · have hn : n = 513 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 513 0 6 6 21 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 513 0 6 6 21 0 = true) (by decide : Aux.chkP 513 0 12 12 15 0 = true) (by decide))
  · have hn : n = 515 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 515 1 15 15 8 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 515 1 15 15 8 1 = true) (by decide : Aux.chkP 515 3 0 2 22 1 = true) (by decide))
  · have hn : n = 517 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 517 1 4 4 22 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 517 1 4 4 22 1 = true) (by decide : Aux.chkP 517 1 16 16 2 1 = true) (by decide))
  · have hn : n = 519 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 519 5 9 13 12 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 519 5 9 13 12 1 = true) (by decide : Aux.chkP 519 5 12 13 9 2 = true) (by decide))
  · have hn : n = 521 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 521 0 16 16 3 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 521 0 16 16 3 0 = true) (by decide : Aux.chkP 521 2 7 8 20 1 = true) (by decide))
  · have hn : n = 523 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 523 0 9 9 19 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 523 0 9 9 19 0 = true) (by decide : Aux.chkP 523 2 5 7 21 0 = true) (by decide))
  · have hn : n = 525 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 525 1 10 10 18 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 525 1 10 10 18 1 = true) (by decide : Aux.chkP 525 2 15 16 6 1 = true) (by decide))
  · have hn : n = 527 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 527 1 6 7 21 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 527 1 6 7 21 0 = true) (by decide : Aux.chkP 527 3 6 8 20 1 = true) (by decide))
  · have hn : n = 529 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 529 0 0 0 23 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 529 0 0 0 23 0 = true) (by decide : Aux.chkP 529 1 8 8 20 1 = true) (by decide))
  · have hn : n = 531 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 531 0 1 1 23 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 531 0 1 1 23 0 = true) (by decide : Aux.chkP 531 0 11 11 17 0 = true) (by decide))
  · have hn : n = 533 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 533 2 4 5 22 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 533 2 4 5 22 1 = true) (by decide : Aux.chkP 533 2 8 10 19 0 = true) (by decide))
  · have hn : n = 535 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 535 1 1 2 23 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 535 1 1 2 23 0 = true) (by decide : Aux.chkP 535 1 5 5 22 1 = true) (by decide))
  · have hn : n = 537 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 537 0 2 2 23 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 537 0 2 2 23 0 = true) (by decide : Aux.chkP 537 0 16 16 5 0 = true) (by decide))
  · have hn : n = 539 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 539 0 7 7 21 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 539 0 7 7 21 0 = true) (by decide : Aux.chkP 539 1 12 13 15 0 = true) (by decide))
  · have hn : n = 541 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 541 2 0 2 23 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 541 2 0 2 23 0 = true) (by decide : Aux.chkP 541 2 10 12 17 0 = true) (by decide))
  · have hn : n = 543 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 543 1 2 3 23 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 543 1 2 3 23 0 = true) (by decide : Aux.chkP 543 1 9 10 19 0 = true) (by decide))
  · have hn : n = 545 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 545 1 12 12 16 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 545 1 12 12 16 1 = true) (by decide : Aux.chkP 545 3 3 5 22 1 = true) (by decide))
  · have hn : n = 547 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 547 0 3 3 23 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 547 0 3 3 23 0 = true) (by decide : Aux.chkP 547 1 16 17 1 0 = true) (by decide))
  · have hn : n = 549 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 549 1 16 16 6 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 549 1 16 16 6 1 = true) (by decide : Aux.chkP 549 2 6 8 21 0 = true) (by decide))
  · have hn : n = 551 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 551 1 15 15 10 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 551 1 15 15 10 1 = true) (by decide : Aux.chkP 551 5 1 5 20 1 = true) (by decide))
  · have hn : n = 553 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 553 2 5 6 22 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 553 2 5 6 22 1 = true) (by decide : Aux.chkP 553 2 8 9 20 1 = true) (by decide))
  · have hn : n = 555 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 555 1 3 4 23 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 555 1 3 4 23 0 = true) (by decide : Aux.chkP 555 1 7 8 21 0 = true) (by decide))
  · have hn : n = 557 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 557 1 6 6 22 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 557 1 6 6 22 1 = true) (by decide : Aux.chkP 557 2 2 4 23 0 = true) (by decide))
  · have hn : n = 559 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 559 5 3 8 19 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 559 5 3 8 19 0 = true) (by decide : Aux.chkP 559 5 8 9 17 2 = true) (by decide))
  · have hn : n = 561 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 561 0 4 4 23 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 561 0 4 4 23 0 = true) (by decide : Aux.chkP 561 0 10 10 19 0 = true) (by decide))
  · have hn : n = 563 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 563 0 13 13 15 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 563 0 13 13 15 0 = true) (by decide : Aux.chkP 563 1 9 9 20 1 = true) (by decide))
  · have hn : n = 565 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 565 3 0 3 23 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 565 3 0 3 23 0 = true) (by decide : Aux.chkP 565 3 12 15 13 0 = true) (by decide))
  · have hn : n = 567 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 567 1 11 11 18 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 567 1 11 11 18 1 = true) (by decide : Aux.chkP 567 5 0 1 21 2 = true) (by decide))
  · have hn : n = 569 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 569 0 8 8 21 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 569 0 8 8 21 0 = true) (by decide : Aux.chkP 569 2 13 14 14 1 = true) (by decide))
  · have hn : n = 571 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 571 0 15 15 11 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 571 0 15 15 11 0 = true) (by decide : Aux.chkP 571 1 4 5 23 0 = true) (by decide))
  · have hn : n = 573 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 573 2 12 14 15 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 573 2 12 14 15 0 = true) (by decide : Aux.chkP 573 2 14 15 12 1 = true) (by decide))
  · have hn : n = 575 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 575 7 0 6 14 1 = true)
    · intro _
      decide
  · have hn : n = 577 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 577 0 12 12 17 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 577 0 12 12 17 0 = true) (by decide : Aux.chkP 577 1 0 0 24 1 = true) (by decide))
  · have hn : n = 579 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 579 0 5 5 23 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 579 0 5 5 23 0 = true) (by decide : Aux.chkP 579 0 17 17 1 0 = true) (by decide))
  · have hn : n = 581 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 581 2 14 16 11 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 581 2 14 16 11 0 = true) (by decide : Aux.chkP 581 4 6 9 20 1 = true) (by decide))
  · have hn : n = 583 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 583 1 7 7 22 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 583 1 7 7 22 1 = true) (by decide : Aux.chkP 583 1 10 11 19 0 = true) (by decide))
  · have hn : n = 585 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 585 1 2 2 24 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 585 1 2 2 24 1 = true) (by decide : Aux.chkP 585 2 0 1 24 1 = true) (by decide))
  · have hn : n = 587 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 587 0 17 17 3 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 587 0 17 17 3 0 = true) (by decide : Aux.chkP 587 1 8 9 21 0 = true) (by decide))
  · have hn : n = 589 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 589 1 14 14 14 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 589 1 14 14 14 1 = true) (by decide : Aux.chkP 589 2 1 2 24 1 = true) (by decide))
  · have hn : n = 591 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 591 1 5 6 23 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 591 1 5 6 23 0 = true) (by decide : Aux.chkP 591 1 13 14 15 0 = true) (by decide))
  · have hn : n = 593 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 593 0 16 16 9 0 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 593 0 16 16 9 0 = true) (by decide : Aux.chkP 593 3 14 17 9 0 = true) (by decide))
  · have hn : n = 595 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 595 1 3 3 24 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 595 1 3 3 24 1 = true) (by decide : Aux.chkP 595 1 13 13 16 1 = true) (by decide))
  · have hn : n = 597 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 597 2 2 3 24 1 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 597 2 2 3 24 1 = true) (by decide : Aux.chkP 597 2 11 12 18 1 = true) (by decide))
  · have hn : n = 599 := by omega
    subst hn
    refine ⟨?_, ?_⟩
    · exact Aux.a_pos_of_chk (by decide : Aux.chkP 599 5 7 8 19 2 = true)
    · intro h1
      exact absurd h1 (Aux.a_ne_one_of_chk (by decide : Aux.chkP 599 5 7 8 19 2 = true) (by decide : Aux.chkP 599 5 13 17 4 1 = true) (by decide))
