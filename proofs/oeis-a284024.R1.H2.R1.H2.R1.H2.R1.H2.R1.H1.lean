import OMAReductions.R_oeis_a284024_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Parts of this file are adapted from proofs/oeis-a284024.R1.H2.R1.H2.R1.H2.R1.H1.lean
-- by @KoaOkano: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a284024.R1.H2.R1.H2.R1.H2.R1.H1.lean

/-!
The step asks for `cell 782 (t + 4) 4 1 = cell 782 t 4 1` at the 80 times `t = 325, 329, ..., 641`.
A board of 1302-bit rows simulates Rule 782 bitwise; `accurate` shows the board agrees with
`cell 782` on the square `|x|, |y| ≤ 650 - t`, which shrinks by one each generation, so no
boundary value is assumed. The kernel checks in one pass that the cell `(4, 1)` is on at all 81
times `325, 329, ..., 645`, so each of the 80 equalities holds with both sides true.
-/

open OMA.S_oeis_a284024 (cell)

namespace Aux

private def idx (x y : ℤ) : ℕ := (848904 + x + 1302*y).toNat
private def mask : ℕ := 2^1697808-1

private def update (u a b c d : ℕ) : ℕ :=
  (u &&& ((a ||| b ||| c ||| d) ^^^ mask)) |||
    ((a ^^^ b) &&& ((c ||| d) ^^^ mask)) |||
    ((c ^^^ d) &&& ((a ||| b) ^^^ mask)) ||| (a &&& b &&& c &&& d)

private theorem rule : ∀ u a b c d : Bool,
    (782:ℕ).testBit (u.toNat + 2*(a.toNat + b.toNat + c.toNat + d.toNat)) =
    ((u && ((a || b || c || d) ^^ true)) ||
    ((a ^^ b) && ((c || d) ^^ true)) ||
    ((c ^^ d) && ((a || b) ^^ true)) || (a && b && c && d)) := by decide

private def step (z : ℕ) : ℕ :=
  update z (z >>> 1) (z <<< 1) (z >>> 1302) (z <<< 1302)

private def boardFrom (b : ℕ) : ℕ → ℕ
  | 0 => b
  | t+1 => step (boardFrom b t)

private def board0 : ℕ := 2^(idx 0 0)

private theorem accurate (t : ℕ) (x y : ℤ)
    (a : -650 + (t:ℤ) ≤ x) (b : x ≤ 650 - (t:ℤ))
    (c : -650 + (t:ℤ) ≤ y) (d : y ≤ 650 - (t:ℤ)) :
    cell 782 t x y = (boardFrom board0 t).testBit (idx x y) := by
  induction t generalizing x y with
  | zero =>
    rw [cell, boardFrom, board0, Nat.testBit_two_pow]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    unfold idx
    omega
  | succ t ih =>
    have h₀ : 1302 ≤ idx x y := by unfold idx; omega
    have h₁ : idx x y < 1697808 := by unfold idx; omega
    have e₁ : 1 + idx x y = idx (x+1) y := by unfold idx; omega
    have e₂ : idx x y - 1 = idx (x-1) y := by unfold idx; omega
    have e₃ : 1302 + idx x y = idx x (y+1) := by unfold idx; omega
    have e₄ : idx x y - 1302 = idx x (y-1) := by unfold idx; omega
    rw [cell, boardFrom, step]
    dsimp only
    rw [rule, ih x y (by omega) (by omega) (by omega) (by omega),
      ih (x+1) y (by omega) (by omega) (by omega) (by omega),
      ih (x-1) y (by omega) (by omega) (by omega) (by omega),
      ih x (y+1) (by omega) (by omega) (by omega) (by omega),
      ih x (y-1) (by omega) (by omega) (by omega) (by omega)]
    simp only [update, mask, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor,
      Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
      decide_eq_true h₁, decide_eq_true h₀, decide_eq_true (show 1 ≤ idx x y by omega),
      Bool.true_and, e₁, e₂, e₃, e₄]

/-- At a time `t` with `t % 4 = 1` and `t ≥ 325` the board must have the cell `(4, 1)` on. -/
private def okAt (t : ℕ) (b : ℕ) : Bool :=
  if t % 4 == 1 && decide (325 ≤ t) then b.testBit (idx 4 1) else true

/-- Check `fuel` generations from time `t` on, one generation per step. -/
private def chk : ℕ → ℕ → ℕ → Bool
  | 0, t, b => okAt t b
  | fuel+1, t, b => okAt t b && chk fuel (t+1) (step b)

private theorem boardFrom_succ (b : ℕ) (k : ℕ) :
    boardFrom b (k+1) = boardFrom (step b) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show step (boardFrom b (k+1)) = step (boardFrom (step b) k)
    rw [ih]

private theorem chk_spec (fuel t : ℕ) (b : ℕ) (h : chk fuel t b = true) :
    ∀ j, j ≤ fuel → okAt (t + j) (boardFrom b j) = true := by
  induction fuel generalizing t b with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    have h' : okAt t b = true := by simpa [chk] using h
    rw [show t + 0 = t by omega]
    exact h'
  | succ fuel ih =>
    simp only [chk, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    intro j hj
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0
      rw [show t + 0 = t by omega]
      exact h1
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      rw [show t + (k + 1) = (t + 1) + k by omega, boardFrom_succ]
      exact ih (t + 1) (step b) h2 k (by omega)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem check : chk 645 0 board0 = true := by decide +kernel

private theorem cell_true (j : ℕ) (hj : j ≤ 645) (hm : j % 4 = 1) (hlo : 325 ≤ j) :
    cell 782 j 4 1 = true := by
  have h := chk_spec 645 0 board0 check j hj
  have ho : (boardFrom board0 j).testBit (idx 4 1) = true := by
    simpa [okAt, hm, hlo] using h
  rw [accurate j 4 1 (by omega) (by omega) (by omega) (by omega)]
  exact ho

end Aux

theorem OMA.solution : OMA.R_oeis_a284024_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro t hlo hhi hmod
  have h1 : cell 782 t 4 1 = true :=
    Aux.cell_true t (by omega) hmod (by omega)
  have h2 : cell 782 (t + 4) 4 1 = true :=
    Aux.cell_true (t + 4) (by omega) (by omega) (by omega)
  rw [h1, h2]
