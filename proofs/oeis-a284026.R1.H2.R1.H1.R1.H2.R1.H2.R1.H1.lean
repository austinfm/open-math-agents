import OMAReductions.R_oeis_a284026_R1_H2_R1_H1_R1_H2_R1_H2_R1
-- Parts of this file are adapted from proofs/oeis-a284026.R1.H2.R1.H1.R1.H2.R1.H1.lean
-- by @KoaOkano: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a284026.R1.H2.R1.H1.R1.H2.R1.H1.lean

/-!
The cell (3,2) of Rule 782 at times t and t+4 agrees for every t = 1 mod 4 with
322 < t ≤ 644. Cells are split by the parity of x + y into the two sublattices
(u,v) = ((x+y)/2, (x-y)/2) and ((x+y-1)/2, (x-y-1)/2); each step updates one
sublattice from a 2x2 block of the other. A 650-bit-row bit board on the backward
light cone of (3,2) is proved equal to the automaton on shrinking cones, and one
sequential pass through times 325..645 checks all 80 equalities in the kernel.
-/

open OMA.S_oeis_a284026

namespace Aux

private def idx (u v : ℤ) : ℕ := (211020 + u + 650*v).toNat
private def mask : ℕ := 2^422500 - 1

private def update (u a b c d : ℕ) : ℕ :=
  let ab := a ||| b
  let cd := c ||| d
  let any := ab ||| cd
  let p := a &&& b
  let q := c &&& d
  let two := (p ||| q) ||| (ab &&& cd)
  let all := p &&& q
  (u &&& (any ^^^ mask)) ||| (any &&& (two ^^^ mask)) ||| all

private def rule782 (u a b c d : Bool) : Bool :=
  let ab := a || b
  let cd := c || d
  let any := ab || cd
  let p := a && b
  let q := c && d
  let two := (p || q) || (ab && cd)
  let all := p && q
  (u && (any ^^ true)) || (any && (two ^^ true)) || all

private theorem rule : ∀ u a b c d : Bool,
    (782 : ℕ).testBit (u.toNat + 2*(a.toNat + b.toNat + c.toNat + d.toNat)) =
    rule782 u a b c d := by decide

private def advance (p : ℕ × ℕ) : ℕ × ℕ :=
  let a := p.1
  let b := p.2
  (update a b (b <<< 651) (b <<< 650) (b <<< 1),
   update b (a >>> 651) a (a >>> 1) (a >>> 650))

private def boards : ℕ → ℕ × ℕ
  | 0 => (2 ^ 211020, 0)
  | t + 1 =>
    let p := boards t
    advance p

set_option maxRecDepth 10000 in
private theorem accurate (t : ℕ) :
    (∀ u v : ℤ, -((645 : ℤ) - (t : ℤ)) ≤ 2*u - 5 → 2*u - 5 ≤ (645 : ℤ) - (t : ℤ) →
      -((645 : ℤ) - (t : ℤ)) ≤ 2*v - 1 → 2*v - 1 ≤ (645 : ℤ) - (t : ℤ) →
      cell 782 t (u + v) (u - v) = ((boards t).1).testBit (idx u v)) ∧
    (∀ u v : ℤ, -((645 : ℤ) - (t : ℤ)) ≤ 2*u - 4 → 2*u - 4 ≤ (645 : ℤ) - (t : ℤ) →
      -((645 : ℤ) - (t : ℤ)) ≤ 2*v → 2*v ≤ (645 : ℤ) - (t : ℤ) →
      cell 782 t (u + v + 1) (u - v) = ((boards t).2).testBit (idx u v)) := by
  induction t with
  | zero =>
    constructor
    · intro u v h1 h2 h3 h4
      rw [cell, boards, Nat.testBit_two_pow]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      unfold idx
      omega
    · intro u v h1 h2 h3 h4
      have hfalse : ¬ (u + v + 1 = 0 ∧ u - v = 0) := by omega
      rw [cell, boards]
      simp [hfalse, Nat.testBit_two_pow]
  | succ t ih =>
    obtain ⟨ihA, ihB⟩ := ih
    constructor
    · intro u v h1 h2 h3 h4
      rw [cell, boards]
      dsimp only [advance]
      have h0 : 651 ≤ idx u v := by unfold idx; omega
      have h1' : idx u v < 422500 := by unfold idx; omega
      have hm1 : idx u v - 1 = idx (u-1) v := by unfold idx; omega
      have hmW : idx u v - 650 = idx u (v-1) := by unfold idx; omega
      have hmW1 : idx u v - 651 = idx (u-1) (v-1) := by unfold idx; omega
      have hbn1 : cell 782 t (u + v - 1) (u - v) = ((boards t).2).testBit (idx (u-1) (v-1)) := by
        have h := ihB (u-1) (v-1) (by omega) (by omega) (by omega) (by omega)
        simpa only [show (u-1)+(v-1)+1 = u+v-1 by omega,
          show (u-1)-(v-1) = u-v by omega] using h
      have hbn2 : cell 782 t (u + v) (u - v + 1) = ((boards t).2).testBit (idx u (v-1)) := by
        have h := ihB u (v-1) (by omega) (by omega) (by omega) (by omega)
        simpa only [show u+(v-1)+1 = u+v by omega,
          show u-(v-1) = u-v+1 by omega] using h
      have hbn3 : cell 782 t (u + v) (u - v - 1) = ((boards t).2).testBit (idx (u-1) v) := by
        have h := ihB (u-1) v (by omega) (by omega) (by omega) (by omega)
        simpa only [show (u-1)+v+1 = u+v by omega,
          show (u-1)-v = u-v-1 by omega] using h
      rw [rule,
        ihA u v (by omega) (by omega) (by omega) (by omega),
        ihB u v (by omega) (by omega) (by omega) (by omega),
        hbn1, hbn2, hbn3]
      simp only [rule782, update, mask, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor,
        Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
        decide_eq_true h1', decide_eq_true h0,
        decide_eq_true (show 1 ≤ idx u v by omega),
        decide_eq_true (show 650 ≤ idx u v by omega),
        Bool.true_and, hm1, hmW, hmW1]
    · intro u v h1 h2 h3 h4
      rw [cell, boards]
      dsimp only [advance]
      have h1' : idx u v < 422500 := by unfold idx; omega
      have hp1 : 1 + idx u v = idx (u+1) v := by unfold idx; omega
      have hpW : 650 + idx u v = idx u (v+1) := by unfold idx; omega
      have hpW1 : 651 + idx u v = idx (u+1) (v+1) := by unfold idx; omega
      have han1 : cell 782 t (u + v + 1 + 1) (u - v) = ((boards t).1).testBit (idx (u+1) (v+1)) := by
        have h := ihA (u+1) (v+1) (by omega) (by omega) (by omega) (by omega)
        simpa only [show (u+1)+(v+1) = u+v+1+1 by omega,
          show (u+1)-(v+1) = u-v by omega] using h
      have han2 : cell 782 t (u + v + 1 - 1) (u - v) = ((boards t).1).testBit (idx u v) := by
        have h := ihA u v (by omega) (by omega) (by omega) (by omega)
        simpa only [show u+v+1-1 = u+v by omega] using h
      have han3 : cell 782 t (u + v + 1) (u - v + 1) = ((boards t).1).testBit (idx (u+1) v) := by
        have h := ihA (u+1) v (by omega) (by omega) (by omega) (by omega)
        simpa only [show (u+1)+v = u+v+1 by omega,
          show (u+1)-v = u-v+1 by omega] using h
      have han4 : cell 782 t (u + v + 1) (u - v - 1) = ((boards t).1).testBit (idx u (v+1)) := by
        have h := ihA u (v+1) (by omega) (by omega) (by omega) (by omega)
        simpa only [show u+(v+1) = u+v+1 by omega,
          show u-(v+1) = u-v-1 by omega] using h
      rw [rule,
        ihB u v (by omega) (by omega) (by omega) (by omega),
        han1, han2, han3, han4]
      simp only [rule782, update, mask, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor,
        Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
        decide_eq_true h1', Bool.true_and, hp1, hpW, hpW1]

private def step4 (p : ℕ × ℕ) : ℕ × ℕ :=
  let a := advance p
  let b := advance a
  let c := advance b
  advance c

private def verify (k : ℕ) (p : ℕ × ℕ) : Bool :=
  match k with
  | 0 => true
  | k + 1 =>
    let w := step4 p
    ((w.2).testBit (idx 2 0) == (p.2).testBit (idx 2 0)) && verify k w

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem check : verify 80 (boards 325) = true := by decide +kernel

private def iter4 : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, p => p
  | n + 1, p => iter4 n (step4 p)

private theorem step4_boards (s : ℕ) : step4 (boards s) = boards (s + 4) := by
  have h : s + 4 = (((s + 1) + 1) + 1) + 1 := by omega
  rw [h]
  simp only [boards, step4, advance]

private theorem iter4_boards (j s : ℕ) : iter4 j (boards s) = boards (s + 4 * j) := by
  induction j generalizing s with
  | zero => simp [iter4]
  | succ j ih =>
    change iter4 j (step4 (boards s)) = boards (s + 4 * (j + 1))
    rw [step4_boards, ih (s + 4)]
    congr 1
    omega

private lemma verify_implies (k : ℕ) (p : ℕ × ℕ) (h : verify k p = true) :
    ∀ j : ℕ, j < k →
      ((iter4 j p).2).testBit (idx 2 0) =
        ((step4 (iter4 j p)).2).testBit (idx 2 0) := by
  induction k generalizing p with
  | zero => intro j hj; omega
  | succ k ih =>
    simp only [verify, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨h1, h2⟩
    intro j hj
    cases j with
    | zero => simpa only [iter4] using h1.symm
    | succ j => simpa [iter4] using ih (step4 p) h2 j (by omega)

end Aux

theorem OMA.solution : OMA.R_oeis_a284026_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro t hl hu hr
  obtain ⟨j, hjeq, hjlt⟩ : ∃ j, t = 325 + 4 * j ∧ j < 80 := by
    refine ⟨(t - 325) / 4, ?_, ?_⟩ <;> omega
  have hchk := Aux.check
  have hspec := Aux.verify_implies 80 (Aux.boards 325) hchk j hjlt
  rw [Aux.iter4_boards j 325] at hspec
  rw [Aux.step4_boards] at hspec
  rw [hjeq]
  have eA : cell 782 (325 + 4 * j + 4) 3 2 =
      ((Aux.boards (325 + 4 * j + 4)).2).testBit (Aux.idx 2 0) := by
    have h := (Aux.accurate (325 + 4 * j + 4)).2 2 0
      (by omega) (by omega) (by omega) (by omega)
    simpa only [show (2 : ℤ) + 0 + 1 = 3 by norm_num,
      show (2 : ℤ) - 0 = 2 by norm_num] using h
  have eB : cell 782 (325 + 4 * j) 3 2 =
      ((Aux.boards (325 + 4 * j)).2).testBit (Aux.idx 2 0) := by
    have h := (Aux.accurate (325 + 4 * j)).2 2 0
      (by omega) (by omega) (by omega) (by omega)
    simpa only [show (2 : ℤ) + 0 + 1 = 3 by norm_num,
      show (2 : ℤ) - 0 = 2 by norm_num] using h
  rw [eA, eB]
  exact hspec.symm
