import OMAReductions.R_oeis_a210471_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
For even m with 310 < m <= 620, the integer orbit of 5*m+6 under
u -> u/2 (u even) or 3*u + 4*m + 3 (u odd) is bounded.  We list the first N
iterates (uniform N = 1320) and check that the N-th iterate occurs in that list,
so the orbit repeats and all its values are at most the list maximum.  A single
kernel check verifies this certificate for all 155 even m in the interval.
-/

namespace Aux

def step (m u : ℕ) : ℕ :=
  if u % 2 = 0 then u / 2 else 3 * u + (4 * m + 3)

def orbit (m : ℕ) (x : ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => x :: orbit m (step m x) n

def check (m N : ℕ) : Bool :=
  (orbit m (5 * m + 6) N).contains ((step m)^[N] (5 * m + 6))

lemma mem_orbit_iff (m : ℕ) : ∀ (n x y : ℕ),
    y ∈ orbit m x n ↔ ∃ j < n, y = (step m)^[j] x := by
  intro n
  induction n with
  | zero =>
    intro x y
    simp [orbit]
  | succ n ih =>
    intro x y
    rw [show orbit m x (n + 1) = x :: orbit m (step m x) n from rfl]
    rw [List.mem_cons]
    constructor
    · rintro (rfl | hy)
      · exact ⟨0, Nat.zero_lt_succ n, by simp⟩
      · obtain ⟨j, hj, h⟩ := (ih (step m x) y).mp hy
        refine ⟨j + 1, Nat.succ_lt_succ hj, ?_⟩
        rw [h, Function.iterate_succ_apply]
    · rintro ⟨j, hj, h⟩
      cases j with
      | zero =>
        left
        simp only [Function.iterate_zero_apply] at h
        exact h
      | succ j =>
        right
        apply (ih (step m x) y).mpr
        refine ⟨j, Nat.lt_of_succ_lt_succ hj, ?_⟩
        rw [h, Function.iterate_succ_apply]

lemma le_foldr_max : ∀ (L : List ℕ) (y : ℕ), y ∈ L → y ≤ L.foldr max 0 := by
  intro L
  induction L with
  | nil => intro y hy; cases hy
  | cons a t ih =>
    intro y hy
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hy with h_eq | hyt
    · rw [h_eq]
      exact Nat.le_max_left a (t.foldr max 0)
    · exact le_trans (ih y hyt) (Nat.le_max_right a (t.foldr max 0))

lemma repeat_bound (m x N i : ℕ) (hi : i < N)
    (hrep : (step m)^[N] x = (step m)^[i] x) :
    ∃ B : ℕ, ∀ k : ℕ, (step m)^[k] x ≤ B := by
  let L := orbit m x N
  let B := L.foldr max 0
  have hper : ∀ d : ℕ, (step m)^[N + d] x = (step m)^[i + d] x := by
    intro d
    have h1 : (step m)^[N + d] x = (step m)^[d] ((step m)^[N] x) := by
      rw [show N + d = d + N by omega, Function.iterate_add_apply]
    have h2 : (step m)^[i + d] x = (step m)^[d] ((step m)^[i] x) := by
      rw [show i + d = d + i by omega, Function.iterate_add_apply]
    rw [h1, h2, hrep]
  refine ⟨B, ?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < N
    · apply le_foldr_max L
      exact (mem_orbit_iff m N x ((step m)^[k] x)).mpr ⟨k, hk, rfl⟩
    · push_neg at hk
      have hk' : k = N + (k - N) := (Nat.add_sub_of_le hk).symm
      have heq : (step m)^[k] x = (step m)^[i + (k - N)] x := by
        have h := hper (k - N)
        rwa [Nat.add_sub_of_le hk] at h
      rw [heq]
      apply ih (i + (k - N))
      have hlt : i + (k - N) < N + (k - N) := Nat.add_lt_add_right hi _
      rwa [Nat.add_sub_of_le hk] at hlt

lemma bound_of_check (m N : ℕ) (h : check m N = true) :
    ∃ B : ℕ, ∀ k : ℕ, (step m)^[k] (5 * m + 6) ≤ B := by
  have hmem : (step m)^[N] (5 * m + 6) ∈ orbit m (5 * m + 6) N := by
    rw [check, List.contains_iff_mem] at h
    exact h
  obtain ⟨i, hi, hrep⟩ := (mem_orbit_iff m N (5 * m + 6) ((step m)^[N] (5 * m + 6))).mp hmem
  exact repeat_bound m (5 * m + 6) N i hi hrep

def mList : List ℕ :=
  (List.range 621).filter (fun n => decide (310 < n ∧ n ≤ 620 ∧ n % 2 = 0))

lemma all_ok : mList.all (fun m => check m 1320) = true := by
  decide +kernel

end Aux

theorem OMA.solution : OMA.R_oeis_a210471_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro m hlo hhi hm _h1 _h2
  have hmem : m ∈ Aux.mList := by
    rw [Aux.mList, List.mem_filter, List.mem_range]
    exact ⟨by omega, by simp [hlo, hhi, hm]⟩
  have hcheck : Aux.check m 1320 = true :=
    List.all_eq_true.mp Aux.all_ok m hmem
  obtain ⟨B, hB⟩ := Aux.bound_of_check m 1320 hcheck
  exact ⟨B, fun k _ => hB k⟩
