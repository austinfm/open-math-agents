import OMAReductions.R_oeis_a208981_R1_H1_R1_H1_R1_H2_R1

/-!
For `n` with `300 < n ≤ 600` and `n % 16 = 7`, `n = 16 * j + 7` with `19 ≤ j ≤ 37`.
Each of these nineteen values reaches `1` by iterating `collatz` the listed number of
steps (checked by `decide`), and from `1` the cycle `1 -> 4 -> 2 -> 1` keeps every
`3 * m`-th further iterate at most `4`; so `B = 4` gives infinitely many `k`.
-/

namespace Aux

open OMA.S_oeis_a208981

/-- `hit1 k n` is true when `collatz` applied `k` times to `n` gives `1`. -/
def hit1 : ℕ → ℕ → Bool
  | 0, n => n == 1
  | k + 1, n => hit1 k (collatz n)

theorem hit1_spec : ∀ (k n : ℕ), hit1 k n = true → collatz^[k] n = 1 := by
  intro k
  induction k with
  | zero =>
    intro n h
    simp only [hit1, beq_iff_eq] at h
    simpa using h
  | succ k ih =>
    intro n h
    simp only [hit1] at h
    rw [Function.iterate_succ_apply]
    exact ih (collatz n) h

theorem collatz_cycle3 : collatz^[3] 1 = 1 := by decide

theorem collatz_iter3 (m : ℕ) : collatz^[3 * m] 1 = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 3 * (m + 1) = 3 * m + 3 by omega, Function.iterate_add_apply, collatz_cycle3]
    exact ih

theorem infinite_of_hit (n k0 : ℕ) (h : collatz^[k0] n = 1) :
    ∃ B : ℕ, Set.Infinite {k : ℕ | collatz^[k] n ≤ B} := by
  refine ⟨4, ?_⟩
  have hsub : Set.range (fun m : ℕ => k0 + 3 * m) ⊆ {k : ℕ | collatz^[k] n ≤ 4} := by
    rintro k ⟨m, rfl⟩
    simp only [Set.mem_setOf_eq]
    rw [add_comm, Function.iterate_add_apply, h, collatz_iter3 m]
    norm_num
  have hinj : Function.Injective (fun m : ℕ => k0 + 3 * m) := by
    intro a b hab
    simp only at hab
    omega
  exact (Set.infinite_range_of_injective hinj).mono hsub

end Aux

open Aux
open OMA.S_oeis_a208981

set_option maxRecDepth 20000 in
theorem OMA.solution : OMA.R_oeis_a208981_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n hn1 hn2 hn16
  have hsub : n = 16 * ((n - 7) / 16) + 7 := by omega
  have hlo : 19 ≤ (n - 7) / 16 := by omega
  have hhi : (n - 7) / 16 ≤ 37 := by omega
  generalize (n - 7) / 16 = j at hsub hlo hhi
  interval_cases j
  · have hn : n = 311 := by omega
    rw [hn]
    exact infinite_of_hit 311 86 (hit1_spec 86 311 (by decide))
  · have hn : n = 327 := by omega
    rw [hn]
    exact infinite_of_hit 327 143 (hit1_spec 143 327 (by decide))
  · have hn : n = 343 := by omega
    rw [hn]
    exact infinite_of_hit 343 125 (hit1_spec 125 343 (by decide))
  · have hn : n = 359 := by omega
    rw [hn]
    exact infinite_of_hit 359 50 (hit1_spec 50 359 (by decide))
  · have hn : n = 375 := by omega
    rw [hn]
    exact infinite_of_hit 375 45 (hit1_spec 45 375 (by decide))
  · have hn : n = 391 := by omega
    rw [hn]
    exact infinite_of_hit 391 120 (hit1_spec 120 391 (by decide))
  · have hn : n = 407 := by omega
    rw [hn]
    exact infinite_of_hit 407 40 (hit1_spec 40 407 (by decide))
  · have hn : n = 423 := by omega
    rw [hn]
    exact infinite_of_hit 423 32 (hit1_spec 32 423 (by decide))
  · have hn : n = 439 := by omega
    rw [hn]
    exact infinite_of_hit 439 53 (hit1_spec 53 439 (by decide))
  · have hn : n = 455 := by omega
    rw [hn]
    exact infinite_of_hit 455 40 (hit1_spec 40 455 (by decide))
  · have hn : n = 471 := by omega
    rw [hn]
    exact infinite_of_hit 471 128 (hit1_spec 128 471 (by decide))
  · have hn : n = 487 := by omega
    rw [hn]
    exact infinite_of_hit 487 141 (hit1_spec 141 487 (by decide))
  · have hn : n = 503 := by omega
    rw [hn]
    exact infinite_of_hit 503 66 (hit1_spec 66 503 (by decide))
  · have hn : n = 519 := by omega
    rw [hn]
    exact infinite_of_hit 519 61 (hit1_spec 61 519 (by decide))
  · have hn : n = 535 := by omega
    rw [hn]
    exact infinite_of_hit 535 22 (hit1_spec 22 535 (by decide))
  · have hn : n = 551 := by omega
    rw [hn]
    exact infinite_of_hit 551 43 (hit1_spec 43 551 (by decide))
  · have hn : n = 567 := by omega
    rw [hn]
    exact infinite_of_hit 567 61 (hit1_spec 61 567 (by decide))
  · have hn : n = 583 := by omega
    rw [hn]
    exact infinite_of_hit 583 30 (hit1_spec 30 583 (by decide))
  · have hn : n = 599 := by omega
    rw [hn]
    exact infinite_of_hit 599 118 (hit1_spec 118 599 (by decide))
