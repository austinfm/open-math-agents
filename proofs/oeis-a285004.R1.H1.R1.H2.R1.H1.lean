import OMAReductions.R_oeis_a285004_R1_H1_R1_H2_R1

-- Parts of this file are adapted from proofs/oeis-a285004.R1.H1.R1.H1.R1.H1.lean
-- by @kimihiro64: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a285004.R1.H1.R1.H1.R1.H1.lean
-- Credit: @kimihiro64
-- Finite check for the 36 eligible n in (300,600]: each has s n 22 = s n 10,
-- so period 12 from step 10 gives eventual periodicity.

namespace OMA.A285004P
open OMA.S_oeis_a285004

lemma per (n N p : Nat) (hp : p % 2 = 0) (h : s n (N + p) = s n N) :
    forall k, N <= k -> s n (k + p) = s n k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact h
  | succ k hk ih =>
    rw [show k + 1 + p = (k + p) + 1 by omega]
    simp only [s]
    rw [ih, show (k + p) % 2 = k % 2 by omega]

def eligible : List Nat :=
  [303, 309, 325, 327, 343, 345, 351, 355, 375, 393, 415, 417, 425, 427, 435, 445, 453, 455, 459, 483, 505, 513, 517, 519, 537, 543, 553, 555, 559, 561, 565, 567, 573, 583, 589, 597]

set_option maxHeartbeats 1000000 in
lemma k303 : s 303 22 = s 303 10 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k309 : s 309 22 = s 309 10 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k325 : s 325 22 = s 325 10 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k327 : s 327 22 = s 327 10 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k343 : s 343 22 = s 343 10 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k345 : s 345 22 = s 345 10 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k351 : s 351 22 = s 351 10 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k355 : s 355 22 = s 355 10 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k375 : s 375 22 = s 375 10 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k393 : s 393 22 = s 393 10 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k415 : s 415 22 = s 415 10 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k417 : s 417 22 = s 417 10 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k425 : s 425 22 = s 425 10 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k427 : s 427 22 = s 427 10 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k435 : s 435 22 = s 435 10 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k445 : s 445 22 = s 445 10 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k453 : s 453 22 = s 453 10 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k455 : s 455 22 = s 455 10 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k459 : s 459 22 = s 459 10 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k483 : s 483 22 = s 483 10 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k505 : s 505 22 = s 505 10 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k513 : s 513 22 = s 513 10 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k517 : s 517 22 = s 517 10 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k519 : s 519 22 = s 519 10 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k537 : s 537 22 = s 537 10 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k543 : s 543 22 = s 543 10 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k553 : s 553 22 = s 553 10 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k555 : s 555 22 = s 555 10 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k559 : s 559 22 = s 559 10 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k561 : s 561 22 = s 561 10 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k565 : s 565 22 = s 565 10 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k567 : s 567 22 = s 567 10 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k573 : s 573 22 = s 573 10 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k583 : s 583 22 = s 583 10 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k589 : s 589 22 = s 589 10 := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma k597 : s 597 22 = s 597 10 := by decide +kernel

lemma key {n : Nat} (h : n ∈ eligible) : s n 22 = s n 10 := by
  simp only [eligible, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k303
  · exact k309
  · exact k325
  · exact k327
  · exact k343
  · exact k345
  · exact k351
  · exact k355
  · exact k375
  · exact k393
  · exact k415
  · exact k417
  · exact k425
  · exact k427
  · exact k435
  · exact k445
  · exact k453
  · exact k455
  · exact k459
  · exact k483
  · exact k505
  · exact k513
  · exact k517
  · exact k519
  · exact k537
  · exact k543
  · exact k553
  · exact k555
  · exact k559
  · exact k561
  · exact k565
  · exact k567
  · exact k573
  · exact k583
  · exact k589
  · exact k597

lemma mem_of_conds {n : Nat} (hlo : 300 < n) (hhi : n <= 600) (hn : 2 < d n)
    (hd : d (n + d n) = 2) : n ∈ eligible := by
  interval_cases n <;>
    first
    | decide
    | (exfalso; revert hn hd; decide +kernel)

end OMA.A285004P

open OMA.S_oeis_a285004

theorem OMA.solution : OMA.R_oeis_a285004_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a285004_R1_H1_R1_H2_R1.H1
  intro n hlo hhi hn hd
  have hmem := OMA.A285004P.mem_of_conds hlo hhi hn hd
  have hseq : s n 22 = s n 10 := OMA.A285004P.key hmem
  exact ⟨10, 12, by norm_num, OMA.A285004P.per n 10 12 rfl hseq⟩
