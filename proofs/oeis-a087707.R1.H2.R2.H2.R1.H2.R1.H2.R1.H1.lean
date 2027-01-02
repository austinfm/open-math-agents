import OMAReductions.R_oeis_a087707_R1_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
For 301 < n <= 602, the residue condition modulo 729 leaves only n = 314, 353, 389.
Using iter_f, f^(j+1)(n) = 5/3 * g^j(n) with g(k) = (5k+2)/3.
The kernel computes g^14(314) = 401874, g^11(353) = 97512, g^9(389) = 38679,
all divisible by 3, so the corresponding iterates of f are integers above n.
-/

open OMA.S_oeis_a087707

theorem OMA.solution :
    OMA.R_oeis_a087707_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hres _
  simp only [Nat.mod_eq_of_lt (show n < 729 by omega), Finset.mem_insert,
    Finset.mem_singleton] at hres
  have h : n = 314 ∨ n = 353 ∨ n = 389 := by omega
  rcases h with rfl | rfl | rfl
  · refine ⟨15, ?_⟩
    have hg : (fun k : ℕ => (5 * k + 2) / 3)^[14] 314 = 401874 := by decide +kernel
    rw [OMA.R_oeis_a087707_R1.iter_f 314 14, hg]
    norm_num
  · refine ⟨12, ?_⟩
    have hg : (fun k : ℕ => (5 * k + 2) / 3)^[11] 353 = 97512 := by decide +kernel
    rw [OMA.R_oeis_a087707_R1.iter_f 353 11, hg]
    norm_num
  · refine ⟨10, ?_⟩
    have hg : (fun k : ℕ => (5 * k + 2) / 3)^[9] 389 = 38679 := by decide +kernel
    rw [OMA.R_oeis_a087707_R1.iter_f 389 9, hg]
    norm_num
