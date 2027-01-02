import OMAReductions.R_mo_468771_R1_H1_R1_H2_R1
import Mathlib

/-!
Band 300 < n ≤ 600 with n % 36 = 7 for the three consecutive powerful numbers
problem.  Writing n = 36 q + 7 gives 9 ≤ q ≤ 16, so n is one of 331, 367, 403,
439, 475, 511, 547, 583.  Each has a prime divisor p with p^2 not dividing n
(331, 367, 13, 439, 19, 7, 547, 11 respectively), so none of them is Powerful.
-/

open OMA.S_mo_468771

theorem OMA.solution : OMA.R_mo_468771_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi hmod h
  obtain ⟨hn, hp⟩ := h.1
  have hk : n = 36 * (n / 36) + 7 := by omega
  have hq1 : 9 ≤ n / 36 := by omega
  have hq2 : n / 36 ≤ 16 := by omega
  set q := n / 36 with hq
  interval_cases q
  · have hn331 : n = 331 := by omega
    rw [hn331] at hp
    exact absurd (hp 331 (by norm_num) (by norm_num)) (by norm_num)
  · have hn367 : n = 367 := by omega
    rw [hn367] at hp
    exact absurd (hp 367 (by norm_num) (by norm_num)) (by norm_num)
  · have hn403 : n = 403 := by omega
    rw [hn403] at hp
    exact absurd (hp 13 (by norm_num) (by norm_num)) (by norm_num)
  · have hn439 : n = 439 := by omega
    rw [hn439] at hp
    exact absurd (hp 439 (by norm_num) (by norm_num)) (by norm_num)
  · have hn475 : n = 475 := by omega
    rw [hn475] at hp
    exact absurd (hp 19 (by norm_num) (by norm_num)) (by norm_num)
  · have hn511 : n = 511 := by omega
    rw [hn511] at hp
    exact absurd (hp 7 (by norm_num) (by norm_num)) (by norm_num)
  · have hn547 : n = 547 := by omega
    rw [hn547] at hp
    exact absurd (hp 547 (by norm_num) (by norm_num)) (by norm_num)
  · have hn583 : n = 583 := by omega
    rw [hn583] at hp
    exact absurd (hp 11 (by norm_num) (by norm_num)) (by norm_num)
