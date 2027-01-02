import OMAReductions.R_OeisA229969_conjecture_3b_R2_H1_R1_H1_R1_H2_R1

/-!
For `303 < n <= 606` with `3 ∣ n`, `n = 3 * j` with `102 <= j <= 202`.  For each of the
101 values the listed `(x, y, z)` with `x` in `{1, 2, 3}` has `x + y + z = n`, `y <= z`,
`2 * y + 1` and `2 * z + 1` prime, and `2 * x * y * z + 1 < minFac (2 * x * y * z + 1) ^ 3`.
When `2 * x * y * z + 1` is prime this is `m < m ^ 3`; otherwise the least prime factor `p`
is listed together with the check that nothing in `[2, p)` divides it.
-/

namespace Aux

open Finset

lemma minFac_ge (m B : ℕ) (hm : 2 ≤ m) (h : ∀ d ∈ Finset.Icc 2 B, ¬ d ∣ m) :
    B + 1 ≤ m.minFac := by
  by_contra hlt
  have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd : m.minFac ∣ m := Nat.minFac_dvd m
  have h2 : 2 ≤ m.minFac := hp.two_le
  have hmem : m.minFac ∈ Finset.Icc 2 B := by
    rw [Finset.mem_Icc]
    omega
  exact h m.minFac hmem hdvd

end Aux

open Aux

set_option maxRecDepth 30000 in
theorem OMA.solution : OMA.R_OeisA229969_conjecture_3b_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro n hn1 hn2 hn3
  have hsub : n = 3 * (n / 3) := (Nat.mul_div_cancel' hn3).symm
  have hlo : 102 ≤ n / 3 := by omega
  have hhi : n / 3 ≤ 202 := by omega
  generalize n / 3 = j at hsub hlo hhi
  interval_cases j
  · rw [hsub]
    refine ⟨1, 2, 303, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (1213).Prime := by norm_num
    have hEq : (1213).minFac = 1213 := by
      have h1 := Nat.minFac_prime (by decide : (1213) ≠ 1)
      have h2 : (1213).minFac ∣ 1213 := Nat.minFac_dvd 1213
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 8, 300, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (4801).Prime := by norm_num
    have hEq : (4801).minFac = 4801 := by
      have h1 := Nat.minFac_prime (by decide : (4801) ≠ 1)
      have h2 : (4801).minFac ∣ 4801 := Nat.minFac_dvd 4801
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 2, 309, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (1237).Prime := by norm_num
    have hEq : (1237).minFac = 1237 := by
      have h1 := Nat.minFac_prime (by decide : (1237) ≠ 1)
      have h2 : (1237).minFac ∣ 1237 := Nat.minFac_dvd 1237
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 6, 308, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (3697).Prime := by norm_num
    have hEq : (3697).minFac = 3697 := by
      have h1 := Nat.minFac_prime (by decide : (3697) ≠ 1)
      have h2 : (3697).minFac ∣ 3697 := Nat.minFac_dvd 3697
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 2, 315, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hge : 13 ≤ (1261).minFac := Aux.minFac_ge 1261 12 (by decide) (by decide)
    have hlp : (1261).minFac ≤ 13 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hEq : (1261).minFac = 13 := le_antisymm hlp hge
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 5, 315, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hge : 23 ≤ (3151).minFac := Aux.minFac_ge 3151 22 (by decide) (by decide)
    have hlp : (3151).minFac ≤ 23 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hEq : (3151).minFac = 23 := le_antisymm hlp hge
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 3, 320, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hge : 17 ≤ (1921).minFac := Aux.minFac_ge 1921 16 (by decide) (by decide)
    have hlp : (1921).minFac ≤ 17 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hEq : (1921).minFac = 17 := le_antisymm hlp hge
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 6, 320, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hge : 23 ≤ (3841).minFac := Aux.minFac_ge 3841 22 (by decide) (by decide)
    have hlp : (3841).minFac ≤ 23 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hEq : (3841).minFac = 23 := le_antisymm hlp hge
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 3, 326, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hge : 19 ≤ (1957).minFac := Aux.minFac_ge 1957 18 (by decide) (by decide)
    have hlp : (1957).minFac ≤ 19 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hEq : (1957).minFac = 19 := le_antisymm hlp hge
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 2, 330, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (1321).Prime := by norm_num
    have hEq : (1321).minFac = 1321 := by
      have h1 := Nat.minFac_prime (by decide : (1321) ≠ 1)
      have h2 : (1321).minFac ∣ 1321 := Nat.minFac_dvd 1321
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 5, 330, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (3301).Prime := by norm_num
    have hEq : (3301).minFac = 3301 := by
      have h1 := Nat.minFac_prime (by decide : (3301) ≠ 1)
      have h2 : (3301).minFac ∣ 3301 := Nat.minFac_dvd 3301
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 8, 330, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (5281).Prime := by norm_num
    have hEq : (5281).minFac = 5281 := by
      have h1 := Nat.minFac_prime (by decide : (5281) ≠ 1)
      have h2 : (5281).minFac ∣ 5281 := Nat.minFac_dvd 5281
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 3, 338, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (2029).Prime := by norm_num
    have hEq : (2029).minFac = 2029 := by
      have h1 := Nat.minFac_prime (by decide : (2029) ≠ 1)
      have h2 : (2029).minFac ∣ 2029 := Nat.minFac_dvd 2029
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 3, 341, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hge : 23 ≤ (2047).minFac := Aux.minFac_ge 2047 22 (by decide) (by decide)
    have hlp : (2047).minFac ≤ 23 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hEq : (2047).minFac = 23 := le_antisymm hlp hge
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 2, 345, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (1381).Prime := by norm_num
    have hEq : (1381).minFac = 1381 := by
      have h1 := Nat.minFac_prime (by decide : (1381) ≠ 1)
      have h2 : (1381).minFac ∣ 1381 := Nat.minFac_dvd 1381
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 14, 336, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hge : 97 ≤ (9409).minFac := Aux.minFac_ge 9409 96 (by decide) (by decide)
    have hlp : (9409).minFac ≤ 97 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hEq : (9409).minFac = 97 := le_antisymm hlp hge
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 8, 345, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (5521).Prime := by norm_num
    have hEq : (5521).minFac = 5521 := by
      have h1 := Nat.minFac_prime (by decide : (5521) ≠ 1)
      have h2 : (5521).minFac ∣ 5521 := Nat.minFac_dvd 5521
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 2, 354, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hge : 13 ≤ (1417).minFac := Aux.minFac_ge 1417 12 (by decide) (by decide)
    have hlp : (1417).minFac ≤ 13 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hEq : (1417).minFac = 13 := le_antisymm hlp hge
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 5, 354, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (3541).Prime := by norm_num
    have hEq : (3541).minFac = 3541 := by
      have h1 := Nat.minFac_prime (by decide : (3541) ≠ 1)
      have h2 : (3541).minFac ∣ 3541 := Nat.minFac_dvd 3541
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 21, 341, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (14323).Prime := by norm_num
    have hEq : (14323).minFac = 14323 := by
      have h1 := Nat.minFac_prime (by decide : (14323) ≠ 1)
      have h2 : (14323).minFac ∣ 14323 := Nat.minFac_dvd 14323
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 2, 363, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (1453).Prime := by norm_num
    have hEq : (1453).minFac = 1453 := by
      have h1 := Nat.minFac_prime (by decide : (1453) ≠ 1)
      have h2 : (1453).minFac ∣ 1453 := Nat.minFac_dvd 1453
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 5, 363, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (3631).Prime := by norm_num
    have hEq : (3631).minFac = 3631 := by
      have h1 := Nat.minFac_prime (by decide : (3631) ≠ 1)
      have h2 : (3631).minFac ∣ 3631 := Nat.minFac_dvd 3631
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 8, 363, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hge : 37 ≤ (5809).minFac := Aux.minFac_ge 5809 36 (by decide) (by decide)
    have hlp : (5809).minFac ≤ 37 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hEq : (5809).minFac = 37 := le_antisymm hlp hge
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 3, 371, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hge : 17 ≤ (2227).minFac := Aux.minFac_ge 2227 16 (by decide) (by decide)
    have hlp : (2227).minFac ≤ 17 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hEq : (2227).minFac = 17 := le_antisymm hlp hge
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 2, 375, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hge : 19 ≤ (1501).minFac := Aux.minFac_ge 1501 18 (by decide) (by decide)
    have hlp : (1501).minFac ≤ 19 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hEq : (1501).minFac = 19 := le_antisymm hlp hge
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 2, 378, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hge : 17 ≤ (1513).minFac := Aux.minFac_ge 1513 16 (by decide) (by decide)
    have hlp : (1513).minFac ≤ 17 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hEq : (1513).minFac = 17 := le_antisymm hlp hge
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 3, 380, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (2281).Prime := by norm_num
    have hEq : (2281).minFac = 2281 := by
      have h1 := Nat.minFac_prime (by decide : (2281) ≠ 1)
      have h2 : (2281).minFac ∣ 2281 := Nat.minFac_dvd 2281
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 2, 384, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hge : 29 ≤ (1537).minFac := Aux.minFac_ge 1537 28 (by decide) (by decide)
    have hlp : (1537).minFac ≤ 29 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hEq : (1537).minFac = 29 := le_antisymm hlp hge
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 5, 384, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hge : 23 ≤ (3841).minFac := Aux.minFac_ge 3841 22 (by decide) (by decide)
    have hlp : (3841).minFac ≤ 23 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hEq : (3841).minFac = 23 := le_antisymm hlp hge
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 6, 386, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hge : 41 ≤ (4633).minFac := Aux.minFac_ge 4633 40 (by decide) (by decide)
    have hlp : (4633).minFac ≤ 41 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hEq : (4633).minFac = 41 := le_antisymm hlp hge
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 9, 386, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (6949).Prime := by norm_num
    have hEq : (6949).minFac = 6949 := by
      have h1 := Nat.minFac_prime (by decide : (6949) ≠ 1)
      have h2 : (6949).minFac ∣ 6949 := Nat.minFac_dvd 6949
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 5, 393, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (3931).Prime := by norm_num
    have hEq : (3931).minFac = 3931 := by
      have h1 := Nat.minFac_prime (by decide : (3931) ≠ 1)
      have h2 : (3931).minFac ∣ 3931 := Nat.minFac_dvd 3931
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 3, 398, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (2389).Prime := by norm_num
    have hEq : (2389).minFac = 2389 := by
      have h1 := Nat.minFac_prime (by decide : (2389) ≠ 1)
      have h2 : (2389).minFac ∣ 2389 := Nat.minFac_dvd 2389
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 6, 398, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hge : 17 ≤ (4777).minFac := Aux.minFac_ge 4777 16 (by decide) (by decide)
    have hlp : (4777).minFac ≤ 17 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hEq : (4777).minFac = 17 := le_antisymm hlp hge
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 2, 405, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (1621).Prime := by norm_num
    have hEq : (1621).minFac = 1621 := by
      have h1 := Nat.minFac_prime (by decide : (1621) ≠ 1)
      have h2 : (1621).minFac ∣ 1621 := Nat.minFac_dvd 1621
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 5, 405, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (4051).Prime := by norm_num
    have hEq : (4051).minFac = 4051 := by
      have h1 := Nat.minFac_prime (by decide : (4051) ≠ 1)
      have h2 : (4051).minFac ∣ 4051 := Nat.minFac_dvd 4051
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 3, 410, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hge : 23 ≤ (2461).minFac := Aux.minFac_ge 2461 22 (by decide) (by decide)
    have hlp : (2461).minFac ≤ 23 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hEq : (2461).minFac = 23 := le_antisymm hlp hge
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 2, 414, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (1657).Prime := by norm_num
    have hEq : (1657).minFac = 1657 := by
      have h1 := Nat.minFac_prime (by decide : (1657) ≠ 1)
      have h2 : (1657).minFac ∣ 1657 := Nat.minFac_dvd 1657
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 5, 414, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hge : 41 ≤ (4141).minFac := Aux.minFac_ge 4141 40 (by decide) (by decide)
    have hlp : (4141).minFac ≤ 41 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hEq : (4141).minFac = 41 := le_antisymm hlp hge
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 11, 411, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (9043).Prime := by norm_num
    have hEq : (9043).minFac = 9043 := by
      have h1 := Nat.minFac_prime (by decide : (9043) ≠ 1)
      have h2 : (9043).minFac ∣ 9043 := Nat.minFac_dvd 9043
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 6, 419, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hge : 47 ≤ (5029).minFac := Aux.minFac_ge 5029 46 (by decide) (by decide)
    have hlp : (5029).minFac ≤ 47 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hEq : (5029).minFac = 47 := le_antisymm hlp hge
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 14, 414, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (11593).Prime := by norm_num
    have hEq : (11593).minFac = 11593 := by
      have h1 := Nat.minFac_prime (by decide : (11593) ≠ 1)
      have h2 : (11593).minFac ∣ 11593 := Nat.minFac_dvd 11593
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 2, 429, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hge : 17 ≤ (1717).minFac := Aux.minFac_ge 1717 16 (by decide) (by decide)
    have hlp : (1717).minFac ≤ 17 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hEq : (1717).minFac = 17 := le_antisymm hlp hge
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 20, 414, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (16561).Prime := by norm_num
    have hEq : (16561).minFac = 16561 := by
      have h1 := Nat.minFac_prime (by decide : (16561) ≠ 1)
      have h2 : (16561).minFac ∣ 16561 := Nat.minFac_dvd 16561
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 51, 386, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (39373).Prime := by norm_num
    have hEq : (39373).minFac = 39373 := by
      have h1 := Nat.minFac_prime (by decide : (39373) ≠ 1)
      have h2 : (39373).minFac ∣ 39373 := Nat.minFac_dvd 39373
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 2, 438, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (1753).Prime := by norm_num
    have hEq : (1753).minFac = 1753 := by
      have h1 := Nat.minFac_prime (by decide : (1753) ≠ 1)
      have h2 : (1753).minFac ∣ 1753 := Nat.minFac_dvd 1753
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 3, 440, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hge : 19 ≤ (2641).minFac := Aux.minFac_ge 2641 18 (by decide) (by decide)
    have hlp : (2641).minFac ≤ 19 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hEq : (2641).minFac = 19 := le_antisymm hlp hge
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 3, 443, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (2659).Prime := by norm_num
    have hEq : (2659).minFac = 2659 := by
      have h1 := Nat.minFac_prime (by decide : (2659) ≠ 1)
      have h2 : (2659).minFac ∣ 2659 := Nat.minFac_dvd 2659
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 8, 441, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (7057).Prime := by norm_num
    have hEq : (7057).minFac = 7057 := by
      have h1 := Nat.minFac_prime (by decide : (7057) ≠ 1)
      have h2 : (7057).minFac ∣ 7057 := Nat.minFac_dvd 7057
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 11, 441, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hge : 31 ≤ (9703).minFac := Aux.minFac_ge 9703 30 (by decide) (by decide)
    have hlp : (9703).minFac ≤ 31 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hEq : (9703).minFac = 31 := le_antisymm hlp hge
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 14, 441, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hge : 53 ≤ (12349).minFac := Aux.minFac_ge 12349 52 (by decide) (by decide)
    have hlp : (12349).minFac ≤ 53 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hEq : (12349).minFac = 53 := le_antisymm hlp hge
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 3, 455, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (2731).Prime := by norm_num
    have hEq : (2731).minFac = 2731 := by
      have h1 := Nat.minFac_prime (by decide : (2731) ≠ 1)
      have h2 : (2731).minFac ∣ 2731 := Nat.minFac_dvd 2731
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 6, 455, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hge : 43 ≤ (5461).minFac := Aux.minFac_ge 5461 42 (by decide) (by decide)
    have hlp : (5461).minFac ≤ 43 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hEq : (5461).minFac = 43 := le_antisymm hlp hge
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 5, 459, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (4591).Prime := by norm_num
    have hEq : (4591).minFac = 4591 := by
      have h1 := Nat.minFac_prime (by decide : (4591) ≠ 1)
      have h2 : (4591).minFac ∣ 4591 := Nat.minFac_dvd 4591
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 36, 431, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (31033).Prime := by norm_num
    have hEq : (31033).minFac = 31033 := by
      have h1 := Nat.minFac_prime (by decide : (31033) ≠ 1)
      have h2 : (31033).minFac ∣ 31033 := Nat.minFac_dvd 31033
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 2, 468, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (1873).Prime := by norm_num
    have hEq : (1873).minFac = 1873 := by
      have h1 := Nat.minFac_prime (by decide : (1873) ≠ 1)
      have h2 : (1873).minFac ∣ 1873 := Nat.minFac_dvd 1873
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 5, 468, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hge : 31 ≤ (4681).minFac := Aux.minFac_ge 4681 30 (by decide) (by decide)
    have hlp : (4681).minFac ≤ 31 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hEq : (4681).minFac = 31 := le_antisymm hlp hge
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 3, 473, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hge : 17 ≤ (2839).minFac := Aux.minFac_ge 2839 16 (by decide) (by decide)
    have hlp : (2839).minFac ≤ 17 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hEq : (2839).minFac = 17 := le_antisymm hlp hge
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 3, 476, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (2857).Prime := by norm_num
    have hEq : (2857).minFac = 2857 := by
      have h1 := Nat.minFac_prime (by decide : (2857) ≠ 1)
      have h2 : (2857).minFac ∣ 2857 := Nat.minFac_dvd 2857
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 6, 476, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hge : 29 ≤ (5713).minFac := Aux.minFac_ge 5713 28 (by decide) (by decide)
    have hlp : (5713).minFac ≤ 29 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hEq : (5713).minFac = 29 := le_antisymm hlp hge
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 2, 483, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (1933).Prime := by norm_num
    have hEq : (1933).minFac = 1933 := by
      have h1 := Nat.minFac_prime (by decide : (1933) ≠ 1)
      have h2 : (1933).minFac ∣ 1933 := Nat.minFac_dvd 1933
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 3, 485, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hge : 41 ≤ (2911).minFac := Aux.minFac_ge 2911 40 (by decide) (by decide)
    have hlp : (2911).minFac ≤ 41 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hEq : (2911).minFac = 41 := le_antisymm hlp hge
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 3, 488, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hge : 29 ≤ (2929).minFac := Aux.minFac_ge 2929 28 (by decide) (by decide)
    have hlp : (2929).minFac ≤ 29 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hEq : (2929).minFac = 29 := le_antisymm hlp hge
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 6, 488, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (5857).Prime := by norm_num
    have hEq : (5857).minFac = 5857 := by
      have h1 := Nat.minFac_prime (by decide : (5857) ≠ 1)
      have h2 : (5857).minFac ∣ 5857 := Nat.minFac_dvd 5857
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 6, 491, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hge : 71 ≤ (5893).minFac := Aux.minFac_ge 5893 70 (by decide) (by decide)
    have hlp : (5893).minFac ≤ 71 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hEq : (5893).minFac = 71 := le_antisymm hlp hge
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 2, 498, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (1993).Prime := by norm_num
    have hEq : (1993).minFac = 1993 := by
      have h1 := Nat.minFac_prime (by decide : (1993) ≠ 1)
      have h2 : (1993).minFac ∣ 1993 := Nat.minFac_dvd 1993
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 8, 495, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hge : 89 ≤ (7921).minFac := Aux.minFac_ge 7921 88 (by decide) (by decide)
    have hlp : (7921).minFac ≤ 89 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hEq : (7921).minFac = 89 := le_antisymm hlp hge
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 2, 504, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (2017).Prime := by norm_num
    have hEq : (2017).minFac = 2017 := by
      have h1 := Nat.minFac_prime (by decide : (2017) ≠ 1)
      have h2 : (2017).minFac ∣ 2017 := Nat.minFac_dvd 2017
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 3, 506, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (3037).Prime := by norm_num
    have hEq : (3037).minFac = 3037 := by
      have h1 := Nat.minFac_prime (by decide : (3037) ≠ 1)
      have h2 : (3037).minFac ∣ 3037 := Nat.minFac_dvd 3037
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 2, 510, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hge : 13 ≤ (2041).minFac := Aux.minFac_ge 2041 12 (by decide) (by decide)
    have hlp : (2041).minFac ≤ 13 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hEq : (2041).minFac = 13 := le_antisymm hlp hge
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 5, 510, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (5101).Prime := by norm_num
    have hEq : (5101).minFac = 5101 := by
      have h1 := Nat.minFac_prime (by decide : (5101) ≠ 1)
      have h2 : (5101).minFac ∣ 5101 := Nat.minFac_dvd 5101
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 8, 510, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (8161).Prime := by norm_num
    have hEq : (8161).minFac = 8161 := by
      have h1 := Nat.minFac_prime (by decide : (8161) ≠ 1)
      have h2 : (8161).minFac ∣ 8161 := Nat.minFac_dvd 8161
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 2, 519, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hge : 31 ≤ (2077).minFac := Aux.minFac_ge 2077 30 (by decide) (by decide)
    have hlp : (2077).minFac ≤ 31 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hEq : (2077).minFac = 31 := le_antisymm hlp hge
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 5, 519, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hge : 29 ≤ (5191).minFac := Aux.minFac_ge 5191 28 (by decide) (by decide)
    have hlp : (5191).minFac ≤ 29 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hEq : (5191).minFac = 29 := le_antisymm hlp hge
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 11, 516, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (11353).Prime := by norm_num
    have hEq : (11353).minFac = 11353 := by
      have h1 := Nat.minFac_prime (by decide : (11353) ≠ 1)
      have h2 : (11353).minFac ∣ 11353 := Nat.minFac_dvd 11353
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 5, 525, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hge : 59 ≤ (5251).minFac := Aux.minFac_ge 5251 58 (by decide) (by decide)
    have hlp : (5251).minFac ≤ 59 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hEq : (5251).minFac = 59 := le_antisymm hlp hge
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 3, 530, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (3181).Prime := by norm_num
    have hEq : (3181).minFac = 3181 := by
      have h1 := Nat.minFac_prime (by decide : (3181) ≠ 1)
      have h2 : (3181).minFac ∣ 3181 := Nat.minFac_dvd 3181
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 2, 534, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (2137).Prime := by norm_num
    have hEq : (2137).minFac = 2137 := by
      have h1 := Nat.minFac_prime (by decide : (2137) ≠ 1)
      have h2 : (2137).minFac ∣ 2137 := Nat.minFac_dvd 2137
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 8, 531, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hge : 29 ≤ (8497).minFac := Aux.minFac_ge 8497 28 (by decide) (by decide)
    have hlp : (8497).minFac ≤ 29 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hEq : (8497).minFac = 29 := le_antisymm hlp hge
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 26, 516, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (26833).Prime := by norm_num
    have hEq : (26833).minFac = 26833 := by
      have h1 := Nat.minFac_prime (by decide : (26833) ≠ 1)
      have h2 : (26833).minFac ∣ 26833 := Nat.minFac_dvd 26833
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 2, 543, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hge : 41 ≤ (2173).minFac := Aux.minFac_ge 2173 40 (by decide) (by decide)
    have hlp : (2173).minFac ≤ 41 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hEq : (2173).minFac = 41 := le_antisymm hlp hge
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 3, 545, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (3271).Prime := by norm_num
    have hEq : (3271).minFac = 3271 := by
      have h1 := Nat.minFac_prime (by decide : (3271) ≠ 1)
      have h2 : (3271).minFac ∣ 3271 := Nat.minFac_dvd 3271
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 5, 546, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hge : 43 ≤ (5461).minFac := Aux.minFac_ge 5461 42 (by decide) (by decide)
    have hlp : (5461).minFac ≤ 43 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hEq : (5461).minFac = 43 := le_antisymm hlp hge
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 3, 551, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (3307).Prime := by norm_num
    have hEq : (3307).minFac = 3307 := by
      have h1 := Nat.minFac_prime (by decide : (3307) ≠ 1)
      have h2 : (3307).minFac ∣ 3307 := Nat.minFac_dvd 3307
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 11, 546, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hge : 41 ≤ (12013).minFac := Aux.minFac_ge 12013 40 (by decide) (by decide)
    have hlp : (12013).minFac ≤ 41 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hEq : (12013).minFac = 41 := le_antisymm hlp hge
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 6, 554, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hge : 61 ≤ (6649).minFac := Aux.minFac_ge 6649 60 (by decide) (by decide)
    have hlp : (6649).minFac ≤ 61 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hEq : (6649).minFac = 61 := le_antisymm hlp hge
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 5, 558, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (5581).Prime := by norm_num
    have hEq : (5581).minFac = 5581 := by
      have h1 := Nat.minFac_prime (by decide : (5581) ≠ 1)
      have h2 : (5581).minFac ∣ 5581 := Nat.minFac_dvd 5581
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 2, 564, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hge : 37 ≤ (2257).minFac := Aux.minFac_ge 2257 36 (by decide) (by decide)
    have hlp : (2257).minFac ≤ 37 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hEq : (2257).minFac = 37 := le_antisymm hlp hge
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 5, 564, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (5641).Prime := by norm_num
    have hEq : (5641).minFac = 5641 := by
      have h1 := Nat.minFac_prime (by decide : (5641) ≠ 1)
      have h2 : (5641).minFac ∣ 5641 := Nat.minFac_dvd 5641
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 11, 561, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (12343).Prime := by norm_num
    have hEq : (12343).minFac = 12343 := by
      have h1 := Nat.minFac_prime (by decide : (12343) ≠ 1)
      have h2 : (12343).minFac ∣ 12343 := Nat.minFac_dvd 12343
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 11, 564, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (12409).Prime := by norm_num
    have hEq : (12409).minFac = 12409 := by
      have h1 := Nat.minFac_prime (by decide : (12409) ≠ 1)
      have h2 : (12409).minFac ∣ 12409 := Nat.minFac_dvd 12409
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 30, 548, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hge : 131 ≤ (32881).minFac := Aux.minFac_ge 32881 130 (by decide) (by decide)
    have hlp : (32881).minFac ≤ 131 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hEq : (32881).minFac = 131 := le_antisymm hlp hge
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 6, 575, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hge : 67 ≤ (6901).minFac := Aux.minFac_ge 6901 66 (by decide) (by decide)
    have hlp : (6901).minFac ≤ 67 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hEq : (6901).minFac = 67 := le_antisymm hlp hge
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 23, 561, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hge : 131 ≤ (25807).minFac := Aux.minFac_ge 25807 130 (by decide) (by decide)
    have hlp : (25807).minFac ≤ 131 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hEq : (25807).minFac = 131 := le_antisymm hlp hge
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 2, 585, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (2341).Prime := by norm_num
    have hEq : (2341).minFac = 2341 := by
      have h1 := Nat.minFac_prime (by decide : (2341) ≠ 1)
      have h2 : (2341).minFac ∣ 2341 := Nat.minFac_dvd 2341
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 5, 585, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (5851).Prime := by norm_num
    have hEq : (5851).minFac = 5851 := by
      have h1 := Nat.minFac_prime (by decide : (5851) ≠ 1)
      have h2 : (5851).minFac ∣ 5851 := Nat.minFac_dvd 5851
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 3, 590, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (3541).Prime := by norm_num
    have hEq : (3541).minFac = 3541 := by
      have h1 := Nat.minFac_prime (by decide : (3541) ≠ 1)
      have h2 : (3541).minFac ∣ 3541 := Nat.minFac_dvd 3541
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 3, 593, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (3559).Prime := by norm_num
    have hEq : (3559).minFac = 3559 := by
      have h1 := Nat.minFac_prime (by decide : (3559) ≠ 1)
      have h2 : (3559).minFac ∣ 3559 := Nat.minFac_dvd 3559
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 14, 585, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (16381).Prime := by norm_num
    have hEq : (16381).minFac = 16381 := by
      have h1 := Nat.minFac_prime (by decide : (16381) ≠ 1)
      have h2 : (16381).minFac ∣ 16381 := Nat.minFac_dvd 16381
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 6, 596, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hge : 23 ≤ (7153).minFac := Aux.minFac_ge 7153 22 (by decide) (by decide)
    have hlp : (7153).minFac ≤ 23 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hEq : (7153).minFac = 23 := le_antisymm hlp hge
    rw [hEq]
    norm_num
  · rw [hsub]
    refine ⟨1, 9, 596, by decide, by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩
    have hpm : (10729).Prime := by norm_num
    have hEq : (10729).minFac = 10729 := by
      have h1 := Nat.minFac_prime (by decide : (10729) ≠ 1)
      have h2 : (10729).minFac ∣ 10729 := Nat.minFac_dvd 10729
      rcases (Nat.dvd_prime hpm).mp h2 with h | h
      · exact absurd h (by have := h1.one_lt; omega)
      · exact h
    rw [hEq]
    norm_num
