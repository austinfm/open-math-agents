import OMAReductions.R_oeis_a230668_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
Only 280 values of m satisfy the congruence and bound hypotheses.
For 276 of them one of the listed moduli already gives a contradiction
with the local Fermat-order hypothesis. For the remaining four values
one of the five numbers is composite with a failing base-2 Fermat test.
-/

namespace Aux

lemma form_360 {m : ℕ} (h180 : m % 180 = 103) (h8 : m % 8 = 7) :
    ∃ k : ℕ, m = 360 * k + 103 := by
  let q := m / 180
  have hq : q * 180 + 103 = m := by
    have h := Nat.div_add_mod m 180
    dsimp [q]
    omega
  have hmod : (q * 180 + 103) % 8 = 7 := by rw [hq, h8]
  have hq_even : q % 2 = 0 := by omega
  have hq2 : q = 2 * (q / 2) := by
    have h := Nat.div_add_mod q 2
    omega
  refine ⟨q / 2, ?_⟩
  omega

end Aux

open OMA.S_oeis_a230668

theorem OMA.solution : OMA.R_oeis_a230668_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro m hlo hhi h180 h8 hcond hall
  obtain ⟨k, rfl⟩ := Aux.form_360 h180 h8
  have hklo : 281 ≤ k := by omega
  have hkhi : k ≤ 560 := by omega
  interval_cases k
  -- k = 281, m = 101263
  have h := hcond 1 (by decide) (43, 14) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 282, m = 101623
  have h := hcond 1 (by decide) (25, 20) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 283, m = 101983
  have h := hcond 0 (by decide) (17, 8) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 284, m = 102343
  have h := hcond 0 (by decide) (53, 52) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 285, m = 102703
  have h := hcond 0 (by decide) (31, 5) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 286, m = 103063
  have h := hcond 0 (by decide) (23, 11) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 287, m = 103423
  have h := hcond 1 (by decide) (7, 3) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 288, m = 103783
  have h := hcond 0 (by decide) (67, 66) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 289, m = 104143
  have h := hcond 0 (by decide) (13, 12) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 290, m = 104503
  have h := hcond 2 (by decide) (13, 12) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 291, m = 104863
  have h := hcond 0 (by decide) (11, 10) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 292, m = 105223
  have h := hcond 1 (by decide) (23, 11) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 293, m = 105583
  have h := hcond 0 (by decide) (19, 18) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 294, m = 105943
  have h := hcond 1 (by decide) (7, 3) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 295, m = 106303
  have h := hcond 1 (by decide) (19, 18) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 296, m = 106663
  have h := hcond 1 (by decide) (13, 12) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 297, m = 107023
  have h := hcond 1 (by decide) (25, 20) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 298, m = 107383
  have h := hcond 0 (by decide) (73, 9) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 299, m = 107743
  have h := hcond 1 (by decide) (11, 10) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 300, m = 108103
  have h := hcond 0 (by decide) (17, 8) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 301, m = 108463
  have h := hcond 1 (by decide) (7, 3) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 302, m = 108823
  have h := hcond 0 (by decide) (11, 10) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 303, m = 109183
  have h := hcond 0 (by decide) (41, 20) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 304, m = 109543
  have h := hcond 1 (by decide) (67, 66) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 305, m = 109903
  have h := hcond 2 (by decide) (7, 3) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 306, m = 110263
  have h := hcond 0 (by decide) (71, 35) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 307, m = 110623
  have h := hcond 1 (by decide) (25, 20) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 308, m = 110983
  have h := hcond 0 (by decide) (29, 28) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 309, m = 111343
  have h := hcond 0 (by decide) (47, 23) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 310, m = 111703
  have h := hcond 0 (by decide) (37, 36) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 311, m = 112063
  have h := hcond 0 (by decide) (49, 21) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 312, m = 112423
  have h := hcond 0 (by decide) (19, 18) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 313, m = 112783
  have h := hcond 0 (by decide) (11, 10) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 314, m = 113143
  have h := hcond 1 (by decide) (19, 18) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 315, m = 113503
  have h := hcond 0 (by decide) (13, 12) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 316, m = 113863
  have h := hcond 0 (by decide) (31, 5) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 317, m = 114223
  have h := hcond 0 (by decide) (17, 8) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 318, m = 114583
  have h := hcond 2 (by decide) (11, 10) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 319, m = 114943
  have h := hcond 1 (by decide) (79, 39) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 320, m = 115303
  have h := hcond 2 (by decide) (67, 66) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 321, m = 115663
  have h := hcond 1 (by decide) (11, 10) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 322, m = 116023
  have h := hcond 1 (by decide) (7, 3) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 323, m = 116383
  have hnp : ¬ Nat.Prime (116383 + 2 * 0) := by
    intro hp
    have hd : (181 : ℕ) ∣ 116383 + 2 * 0 := ⟨643, by norm_num⟩
    have hprime : Nat.Prime 181 := by norm_num
    have heq := (Nat.prime_dvd_prime_iff_eq hprime hp).mp hd
    exact absurd heq (by norm_num)
  have hf : 2 ^ ((116383 + 2 * 0) - 1) % (116383 + 2 * 0) ≠ 1 := by decide +kernel
  have hbad : ¬ Good (116383 + 2 * 0) := by
    intro hg
    rcases hg with hp | ⟨_, h2⟩
    · exact hnp hp
    · exact hf h2
  exact hbad (hall 0 (by decide))
  -- k = 324, m = 116743
  have h := hcond 0 (by decide) (11, 10) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 325, m = 117103
  have h := hcond 1 (by decide) (37, 36) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 326, m = 117463
  have h := hcond 0 (by decide) (101, 100) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 327, m = 117823
  have h := hcond 0 (by decide) (59, 58) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 328, m = 118183
  have h := hcond 0 (by decide) (13, 12) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 329, m = 118543
  have h := hcond 1 (by decide) (7, 3) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 330, m = 118903
  have h := hcond 4 (by decide) (13, 12) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 331, m = 119263
  have h := hcond 0 (by decide) (19, 18) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 332, m = 119623
  have h := hcond 0 (by decide) (23, 11) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 333, m = 119983
  have h := hcond 1 (by decide) (19, 18) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 334, m = 120343
  have h := hcond 0 (by decide) (17, 8) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 335, m = 120703
  have h := hcond 0 (by decide) (11, 10) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 336, m = 121063
  have h := hcond 1 (by decide) (7, 3) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 337, m = 121423
  have h := hcond 0 (by decide) (29, 28) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 338, m = 121783
  have h := hcond 1 (by decide) (23, 11) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 339, m = 122143
  have h := hcond 4 (by decide) (19, 18) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 340, m = 122503
  have h := hcond 2 (by decide) (7, 3) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 341, m = 122863
  have h := hcond 0 (by decide) (13, 12) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 342, m = 123223
  have h := hcond 1 (by decide) (25, 20) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 343, m = 123583
  have h := hcond 1 (by decide) (7, 3) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 344, m = 123943
  have h := hcond 0 (by decide) (41, 20) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 345, m = 124303
  have hnp : ¬ Nat.Prime (124303 + 2 * 1) := by
    intro hp
    have hd : (3 : ℕ) ∣ 124303 + 2 * 1 := ⟨41435, by norm_num⟩
    have hprime : Nat.Prime 3 := by norm_num
    have heq := (Nat.prime_dvd_prime_iff_eq hprime hp).mp hd
    exact absurd heq (by norm_num)
  have hf : 2 ^ ((124303 + 2 * 1) - 1) % (124303 + 2 * 1) ≠ 1 := by decide +kernel
  have hbad : ¬ Good (124303 + 2 * 1) := by
    intro hg
    rcases hg with hp | ⟨_, h2⟩
    · exact hnp hp
    · exact hf h2
  exact hbad (hall 1 (by decide))
  -- k = 346, m = 124663
  have h := hcond 0 (by decide) (11, 10) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 347, m = 125023
  have h := hcond 0 (by decide) (31, 5) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 348, m = 125383
  have h := hcond 1 (by decide) (13, 12) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 349, m = 125743
  have h := hcond 1 (by decide) (83, 82) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 350, m = 126103
  have h := hcond 0 (by decide) (19, 18) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 351, m = 126463
  have h := hcond 0 (by decide) (17, 8) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 352, m = 126823
  have h := hcond 1 (by decide) (19, 18) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 353, m = 127183
  have h := hcond 1 (by decide) (61, 60) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 354, m = 127543
  have h := hcond 0 (by decide) (13, 12) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 355, m = 127903
  have h := hcond 0 (by decide) (23, 11) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 356, m = 128263
  have h := hcond 0 (by decide) (47, 23) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 357, m = 128623
  have h := hcond 0 (by decide) (11, 10) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 358, m = 128983
  have h := hcond 4 (by decide) (19, 18) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 359, m = 129343
  have h := hcond 3 (by decide) (11, 10) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 360, m = 129703
  have h := hcond 0 (by decide) (49, 21) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 361, m = 130063
  have h := hcond 0 (by decide) (113, 28) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 362, m = 130423
  have h := hcond 1 (by decide) (25, 20) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 363, m = 130783
  have h := hcond 3 (by decide) (31, 5) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 364, m = 131143
  have h := hcond 1 (by decide) (7, 3) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 365, m = 131503
  have h := hcond 0 (by decide) (107, 106) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 366, m = 131863
  have h := hcond 0 (by decide) (29, 28) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 367, m = 132223
  have h := hcond 0 (by decide) (13, 12) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 368, m = 132583
  have h := hcond 0 (by decide) (11, 10) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 369, m = 132943
  have h := hcond 0 (by decide) (19, 18) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 370, m = 133303
  have h := hcond 2 (by decide) (109, 36) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 371, m = 133663
  have h := hcond 0 (by decide) (73, 9) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 372, m = 134023
  have h := hcond 1 (by decide) (25, 20) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 373, m = 134383
  have h := hcond 0 (by decide) (61, 60) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 374, m = 134743
  have h := hcond 1 (by decide) (13, 12) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 375, m = 135103
  have h := hcond 2 (by decide) (7, 3) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 376, m = 135463
  have h := hcond 1 (by decide) (11, 10) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 377, m = 135823
  have h := hcond 0 (by decide) (71, 35) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 378, m = 136183
  have h := hcond 0 (by decide) (23, 11) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 379, m = 136543
  have h := hcond 0 (by decide) (11, 10) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 380, m = 136903
  have h := hcond 0 (by decide) (13, 12) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 381, m = 137263
  have h := hcond 2 (by decide) (13, 12) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 382, m = 137623
  have h := hcond 1 (by decide) (25, 20) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 383, m = 137983
  have h := hcond 2 (by decide) (43, 14) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 384, m = 138343
  have h := hcond 0 (by decide) (37, 36) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 385, m = 138703
  have h := hcond 0 (by decide) (17, 8) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 386, m = 139063
  have h := hcond 0 (by decide) (59, 58) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 387, m = 139423
  have h := hcond 1 (by decide) (11, 10) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 388, m = 139783
  have h := hcond 0 (by decide) (19, 18) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 389, m = 140143
  have h := hcond 2 (by decide) (7, 3) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 390, m = 140503
  have h := hcond 0 (by decide) (11, 10) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 391, m = 140863
  have hnp : ¬ Nat.Prime (140863 + 2 * 1) := by
    intro hp
    have hd : (3 : ℕ) ∣ 140863 + 2 * 1 := ⟨46955, by norm_num⟩
    have hprime : Nat.Prime 3 := by norm_num
    have heq := (Nat.prime_dvd_prime_iff_eq hprime hp).mp hd
    exact absurd heq (by norm_num)
  have hf : 2 ^ ((140863 + 2 * 1) - 1) % (140863 + 2 * 1) ≠ 1 := by decide +kernel
  have hbad : ¬ Good (140863 + 2 * 1) := by
    intro hg
    rcases hg with hp | ⟨_, h2⟩
    · exact hnp hp
    · exact hf h2
  exact hbad (hall 1 (by decide))
  -- k = 392, m = 141223
  have h := hcond 1 (by decide) (7, 3) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 393, m = 141583
  have h := hcond 0 (by decide) (13, 12) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 394, m = 141943
  have h := hcond 0 (by decide) (43, 14) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 395, m = 142303
  have h := hcond 0 (by decide) (29, 28) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 396, m = 142663
  have h := hcond 2 (by decide) (7, 3) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 397, m = 143023
  have h := hcond 1 (by decide) (25, 20) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 398, m = 143383
  have h := hcond 0 (by decide) (127, 7) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 399, m = 143743
  have h := hcond 1 (by decide) (7, 3) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 400, m = 144103
  have h := hcond 1 (by decide) (13, 12) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 401, m = 144463
  have h := hcond 0 (by decide) (11, 10) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 402, m = 144823
  have h := hcond 0 (by decide) (17, 8) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 403, m = 145183
  have h := hcond 0 (by decide) (47, 23) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 404, m = 145543
  have h := hcond 1 (by decide) (31, 5) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 405, m = 145903
  have h := hcond 1 (by decide) (71, 35) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 406, m = 146263
  have h := hcond 0 (by decide) (13, 12) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 407, m = 146623
  have h := hcond 0 (by decide) (19, 18) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 408, m = 146983
  have h := hcond 1 (by decide) (41, 20) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 409, m = 147343
  have h := hcond 0 (by decide) (31, 5) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 410, m = 147703
  have h := hcond 1 (by decide) (43, 14) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 411, m = 148063
  have h := hcond 2 (by decide) (19, 18) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 412, m = 148423
  have h := hcond 0 (by decide) (11, 10) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 413, m = 148783
  have h := hcond 1 (by decide) (7, 3) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 414, m = 149143
  have h := hcond 1 (by decide) (61, 60) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 415, m = 149503
  have h := hcond 2 (by decide) (47, 23) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 416, m = 149863
  have h := hcond 0 (by decide) (79, 39) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 417, m = 150223
  have h := hcond 1 (by decide) (25, 20) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 418, m = 150583
  have h := hcond 4 (by decide) (7, 3) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 419, m = 150943
  have h := hcond 0 (by decide) (13, 12) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 420, m = 151303
  have h := hcond 1 (by decide) (7, 3) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 421, m = 151663
  have h := hcond 0 (by decide) (37, 36) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 422, m = 152023
  have h := hcond 0 (by decide) (67, 66) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 423, m = 152383
  have h := hcond 0 (by decide) (11, 10) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 424, m = 152743
  have h := hcond 0 (by decide) (23, 11) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 425, m = 153103
  have h := hcond 1 (by decide) (59, 58) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 426, m = 153463
  have h := hcond 0 (by decide) (19, 18) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 427, m = 153823
  have h := hcond 0 (by decide) (101, 100) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 428, m = 154183
  have h := hcond 1 (by decide) (19, 18) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 429, m = 154543
  have h := hcond 2 (by decide) (17, 8) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 430, m = 154903
  have h := hcond 1 (by decide) (23, 11) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 431, m = 155263
  have h := hcond 1 (by decide) (11, 10) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 432, m = 155623
  have h := hcond 0 (by decide) (13, 12) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 433, m = 155983
  have h := hcond 2 (by decide) (13, 12) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 434, m = 156343
  have h := hcond 0 (by decide) (11, 10) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 435, m = 156703
  have h := hcond 1 (by decide) (31, 5) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 436, m = 157063
  have h := hcond 0 (by decide) (17, 8) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 437, m = 157423
  have h := hcond 0 (by decide) (43, 14) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 438, m = 157783
  have h := hcond 0 (by decide) (83, 82) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 439, m = 158143
  have h := hcond 1 (by decide) (13, 12) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 440, m = 158503
  have h := hcond 0 (by decide) (31, 5) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 441, m = 158863
  have h := hcond 1 (by decide) (7, 3) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 442, m = 159223
  have h := hcond 1 (by decide) (11, 10) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 443, m = 159583
  have h := hcond 0 (by decide) (53, 52) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 444, m = 159943
  have h := hcond 0 (by decide) (73, 9) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 445, m = 160303
  have h := hcond 0 (by decide) (11, 10) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 446, m = 160663
  have h := hcond 2 (by decide) (13, 12) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 447, m = 161023
  have h := hcond 0 (by decide) (23, 11) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 448, m = 161383
  have h := hcond 0 (by decide) (71, 35) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 449, m = 161743
  have h := hcond 1 (by decide) (41, 20) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 450, m = 162103
  have h := hcond 0 (by decide) (47, 23) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 451, m = 162463
  have h := hcond 2 (by decide) (37, 36) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 452, m = 162823
  have h := hcond 1 (by decide) (13, 12) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 453, m = 163183
  have h := hcond 0 (by decide) (17, 8) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 454, m = 163543
  have h := hcond 2 (by decide) (67, 66) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 455, m = 163903
  have h := hcond 1 (by decide) (7, 3) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 456, m = 164263
  have h := hcond 0 (by decide) (11, 10) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 457, m = 164623
  have h := hcond 1 (by decide) (25, 20) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 458, m = 164983
  have h := hcond 0 (by decide) (13, 12) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 459, m = 165343
  have h := hcond 1 (by decide) (73, 9) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 460, m = 165703
  have h := hcond 4 (by decide) (7, 3) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 461, m = 166063
  have h := hcond 2 (by decide) (11, 10) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 462, m = 166423
  have h := hcond 1 (by decide) (7, 3) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 463, m = 166783
  have h := hcond 2 (by decide) (17, 8) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 464, m = 167143
  have h := hcond 0 (by decide) (19, 18) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 465, m = 167503
  have h := hcond 1 (by decide) (13, 12) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 466, m = 167863
  have h := hcond 1 (by decide) (19, 18) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 467, m = 168223
  have h := hcond 0 (by decide) (11, 10) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 468, m = 168583
  have h := hcond 2 (by decide) (19, 18) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 469, m = 168943
  have h := hcond 1 (by decide) (7, 3) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 470, m = 169303
  have h := hcond 0 (by decide) (17, 8) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 471, m = 169663
  have h := hcond 0 (by decide) (13, 12) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 472, m = 170023
  have h := hcond 0 (by decide) (107, 106) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 473, m = 170383
  have h := hcond 1 (by decide) (37, 36) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 474, m = 170743
  have h := hcond 0 (by decide) (113, 28) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 475, m = 171103
  have h := hcond 1 (by decide) (11, 10) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 476, m = 171463
  have h := hcond 1 (by decide) (7, 3) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 477, m = 171823
  have h := hcond 1 (by decide) (25, 20) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 478, m = 172183
  have h := hcond 0 (by decide) (11, 10) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 479, m = 172543
  have h := hcond 2 (by decide) (109, 36) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 480, m = 172903
  have h := hcond 0 (by decide) (43, 14) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 481, m = 173263
  have h := hcond 4 (by decide) (7, 3) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 482, m = 173623
  have h := hcond 0 (by decide) (29, 28) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 483, m = 173983
  have h := hcond 0 (by decide) (19, 18) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 484, m = 174343
  have h := hcond 0 (by decide) (13, 12) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 485, m = 174703
  have h := hcond 1 (by decide) (19, 18) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 486, m = 175063
  have h := hcond 0 (by decide) (89, 11) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 487, m = 175423
  have h := hcond 0 (by decide) (17, 8) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 488, m = 175783
  have h := hcond 2 (by decide) (37, 36) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 489, m = 176143
  have h := hcond 0 (by decide) (11, 10) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 490, m = 176503
  have h := hcond 1 (by decide) (7, 3) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 491, m = 176863
  have h := hcond 1 (by decide) (13, 12) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 492, m = 177223
  have h := hcond 1 (by decide) (25, 20) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 493, m = 177583
  have h := hcond 0 (by decide) (23, 11) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 494, m = 177943
  have h := hcond 2 (by decide) (7, 3) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 495, m = 178303
  have h := hcond 0 (by decide) (37, 36) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 496, m = 178663
  have h := hcond 0 (by decide) (53, 52) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 497, m = 179023
  have h := hcond 0 (by decide) (13, 12) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 498, m = 179383
  have h := hcond 2 (by decide) (13, 12) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 499, m = 179743
  have h := hcond 1 (by decide) (23, 11) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 500, m = 180103
  have h := hcond 0 (by decide) (11, 10) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 501, m = 180463
  have h := hcond 1 (by decide) (53, 52) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 502, m = 180823
  have h := hcond 0 (by decide) (19, 18) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 503, m = 181183
  have h := hcond 1 (by decide) (47, 23) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 504, m = 181543
  have h := hcond 0 (by decide) (17, 8) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 505, m = 181903
  have h := hcond 1 (by decide) (67, 66) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 506, m = 182263
  have h := hcond 0 (by decide) (97, 48) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 507, m = 182623
  have h := hcond 0 (by decide) (49, 21) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 508, m = 182983
  have h := hcond 0 (by decide) (41, 20) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 509, m = 183343
  have h := hcond 2 (by decide) (47, 23) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 510, m = 183703
  have h := hcond 0 (by decide) (13, 12) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 511, m = 184063
  have h := hcond 0 (by decide) (11, 10) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 512, m = 184423
  have h := hcond 1 (by decide) (25, 20) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 513, m = 184783
  have h := hcond 1 (by decide) (97, 48) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 514, m = 185143
  have h := hcond 2 (by decide) (17, 8) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 515, m = 185503
  have h := hcond 0 (by decide) (103, 51) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 516, m = 185863
  have h := hcond 0 (by decide) (23, 11) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 517, m = 186223
  have h := hcond 0 (by decide) (73, 9) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 518, m = 186583
  have h := hcond 1 (by decide) (7, 3) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 519, m = 186943
  have h := hcond 0 (by decide) (71, 35) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 520, m = 187303
  have h := hcond 2 (by decide) (97, 48) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 521, m = 187663
  have h := hcond 0 (by decide) (17, 8) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 522, m = 188023
  have h := hcond 0 (by decide) (11, 10) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 523, m = 188383
  have h := hcond 0 (by decide) (13, 12) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 524, m = 188743
  have h := hcond 2 (by decide) (13, 12) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 525, m = 189103
  have h := hcond 0 (by decide) (127, 7) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 526, m = 189463
  have hnp : ¬ Nat.Prime (189463 + 2 * 1) := by
    intro hp
    have hd : (3 : ℕ) ∣ 189463 + 2 * 1 := ⟨63155, by norm_num⟩
    have hprime : Nat.Prime 3 := by norm_num
    have heq := (Nat.prime_dvd_prime_iff_eq hprime hp).mp hd
    exact absurd heq (by norm_num)
  have hf : 2 ^ ((189463 + 2 * 1) - 1) % (189463 + 2 * 1) ≠ 1 := by decide +kernel
  have hbad : ¬ Good (189463 + 2 * 1) := by
    intro hg
    rcases hg with hp | ⟨_, h2⟩
    · exact hnp hp
    · exact hf h2
  exact hbad (hall 1 (by decide))
  -- k = 527, m = 189823
  have h := hcond 1 (by decide) (25, 20) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 528, m = 190183
  have h := hcond 0 (by decide) (101, 100) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 529, m = 190543
  have h := hcond 2 (by decide) (7, 3) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 530, m = 190903
  have h := hcond 1 (by decide) (11, 10) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 531, m = 191263
  have h := hcond 1 (by decide) (41, 20) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 532, m = 191623
  have h := hcond 0 (by decide) (37, 36) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 533, m = 191983
  have h := hcond 0 (by decide) (11, 10) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 534, m = 192343
  have h := hcond 3 (by decide) (23, 11) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 535, m = 192703
  have h := hcond 1 (by decide) (29, 28) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 536, m = 193063
  have h := hcond 0 (by decide) (13, 12) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 537, m = 193423
  have h := hcond 1 (by decide) (25, 20) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 538, m = 193783
  have h := hcond 0 (by decide) (17, 8) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 539, m = 194143
  have h := hcond 0 (by decide) (23, 11) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 540, m = 194503
  have h := hcond 0 (by decide) (19, 18) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 541, m = 194863
  have h := hcond 1 (by decide) (11, 10) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 542, m = 195223
  have h := hcond 1 (by decide) (19, 18) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 543, m = 195583
  have h := hcond 1 (by decide) (13, 12) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 544, m = 195943
  have h := hcond 0 (by decide) (11, 10) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 545, m = 196303
  have h := hcond 1 (by decide) (23, 11) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 546, m = 196663
  have h := hcond 1 (by decide) (7, 3) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 547, m = 197023
  have h := hcond 1 (by decide) (25, 20) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 548, m = 197383
  have h := hcond 2 (by decide) (17, 8) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 549, m = 197743
  have h := hcond 0 (by decide) (13, 12) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 550, m = 198103
  have h := hcond 1 (by decide) (47, 23) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 551, m = 198463
  have h := hcond 1 (by decide) (101, 100) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 552, m = 198823
  have h := hcond 1 (by decide) (11, 10) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 553, m = 199183
  have h := hcond 1 (by decide) (7, 3) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 554, m = 199543
  have h := hcond 1 (by decide) (53, 52) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 555, m = 199903
  have h := hcond 0 (by decide) (11, 10) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 556, m = 200263
  have h := hcond 0 (by decide) (49, 21) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 557, m = 200623
  have h := hcond 1 (by decide) (25, 20) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 558, m = 200983
  have h := hcond 4 (by decide) (7, 3) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 559, m = 201343
  have h := hcond 0 (by decide) (19, 18) (by decide) (by decide)
  exact absurd h (by decide)
  -- k = 560, m = 201703
  have h := hcond 1 (by decide) (7, 3) (by decide) (by decide)
  exact absurd h (by decide)
