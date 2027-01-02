import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1

/-!
The assumptions are inconsistent for 75 < a <= 150. In the second disjunct,
j | a forces j = 5 or 7, and the bounds on y and its divisibility conditions
eliminate both cases directly. In the first disjunct, y <= a <= 150 and the
sum identity gives c <= y; a kernel check over the remaining finite box
(j <= 74, 3 <= i < j, 2j+1 <= y <= 150, y = 1 mod 2j, x*y in (75,150],
x^i < c <= y) verifies that no tuple satisfying the parity, coprimality and
divisibility conditions can also have the sum equal to y^i. Hence no such
tuple exists and the step holds by contradiction.
-/

namespace Aux

open Finset

private lemma even_mod (n : Nat) (h : Even n) : n % 2 = 0 := by
  rw [even_iff_two_dvd] at h
  exact Nat.dvd_iff_mod_eq_zero.mp h

private lemma odd_mod (n : Nat) (h : Odd n) : n % 2 = 1 :=
  Nat.odd_iff.mp h

private lemma mod_even (n : Nat) (h : n % 2 = 0) : Even n := by
  rw [even_iff_two_dvd]
  exact Nat.dvd_iff_mod_eq_zero.mpr h

private abbrev condA (j i y x z c : Nat) : Prop :=
  let a := x * y
  let b := c - z
  76 ≤ a ∧ a ≤ 150 ∧ ¬ j ∣ a ∧
  Nat.Coprime x y ∧ Nat.Coprime a b ∧ Nat.Coprime a c ∧ Nat.Coprime b c ∧
  ((a % 2 = 0 ∧ b % 2 = 1 ∧ c % 2 = 1) ∨
    (a % 2 = 1 ∧ b % 2 = 0 ∧ c % 2 = 1) ∨
    (a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 0)) ∧
  (a % 2 = 0 → 2 ^ i ∣ z ∧ 8 ∣ z ∧ (5 ≤ i → 32 ∣ z)) ∧
  (b % 2 = 0 → a % 8 = c % 8 ∧ 2 ^ j ∣ c ^ j - a ^ i) ∧
  (c % 2 = 0 → 8 ∣ a + b ∧ 2 ^ j ∣ a ^ i + b ^ j)

private def checkA (j i y x z c : Nat) : Bool :=
  if condA j i y x z c then
    decide ((∑ k ∈ Finset.range j, c ^ k * (c - z) ^ (j - 1 - k)) ≠ y ^ i)
  else true

private def scanC (j i y x z : Nat) : Nat → Bool
  | 0 => true
  | c + 1 =>
      if z < c + 1 then
        checkA j i y x z (c + 1) && scanC j i y x z c
      else true

private def scanX (j i y : Nat) : Nat → Bool
  | 0 => true
  | x + 1 =>
      if 76 ≤ (x + 1) * y ∧ (x + 1) * y ≤ 150 then
        if (x + 1) ^ i < y then
          scanC j i y (x + 1) ((x + 1) ^ i) y && scanX j i y x
        else scanX j i y x
      else scanX j i y x

private def scanY (j i : Nat) : Nat → Bool
  | 0 => true
  | y + 1 =>
      if 2 * j + 1 ≤ y + 1 ∧ (y + 1) % (2 * j) = 1 then
        scanX j i (y + 1) 150 && scanY j i y
      else scanY j i y

private def scanI (j : Nat) : Nat → Bool
  | 0 => true
  | i + 1 =>
      if 3 ≤ i + 1 ∧ i + 1 < j ∧ (i + 1).Prime then
        scanY j (i + 1) 150 && scanI j i
      else scanI j i

private def scanJ : Nat → Bool
  | 0 => true
  | j + 1 =>
      if 5 ≤ j + 1 ∧ j + 1 ≤ 74 ∧ (j + 1).Prime then
        scanI (j + 1) j && scanJ j
      else scanJ j

set_option maxHeartbeats 4000000 in
private theorem scan_checked : scanJ 74 = true := by
  decide +kernel

private lemma scanC_spec (j i y x z : Nat) :
    ∀ n d, scanC j i y x z n = true → z < d → d ≤ n → checkA j i y x z d = true := by
  intro n
  induction n with
  | zero =>
      intro d _ hzd hd
      omega
  | succ n ih =>
      intro d hscan hzd hd
      dsimp only [scanC] at hscan
      split at hscan
      · rw [Bool.and_eq_true] at hscan
        rcases Nat.lt_or_eq_of_le hd with hdle | rfl
        · exact ih d hscan.2 hzd (by omega)
        · exact hscan.1
      · omega

private lemma scanX_spec (j i y : Nat) :
    ∀ n x0, x0 ≤ n → scanX j i y n = true → 1 ≤ x0 → x0 ^ i < y →
      76 ≤ x0 * y → x0 * y ≤ 150 →
        scanC j i y x0 (x0 ^ i) y = true := by
  intro n
  induction n with
  | zero =>
      intro x0 hx _ hx1 _ _ _
      omega
  | succ n ih =>
      intro x0 hx hscan hx1 hz ha76 ha150
      by_cases hcur : x0 = n + 1
      · subst x0
        dsimp only [scanX] at hscan
        rw [if_pos (show 76 ≤ (n + 1) * y ∧ (n + 1) * y ≤ 150 from ⟨ha76, ha150⟩)] at hscan
        rw [if_pos hz] at hscan
        rw [Bool.and_eq_true] at hscan
        exact hscan.1
      · have hxle : x0 ≤ n := by omega
        dsimp only [scanX] at hscan
        split at hscan
        · split at hscan
          · rw [Bool.and_eq_true] at hscan
            exact ih x0 hxle hscan.2 hx1 hz ha76 ha150
          · exact ih x0 hxle hscan hx1 hz ha76 ha150
        · exact ih x0 hxle hscan hx1 hz ha76 ha150

private lemma scanY_spec (j i : Nat) :
    ∀ n y0, y0 ≤ n → scanY j i n = true →
      2 * j + 1 ≤ y0 → y0 % (2 * j) = 1 →
        scanX j i y0 150 = true := by
  intro n
  induction n with
  | zero =>
      intro y0 hy _ hge _
      omega
  | succ n ih =>
      intro y0 hy hscan hge hmod
      by_cases hcur : y0 = n + 1
      · subst y0
        dsimp only [scanY] at hscan
        rw [if_pos (show 2 * j + 1 ≤ n + 1 ∧ (n + 1) % (2 * j) = 1 from ⟨hge, hmod⟩)] at hscan
        rw [Bool.and_eq_true] at hscan
        exact hscan.1
      · have hy0 : y0 ≤ n := by omega
        dsimp only [scanY] at hscan
        split at hscan
        · rw [Bool.and_eq_true] at hscan
          exact ih y0 hy0 hscan.2 hge hmod
        · exact ih y0 hy0 hscan hge hmod

private lemma scanI_spec (j : Nat) :
    ∀ n i0, i0 ≤ n → scanI j n = true →
      3 ≤ i0 → i0 < j → i0.Prime →
        scanY j i0 150 = true := by
  intro n
  induction n with
  | zero =>
      intro i0 hi _ h3 _
      omega
  | succ n ih =>
      intro i0 hi hscan h3 hlt hp
      by_cases hcur : i0 = n + 1
      · subst i0
        dsimp only [scanI] at hscan
        rw [if_pos (show 3 ≤ n + 1 ∧ n + 1 < j ∧ (n + 1).Prime from ⟨h3, hlt, hp⟩)] at hscan
        rw [Bool.and_eq_true] at hscan
        exact hscan.1
      · have hile : i0 ≤ n := by omega
        dsimp only [scanI] at hscan
        split at hscan
        · rw [Bool.and_eq_true] at hscan
          exact ih i0 hile hscan.2 h3 hlt hp
        · exact ih i0 hile hscan h3 hlt hp

private lemma scanJ_spec :
    ∀ n j0, j0 ≤ n → scanJ n = true →
      5 ≤ j0 → j0 ≤ 74 → j0.Prime →
        scanI j0 (j0 - 1) = true := by
  intro n
  induction n with
  | zero =>
      intro j0 hj _ h5
      omega
  | succ n ih =>
      intro j0 hj hscan h5 hle hp
      by_cases hcur : j0 = n + 1
      · subst j0
        dsimp only [scanJ] at hscan
        rw [if_pos (show 5 ≤ n + 1 ∧ n + 1 ≤ 74 ∧ (n + 1).Prime from ⟨h5, hle, hp⟩)] at hscan
        rw [Bool.and_eq_true] at hscan
        exact hscan.1
      · have hjle : j0 ≤ n := by omega
        dsimp only [scanJ] at hscan
        split at hscan
        · rw [Bool.and_eq_true] at hscan
          exact ih j0 hjle hscan.2 h5 hle hp
        · exact ih j0 hjle hscan h5 hle hp

private lemma sum_lower_pow {j c b : Nat} (hj : 1 ≤ j) :
    c ^ (j - 1) ≤ ∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k) := by
  have hmem : j - 1 ∈ Finset.range j := Finset.mem_range.mpr (by omega)
  have h := Finset.single_le_sum
    (f := fun k => c ^ k * b ^ (j - 1 - k))
    (fun k _ => Nat.zero_le _) hmem
  simpa using h

private lemma sum_lower_five {c b : Nat} :
    c ^ 4 ≤ ∑ k ∈ Finset.range 5, c ^ k * b ^ (5 - 1 - k) := by
  simpa using sum_lower_pow (j := 5) (c := c) (b := b) (by omega)

end Aux

open Finset Aux

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro a b c i j x y hhi hle ha0 hb0 hc0 hx0 hy0
    hab hac hbc hip hiodd hi3 hjp hjodd hij hj5
    hbclt h2ja hcJ hc2 hpar hEvA hEvB hEvC
    hxy hyodd hnj hy2j hq ymod hdisj
  rcases hdisj with ⟨hnja, haxy, hcb, hS⟩ | ⟨hja, hj2ja, haxy, hcb, hS⟩
  · -- first disjunct: ¬ j | a
    have hx1 : 1 ≤ x := by omega
    have hy1 : 1 ≤ y := by omega
    have hi_le_jm2 : i ≤ j - 2 := by
      obtain ⟨u, hu⟩ := hiodd
      obtain ⟨v, hv⟩ := hjodd
      omega
    have hc_pow_le : c ^ (j - 1) ≤ y ^ i := by
      have h := sum_lower_pow (j := j) (c := c) (b := b) (by omega)
      rw [hS] at h
      exact h
    have hy_pow_le : y ^ i ≤ y ^ (j - 1) := by
      apply Nat.pow_le_pow_right
      · omega
      · omega
    have hc_le_y : c ≤ y := by
      have h := (hc_pow_le.trans hy_pow_le)
      exact le_of_pow_le_pow_left₀ (by omega : j - 1 ≠ 0) (Nat.zero_le y) h
    have hy_le_a : y ≤ a := by
      rw [haxy]
      have h := Nat.mul_le_mul_right y hx1
      simpa using h
    have hy_le_150 : y ≤ 150 := hy_le_a.trans hle
    have hj_le_74 : j ≤ 74 := by omega
    have hx_le_150 : x ≤ 150 := by
      have hx_le_xy : x ≤ x * y := by
        have h := Nat.mul_le_mul_left x hy1
        simpa using h
      have h := hx_le_xy.trans (le_of_eq haxy.symm) |>.trans hle
      exact h
    have hz_lt_y : x ^ i < y := by
      have hz_lt_c : x ^ i < c := by
        have : b + x ^ i = c := by omega
        omega
      exact hz_lt_c.trans_le hc_le_y
    have hscanJ := scanJ_spec 74 j (by omega) scan_checked (by omega) hj_le_74 hjp
    have hscanI := scanI_spec j (j - 1) i (by omega) hscanJ hi3 hij hip
    have hscanY := scanY_spec j i 150 y (by omega) hscanI hy2j ymod
    have hscanX := scanX_spec j i y 150 x hx_le_150 hscanY hx1 hz_lt_y
      (by omega) (by omega)
    have hscanC := hscanX
    have hsumc : b + x ^ i = c := by omega
    have hz_lt_c : x ^ i < c := by omega
    have hb_eq : c - x ^ i = b := by omega
    have hcheck := scanC_spec j i y x (x ^ i) y c hscanC hz_lt_c hc_le_y
    have hpar_mod :
        (a % 2 = 0 ∧ b % 2 = 1 ∧ c % 2 = 1) ∨
        (a % 2 = 1 ∧ b % 2 = 0 ∧ c % 2 = 1) ∨
        (a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 0) := by
      rcases hpar with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · left; exact ⟨even_mod a h1, odd_mod b h2, odd_mod c h3⟩
      · right; left; exact ⟨odd_mod a h1, even_mod b h2, odd_mod c h3⟩
      · right; right; exact ⟨odd_mod a h1, odd_mod b h2, even_mod c h3⟩
    have hcond : condA j i y x (x ^ i) c := by
      dsimp only [condA]
      rw [hb_eq, ← haxy]
      refine ⟨by omega, hle, hnja, hxy, hab, hac, hbc, hpar_mod, ?_, ?_, ?_⟩
      · intro hma
        have h := hEvA ((mod_even a hma))
        refine ⟨?_, ?_, ?_⟩
        · rw [← hcb]; exact h.1
        · rw [← hcb]; exact h.2.1
        · intro h5i; rw [← hcb]; exact h.2.2 h5i
      · intro hmb
        exact hEvB (mod_even b hmb)
      · intro hmc
        exact hEvC (mod_even c hmc)
    dsimp only [checkA] at hcheck
    rw [if_pos hcond] at hcheck
    have hne : (∑ k ∈ Finset.range j, c ^ k * (c - x ^ i) ^ (j - 1 - k)) ≠ y ^ i :=
      of_decide_eq_true hcheck
    exfalso
    apply hne
    rw [hb_eq]
    exact hS
  · -- second disjunct: j | a
    have hj_le8 : j ≤ 8 := by nlinarith [hj2ja, hle]
    interval_cases j
    · -- j = 5, so i = 3
      have hi_eq : i = 3 := by
        interval_cases i
        · rfl
        · exfalso; norm_num at hip
      subst hi_eq
      have hx1 : 1 ≤ x := by omega
      have hy_le_xy : y ≤ x * y := by
        have h := Nat.mul_le_mul_right y hx1
        simpa using h
      have h5y : 5 * y ≤ a := by
        calc 5 * y ≤ 5 * (x * y) := Nat.mul_le_mul_left 5 hy_le_xy
          _ = 5 * x * y := by ring
          _ = a := by rw [haxy]
      have hy_ub : y ≤ 30 := by nlinarith [h5y, hle]
      have hy_lb : 11 ≤ y := by omega
      have hy_cases : y = 11 ∨ y = 21 := by
        omega
      rcases hy_cases with hy11 | hy21
      · subst hy11
        have hx2 : x = 2 := by nlinarith [haxy, hhi, hle]
        subst hx2
        norm_num at hcb
        have hc_ge : 201 ≤ c := by omega
        have hsum : (∑ k ∈ Finset.range 5, c ^ k * b ^ (5 - 1 - k)) = 6655 := by
          rw [hS]
          norm_num
        have hge := sum_lower_five (c := c) (b := b)
        have hc4 : c ^ 4 ≤ 6655 := by rw [← hsum]; exact hge
        have h201 : (201 : Nat) ^ 4 ≤ c ^ 4 :=
          pow_le_pow_left₀ (Nat.zero_le 201) hc_ge 4
        have hbad : (201 : Nat) ^ 4 ≤ 6655 := h201.trans hc4
        norm_num at hbad
      · subst hy21
        have h3p : (3 : Nat).Prime := by norm_num
        have h3d : (3 : Nat) ∣ 21 := by norm_num
        have h3m := hq 3 h3p h3d
        norm_num at h3m
    · exfalso; norm_num at hjp
    · -- j = 7
      have hx1 : 1 ≤ x := by omega
      have hy_le_xy : y ≤ x * y := by
        have h := Nat.mul_le_mul_right y hx1
        simpa using h
      have h7y : 7 * y ≤ a := by
        calc 7 * y ≤ 7 * (x * y) := Nat.mul_le_mul_left 7 hy_le_xy
          _ = 7 * x * y := by ring
          _ = a := by rw [haxy]
      have hy_ub : y ≤ 21 := by nlinarith [h7y, hle]
      have hy_lb : 15 ≤ y := by omega
      have hy15 : y = 15 := by
        omega
      subst hy15
      have h3p : (3 : Nat).Prime := by norm_num
      have h3d : (3 : Nat) ∣ 15 := by norm_num
      have h3m := hq 3 h3p h3d
      norm_num at h3m
    · exfalso; norm_num at hjp
