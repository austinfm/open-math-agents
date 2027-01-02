import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
For 1200 < n ≤ 2400, a crystal n = ab with a ≤ b has a ≤ 48 (since
a^2 ≤ ab = n ≤ 2400).  A boolean test over all 1201 ≤ n ≤ 2400 and
2 ≤ a ≤ 48 with the crystal divisibility condition leaves only the three
pairs (n,a,b) = (1455,15,97), (2159,17,127), (1519,31,49).  These three
have distinct n, so two crystal pairs for the same n coincide, and the
product of their shifted products is the square of (a+1)(b+1).
-/

open Arxiv.«1601.03081»

namespace Aux

open Arxiv.«1601.03081»

/-- Boolean test: if `a` divides `n` and `a`, `n / a` are crystal components
with `a ≤ n / a`, then the pair is one of the three in the range. -/
def pairOK (n a : ℕ) : Bool :=
  if n % 2 = 0 then true
  else if a % 2 = 0 then true
  else if _ : a ∣ n then
    if _ : 1 < a ∧ 1 < n / a ∧ a * (n / a) = n ∧ a ≤ n / a ∧
        2 * (a + 1) * (n / a + 1) ∣ (a + n / a) ^ 2 + (a * (n / a) + 1) ^ 2 then
      decide ((n = 1455 ∧ a = 15) ∨ (n = 2159 ∧ a = 17) ∨ (n = 1519 ∧ a = 31))
    else true
  else true

set_option maxRecDepth 50000 in
theorem check :
    ∀ n ∈ Finset.Icc 1201 2400, ∀ a ∈ Finset.Icc 2 48, pairOK n a = true := by
  decide

lemma classify (n a b : ℕ) (hn1 : 1200 < n) (hn2 : n ≤ 2400)
    (h : IsCrystalWithComponents n a b) (hab : a ≤ b) :
    (a = 15 ∧ b = 97) ∨ (a = 17 ∧ b = 127) ∨ (a = 31 ∧ b = 49) := by
  rw [IsCrystalWithComponents] at h
  obtain ⟨hodd, ha, hb, hn, hdvd⟩ := h
  have hn_odd : n % 2 = 1 := Nat.odd_iff.mp hodd
  have ha_odd : a % 2 = 1 := by
    have : Odd a := Nat.Odd.of_mul_left (hn ▸ hodd)
    exact Nat.odd_iff.mp this
  have ha48 : a ≤ 48 := by
    rw [hn] at hn2
    have h1 : a * a ≤ a * b := Nat.mul_le_mul_left a hab
    by_contra hgt
    have h2 : 49 * 49 ≤ a * a := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hdiv_a : a ∣ n := ⟨b, hn⟩
  have hdiv_b : n / a = b := by
    rw [hn]
    exact Nat.mul_div_cancel_left b (by omega)
  have hcond : 1 < a ∧ 1 < n / a ∧ a * (n / a) = n ∧ a ≤ n / a ∧
      2 * (a + 1) * (n / a + 1) ∣ (a + n / a) ^ 2 + (a * (n / a) + 1) ^ 2 := by
    rw [hdiv_b]
    exact ⟨ha, hb, hn.symm, hab, hdvd⟩
  have hmem_n : n ∈ Finset.Icc 1201 2400 := by
    simp only [Finset.mem_Icc]
    omega
  have hmem_a : a ∈ Finset.Icc 2 48 := by
    simp only [Finset.mem_Icc]
    exact ⟨by omega, ha48⟩
  have hok := check n hmem_n a hmem_a
  have hn0 : ¬ (n % 2 = 0) := by omega
  have ha0 : ¬ (a % 2 = 0) := by omega
  rw [pairOK, if_neg hn0, if_neg ha0, dif_pos hdiv_a, dif_pos hcond] at hok
  have hres := of_decide_eq_true hok
  rcases hres with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hb97 : b = 97 := by
      norm_num at hdiv_b
      omega
    exact Or.inl ⟨rfl, hb97⟩
  · have hb127 : b = 127 := by
      norm_num at hdiv_b
      omega
    exact Or.inr (Or.inl ⟨rfl, hb127⟩)
  · have hb49 : b = 49 := by
      norm_num at hdiv_b
      omega
    exact Or.inr (Or.inr ⟨rfl, hb49⟩)

end Aux

theorem OMA.solution :
    OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n a b c e hn1 hn2 hab hce hab' hce' hncop
  obtain ⟨hoa, ha1, hb1, hnab, _⟩ :=
    (isCrystalWithComponents_iff_sum_sq_dvd n a b).mp hab
  obtain ⟨hoc, hc1, he1, hnce, _⟩ :=
    (isCrystalWithComponents_iff_sum_sq_dvd n c e).mp hce
  have h1 := Aux.classify n a b hn1 hn2 hab hab'
  have h2 := Aux.classify n c e hn1 hn2 hce hce'
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
  all_goals
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
  · exact ⟨(15 + 1) * (97 + 1), by norm_num⟩
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · exact ⟨(17 + 1) * (127 + 1), by norm_num⟩
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · exact ⟨(31 + 1) * (49 + 1), by norm_num⟩
