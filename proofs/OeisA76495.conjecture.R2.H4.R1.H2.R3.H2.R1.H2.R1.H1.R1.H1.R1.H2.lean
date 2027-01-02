import OMAReductions.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
The hypotheses `a + 1 = 2^e * t` with `e ∈ {1, 2}` and `t = 1` or
`t` prime `3 mod 4` restrict `75 < a <= 150` to the seven values
85, 91, 93, 117, 123, 133, 141.  For each such `a` a prime `q` divides
`2^(a+1) - 1`, and `legendreSym q (-5) = -1`.  The divisibility condition
forces `(u * s)^2 = -5` in `ZMod q`, contradicting that `-5` is a
non-square modulo `q`.
-/

namespace Aux

lemma no_solution (q a u s : ℕ) [Fact q.Prime] (hq2 : 2 < q)
    (hqdiv : q ∣ 2^(a+1)-1)
    (hleg : legendreSym q (-5) = -1)
    (hdvd : 2^(a+1)-1 ∣ 2*u^2*s^2+10) : False := by
  have hq_expr : q ∣ 2*u^2*s^2+10 := dvd_trans hqdiv hdvd
  have hcast : ((2*u^2*s^2+10 : ℕ) : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff _ q).mpr hq_expr
  push_cast at hcast
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h
    have hzero : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    have := Nat.le_of_dvd (by norm_num : 0 < 2) hzero
    omega
  have hfac : (2 : ZMod q) * ((((u : ZMod q) * (s : ZMod q))^2) + 5) = 0 := by
    calc (2 : ZMod q) * (((u : ZMod q) * (s : ZMod q))^2 + 5)
        = 2 * (u : ZMod q)^2 * (s : ZMod q)^2 + 10 := by ring
      _ = 0 := hcast
  have hinner : (((u : ZMod q) * (s : ZMod q))^2) + 5 = 0 := by
    rcases mul_eq_zero.mp hfac with h | h
    · exact absurd h h2
    · exact h
  have hsq : IsSquare (-5 : ZMod q) := by
    refine ⟨(u : ZMod q) * (s : ZMod q), ?_⟩
    have hw : ((u : ZMod q) * (s : ZMod q))^2 = -5 := (eq_neg_iff_add_eq_zero).mpr hinner
    rw [← pow_two]
    exact hw.symm
  have hnot : ¬ IsSquare ((-5 : ℤ) : ZMod q) := by
    rwa [legendreSym.eq_neg_one_iff] at hleg
  apply hnot
  simpa using hsq

end Aux

theorem OMA.solution : OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H2_R1_H2_R1_H1_R1_H1_R1.H2
  intro a e t u s hlo hhi ha3 hu he he12 ht hcop h3 hcard hdvd
  exfalso
  have hcases : a = 85 ∨ a = 91 ∨ a = 93 ∨ a = 117 ∨ a = 123 ∨ a = 133 ∨ a = 141 := by
    rcases he12 with rfl | rfl
    · have he1 : a + 1 = 2 * t := by simpa using he
      have htlo : 38 ≤ t := by omega
      have hthi : t ≤ 75 := by omega
      interval_cases t
      all_goals norm_num at ht
      all_goals simp_all
      all_goals
        by_contra hcon
        push_neg at hcon
        omega
    · have he1 : a + 1 = 4 * t := by simpa using he
      have htlo : 19 ≤ t := by omega
      have hthi : t ≤ 37 := by omega
      interval_cases t
      all_goals norm_num at ht
      all_goals simp_all
      all_goals
        by_contra hcon
        push_neg at hcon
        omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · haveI : Fact (Nat.Prime 431) := ⟨by norm_num⟩
    exact Aux.no_solution 431 85 u s (by norm_num) (by norm_num) (by norm_num) hdvd
  · haveI : Fact (Nat.Prime 277) := ⟨by norm_num⟩
    exact Aux.no_solution 277 91 u s (by norm_num) (by norm_num) (by norm_num) hdvd
  · haveI : Fact (Nat.Prime 2351) := ⟨by norm_num⟩
    exact Aux.no_solution 2351 93 u s (by norm_num) (by norm_num) (by norm_num) hdvd
  · haveI : Fact (Nat.Prime 2833) := ⟨by norm_num⟩
    exact Aux.no_solution 2833 117 u s (by norm_num) (by norm_num) (by norm_num) hdvd
  · haveI : Fact (Nat.Prime 49477) := ⟨by norm_num⟩
    exact Aux.no_solution 49477 123 u s (by norm_num) (by norm_num) (by norm_num) hdvd
  · haveI : Fact (Nat.Prime 7327657) := ⟨by norm_num⟩
    exact Aux.no_solution 7327657 133 u s (by norm_num) (by norm_num) (by norm_num) hdvd
  · haveI : Fact (Nat.Prime 228479) := ⟨by norm_num⟩
    exact Aux.no_solution 228479 141 u s (by norm_num) (by norm_num) (by norm_num) hdvd
