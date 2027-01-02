import OMAReductions.R_mo_357848_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Parts of this file are adapted from proofs/mo-357848.R1.H1.R1.H1.R1.H2.R1.H2.lean
-- by @ordinarybob: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-357848.R1.H1.R1.H1.R1.H2.R1.H2.lean

/-!
A rational sum of cubes `x^3 + y^3 = 6p` gives the rational point
`X = 3(x^2-xy+y^2)`, `Y = (9/2)(x^2-xy+y^2)(x-y)` on `Y^2 + 243p^2 = X^3`
with `X > 0`. Writing `X, Y` over the common denominator `c^2, c^3` yields a
coprime numerator `a` with `b^2 + 243p^2c^6 = a^3`. That equation with
`gcd(a,c)=1` and `p ≥ 5` prime forces `a` odd (mod 8) and `3 ∤ a` (3-adic
valuation), and then `a` is a nonzero square mod 3, so `a % 6 = 1`.
-/

open OMA.S_mo_357848 (Rep)

namespace Aux

lemma curve (p : ℕ) (hp : 5 ≤ p) (rep : Rep 1 1 (6*p)) :
    ∃ X Y : ℚ, 0 < X ∧ Y^2 + 243 * (p : ℚ)^2 = X^3 := by
  obtain ⟨x,y,e⟩ := rep
  push_cast at e
  rw [one_mul,one_mul] at e
  have h : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  let z := x^2 - x*y + y^2
  have pos : 0 < z := by
    by_contra! bad
    unfold z at bad
    have hx : x = 0 := by nlinarith [sq_nonneg (x-y), sq_nonneg x, sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg (x-y), sq_nonneg x, sq_nonneg y]
    rw [hx,hy] at e
    linarith
  refine ⟨3*z,9/2*z*(x-y),by positivity, ?_⟩
  unfold z
  linear_combination 27/4 * (6*p + (x^3+y^3)) * e

lemma integral_form (p : ℕ) (X Y : ℚ)
    (e : Y^2 + 243 * (p : ℚ)^2 = X^3) :
    ∃ a b c : ℕ, 0 < c ∧ a.Coprime c ∧ b^2 + 243*p^2*c^6 = a^3 := by
  have d := congrArg Rat.den e
  rw [show 243*(p:ℚ)^2 = ((243*p^2 : ℕ) : ℚ) by push_cast; ring,
    Rat.add_natCast_den, Rat.den_pow, Rat.den_pow] at d
  have dv : X.den ∣ Y.den := by
    apply (Nat.pow_dvd_pow_iff (n := 2) (by decide)).mp
    rw [d]
    exact pow_dvd_pow _ (by decide)
  obtain ⟨c,hc⟩ := dv
  have hc2 : X.den = c^2 := by
    rw [hc, mul_pow, show X.den^3 = X.den^2*X.den by ring] at d
    exact (Nat.eq_of_mul_eq_mul_left (pow_pos X.den_pos 2) d).symm
  have hc3 : Y.den = c^3 := by rw [hc,hc2]; ring
  have cp : 0 < c := by
    have h := X.den_pos
    rw [hc2] at h
    exact Nat.pos_of_ne_zero fun he => by simp [he] at h
  have co := X.reduced
  rw [hc2, sq, Nat.coprime_mul_iff_right] at co
  refine ⟨X.num.natAbs,Y.num.natAbs,c,cp,co.1,?_⟩
  have eq : Y.num^2 + 243*(p:ℤ)^2*c^6 = X.num^3 := by
    have ex : (X.num : ℚ) = X*(c:ℚ)^2 := by
      rw [← Nat.cast_pow, ← hc2]
      exact (div_eq_iff (by exact_mod_cast X.den_ne_zero : (X.den:ℚ) ≠ 0)).mp X.num_div_den
    have ey : (Y.num : ℚ) = Y*(c:ℚ)^3 := by
      rw [← Nat.cast_pow, ← hc3]
      exact (div_eq_iff (by exact_mod_cast Y.den_ne_zero : (Y.den:ℚ) ≠ 0)).mp Y.num_div_den
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [ex,ey]
    linear_combination (c:ℚ)^6 * e
  have h := congrArg Int.natAbs eq
  rw [Int.natAbs_add_of_nonneg (by positivity) (by positivity)] at h
  simpa [Int.natAbs_mul, Int.natAbs_pow] using h

lemma residue (p a b c : ℕ) (hp : p.Prime) (hl : 5 ≤ p)
    (co : a.Coprime c) (e : b^2 + 243*p^2*c^6 = a^3) : a % 6 = 1 := by
  have odd : ¬ 2 ∣ a := by
    intro ha
    have hpo : ¬ 2 ∣ p := fun h => (by omega : p ≠ 2) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
    have hco : ¬ 2 ∣ c := by
      intro h
      have hm := Nat.dvd_gcd ha h
      rw [co.gcd_eq_one] at hm
      omega
    have h8 (x : ℕ) (h : ¬ 2 ∣ x) : x^2 % 8 = 1 := by
      rw [Nat.pow_mod]
      have hu : x%8 = 1 ∨ x%8 = 3 ∨ x%8 = 5 ∨ x%8 = 7 := by omega
      rcases hu with h | h | h | h <;> rw [h]
    have hb : b^2%8 ≠ 5 := by
      rw [Nat.pow_mod]
      have : b%8 < 8 := Nat.mod_lt _ (by decide)
      interval_cases b%8 <;> decide
    have hm := congrArg (· % 8) e
    have eq : c^6 % 8 = 1 := by
      rw [show c^6 = (c^2)^3 by ring, Nat.pow_mod, h8 c hco]
    have hu : a^3%8=0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow_of_dvd ha 3)
    rw [hu, Nat.add_mod, Nat.mul_mod, Nat.mul_mod 243, h8 p hpo, eq] at hm
    omega
  have ns : ¬ 3 ∣ a := by
    rintro ⟨u,rfl⟩
    have h3 := Nat.prime_three
    rw [mul_assoc 243, mul_pow] at e
    have hb := h3.dvd_of_dvd_pow (show 3 ∣ b^2 by omega)
    obtain ⟨v,rfl⟩ := hb
    rw [mul_pow] at e
    have hv := h3.dvd_of_dvd_pow (show 3 ∣ v^2 by omega)
    obtain ⟨w,rfl⟩ := hv
    rw [mul_pow] at e
    have hu := h3.dvd_of_dvd_pow (show 3 ∣ u^3 by omega)
    obtain ⟨z,rfl⟩ := hu
    rw [mul_pow] at e
    have hw := h3.dvd_of_dvd_pow (show 3 ∣ w^2 by omega)
    obtain ⟨k,rfl⟩ := hw
    rw [mul_pow] at e
    have hd : 3 ∣ p^2*c^6 := by
      omega
    rcases h3.dvd_mul.mp hd with h|h
    · have := (Nat.prime_dvd_prime_iff_eq h3 hp).mp (h3.dvd_of_dvd_pow h)
      omega
    · have tm := Nat.dvd_gcd (show 3 ∣ 3*(3*z) by simp) (h3.dvd_of_dvd_pow h)
      rw [co.gcd_eq_one] at tm
      omega
  have hm := congrArg (· % 3) e
  rw [Nat.add_mod, Nat.pow_mod b, Nat.mul_mod, Nat.mul_mod 243, Nat.pow_mod a] at hm
  have h1 : a%3 = 1 ∨ a%3 = 2 := by omega
  have h2 : b%3 = 0 ∨ b%3 = 1 ∨ b%3 = 2 := by omega
  rcases h1 with ha|ha
  · omega
  · rcases h2 with hb|hb|hb <;> rw [ha,hb] at hm <;> norm_num at hm

end Aux

theorem OMA.solution : OMA.R_mo_357848_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro p hp hl rep
  obtain ⟨X,Y,_,eq⟩ := Aux.curve p hl rep
  obtain ⟨a,b,c,hc,co,he⟩ := Aux.integral_form p X Y eq
  have ra := Aux.residue p a b c hp hl co he
  exact ⟨a,b,c,hc,co,ra,he⟩
