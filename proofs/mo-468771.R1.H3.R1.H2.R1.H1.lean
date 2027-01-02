import OMAReductions.R_mo_468771_R1_H3_R1_H2_R1

/-!
For n with 300 < n <= 600 and n % 36 = 35, n is one of 323, 359, 395, 431,
467, 503, 539, 575. Each of these is not powerful because it has a prime
divisor whose square does not divide it: 17, 359, 5, 431, 467, 503, 11 and 23
respectively (their squares are 289, 128881, 25, 185761, 218089, 253009, 121,
529). Hence n, n+1, n+2 are never all powerful.
-/

open OMA.S_mo_468771

namespace Aux

private theorem not_powerful_of {m p : ℕ} (hp : p.Prime) (hd : p ∣ m)
    (hnd : ¬ (p ^ 2 ∣ m)) : ¬ Powerful m :=
  fun h => hnd (h.2 p hp hd)

end Aux

theorem OMA.solution : OMA.R_mo_468771_R1_H3_R1_H2_R1.H1 := by
  intro n hlo hhi hmod h
  have hcases : n = 323 ∨ n = 359 ∨ n = 395 ∨ n = 431 ∨ n = 467 ∨ n = 503 ∨
      n = 539 ∨ n = 575 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Aux.not_powerful_of (p := 17) (by norm_num) (by norm_num) (by norm_num) h.1
  · exact Aux.not_powerful_of (p := 359) (by norm_num) (dvd_refl 359) (by norm_num) h.1
  · exact Aux.not_powerful_of (p := 5) (by norm_num) (by norm_num) (by norm_num) h.1
  · exact Aux.not_powerful_of (p := 431) (by norm_num) (dvd_refl 431) (by norm_num) h.1
  · exact Aux.not_powerful_of (p := 467) (by norm_num) (dvd_refl 467) (by norm_num) h.1
  · exact Aux.not_powerful_of (p := 503) (by norm_num) (dvd_refl 503) (by norm_num) h.1
  · exact Aux.not_powerful_of (p := 11) (by norm_num) (by norm_num) (by norm_num) h.1
  · exact Aux.not_powerful_of (p := 23) (by norm_num) (by norm_num) (by norm_num) h.1
