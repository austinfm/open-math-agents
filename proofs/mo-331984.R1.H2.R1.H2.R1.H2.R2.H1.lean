import OMAReductions.R_mo_331984_R1_H2_R1_H2_R1_H2_R2
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Ring

/-!
Put C = phi(d) and A = d - C. Since 1 < d we have 0 < A and A + C = d. The
hypothesis (A*b+C)*(A*c+C) = A*t+d*C cancels to A*(A*b*c + C*(b+c) - t - C) = 0,
so t + C*(b-1)*(c-1) = d*b*c. For x = d*b^(i+1)*c^(j+1), coprimality of d, b and c
gives phi(x) = C * (b^i*(b-1)) * (c^j*(c-1)), and then
b^i*c^j*t + phi(x) = b^i*c^j*(t + C*(b-1)*(c-1)) = b^i*c^j*(d*b*c) = x.
-/

namespace Aux

private theorem arith_key {d C A b c t : ℕ} (hA : A + C = d) (hA0 : 0 < A)
    (hb : 1 ≤ b) (hc : 1 ≤ c)
    (h : (A*b+C)*(A*c+C) = A*t + d*C) :
    t + C*(b-1)*(c-1) = d*b*c := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  rw [show b' + 1 - 1 = b' by omega, show c' + 1 - 1 = c' by omega]
  have hh : ((A:ℤ)*(b'+1)+C)*((A:ℤ)*(c'+1)+C) = (A:ℤ)*t + (d:ℤ)*C := by exact_mod_cast h
  have hAd : (A:ℤ) + C = d := by exact_mod_cast hA
  have hAz : (A:ℤ) ≠ 0 := by exact_mod_cast hA0.ne'
  have expand : ((A:ℤ)*(b'+1)+C)*((A:ℤ)*(c'+1)+C) - ((A:ℤ)*t + (d:ℤ)*C)
      = (A:ℤ) * ((A:ℤ)*(b'+1)*(c'+1) + C*(b'+1) + C*(c'+1) - t - C) := by
    rw [← hAd]; ring
  rw [hh, sub_self] at expand
  have E : (A:ℤ)*(b'+1)*(c'+1) + C*(b'+1) + C*(c'+1) - t - C = 0 := by
    rcases mul_eq_zero.mp expand.symm with h' | h'
    · exact absurd h' hAz
    · exact h'
  have hgoal : (t:ℤ) + C*b'*c' = (d:ℤ)*(b'+1)*(c'+1) := by
    linear_combination -E + (b'+1)*(c'+1) * hAd
  exact_mod_cast hgoal

end Aux

theorem OMA.solution : OMA.R_mo_331984_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro d b c i j t hd hb hc hbc hbd hcd
  dsimp only
  intro h
  show d * b ^ (i+1) * c ^ (j+1) = b^i * c^j * t + (d * b ^ (i+1) * c ^ (j+1)).totient
  set C := d.totient with hC
  set A := d - C with hAdef
  have hAC : (A*b+C)*(A*c+C) = A*t + d*C := by
    simpa only [hC, hAdef] using h
  have hCle : C ≤ d := Nat.totient_le d
  have hClt : C < d := Nat.totient_lt d hd
  have hA0 : 0 < A := by omega
  have hA : A + C = d := by omega
  have hcop_bd : d.Coprime b := ((hb.coprime_iff_not_dvd).mpr hbd).symm
  have hcop_cd : d.Coprime c := ((hc.coprime_iff_not_dvd).mpr hcd).symm
  have hcop_bc : b.Coprime c := (Nat.coprime_primes hb hc).mpr hbc
  have h1 : d.Coprime (b ^ (i+1)) := hcop_bd.pow_right (i+1)
  have h2 : (d * b ^ (i+1)).Coprime (c ^ (j+1)) :=
    (hcop_cd.mul_left (hcop_bc.pow_left (i+1))).pow_right (j+1)
  have hphi : (d * b ^ (i+1) * c ^ (j+1)).totient
      = C * (b^i * (b-1)) * (c^j * (c-1)) := by
    rw [Nat.totient_mul h2, Nat.totient_mul h1, ← hC]
    rw [Nat.totient_prime_pow_succ hb i, Nat.totient_prime_pow_succ hc j]
  have key := Aux.arith_key hA hA0 hb.one_le hc.one_le hAC
  rw [hphi]
  calc d * b ^ (i+1) * c ^ (j+1)
      = b^i * c^j * (d*b*c) := by rw [pow_succ, pow_succ]; ring
    _ = b^i * c^j * (t + C*(b-1)*(c-1)) := by rw [key]
    _ = b^i * c^j * t + C * (b^i * (b-1)) * (c^j * (c-1)) := by ring
