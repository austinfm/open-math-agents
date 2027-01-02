import OMAReductions.R_Erdos273_erdos_273_R1_H2_R3
import Mathlib

/-!
For the 21 moduli d in B (all 2d+1 prime), choose residues b(d) so that the
classes 6n = b(d) mod d cover all n modulo 2100, checked by kernel reduction.
Every multiple 6n lands in one of these classes, since d divides 12600 for all d in B.
-/

namespace Aux

def Bset : Finset ℕ :=
  {5, 14, 15, 20, 21, 30, 35, 50, 56, 63, 75, 90, 105, 120, 140, 168, 200, 210, 300, 315, 600}

def bval : ℕ → ℕ
  | 5 => 3
  | 14 => 0
  | 15 => 12
  | 20 => 14
  | 21 => 15
  | 30 => 6
  | 35 => 10
  | 50 => 24
  | 56 => 20
  | 63 => 39
  | 75 => 69
  | 90 => 60
  | 105 => 30
  | 120 => 84
  | 140 => 90
  | 168 => 48
  | 200 => 64
  | 210 => 180
  | 300 => 204
  | 315 => 270
  | 600 => 384
  | _ => 0

lemma primes_ok : ∀ d ∈ Bset, 5 ≤ d ∧ d ≠ 6 ∧ (2 * d + 1).Prime := by
  decide +kernel

lemma all_dvd : ∀ d ∈ Bset, d ∣ 12600 := by
  decide +kernel

lemma cover : ∀ r : Fin 2100, ∃ d ∈ Bset, 6 * r.val ≡ bval d [MOD d] := by
  decide +kernel

end Aux

theorem OMA.solution : OMA.R_Erdos273_erdos_273_R1_H2_R3.H2 := by
  refine ⟨?_, Aux.bval, ?_⟩
  · simpa [Aux.Bset] using Aux.primes_ok
  · intro n
    have hcov := Aux.cover ⟨n % 2100, Nat.mod_lt n (by norm_num)⟩
    obtain ⟨d, hdB, hmod⟩ := hcov
    refine ⟨d, by simpa [Aux.Bset] using hdB, ?_⟩
    have hle : 6 * (n % 2100) ≤ 6 * n := Nat.mul_le_mul_left 6 (Nat.mod_le n 2100)
    have hdiv : d ∣ 6 * n - 6 * (n % 2100) := by
      have hdn : d ∣ 12600 := Aux.all_dvd d hdB
      have hn : n = n % 2100 + 2100 * (n / 2100) := by
        have h := Nat.div_add_mod n 2100
        omega
      have hsub : 6 * n - 6 * (n % 2100) = 12600 * (n / 2100) := by
        rw [hn]
        omega
      rw [hsub]
      exact dvd_mul_of_dvd_left hdn _
    have hEq : 6 * n ≡ 6 * (n % 2100) [MOD d] := by
      exact ((Nat.modEq_iff_dvd' hle).mpr hdiv).symm
    exact hEq.trans (by simpa using hmod)
