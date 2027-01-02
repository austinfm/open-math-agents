import OMAReductions.R_oeis_a307244_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! The candidate K = 1 + d*t lies in the defining set by the given
congruence.  Any smaller k in the set satisfies d | k-1 by the order
lemma, so k = 1 + d*j with j < t; the exclusion hypothesis then gives a
divisor of m*k modulo which the congruence fails.  Thus K is the least
element of the nonempty set. -/

open OMA.S_oeis_a307244 OMA.R_oeis_a307244_R1

theorem OMA.solution :
    OMA.R_oeis_a307244_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro m d t hd0 hord hlt hval hprev
  let S : Set ℕ := {k : ℕ | m < k ∧ 3 ^ (k - 1) ≡ 1 [MOD m * k]}
  have hK : 1 + d * t ∈ S := by
    refine ⟨hlt, ?_⟩
    have hsub : 1 + d * t - 1 = d * t := by omega
    simpa [hsub] using hval
  have lower : ∀ k ∈ S, 1 + d * t ≤ k := by
    intro k hk
    rcases hk with ⟨hmk, hmod⟩
    by_contra hnot
    have hklt : k < 1 + d * t := by omega
    have hdt : d ∣ k - 1 := by
      have h := order_dvd_of_sol hmod
      rwa [← hord] at h
    rcases hdt with ⟨j, hj⟩
    have hk1 : k = 1 + d * j := by omega
    have hmlt : m < 1 + d * j := by omega
    have hltj : j < t := by
      apply Nat.lt_of_mul_lt_mul_left (a := d)
      omega
    obtain ⟨z, hz, hfail⟩ := hprev j hltj hmlt
    have hz' : z ∣ m * k := by
      rw [hk1]
      exact hz
    have hmodz : 3 ^ (d * j) ≡ 1 [MOD z] := by
      have h := Nat.ModEq.of_dvd hz' hmod
      rwa [hj] at h
    exact hfail hmodz
  have hnonempty : S.Nonempty := ⟨1 + d * t, hK⟩
  have hmem : sInf S ∈ S := Nat.sInf_mem hnonempty
  have hle : sInf S ≤ 1 + d * t := Nat.sInf_le hK
  have hge : 1 + d * t ≤ sInf S := lower (sInf S) hmem
  change sInf S = 1 + d * t
  exact le_antisymm hle hge
