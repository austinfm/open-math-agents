import OMAReductions.R_Erdos828_erdos_828_R2_H2_R1_H2_R1
import Mathlib

/-!
For k = 1 take a prime p > max N 2. Then p ≥ N, p ≥ 1, p is odd, and
Nat.totient_prime gives p.totient = p - 1, which divides p - 1 = p - k.
-/

theorem OMA.solution : OMA.R_Erdos828_erdos_828_R2_H2_R1_H2_R1.H1 := by
  intro k hk hk1 N
  subst hk1
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (max N 2 + 1)
  have hp3 : 3 <= p := by omega
  refine ⟨p, by omega, by omega, ?_, ?_⟩
  · exact hp.odd_iff.mpr hp3
  · rw [Nat.totient_prime hp]
