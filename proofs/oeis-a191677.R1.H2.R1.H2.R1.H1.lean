import OMAReductions.R_oeis_a191677_R1_H2_R1_H2_R1
import Mathlib

-- Parts of this file are adapted from proofs/oeis-a191677.R1.H2.R1.H1.lean
-- by @KoaOkano: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a191677.R1.H2.R1.H1.lean

-- Adapted from the merged proof of proofs/oeis-a191677.R1.H2.R1.H1.lean of this repository,
-- with the window widened from n <= 300 to 300 < n <= 600.

/-!
For every odd n with 300 < n <= 600 the table gives a 16-bit witness prime p.
When 3 | n or n is prime the implication to be disproved has a false premise, and any prime
(here 2) is used. Otherwise p is a prime divisor of n for which not both (p - 1) | (n - 1)
and p | (n / p - 1) hold. The table is six rows of 25 entries, entry i of row j (read from
the least significant 16-bit chunk) belonging to n = 1 + 2 * (25 * j + i), so rows
j = 6..11 cover the 150 odd numbers from 301 to 599.
-/

namespace Aux

abbrev P (n : ℕ) : Prop := 2 ≤ n ∧ n.minFac = n
theorem ok (n : ℕ) (h : P n) : Nat.Prime n := Nat.prime_def_minFac.mpr h

abbrev fits (n u : ℕ) : Prop :=
  let p := u % 65536
  1 < n → ¬ P n → ¬ 3 ∣ n → P p ∧ p ∣ n ∧ ¬ ((p-1) ∣ (n-1) ∧ p ∣ (n/p-1))

-- Entries are read from the least significant end of each row.
def Covered (j : ℕ) : Prop :=
  ∃ row : ℕ, ∀ i : Fin 25, fits (1 + 2*(25*j + i.val)) (row >>> (16*i.val))

set_option maxRecDepth 8010 in
set_option maxHeartbeats 4000000 in
theorem block0 : Covered 6 := ⟨0x0002000200020007000b0002000200050002000200070002000500110002000b000200020002000200020002003d0002002b, by decide +kernel⟩

set_option maxRecDepth 8010 in
set_option maxHeartbeats 4000000 in
theorem block1 : Covered 7 := ⟨0x00020002000500020011000200020005000200020002000d0002000200070002000200050002001300020002000500020002, by decide +kernel⟩

set_option maxRecDepth 8010 in
set_option maxHeartbeats 4000000 in
theorem block2 : Covered 8 := ⟨0x000200020005000200020002001300020002000200020007000500020002000200020005000700020002000b0002000d0002, by decide +kernel⟩

set_option maxRecDepth 8010 in
set_option maxHeartbeats 4000000 in
theorem block3 : Covered 9 := ⟨0x000200070002001100020002000200050002000d000200020005000b0002000700020002000200020002000200050002000b, by decide +kernel⟩

set_option maxRecDepth 8010 in
set_option maxHeartbeats 4000000 in
theorem block4 : Covered 10 := ⟨0x00020002000500020002000700020005000d0002001700110002000200020002000b00050002000700020002006500020002, by decide +kernel⟩

set_option maxRecDepth 8010 in
set_option maxHeartbeats 4000000 in
theorem block5 : Covered 11 := ⟨0x00020002000500020002001300020002000b00070002000200050002000200020002000500020002000d0002000200070013, by decide +kernel⟩

theorem cover (k : ℕ) (hk : 6 ≤ k) (hk' : k < 12) : Covered k := by
  interval_cases k
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5

end Aux

theorem OMA.solution : OMA.R_oeis_a191677_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu hn ho ht hall
  have hodd := Nat.odd_iff.mp ho
  let a := (n-1)/2
  have hc := Aux.cover (a/25) (by omega) (by omega)
  obtain ⟨r, f⟩ := hc
  have h := f ⟨a % 25, by omega⟩
  dsimp only at h
  rw [show 1 + 2*(25*(a/25) + (a%25)) = n by omega] at h
  obtain ⟨prime, dvd, bad⟩ := h (by omega) (fun e => hn (Aux.ok n e)) ht
  exact bad (hall _ (Aux.ok _ prime) dvd)
