import OMAReductions.R_oeis_a002450_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
Here 1204 < n ≤ 2408 < 16384, so n % 16384 = n and only n in the list, namely
1407, 1883, 2139, 2407, satisfy 1204 < n ≤ 2408. The bit test reads the bits
128 * idxOf (n % 16384) + 0, i.e. 512, 640, 768, 896 for these four; the three
bits 640, 768, 896 of the literal are zero, so n = 1407. Then collatz^[132] 1407
= 1256 < 1407, checked by the kernel.
-/

theorem OMA.solution :
    OMA.R_oeis_a002450_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hodd hmem hbit
  have hnlt : n < 16384 := by omega
  rw [Nat.mod_eq_of_lt hnlt] at hmem
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h
  · omega
  · omega
  · omega
  · omega
  · subst h
    refine ⟨132, ?_⟩
    decide +kernel
  · subst h
    exfalso
    have hidx : 128 * ([103, 359, 859, 1127, 1407, 1883, 2139, 2407, 2687, 3163, 3227, 3931] : List ℕ).idxOf (1883 % 16384) + 1883 % 2097152 / 16384 = 640 := by decide
    rw [hidx] at hbit
    exact absurd hbit (by decide +kernel)
  · subst h
    exfalso
    have hidx : 128 * ([103, 359, 859, 1127, 1407, 1883, 2139, 2407, 2687, 3163, 3227, 3931] : List ℕ).idxOf (2139 % 16384) + 2139 % 2097152 / 16384 = 768 := by decide
    rw [hidx] at hbit
    exact absurd hbit (by decide +kernel)
  · subst h
    exfalso
    have hidx : 128 * ([103, 359, 859, 1127, 1407, 1883, 2139, 2407, 2687, 3163, 3227, 3931] : List ℕ).idxOf (2407 % 16384) + 2407 % 2097152 / 16384 = 896 := by decide
    rw [hidx] at hbit
    exact absurd hbit (by decide +kernel)
  · omega
  · omega
  · omega
  · omega
