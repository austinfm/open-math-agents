import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Here n ≤ 2408 < 131072, so n % 131072 = n and n / 131072 = 0; the listed residues
leave only n = 2043, 2047, 2287.  For n = 2043 the bit of the mask at index 0 is
false, so the bit-test hypothesis fails.  For n = 2047 and n = 2287 the iterates
collatz^[94] 2047 = 1067 and collatz^[81] 2287 = 1256 are smaller than n.
-/

namespace Aux

def resList : List ℕ := [2043, 2047, 2287, 2527, 2535, 2543, 2559, 2811, 2815, 3055, 3071, 3311, 3323, 3327, 3567, 3583, 3823, 3839]

lemma findIdx_2043 : resList.findIdx (· == 2043 % 131072) * 128 + 2043 / 131072 % 128 = 0 := by
  decide +kernel

lemma mask_bit0 : 0xff7fffffff7df7ff7fffff7fff6ffffffaee3effeebe7ca7fe6ffebe7eee7ebf200202802200228202000282228002029faffebb8fbffbaf9f29ff9bffaf9fbb0080880080a0088008a0808000a088a07ff5dc7dffdd7cf94ffcdffd7cfddcfd03aa23eb1b6a232b1aa9234a3ba21b6bfffdfffdbffffffdfffffffdf7dffdfffffefffffffefbeffefffffefffedfffac0ea88fac6da88cac6aa48d28ee886da0088008a0808000a088a00080880080df7dffdfffffdfffdbffffffdfffffff40010110010140110011410100014111ebe7ca7fe6ffebe7eee7ebffaee3effe5ffd771f7ff75f3e53ff37ff5f3f773ff7fff6fffffff7fffffff7df7ff7fffffdfffffffdf7dffdfffffdfffdbfffff22800202200202802200228202000282.testBit 0 = false := by
  decide +kernel

lemma collatz_2047 : OMA.S_oeis_a002450.collatz^[94] 2047 < 2047 := by
  decide +kernel

lemma collatz_2287 : OMA.S_oeis_a002450.collatz^[81] 2287 < 2287 := by
  decide +kernel

end Aux

theorem OMA.solution :
    OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hodd hmem hmask
  have hmod : n % 131072 = n := Nat.mod_eq_of_lt (by omega)
  have hdiv : n / 131072 = 0 := Nat.div_eq_of_lt (by omega)
  rw [hmod] at hmem
  rw [hmod, hdiv] at hmask
  have hcases : n = 2043 ∨ n = 2047 ∨ n = 2287 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    omega
  rcases hcases with rfl | rfl | rfl
  · have hidx : ([2043, 2047, 2287, 2527, 2535, 2543, 2559, 2811, 2815, 3055, 3071, 3311, 3323, 3327, 3567, 3583, 3823, 3839] : List ℕ).findIdx (· == 2043 % 131072) * 128 + 2043 / 131072 % 128 = 0 := by
      decide +kernel
    rw [hidx, Aux.mask_bit0] at hmask
    exact absurd hmask (by decide)
  · exact ⟨94, Aux.collatz_2047⟩
  · exact ⟨81, Aux.collatz_2287⟩
