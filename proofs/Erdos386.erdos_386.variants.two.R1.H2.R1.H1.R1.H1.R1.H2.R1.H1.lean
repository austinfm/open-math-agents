import OMAReductions.R_Erdos386_erdos_386_variants_two_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-!
For every `B` with `300 < B <= 600` the single triple `n = 715`, `a = 3`, `b = 17` works:
`715.choose 2 = 255255 = 3 * 5 * 7 * 11 * 13 * 17` is squarefree, its prime divisors are exactly
the primes between 3 and 17, so `a <= p <= b`, and the product of the primes in `[3, 17]` is
`255255 < 3 * 255255`.
-/

namespace Aux

theorem sqfree_prod_list : ∀ (L : List Nat), (∀ p ∈ L, p.Prime) → L.Nodup → Squarefree L.prod
  | [], _, _ => by simp
  | p :: t, h, hnd => by
    have hp : p.Prime := h p (by simp)
    have ht : ∀ q ∈ t, q.Prime := fun q hq => h q (by simp [hq])
    have hpn : p ∉ t := (List.nodup_cons.mp hnd).1
    have hnd' : t.Nodup := (List.nodup_cons.mp hnd).2
    rw [List.prod_cons, squarefree_mul_iff]
    refine ⟨?_, hp.squarefree, sqfree_prod_list t ht hnd'⟩
    rw [hp.isRelPrime_iff_not_dvd]
    intro hd
    obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff hp.prime).1 hd
    have hap : p = a := (Nat.prime_dvd_prime_iff_eq hp (ht a ha)).1 hpa
    exact hpn (hap ▸ ha)

end Aux

theorem OMA.solution : OMA.R_Erdos386_erdos_386_variants_two_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro B h300 h600
  refine ⟨715, 3, 17, by omega, ?_, ?_, ?_⟩
  · have hc : Nat.choose 715 2 = [3, 5, 7, 11, 13, 17].prod := by decide +kernel
    have hnd : [3, 5, 7, 11, 13, 17].Nodup := by decide +kernel
    have hp : ∀ p ∈ [3, 5, 7, 11, 13, 17], p.Prime := by
      intro p hp'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    rw [hc]
    exact Aux.sqfree_prod_list _ hp hnd
  · intro p hpp hd
    have hc : Nat.choose 715 2 = [3, 5, 7, 11, 13, 17].prod := by decide +kernel
    rw [hc] at hd
    have hp : ∀ q ∈ [3, 5, 7, 11, 13, 17], q.Prime := by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_prod_iff hpp.prime).1 hd
    have hpq' : p = q := (Nat.prime_dvd_prime_iff_eq hpp (hp q hq)).1 hpq
    rw [hpq']
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have hP : (∏ p ∈ (Finset.Icc 3 17).filter Nat.Prime, p) = 255255 := by decide +kernel
    have hc : Nat.choose 715 2 = 255255 := by decide +kernel
    rw [hP, hc]
    norm_num
