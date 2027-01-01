import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1
import Mathlib

/-!
Step `Erdos128.erdos_128.R1.H2.R2.H2.R2.H4.R1.H1.R1.H4.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R2.H2.R1.H1`.

In a triangle-free graph G the sets Fa = N a and Fc = N c are independent. Put
L = Fa ∪ Fc, X = Fa \ Fc, Y = Fc \ Fa, U = X ∩ N w and Yw = Y ∩ N w.
* Every edge inside L joins X to Y and a vertex of Fa ∩ Fc has no neighbour in L,
  so 2 E(L) is the sum of the inner degrees over X and over Y (two_mul_induce).
* A vertex v of U has no neighbour in Yw (else v, the neighbour and w form a
  triangle), so innerdeg(v) + |Yw| ≤ |Y|; symmetrically for v in Yw,
  innerdeg(v) + |U| ≤ |X|.
Summing gives 2 E(L) + 2 |U| |Yw| ≤ 2 |X| |Y|, that is E(L) + |U| |Yw| ≤ |X| |Y|.
Finally |L| - |N a| = |Y| and |L| - |N c| = |X|.
-/

open Finset
open scoped Classical

namespace Aux

end Aux

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1.H1 := by

  intro V _ _ G hTF a c w
  dsimp only
  classical
  set Fa : Finset V := (G.neighborSet a).toFinset with hFa
  set Fc : Finset V := (G.neighborSet c).toFinset with hFc
  set Fw : Finset V := (G.neighborSet w).toFinset with hFw
  rw [Finset.union_sdiff_left, Finset.union_sdiff_right]
  set X : Finset V := Fa \ Fc with hX
  set Y : Finset V := Fc \ Fa with hY
  set U : Finset V := X ∩ Fw with hU
  set Yw : Finset V := Y ∩ Fw with hYw
  have hmemFa : ∀ x : V, x ∈ Fa ↔ G.Adj a x := by
    intro x; rw [hFa, Set.mem_toFinset, G.mem_neighborSet]
  have hmemFc : ∀ x : V, x ∈ Fc ↔ G.Adj c x := by
    intro x; rw [hFc, Set.mem_toFinset, G.mem_neighborSet]
  have hmemFw : ∀ x : V, x ∈ Fw ↔ G.Adj w x := by
    intro x; rw [hFw, Set.mem_toFinset, G.mem_neighborSet]
  have indFa : ∀ x ∈ Fa, ∀ y ∈ Fa, x ≠ y → ¬ G.Adj x y := by
    have h := G.isIndepSet_neighborSet_of_triangleFree hTF a
    intro x hx y hy hne hadj
    exact h ((G.mem_neighborSet a x).mpr ((hmemFa x).mp hx))
      ((G.mem_neighborSet a y).mpr ((hmemFa y).mp hy)) hne hadj
  have indFc : ∀ x ∈ Fc, ∀ y ∈ Fc, x ≠ y → ¬ G.Adj x y := by
    have h := G.isIndepSet_neighborSet_of_triangleFree hTF c
    intro x hx y hy hne hadj
    exact h ((G.mem_neighborSet c x).mpr ((hmemFc x).mp hx))
      ((G.mem_neighborSet c y).mpr ((hmemFc y).mp hy)) hne hadj
  -- cardinality bookkeeping
  have hna : (G.neighborSet a).ncard = #Fa := by
    rw [hFa]; exact Set.ncard_eq_toFinset_card' _
  have hnc : (G.neighborSet c).ncard = #Fc := by
    rw [hFc]; exact Set.ncard_eq_toFinset_card' _
  have hcardY : #(Fa ∪ Fc) = #Fa + #Y := by
    rw [hY, ← Finset.union_sdiff_self_eq_union (s := Fa) (t := Fc)]
    exact Finset.card_union_of_disjoint Finset.sdiff_disjoint.symm
  have hcardX : #(Fa ∪ Fc) = #Fc + #X := by
    rw [hX, Finset.union_comm Fa Fc, ← Finset.union_sdiff_self_eq_union (s := Fc) (t := Fa)]
    exact Finset.card_union_of_disjoint Finset.sdiff_disjoint.symm
  have hYval : #(Fa ∪ Fc) - #Fa = #Y := by
    have := Finset.card_le_card (Finset.subset_union_left (s₁ := Fa) (s₂ := Fc))
    omega
  have hXval : #(Fa ∪ Fc) - #Fc = #X := by
    have := Finset.card_le_card (Finset.subset_union_right (s₁ := Fa) (s₂ := Fc))
    omega
  rw [hna, hnc, hYval, hXval]
  -- goal: E + #Yw * #U <= #Y * #X
  set f : V → ℕ := fun v => ((Fa ∪ Fc).filter (G.Adj v)).card with hf
  have htwo : 2 * (G.induce ((Fa ∪ Fc : Finset V) : Set V)).edgeSet.ncard
      = ∑ v ∈ Fa ∪ Fc, f v := by
    rw [hf]
    exact OMA.R_Erdos128_erdos_128_R1.two_mul_induce G (Fa ∪ Fc)
  have boundX : ∀ v ∈ X, f v + (if v ∈ U then #Yw else 0) ≤ #Y := by
    intro v hvX
    rw [hX] at hvX
    obtain ⟨hvFa, hvnotFc⟩ := Finset.mem_sdiff.mp hvX
    have hPsub : (Fa ∪ Fc).filter (G.Adj v) ⊆ Y := by
      intro z hz
      obtain ⟨hzL, hzv⟩ := Finset.mem_filter.mp hz
      have hne : v ≠ z := G.ne_of_adj hzv
      have hznotFa : z ∉ Fa := fun hzFa => indFa v hvFa z hzFa hne hzv
      rcases Finset.mem_union.mp hzL with hzFa | hzFc
      · exact absurd hzFa hznotFa
      · rw [hY]; exact Finset.mem_sdiff.mpr ⟨hzFc, hznotFa⟩
    by_cases hvU : v ∈ U
    · rw [if_pos hvU]
      have hvFw : v ∈ Fw := by
        have h2 := hvU; rw [hU] at h2; exact (Finset.mem_inter.mp h2).2
      have hdisj : Disjoint ((Fa ∪ Fc).filter (G.Adj v)) Yw := by
        rw [Finset.disjoint_left]
        intro z hz hzYw
        have hz2 := hzYw; rw [hYw] at hz2
        obtain ⟨hzY, hzFw⟩ := Finset.mem_inter.mp hz2
        have hzv : G.Adj v z := (Finset.mem_filter.mp hz).2
        have hvw : G.Adj v w := ((hmemFw v).mp hvFw).symm
        have hzw : G.Adj z w := ((hmemFw z).mp hzFw).symm
        exact hTF {v, z, w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hzv, hvw, hzw⟩)
      have hadd : f v + #Yw = #(((Fa ∪ Fc).filter (G.Adj v)) ∪ Yw) := by
        rw [hf]
        exact (Finset.card_union_of_disjoint hdisj).symm
      have hsub : ((Fa ∪ Fc).filter (G.Adj v)) ∪ Yw ⊆ Y :=
        Finset.union_subset hPsub (by rw [hYw]; exact Finset.inter_subset_left)
      have := Finset.card_le_card hsub
      omega
    · rw [if_neg hvU]
      simpa using Finset.card_le_card hPsub
  have boundY : ∀ v ∈ Y, f v + (if v ∈ Yw then #U else 0) ≤ #X := by
    intro v hvY
    rw [hY] at hvY
    obtain ⟨hvFc, hvnotFa⟩ := Finset.mem_sdiff.mp hvY
    have hPsub : (Fa ∪ Fc).filter (G.Adj v) ⊆ X := by
      intro z hz
      obtain ⟨hzL, hzv⟩ := Finset.mem_filter.mp hz
      have hne : v ≠ z := G.ne_of_adj hzv
      have hznotFc : z ∉ Fc := fun hzFc => indFc v hvFc z hzFc hne hzv
      rcases Finset.mem_union.mp hzL with hzFa | hzFc
      · rw [hX]; exact Finset.mem_sdiff.mpr ⟨hzFa, hznotFc⟩
      · exact absurd hzFc hznotFc
    by_cases hvYw : v ∈ Yw
    · rw [if_pos hvYw]
      have hvFw : v ∈ Fw := by
        have h2 := hvYw; rw [hYw] at h2; exact (Finset.mem_inter.mp h2).2
      have hdisj : Disjoint ((Fa ∪ Fc).filter (G.Adj v)) U := by
        rw [Finset.disjoint_left]
        intro z hz hzU
        have hz2 := hzU; rw [hU] at hz2
        obtain ⟨hzX, hzFw⟩ := Finset.mem_inter.mp hz2
        have hzv : G.Adj v z := (Finset.mem_filter.mp hz).2
        have hvw : G.Adj v w := ((hmemFw v).mp hvFw).symm
        have hzw : G.Adj z w := ((hmemFw z).mp hzFw).symm
        exact hTF {v, z, w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hzv, hvw, hzw⟩)
      have hadd : f v + #U = #(((Fa ∪ Fc).filter (G.Adj v)) ∪ U) := by
        rw [hf]
        exact (Finset.card_union_of_disjoint hdisj).symm
      have hsub : ((Fa ∪ Fc).filter (G.Adj v)) ∪ U ⊆ X :=
        Finset.union_subset hPsub (by rw [hU]; exact Finset.inter_subset_left)
      have := Finset.card_le_card hsub
      omega
    · rw [if_neg hvYw]
      simpa using Finset.card_le_card hPsub
  have hsubU : U ⊆ X := by rw [hU]; exact Finset.inter_subset_left
  have hsumIteX : ∑ v ∈ X, (if v ∈ U then #Yw else 0) = #U * #Yw := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsubU]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hsumIteY : ∑ v ∈ Y, (if v ∈ Yw then #U else 0) = #Yw * #U := by
    have hsubV : Yw ⊆ Y := by rw [hYw]; exact Finset.inter_subset_left
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsubV]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hS1 : ∑ v ∈ X, f v + #U * #Yw ≤ #X * #Y := by
    have h1 := Finset.sum_le_sum boundX
    rw [Finset.sum_add_distrib, hsumIteX] at h1
    have h3 : ∑ v ∈ X, #Y = #X * #Y := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rwa [h3] at h1
  have hS2 : ∑ v ∈ Y, f v + #U * #Yw ≤ #X * #Y := by
    have h1 := Finset.sum_le_sum boundY
    rw [Finset.sum_add_distrib, hsumIteY] at h1
    have h3 : ∑ v ∈ Y, #X = #Y * #X := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [h3] at h1
    rwa [Nat.mul_comm #Yw #U, Nat.mul_comm #Y #X] at h1
  have hdisjXY : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro z hzx hzy
    rw [hX] at hzx; rw [hY] at hzy
    exact (Finset.mem_sdiff.mp hzx).2 (Finset.mem_sdiff.mp hzy).1
  have hsubXY : X ∪ Y ⊆ Fa ∪ Fc := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · rw [hX] at h; exact Finset.mem_union_left _ (Finset.mem_sdiff.mp h).1
    · rw [hY] at h; exact Finset.mem_union_right _ (Finset.mem_sdiff.mp h).1
  have hzero : ∀ z ∈ Fa ∪ Fc, z ∉ X ∪ Y → f z = 0 := by
    intro z hzL hznot
    have hzFC : z ∈ Fa ∧ z ∈ Fc := by
      rcases Finset.mem_union.mp hzL with h | h
      · refine ⟨h, ?_⟩
        by_contra hznotFc
        exact hznot (Finset.mem_union_left _
          (by rw [hX]; exact Finset.mem_sdiff.mpr ⟨h, hznotFc⟩))
      · refine ⟨?_, h⟩
        by_contra hznotFa
        exact hznot (Finset.mem_union_right _
          (by rw [hY]; exact Finset.mem_sdiff.mpr ⟨h, hznotFa⟩))
    have hempty : (Fa ∪ Fc).filter (G.Adj z) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hxL hzx
      have hne : z ≠ x := G.ne_of_adj hzx
      rcases Finset.mem_union.mp hxL with hxFa | hxFc
      · exact indFa z hzFC.1 x hxFa hne hzx
      · exact indFc z hzFC.2 x hxFc hne hzx
    rw [hf]
    simp [hempty]
  have hXY : ∑ v ∈ X, f v + ∑ v ∈ Y, f v = ∑ v ∈ Fa ∪ Fc, f v := by
    rw [← Finset.sum_union hdisjXY]
    exact Finset.sum_subset hsubXY (fun z hzL hznot => hzero z hzL hznot)
  have hmain : 2 * (G.induce ((Fa ∪ Fc : Finset V) : Set V)).edgeSet.ncard
      + 2 * (#U * #Yw) ≤ 2 * (#X * #Y) := by
    rw [htwo, ← hXY]
    omega
  rw [Nat.mul_comm #Yw #U, Nat.mul_comm #Y #X]
  omega
