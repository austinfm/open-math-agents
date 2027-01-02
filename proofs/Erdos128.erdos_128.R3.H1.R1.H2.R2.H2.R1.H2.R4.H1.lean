import OMAReductions.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R4
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
The `G.Colorable 3` hypothesis gives three independent colour classes.  If one of them has
at least `n / 2` vertices (`n = Fintype.card V`), a subset of it of size `(n + 1) / 2` is
independent, so it spans no edges.  Otherwise, for each pair of classes we take the smaller
class and top it up to `(n + 1) / 2` vertices by the vertices of the larger class with the
fewest neighbours in the smaller one (a subset whose neighbour sum is at most the average).
Writing the class sizes as `a ≥ b ≥ c` and `h = (n + 1) / 2`, the three bounds are
`(h - b) / a · e(A, B)`, `(h - c) / a · e(A, C)`, `(h - c) / b · e(B, C)`; since `4 ∣ n`
one has `a / (h - b) + a / (h - c) + b / (h - c) ≥ 5`, so one of the three is at most
`m / 5 ≤ n ^ 2 / 50`, where `m = #G.edgeSet`.
-/

namespace Aux

open Finset

variable {V : Type _}

lemma indep_adj_false {G : SimpleGraph V} {s : Set V} (h : G.IsIndepSet s) {u v : V}
    (hu : u ∈ s) (hv : v ∈ s) (hadj : G.Adj u v) : False :=
  h hu hv hadj.ne hadj

lemma exists_subset_le_average [DecidableEq V] (k : ℕ) :
    ∀ (Y : Finset V) (f : V → ℚ), (∀ v ∈ Y, 0 ≤ f v) → k ≤ Y.card →
      ∃ K ⊆ Y, K.card = k ∧ (Y.card : ℚ) * (∑ v ∈ K, f v) ≤ (k : ℚ) * (∑ v ∈ Y, f v) := by
  induction k with
  | zero =>
    intro Y f hf hk
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | succ k ih =>
    intro Y f hf hk
    rcases Nat.eq_zero_or_pos Y.card with h0 | hpos
    · omega
    obtain ⟨v0, hv0, hmin⟩ := Finset.exists_min_image Y f (Finset.card_pos.mp hpos)
    have hcer : (Y.erase v0).card = Y.card - 1 := Finset.card_erase_of_mem hv0
    have hk' : k ≤ (Y.erase v0).card := by omega
    obtain ⟨K', hK'sub, hK'card, hK'le⟩ :=
      ih (Y.erase v0) f (fun v hv => hf v (Finset.mem_of_mem_erase hv)) hk'
    have hv0not : v0 ∉ K' := fun h => (Finset.notMem_erase v0 Y) (hK'sub h)
    refine ⟨insert v0 K', ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hv0
      · exact Finset.mem_of_mem_erase (hK'sub hx)
    · rw [Finset.card_insert_of_notMem hv0not, hK'card]
    · set m : ℚ := f v0 with hm
      set T : ℚ := ∑ v ∈ K', f v with hT
      set e : ℚ := ∑ v ∈ Y.erase v0, f v with he
      have hcast1 : ((k : ℕ) : ℚ) ≤ ((Y.erase v0).card : ℚ) := by exact_mod_cast hk'
      have hce : ((Y.erase v0).card : ℚ) = (Y.card : ℚ) - 1 := by
        rw [hcer]
        have := hpos
        push_cast [Nat.cast_sub (by omega : 1 ≤ Y.card)]
        ring
      have hinner : ((Y.card : ℚ) - 1) * T ≤ (k : ℚ) * e := by
        have h1 : ((Y.erase v0).card : ℚ) * T ≤ (k : ℚ) * e := hK'le
        rwa [hce] at h1
      have hkT : (k : ℚ) * m ≤ T := by
        have h1 : ∑ v ∈ K', f v0 ≤ ∑ v ∈ K', f v :=
          Finset.sum_le_sum (fun v hv => hmin v (Finset.mem_of_mem_erase (hK'sub hv)))
        have h2 : ∑ v ∈ K', f v0 = ((K'.card : ℕ) : ℚ) * m := by
          rw [Finset.sum_const, nsmul_eq_mul, ← hm]
        rw [h2, hK'card] at h1
        simpa [hT] using h1
      have hcarddiff : (Y.erase v0 \ K').card = (Y.erase v0).card - k := by
        rw [Finset.card_sdiff_of_subset hK'sub, hK'card]
      have hrest : T + (((Y.erase v0).card - k : ℕ) : ℚ) * m ≤ e := by
        have hun : (Y.erase v0 \ K') ∪ K' = Y.erase v0 := Finset.sdiff_union_of_subset hK'sub
        have hdisj : Disjoint (Y.erase v0 \ K') K' := Finset.disjoint_sdiff.symm
        have hsum := Finset.sum_union (f := f) hdisj
        rw [hun] at hsum
        have hle_sum : (((Y.erase v0 \ K').card : ℕ) : ℚ) * m ≤ ∑ v ∈ Y.erase v0 \ K', f v := by
          have h1 : ∑ v ∈ Y.erase v0 \ K', f v0 ≤ ∑ v ∈ Y.erase v0 \ K', f v :=
            Finset.sum_le_sum
              (fun v hv => hmin v (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hv).1))
          have h2 : ∑ v ∈ Y.erase v0 \ K', f v0 = (((Y.erase v0 \ K').card : ℕ) : ℚ) * m := by
            rw [Finset.sum_const, nsmul_eq_mul, ← hm]
          rw [h2] at h1
          exact h1
        have hrew : e = (∑ v ∈ Y.erase v0 \ K', f v) + T := by
          rw [he, ← hsum]
        have hcd : ((((Y.erase v0).card - k : ℕ)) : ℚ) = (((Y.erase v0 \ K').card : ℕ) : ℚ) := by
          rw [hcarddiff]
        rw [hcd, hrew]
        linarith
      have hyge : (k : ℚ) ≤ ((Y.card : ℚ) - 1) := by
        rw [← hce]; exact hcast1
      have hsub : ((((Y.erase v0).card - k : ℕ)) : ℚ) = ((Y.card : ℚ) - 1) - (k : ℚ) := by
        have hk1 : k ≤ (Y.erase v0).card := hk'
        rw [← hce]
        push_cast [Nat.cast_sub hk1]
        ring
      rw [hsub] at hrest
      have hcastk : ((k + 1 : ℕ) : ℚ) = (k : ℚ) + 1 := by push_cast; ring
      have hmul : (Y.card : ℚ) * (m + T) ≤ ((k + 1 : ℕ) : ℚ) * (m + e) := by
        rw [hcastk]
        have hexp : (Y.card : ℚ) * (m + T) = ((Y.card : ℚ) - 1) * T + (Y.card : ℚ) * m + T := by ring
        have hexp2 : ((k : ℚ) + 1) * (m + e) = (k : ℚ) * e + (m + e) + (k : ℚ) * m := by ring
        rw [hexp, hexp2]
        nlinarith [hinner, hrest, hkT, hyge]
      rw [Finset.sum_insert hv0not, ← hm, ← hT]
      have hYsum : ∑ v ∈ Y, f v = m + e := by
        rw [← Finset.add_sum_erase Y f hv0]
      rw [hYsum]
      exact hmul

def cross (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (X Y : Finset V) : ℕ :=
  ∑ v ∈ X, (G.neighborFinset v ∩ Y).card

lemma cross_eq_sum [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) :
    cross G X Y = ∑ v ∈ X, ∑ w ∈ Y, if G.Adj v w then 1 else 0 := by
  unfold cross
  apply Finset.sum_congr rfl
  intro v _
  have h : G.neighborFinset v ∩ Y = Y.filter (fun w => G.Adj v w) := by
    ext w
    simp [SimpleGraph.mem_neighborFinset, and_comm]
  rw [h, Finset.card_eq_sum_ones, Finset.sum_filter]

lemma cross_comm [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) : cross G X Y = cross G Y X := by
  rw [cross_eq_sum, cross_eq_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro w _
  simp [SimpleGraph.adj_comm]

lemma two_mul_ncard_induce [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ v ∈ S, (G.neighborFinset v ∩ S).card := by
  classical
  have h : (∑ x : S, (G.induce (S : Set V)).degree x) =
      2 * (G.induce (S : Set V)).edgeSet.ncard := by
    have h0 := SimpleGraph.sum_degrees_eq_twice_card_edges (G := G.induce (S : Set V))
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset] at h0
    exact h0
  rw [← h]
  rw [← Finset.sum_coe_sort S (fun v : V => (G.neighborFinset v ∩ S).card)]
  apply Finset.sum_congr rfl
  intro x _
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hgoal : #((G.induce (S : Set V)).neighborFinset x) =
      #(G.neighborFinset x.val ∩ S) := by
    apply Finset.card_bij (fun (a : ↥(S : Set V)) _ => a.val)
    · intro a ha
      rw [SimpleGraph.mem_neighborFinset] at ha
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
      exact ⟨ha, a.2⟩
    · intro a1 _ a2 _ hh
      exact Subtype.ext hh
    · intro b hb
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hb
      exact ⟨⟨b, hb.2⟩, by rw [SimpleGraph.mem_neighborFinset]; exact hb.1, rfl⟩
  exact hgoal

lemma ncard_induce_union [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X K : Finset V) (hX : G.IsIndepSet (X : Set V)) (hK : G.IsIndepSet (K : Set V))
    (hdisj : Disjoint X K) :
    (G.induce ((X ∪ K : Finset V) : Set V)).edgeSet.ncard = cross G X K := by
  classical
  have h2 := two_mul_ncard_induce G (X ∪ K)
  have hpart : ∑ v ∈ X ∪ K, (G.neighborFinset v ∩ (X ∪ K)).card =
      (∑ v ∈ X, (G.neighborFinset v ∩ K).card) + (∑ v ∈ K, (G.neighborFinset v ∩ X).card) := by
    rw [Finset.sum_union hdisj]
    congr 1
    · apply Finset.sum_congr rfl
      intro v hv
      have hno : G.neighborFinset v ∩ X = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
        exact indep_adj_false hX hv hw.2 hw.1
      rw [Finset.inter_union_distrib_left, hno, Finset.empty_union]
    · apply Finset.sum_congr rfl
      intro v hv
      have hno : G.neighborFinset v ∩ K = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
        exact indep_adj_false hK hv hw.2 hw.1
      rw [Finset.inter_union_distrib_left, hno, Finset.union_empty]
  have h2' : 2 * (G.induce ((X ∪ K : Finset V) : Set V)).edgeSet.ncard =
      cross G X K + cross G K X := by
    rw [h2, hpart]
    simp only [cross]
  rw [cross_comm G K X] at h2'
  omega

lemma ncard_edges_eq_cross [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B C : Finset V) (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V))
    (hC : G.IsIndepSet (C : Set V)) (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) (hunion : A ∪ B ∪ C = Finset.univ) :
    G.edgeSet.ncard = cross G A B + cross G A C + cross G B C := by
  classical
  have h := SimpleGraph.sum_degrees_eq_twice_card_edges (G := G)
  rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset] at h
  suffices hs : 2 * G.edgeSet.ncard = 2 * (cross G A B + cross G A C + cross G B C) by omega
  rw [← h]
  have hdeg : ∀ v : V, G.degree v = ∑ w : V, if G.Adj v w then 1 else 0 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have h1 : G.neighborFinset v = Finset.univ.filter (fun w => G.Adj v w) := by
      ext w; simp [SimpleGraph.mem_neighborFinset]
    rw [h1, Finset.card_eq_sum_ones, Finset.sum_filter]
  simp only [hdeg]
  have hsplit : ∀ v : V, (∑ w : V, if G.Adj v w then 1 else 0) =
      (∑ w ∈ A, if G.Adj v w then 1 else 0) + (∑ w ∈ B, if G.Adj v w then 1 else 0) +
        (∑ w ∈ C, if G.Adj v w then 1 else 0) := by
    intro v
    have htot : (∑ w : V, if G.Adj v w then 1 else 0) =
        ∑ w ∈ A ∪ B ∪ C, if G.Adj v w then 1 else 0 := by rw [hunion]
    rw [htot, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩), Finset.sum_union hAB]
  simp only [hsplit]
  rw [← hunion, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩), Finset.sum_union hAB]
  have hzeroA : ∀ v ∈ A, (∑ w ∈ A, if G.Adj v w then 1 else 0) = 0 := by
    intro v hv
    apply Finset.sum_eq_zero
    intro w hw
    rw [if_neg]
    intro hadj
    exact indep_adj_false hA hv hw hadj
  have hzeroB : ∀ v ∈ B, (∑ w ∈ B, if G.Adj v w then 1 else 0) = 0 := by
    intro v hv
    apply Finset.sum_eq_zero
    intro w hw
    rw [if_neg]
    intro hadj
    exact indep_adj_false hB hv hw hadj
  have hzeroC : ∀ v ∈ C, (∑ w ∈ C, if G.Adj v w then 1 else 0) = 0 := by
    intro v hv
    apply Finset.sum_eq_zero
    intro w hw
    rw [if_neg]
    intro hadj
    exact indep_adj_false hC hv hw hadj
  have hA' : ∑ v ∈ A, ((∑ w ∈ A, if G.Adj v w then 1 else 0) +
      (∑ w ∈ B, if G.Adj v w then 1 else 0) + (∑ w ∈ C, if G.Adj v w then 1 else 0)) =
      (∑ v ∈ A, ∑ w ∈ B, if G.Adj v w then 1 else 0) +
        (∑ v ∈ A, ∑ w ∈ C, if G.Adj v w then 1 else 0) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_eq_zero (fun v hv => hzeroA v hv), zero_add]
  have hB' : ∑ v ∈ B, ((∑ w ∈ A, if G.Adj v w then 1 else 0) +
      (∑ w ∈ B, if G.Adj v w then 1 else 0) + (∑ w ∈ C, if G.Adj v w then 1 else 0)) =
      (∑ v ∈ B, ∑ w ∈ A, if G.Adj v w then 1 else 0) +
        (∑ v ∈ B, ∑ w ∈ C, if G.Adj v w then 1 else 0) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_eq_zero (fun v hv => hzeroB v hv), add_zero]
  have hC' : ∑ v ∈ C, ((∑ w ∈ A, if G.Adj v w then 1 else 0) +
      (∑ w ∈ B, if G.Adj v w then 1 else 0) + (∑ w ∈ C, if G.Adj v w then 1 else 0)) =
      (∑ v ∈ C, ∑ w ∈ A, if G.Adj v w then 1 else 0) +
        (∑ v ∈ C, ∑ w ∈ B, if G.Adj v w then 1 else 0) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_eq_zero (fun v hv => hzeroC v hv), add_zero]
  rw [hA', hB', hC']
  rw [← cross_eq_sum G A B, ← cross_eq_sum G A C, ← cross_eq_sum G B A,
    ← cross_eq_sum G B C, ← cross_eq_sum G C A, ← cross_eq_sum G C B]
  rw [cross_comm G B A, cross_comm G C A, cross_comm G C B]
  ring

lemma three_ratio_ge_five (a b c n h : ℕ)
    (hsum : a + b + c = n) (hba : b ≤ a) (hcb : c ≤ b)
    (hsmall : 2 * a < n) (h4 : 4 ∣ n)
    (hh : h = (n + 1) / 2) :
    5 ≤ (a : ℚ) / ((h - b : ℕ) : ℚ) + (a : ℚ) / ((h - c : ℕ) : ℚ) +
      (b : ℚ) / ((h - c : ℕ) : ℚ) := by
  obtain ⟨t, ht⟩ := h4
  set s : ℕ := 2 * t with hs
  have hpar : n = 2 * s := by omega
  have hhe : h = s := by omega
  set p : ℕ := s - b with hp_def
  set q : ℕ := s - c with hq_def
  have hb_eq : b = s - p := by omega
  have hp1 : 1 ≤ p := by omega
  have hq1 : 1 ≤ q := by omega
  have ha_eq : a = p + q := by omega
  have hspq : p + q + 1 ≤ s := by omega
  have hb_t : h - b = p := by omega
  have hc_t : h - c = q := by omega
  rw [hb_t, hc_t, ha_eq, hb_eq]
  have hpQ : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (show 0 < p by omega)
  have hqQ : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (show 0 < q by omega)
  have hs1Q : (p : ℚ) + (q : ℚ) + 1 ≤ (s : ℚ) := by exact_mod_cast hspq
  have hbase : 2 ≤ (q : ℚ) / (p : ℚ) + (p : ℚ) / (q : ℚ) := by
    have he : (q : ℚ) / (p : ℚ) + (p : ℚ) / (q : ℚ) - 2 = ((q : ℚ) - p) ^ 2 / ((p : ℚ) * q) := by
      field_simp
      ring
    have hnn : 0 ≤ ((q : ℚ) - p) ^ 2 / ((p : ℚ) * q) :=
      div_nonneg (sq_nonneg _) (le_of_lt (mul_pos hpQ hqQ))
    linarith
  have hmid : ((p : ℚ) + (q : ℚ) + 1) / (q : ℚ) ≤ (s : ℚ) / (q : ℚ) :=
    div_le_div_of_nonneg_right hs1Q (le_of_lt hqQ)
  have hmid2 : ((p : ℚ) + (q : ℚ) + 1) / (q : ℚ) = (p : ℚ) / (q : ℚ) + 1 + 1 / (q : ℚ) := by
    field_simp
  have hinv : 0 < 1 / (q : ℚ) := by positivity
  have hs_q : (p : ℚ) / (q : ℚ) + 1 ≤ (s : ℚ) / (q : ℚ) := by
    rw [hmid2] at hmid
    linarith
  have htot : ((p + q : ℕ) : ℚ) / ((p : ℕ) : ℚ) + ((p + q : ℕ) : ℚ) / ((q : ℕ) : ℚ) +
      ((s - p : ℕ) : ℚ) / ((q : ℕ) : ℚ) = 2 + (q : ℚ) / (p : ℚ) + (s : ℚ) / (q : ℚ) := by
    have hsp : ((s - p : ℕ) : ℚ) = (s : ℚ) - (p : ℚ) := by
      rw [Nat.cast_sub (by omega : p ≤ s)]
    have hpq' : ((p + q : ℕ) : ℚ) = (p : ℚ) + (q : ℚ) := by push_cast; ring
    rw [hsp, hpq']
    field_simp
    ring
  rw [htot]
  linarith

lemma core_find [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B C : Finset V)
    (hA : G.IsIndepSet (A : Set V)) (hB : G.IsIndepSet (B : Set V))
    (hC : G.IsIndepSet (C : Set V))
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hunion : A ∪ B ∪ C = Finset.univ)
    (hsz1 : B.card ≤ A.card) (hsz2 : C.card ≤ B.card)
    (hsmall : 2 * A.card < Fintype.card V)
    (h4 : 4 ∣ Fintype.card V)
    (hdense : 2 * (Fintype.card V) ^ 2 < 25 * G.edgeSet.ncard)
    (h10 : 10 * G.edgeSet.ncard ≤ (Fintype.card V) ^ 2) :
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ (Fintype.card V) ^ 2 := by
  classical
  set n := Fintype.card V with hn
  set h := (n + 1) / 2 with hh
  have hsum : A.card + B.card + C.card = n := by
    rw [hn, ← Finset.card_univ, ← hunion,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
      Finset.card_union_of_disjoint hAB]
  have hn4 : 4 ≤ n := by
    obtain ⟨t, ht⟩ := h4
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · rw [h0] at ht; omega
    · omega
  have hApos : 1 ≤ A.card := by omega
  have hBpos : 1 ≤ B.card := by
    by_contra hcon
    push_neg at hcon
    omega
  have hcross := ncard_edges_eq_cross G A B C hA hB hC hAB hAC hBC hunion
  have cand : ∀ (X Y : Finset V) (hX : G.IsIndepSet (X : Set V)) (hY : G.IsIndepSet (Y : Set V))
      (hd : Disjoint X Y), X.card < h → h ≤ X.card + Y.card →
      ∃ S : Set V, 2 * S.ncard + 1 ≥ n ∧
        (Y.card : ℚ) * ((G.induce S).edgeSet.ncard : ℚ) ≤
          ((h - X.card : ℕ) : ℚ) * ((cross G Y X : ℕ) : ℚ) := by
    intro X Y hX hY hd hXh htop
    have hk : h - X.card ≤ Y.card := by omega
    have hf : ∀ v ∈ Y, (0 : ℚ) ≤ ((G.neighborFinset v ∩ X).card : ℚ) := fun v _ => by positivity
    obtain ⟨K, hKsub, hKcard, hKle⟩ :=
      exists_subset_le_average (h - X.card) Y (fun v => ((G.neighborFinset v ∩ X).card : ℚ)) hf hk
    have hdXK : Disjoint X K := Disjoint.mono_right hKsub hd
    have hKind : G.IsIndepSet (K : Set V) := by
      intro u hu v hv huv hadj
      exact hY (Finset.mem_coe.mp (hKsub (Finset.mem_coe.mp hu)))
        (Finset.mem_coe.mp (hKsub (Finset.mem_coe.mp hv))) huv hadj
    refine ⟨((X ∪ K : Finset V) : Set V), ?_, ?_⟩
    · rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hdXK, hKcard]
      omega
    · have hedge := ncard_induce_union G X K hX hKind hdXK
      rw [hedge, cross_comm G X K]
      have hL : (∑ v ∈ K, ((G.neighborFinset v ∩ X).card : ℚ)) = ((cross G K X : ℕ) : ℚ) := by
        rw [cross]; push_cast; rfl
      have hR : (∑ v ∈ Y, ((G.neighborFinset v ∩ X).card : ℚ)) = ((cross G Y X : ℕ) : ℚ) := by
        rw [cross]; push_cast; rfl
      rw [hL, hR] at hKle
      exact hKle
  have hBh : B.card < h := by omega
  have hCh : C.card < h := by omega
  have hBA : h ≤ B.card + A.card := by omega
  have hCA : h ≤ C.card + A.card := by omega
  have hCB : h ≤ C.card + B.card := by omega
  obtain ⟨S1, hS1sz, hS1b⟩ := cand B A hB hA hAB.symm hBh hBA
  obtain ⟨S2, hS2sz, hS2b⟩ := cand C A hC hA hAC.symm hCh hCA
  obtain ⟨S3, hS3sz, hS3b⟩ := cand C B hC hB hBC.symm hCh hCB
  by_cases h1 : 50 * (G.induce S1).edgeSet.ncard ≤ n ^ 2
  · exact ⟨S1, hS1sz, h1⟩
  by_cases h2 : 50 * (G.induce S2).edgeSet.ncard ≤ n ^ 2
  · exact ⟨S2, hS2sz, h2⟩
  by_cases h3 : 50 * (G.induce S3).edgeSet.ncard ≤ n ^ 2
  · exact ⟨S3, hS3sz, h3⟩
  exfalso
  push_neg at h1 h2 h3
  set mq : ℚ := ((G.edgeSet.ncard : ℕ) : ℚ) with hmq
  set nq : ℚ := (n : ℚ) with hnq
  set xA : ℚ := (A.card : ℚ) with hxA
  set xB : ℚ := (B.card : ℚ) with hxB
  set k1 : ℚ := ((h - B.card : ℕ) : ℚ) with hk1
  set k2 : ℚ := ((h - C.card : ℕ) : ℚ) with hk2
  set E1 : ℚ := ((cross G A B : ℕ) : ℚ) with hE1
  set E2 : ℚ := ((cross G A C : ℕ) : ℚ) with hE2
  set E3 : ℚ := ((cross G B C : ℕ) : ℚ) with hE3
  have hm_eq : mq = E1 + E2 + E3 := by
    rw [hmq, hE1, hE2, hE3, hcross]
    push_cast
    ring
  have hxApos : 0 < xA := by rw [hxA]; exact_mod_cast (show 0 < A.card by omega)
  have hxBpos : 0 < xB := by rw [hxB]; exact_mod_cast (show 0 < B.card by omega)
  have hk1pos : 0 < k1 := by
    rw [hk1]; exact_mod_cast (show 0 < h - B.card by omega)
  have hk2pos : 0 < k2 := by
    rw [hk2]; exact_mod_cast (show 0 < h - C.card by omega)
  have hmpos : 0 < mq := by
    rw [hmq]; exact_mod_cast (show 0 < G.edgeSet.ncard by omega)
  have h10q : 10 * mq ≤ nq ^ 2 := by
    rw [hmq, hnq]; exact_mod_cast h10
  have he1 : mq / 5 < ((G.induce S1).edgeSet.ncard : ℚ) := by
    have h1q : nq ^ 2 < 50 * ((G.induce S1).edgeSet.ncard : ℚ) := by
      rw [hnq]; exact_mod_cast h1
    linarith
  have he2 : mq / 5 < ((G.induce S2).edgeSet.ncard : ℚ) := by
    have h2q : nq ^ 2 < 50 * ((G.induce S2).edgeSet.ncard : ℚ) := by
      rw [hnq]; exact_mod_cast h2
    linarith
  have he3 : mq / 5 < ((G.induce S3).edgeSet.ncard : ℚ) := by
    have h3q : nq ^ 2 < 50 * ((G.induce S3).edgeSet.ncard : ℚ) := by
      rw [hnq]; exact_mod_cast h3
    linarith
  have hb1 : xA * ((G.induce S1).edgeSet.ncard : ℚ) ≤ k1 * E1 := by
    rw [hxA, hk1, hE1]; exact hS1b
  have hb2 : xA * ((G.induce S2).edgeSet.ncard : ℚ) ≤ k2 * E2 := by
    rw [hxA, hk2, hE2]; exact hS2b
  have hb3 : xB * ((G.induce S3).edgeSet.ncard : ℚ) ≤ k2 * E3 := by
    rw [hxB, hk2, hE3]; exact hS3b
  have hq1 : xA * mq / 5 < k1 * E1 := by
    have := mul_lt_mul_of_pos_left he1 hxApos
    linarith [this, hb1]
  have hq2 : xA * mq / 5 < k2 * E2 := by
    have := mul_lt_mul_of_pos_left he2 hxApos
    linarith [this, hb2]
  have hq3 : xB * mq / 5 < k2 * E3 := by
    have := mul_lt_mul_of_pos_left he3 hxBpos
    linarith [this, hb3]
  have hg1 : xA * mq / (5 * k1) < E1 := by
    rw [div_lt_iff₀ (show (0:ℚ) < 5 * k1 by positivity)]
    have h5 : xA * mq / 5 * k1 < k1 * E1 * k1 := mul_lt_mul_of_pos_right hq1 hk1pos
    linarith [h5]
  have hg2 : xA * mq / (5 * k2) < E2 := by
    rw [div_lt_iff₀ (show (0:ℚ) < 5 * k2 by positivity)]
    have h5 : xA * mq / 5 * k2 < k2 * E2 * k2 := mul_lt_mul_of_pos_right hq2 hk2pos
    linarith [h5]
  have hg3 : xB * mq / (5 * k2) < E3 := by
    rw [div_lt_iff₀ (show (0:ℚ) < 5 * k2 by positivity)]
    have h5 : xB * mq / 5 * k2 < k2 * E3 * k2 := mul_lt_mul_of_pos_right hq3 hk2pos
    linarith [h5]
  have hratio := three_ratio_ge_five A.card B.card C.card n h hsum hsz1 hsz2 hsmall h4 hh
  have hratio' : (5 : ℚ) ≤ xA / k1 + xA / k2 + xB / k2 := by
    rw [hxA, hxB, hk1, hk2]; exact hratio
  have hgexp : (xA * mq / (5 * k1) + xA * mq / (5 * k2) + xB * mq / (5 * k2)) =
      (mq / 5) * (xA / k1 + xA / k2 + xB / k2) := by
    field_simp
  have hlt : (mq / 5) * (xA / k1 + xA / k2 + xB / k2) < mq := by
    rw [← hgexp]
    linarith [hg1, hg2, hg3, hm_eq]
  have hge : mq ≤ (mq / 5) * (xA / k1 + xA / k2 + xB / k2) := by
    have h1m : (0:ℚ) ≤ mq / 5 := by positivity
    have h2m := mul_le_mul_of_nonneg_left hratio' h1m
    linarith
  linarith

end Aux

open Aux in
theorem OMA.solution :
    OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R4.H1 := by
  intro V _ G tri far1 far2 h4dvd hcol far3 no8 low dense indep expand pair perm h625 h10
  classical
  obtain ⟨c⟩ := hcol
  set n := Fintype.card V with hn
  set cls : Fin 3 → Finset V := fun i => Finset.univ.filter fun v => c v = i with hcls
  have hcls_mem : ∀ (i : Fin 3) (v : V), v ∈ cls i ↔ c v = i := by
    intro i v; simp [hcls]
  have hcls_indep : ∀ i : Fin 3, G.IsIndepSet (cls i : Set V) := by
    intro i u hu v hv huv hadj
    have hcu : c u = i := (hcls_mem i u).mp (Finset.mem_coe.mp hu)
    have hcv : c v = i := (hcls_mem i v).mp (Finset.mem_coe.mp hv)
    have hne : c u ≠ c v := by
      have hrel := c.map_rel' hadj
      simpa using hrel
    exact hne (by rw [hcu, hcv])
  have hcls_disj : ∀ i j : Fin 3, i ≠ j → Disjoint (cls i) (cls j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    rw [hcls_mem] at hvi hvj
    exact hij (hvi.symm.trans hvj)
  by_cases hbig : ∃ i : Fin 3, n ≤ 2 * (cls i).card
  · obtain ⟨i, hi⟩ := hbig
    have hle : (n + 1) / 2 ≤ (cls i).card := by omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hle
    have hTind : G.IsIndepSet (T : Set V) := by
      intro u hu v hv huv hadj
      have hu' : u ∈ cls i := hTsub (Finset.mem_coe.mp hu)
      have hv' : v ∈ cls i := hTsub (Finset.mem_coe.mp hv)
      exact hcls_indep i (Finset.mem_coe.mpr hu') (Finset.mem_coe.mpr hv') huv hadj
    refine ⟨(T : Set V), ?_, ?_⟩
    · rw [Set.ncard_coe_finset, hTcard]; omega
    · have hzero : (G.induce (T : Set V)).edgeSet.ncard = 0 := by
        have hempty : (G.induce (T : Set V)).edgeSet = ∅ := by
          ext e
          induction e using Sym2.ind with
          | _ a b =>
            simp only [Set.mem_empty_iff_false, iff_false, SimpleGraph.mem_edgeSet]
            intro hadj
            have hadj' : G.Adj a.val b.val := hadj
            exact hTind a.2 b.2 hadj'.ne hadj' 
        rw [hempty, Set.ncard_empty]
      rw [hzero]; simp
  · push_neg at hbig
    have hsmall : ∀ i : Fin 3, 2 * (cls i).card < n := by
      intro i
      have := hbig i
      omega
    obtain ⟨i0, _, hi0⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
      (fun i => (cls i).card) ⟨0, Finset.mem_univ _⟩
    have hi0max : ∀ j : Fin 3, (cls j).card ≤ (cls i0).card :=
      fun j => hi0 j (Finset.mem_univ j)
    have finish : ∀ a b c' : Fin 3, a ≠ b → a ≠ c' → b ≠ c' →
        (cls b).card ≤ (cls a).card → (cls c').card ≤ (cls b).card →
        ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
          50 * (G.induce S).edgeSet.ncard ≤ (Fintype.card V) ^ 2 := by
      intro a b c' hab hac hbc h1 h2
      apply core_find G (cls a) (cls b) (cls c') (hcls_indep a) (hcls_indep b) (hcls_indep c')
      · exact hcls_disj a b hab
      · exact hcls_disj a c' hac
      · exact hcls_disj b c' hbc
      · have hset : ({a, b, c'} : Finset (Fin 3)) = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
            Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
          decide
        ext v
        simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        have hmem : c v ∈ ({a, b, c'} : Finset (Fin 3)) := by
          rw [hset]; exact Finset.mem_univ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rw [hcls_mem, hcls_mem, hcls_mem]
        rcases hmem with h | h | h <;> simp [h]
      · exact h1
      · exact h2
      · exact hsmall a
      · exact h4dvd
      · exact dense
      · exact h10
    fin_cases i0
    · rcases le_total (cls 1).card (cls 2).card with h12 | h12
      · exact finish 0 2 1 (by decide) (by decide) (by decide) (hi0max 2) h12
      · exact finish 0 1 2 (by decide) (by decide) (by decide) (hi0max 1) h12
    · rcases le_total (cls 0).card (cls 2).card with h02 | h02
      · exact finish 1 2 0 (by decide) (by decide) (by decide) (hi0max 2) h02
      · exact finish 1 0 2 (by decide) (by decide) (by decide) (hi0max 0) h02
    · rcases le_total (cls 0).card (cls 1).card with h01 | h01
      · exact finish 2 1 0 (by decide) (by decide) (by decide) (hi0max 1) h01
      · exact finish 2 0 1 (by decide) (by decide) (by decide) (hi0max 0) h01
