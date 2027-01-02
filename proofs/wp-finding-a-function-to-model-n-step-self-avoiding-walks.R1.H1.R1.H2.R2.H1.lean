import OMAReductions.R_wp_finding_a_function_to_model_n_step_self_avoiding_walks_R1_H1_R1_H2_R2

/-!
Split every self-avoiding 2n-step walk at its midpoint and translate the
midpoint to the origin.  The last n steps form the first arm, and the
reversed, direction-negated first n steps form the second arm.  Self-avoidance
makes both arms injective and lets them meet only at the origin; the pair
therefore determines the walk, giving the injection.  A straight walk gives
positivity of walkCount.
-/


namespace Aux

open OMA.S_wp_finding_a_function_to_model_n_step_self_avoiding_walks

def flip : Fin 4 → Fin 4 := ![1, 0, 3, 2]

lemma step_flip (a : Fin 4) : step (flip a) = - step a := by
  fin_cases a <;> decide

lemma flip_flip (a : Fin 4) : flip (flip a) = a := by
  fin_cases a <;> decide

def seqStep {m : ℕ} (w : Fin m → Fin 4) : ℕ → ℤ × ℤ :=
  fun k => if h : k < m then step (w ⟨k, h⟩) else 0

lemma vertex_eq_range {m : ℕ} (w : Fin m → Fin 4) (j : Fin (m + 1)) :
    vertex w j = ∑ k ∈ Finset.range j.val, seqStep w k := by
  unfold vertex
  refine Finset.sum_bij
    (fun (i : Fin m) (_ : i ∈ Finset.univ.filter fun i : Fin m => i.val < j.val) => i.val)
    ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_range.mpr hi
  · intro i₁ _ i₂ _ h
    exact Fin.ext h
  · intro k hk
    have hklt : k < j.val := Finset.mem_range.mp hk
    have hkm : k < m := lt_of_lt_of_le hklt (Nat.le_of_lt_succ j.isLt)
    refine ⟨⟨k, hkm⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hklt
  · intro i _
    simp only [seqStep]
    rw [dif_pos i.isLt]

def lastHalf {n : ℕ} (s : Fin (2 * n) → Fin 4) : Fin n → Fin 4 :=
  fun i => s ⟨n + i.val, by omega⟩

def firstRev {n : ℕ} (s : Fin (2 * n) → Fin 4) : Fin n → Fin 4 :=
  fun j => flip (s ⟨n - 1 - j.val, by omega⟩)

lemma vertex_lastHalf {n : ℕ} (s : Fin (2 * n) → Fin 4) (i : Fin (n + 1)) :
    vertex (lastHalf s) i =
      vertex s ⟨n + i.val, by omega⟩ - vertex s ⟨n, by omega⟩ := by
  rw [vertex_eq_range (lastHalf s) i, vertex_eq_range s ⟨n + i.val, by omega⟩,
    vertex_eq_range s ⟨n, by omega⟩]
  have hterm : ∀ k ∈ Finset.range i.val,
      seqStep (lastHalf s) k = seqStep s (n + k) := by
    intro k hk
    have hki : k < i.val := Finset.mem_range.mp hk
    have hin : i.val ≤ n := Nat.le_of_lt_succ i.isLt
    have hklt : k < n := lt_of_lt_of_le hki hin
    have hkn : n + k < 2 * n := by omega
    simp only [seqStep, lastHalf, dif_pos hklt, dif_pos hkn]
  rw [Finset.sum_congr rfl hterm]
  have hsplit := Finset.sum_range_add (seqStep s) n i.val
  rw [hsplit]
  abel

lemma vertex_firstRev {n : ℕ} (s : Fin (2 * n) → Fin 4) (j : Fin (n + 1)) :
    vertex (firstRev s) j =
      vertex s ⟨n - j.val, by omega⟩ - vertex s ⟨n, by omega⟩ := by
  rw [vertex_eq_range (firstRev s) j, vertex_eq_range s ⟨n - j.val, by omega⟩,
    vertex_eq_range s ⟨n, by omega⟩]
  have hterm : ∀ k ∈ Finset.range j.val,
      seqStep (firstRev s) k = - seqStep s (n - 1 - k) := by
    intro k hk
    have hkj : k < j.val := Finset.mem_range.mp hk
    have hjn : j.val ≤ n := Nat.le_of_lt_succ j.isLt
    have hkn : k < n := lt_of_lt_of_le hkj hjn
    have hlt : n - 1 - k < 2 * n := by omega
    simp only [seqStep, firstRev, dif_pos hkn, dif_pos hlt]
    exact step_flip _
  have hsum : (∑ k ∈ Finset.range j.val, seqStep (firstRev s) k) =
      - (∑ k ∈ Finset.range j.val, seqStep s (n - 1 - k)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl hterm
  rw [hsum]
  have hrev : (∑ k ∈ Finset.range j.val, seqStep s (n - 1 - k)) =
      ∑ k ∈ Finset.range j.val, seqStep s (n - j.val + k) := by
    rw [← Finset.sum_range_reflect (fun r => seqStep s (n - j.val + r)) j.val]
    apply Finset.sum_congr rfl
    intro k hk
    have hkj : k < j.val := Finset.mem_range.mp hk
    have hjn : j.val ≤ n := Nat.le_of_lt_succ j.isLt
    congr 1
    omega
  rw [hrev]
  have hsplit := Finset.sum_range_add (seqStep s) (n - j.val) j.val
  have hn : (n - j.val) + j.val = n := by omega
  rw [hn] at hsplit
  rw [hsplit]
  abel

lemma straight_vertex {n : ℕ} (i : Fin (n + 1)) :
    vertex (fun _ : Fin n => (0 : Fin 4)) i = ((i.val : ℤ), 0) := by
  rw [vertex_eq_range]
  have h : ∀ k ∈ Finset.range i.val,
      seqStep (fun _ : Fin n => (0 : Fin 4)) k = ((1 : ℤ), 0) := by
    intro k hk
    have hki : k < i.val := Finset.mem_range.mp hk
    have hin : i.val ≤ n := Nat.le_of_lt_succ i.isLt
    have hkn : k < n := lt_of_lt_of_le hki hin
    simp only [seqStep, dif_pos hkn]
    decide
  rw [Finset.sum_congr rfl h]
  simp

lemma straight_injective (n : ℕ) :
    Function.Injective (vertex (fun _ : Fin n => (0 : Fin 4))) := by
  intro i j h
  rw [straight_vertex, straight_vertex] at h
  have hv : i.val = j.val := by
    have hfst : (i.val : ℤ) = (j.val : ℤ) := by
      have := congrArg Prod.fst h
      simpa using this
    exact_mod_cast hfst
  exact Fin.ext hv

lemma pair_property {n : ℕ} (s : Fin (2 * n) → Fin 4)
    (hs : Function.Injective (vertex s)) :
    Function.Injective (vertex (lastHalf s)) ∧
    Function.Injective (vertex (firstRev s)) ∧
    (∀ i j : Fin (n + 1), vertex (lastHalf s) i = vertex (firstRev s) j →
      i = 0 ∧ j = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    rw [vertex_lastHalf, vertex_lastHalf] at hij
    have heq : vertex s ⟨n + i.val, by omega⟩ = vertex s ⟨n + j.val, by omega⟩ := by
      have := congrArg (fun p : ℤ × ℤ => p + vertex s ⟨n, by omega⟩) hij
      simpa [sub_add_cancel] using this
    have hfin := hs heq
    have hv : n + i.val = n + j.val := congrArg Fin.val hfin
    exact Fin.ext (by omega)
  · intro i j hij
    rw [vertex_firstRev, vertex_firstRev] at hij
    have heq : vertex s ⟨n - i.val, by omega⟩ = vertex s ⟨n - j.val, by omega⟩ := by
      have := congrArg (fun p : ℤ × ℤ => p + vertex s ⟨n, by omega⟩) hij
      simpa [sub_add_cancel] using this
    have hfin := hs heq
    have hv : n - i.val = n - j.val := congrArg Fin.val hfin
    have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
    have hj : j.val ≤ n := Nat.le_of_lt_succ j.isLt
    exact Fin.ext (by omega)
  · intro i j hij
    rw [vertex_lastHalf, vertex_firstRev] at hij
    have heq : vertex s ⟨n + i.val, by omega⟩ = vertex s ⟨n - j.val, by omega⟩ := by
      have := congrArg (fun p : ℤ × ℤ => p + vertex s ⟨n, by omega⟩) hij
      simpa [sub_add_cancel] using this
    have hfin := hs heq
    have hv : n + i.val = n - j.val := congrArg Fin.val hfin
    have hi0 : i.val = 0 := by omega
    have hj0 : j.val = 0 := by omega
    exact ⟨Fin.ext hi0, Fin.ext hj0⟩

lemma pairMap_injective (n : ℕ) :
    Function.Injective (fun s : Fin (2 * n) → Fin 4 => (lastHalf s, firstRev s)) := by
  intro s t hst
  have h1 : lastHalf s = lastHalf t := congrArg Prod.fst hst
  have h2 : firstRev s = firstRev t := congrArg Prod.snd hst
  funext k
  have hk : k.val < 2 * n := k.isLt
  by_cases hkn : k.val < n
  · have hjn : n - 1 - k.val < n := by omega
    have hpt := congrFun h2 ⟨n - 1 - k.val, hjn⟩
    simp only [firstRev] at hpt
    have hflip := congrArg flip hpt
    have hval : n - 1 - (n - 1 - k.val) = k.val := by omega
    have hidx : (⟨n - 1 - (n - 1 - k.val), by omega⟩ : Fin (2 * n)) = k := Fin.ext hval
    simpa [flip_flip, hidx] using hflip
  · have hin : k.val - n < n := by omega
    have hpt := congrFun h1 ⟨k.val - n, hin⟩
    simp only [lastHalf] at hpt
    have hval : n + (k.val - n) = k.val := by omega
    have hidx : (⟨n + (k.val - n), by omega⟩ : Fin (2 * n)) = k := Fin.ext hval
    simpa [hidx] using hpt

lemma walkCount_pos (n : ℕ) : 0 < walkCount n := by
  classical
  unfold walkCount
  rw [Finset.card_pos]
  refine ⟨fun _ : Fin n => (0 : Fin 4), ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact straight_injective n

end Aux

open OMA.S_wp_finding_a_function_to_model_n_step_self_avoiding_walks

set_option maxHeartbeats 2000000 in
theorem OMA.solution :
    OMA.R_wp_finding_a_function_to_model_n_step_self_avoiding_walks_R1_H1_R1_H2_R2.H1 := by
  classical
  intro n
  refine ⟨Aux.walkCount_pos n, ?_⟩
  let Dom := { s : Fin (2 * n) → Fin 4 // Function.Injective (vertex s) }
  let Tgt := { w : (Fin n → Fin 4) × (Fin n → Fin 4) //
    Function.Injective (vertex w.1) ∧ Function.Injective (vertex w.2) ∧
    ∀ i j : Fin (n + 1), vertex w.1 i = vertex w.2 j → i = 0 ∧ j = 0 }
  have hdom : walkCount (2 * n) = Nat.card Dom := by
    unfold Dom
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    unfold walkCount
    rfl
  rw [hdom]
  let F : Dom → Tgt := fun s =>
    ⟨(Aux.lastHalf s.1, Aux.firstRev s.1), Aux.pair_property s.1 s.2⟩
  have hF : Function.Injective F := by
    intro a b h
    apply Subtype.ext
    exact Aux.pairMap_injective n (congrArg Subtype.val h)
  exact Nat.card_le_card_of_injective F hF
