import OMAReductions.R_oeis_a103469_R1_H2_R2_H2_R1_H2_R1

-- Adapted from the upstream proof of step
-- oeis-a103469.R1.H2.R2.H2.R1.H1 (author not stated in source),
-- with the finite range extended from n <= 300 to n <= 600.

/-! For 300 < n <= 600, every m with 1 <= m <= n reaches 1 under the
Collatz step within 150 steps, as checked in the kernel. Following the
trajectory from a representative of any connected component other than
that of 0 either stays in that component until it hits 1, or first leaves
the range [1, n] through a vertex v with step(v+1) > n; the first case
contradicts the component not being the component of 0, and the second
supplies the required escape vertex. -/

namespace Aux

open OMA.S_oeis_a103469

def stepB (m : ℕ) : ℕ :=
  if m % 2 == 0 then m / 2 else 3 * m + 1

lemma stepB_eq_step (m : ℕ) : stepB m = step m := by
  unfold stepB step
  by_cases h : Even m
  · have h0 : m % 2 = 0 := Nat.even_iff.mp h
    simp [h, h0]
  · have h1 : m % 2 ≠ 0 := fun h0 => h (Nat.even_iff.mpr h0)
    simp [h, h1]

def reachesOne : ℕ → ℕ → Bool
  | 0, m => m == 1
  | fuel + 1, m => if m == 1 then true else reachesOne fuel (stepB m)

lemma all_reachesOne :
    (List.range 600).all (fun i => reachesOne 150 (i + 1)) = true := by
  decide +kernel

lemma reachesOne_spec (n : ℕ) (hn : 3 < n) :
    ∀ fuel m (hm1 : 1 ≤ m) (hmn : m ≤ n), reachesOne fuel m = true →
      (graph n).connectedComponentMk ⟨m - 1, by omega⟩ =
          (graph n).connectedComponentMk ⟨0, by omega⟩ ∨
        ∃ v : Fin n,
          (graph n).connectedComponentMk v = (graph n).connectedComponentMk ⟨m - 1, by omega⟩ ∧
          n < step (v.val + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro m _ _ h
    simp only [reachesOne, beq_iff_eq] at h
    subst h
    exact Or.inl rfl
  | succ fuel ih =>
    intro m hm1 hmn h
    by_cases hm : m = 1
    · subst hm
      exact Or.inl rfl
    · simp only [reachesOne, beq_iff_eq, hm, ↓reduceIte, stepB_eq_step] at h
      by_cases hgt : n < step m
      · exact Or.inr ⟨⟨m - 1, by omega⟩, rfl, by simpa [Nat.sub_add_cancel hm1] using hgt⟩
      · have hle' : step m ≤ n := by omega
        have h1' : 1 ≤ step m := by
          unfold step
          by_cases he : Even m
          · have h0 : m % 2 = 0 := Nat.even_iff.mp he
            simp only [he, ↓reduceIte]
            omega
          · simp only [he, ↓reduceIte]
            omega
        have hne' : step m ≠ m := by
          unfold step
          by_cases he : Even m <;> simp only [he, ↓reduceIte] <;> omega
        have hadj : (graph n).Adj ⟨m - 1, by omega⟩ ⟨step m - 1, by omega⟩ := by
          refine ⟨?_, Or.inl ?_⟩
          · intro hfin
            have hval := congrArg Fin.val hfin
            dsimp only at hval
            omega
          · dsimp only
            rw [Nat.sub_add_cancel hm1, Nat.sub_add_cancel h1']
        have hcc : (graph n).connectedComponentMk ⟨m - 1, by omega⟩ =
            (graph n).connectedComponentMk ⟨step m - 1, by omega⟩ :=
          SimpleGraph.ConnectedComponent.sound hadj.reachable
        rcases ih (step m) h1' hle' h with h0 | ⟨v, hv, hstep⟩
        · exact Or.inl (hcc.trans h0)
        · exact Or.inr ⟨v, hv.trans hcc.symm, hstep⟩

end Aux

open OMA.S_oeis_a103469 Aux

theorem OMA.solution :
    OMA.R_oeis_a103469_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro n hn300 hnle hn3 c hc
  induction c using SimpleGraph.ConnectedComponent.ind with
  | _ u =>
    have hu1 : 1 ≤ u.val + 1 := by omega
    have hun : u.val + 1 ≤ n := by omega
    have hreach : reachesOne 150 (u.val + 1) = true :=
      List.all_eq_true.mp all_reachesOne u.val (List.mem_range.mpr (by omega))
    have hfin : (⟨u.val + 1 - 1, by omega⟩ : Fin n) = u := Fin.ext (by simp)
    rcases reachesOne_spec n hn3 150 (u.val + 1) hu1 hun hreach with h0 | ⟨v, hv, hstep⟩
    · rw [hfin] at h0
      exact absurd h0 hc
    · rw [hfin] at hv
      exact ⟨v, hv, hstep⟩
