import OMAReductions.R_oeis_a141833_R1_H2_R2
import Mathlib

/-! The relation adds the same row (q, 1) to both coordinates of a pair.
The seed propagates along any path from (c, 1), giving P at every pair
reachable there.  Moving each step of a path from (1, 0) onto the second
pair, in reverse order, preserves reachability and the dot product.  Hence
the dot product equals the first coordinate of a reachable pair, and P
gives the required second coordinate. -/

namespace Aux

def step (q : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (q * p.1 + p.2, p.1)

def R (a b : ℕ × ℕ) : Prop :=
  ∃ q : ℕ, 1 ≤ q ∧ q ≤ 5 ∧ b = step q a

theorem propagate (P : ℕ → ℕ → Prop)
    (hseed : ∀ c : ℕ, 2 ≤ c → c ≤ 5 → P c 1)
    (hstep : ∀ u v q : ℕ, P u v → 1 ≤ q → q ≤ 5 → P (q*u+v) u)
    (c : ℕ) (hc : 2 ≤ c) (hc' : c ≤ 5) :
    ∀ t : ℕ × ℕ, Relation.ReflTransGen R (c, 1) t → P t.1 t.2 := by
  intro t ht
  induction ht with
  | refl => simpa using hseed c hc hc'
  | tail hb hrel ih =>
    obtain ⟨q, hq1, hq5, rfl⟩ := hrel
    exact hstep _ _ q ih hq1 hq5

theorem transfer (s : ℕ × ℕ)
    (hs : Relation.ReflTransGen R (1, 0) s) :
    ∀ t : ℕ × ℕ, ∃ t' : ℕ × ℕ,
      Relation.ReflTransGen R t t' ∧ t'.1 = s.1 * t.1 + s.2 * t.2 := by
  induction hs with
  | refl =>
    intro t
    exact ⟨t, Relation.ReflTransGen.refl, by simp⟩
  | tail hb hrel ih =>
    intro t
    obtain ⟨q, hq1, hq5, rfl⟩ := hrel
    let t0 : ℕ × ℕ := step q t
    obtain ⟨t', ht', he⟩ := ih t0
    refine ⟨t', ?_, ?_⟩
    · exact Relation.ReflTransGen.trans
        (Relation.ReflTransGen.single ⟨q, hq1, hq5, rfl⟩) ht'
    · rw [he]
      simp only [step, t0]
      ring

end Aux

theorem OMA.solution : OMA.R_oeis_a141833_R1_H2_R2.H3 := by
  intro P hseed hstep R c hc hc' s t hs ht
  obtain ⟨t', ht', he⟩ := Aux.transfer s hs t
  have hP : P t'.1 t'.2 :=
    Aux.propagate P hseed hstep c hc hc' t' (Relation.ReflTransGen.trans ht ht')
  exact ⟨t'.2, by rwa [he] at hP⟩
