import OMAReductions.R_mo_129185_R1

/-!
If an inner automorphism conj g lies in a nilpotent fixed-point-free subgroup H of
Aut(G), then conj g lies in some term of the upper central series of H.  Inducting down
that series gives g = 1: at the bottom conj g = 1 makes g central, and at a successor
step the commutator [conj g, φ] equals conj (g * (φ g)⁻¹) one term lower, so g is fixed
by every φ in H and fixed-point-freeness gives g = 1.  Hence H meets Inn(G) trivially.
-/

namespace Aux

open Subgroup
open scoped commutatorElement

variable {G : Type} [Group G] {H : Subgroup (MulAut G)}

/-- An inner automorphism that is fixed by every element of `H` at some level of the
upper central series of `H` comes from the identity. -/
theorem eq_one_of_conj_mem_upperCentralSeries
    (fixed : ∀ g : G, (∀ φ ∈ H, φ g = g) → g = 1)
    (cen : Subgroup.center G = ⊥) :
    ∀ (n : ℕ) (g : G) (a : H), (a : MulAut G) = MulAut.conj g →
      a ∈ Subgroup.upperCentralSeries H n → g = 1 := by
  intro n
  induction n with
  | zero =>
    intro g a ha level
    rw [Subgroup.upperCentralSeries_zero, mem_bot] at level
    have e : MulAut.conj g = 1 := ha.symm.trans (by rw [level]; rfl)
    have c : g ∈ Subgroup.center G := by
      rw [mem_center_iff]
      intro x
      have h := DFunLike.congr_fun e x
      rw [MulAut.conj_apply, MulAut.one_apply] at h
      exact (mul_inv_eq_iff_eq_mul.mp h).symm
    rwa [cen, mem_bot] at c
  | succ n ih =>
    intro g a ha level
    apply fixed
    intro φ hφ
    let b : H := ⟨φ, hφ⟩
    have h := Subgroup.mem_upperCentralSeries_succ_iff.mp level b
    have e : (↑⁅a, b⁆ : MulAut G) = MulAut.conj (g * (φ g)⁻¹) := by
      rw [commutatorElement_def]
      change (a : MulAut G) * φ * (a : MulAut G)⁻¹ * φ⁻¹ = _
      rw [ha, ← map_inv]
      apply MulEquiv.ext
      intro y
      simp only [MulAut.mul_apply, MulAut.conj_apply]
      simp only [map_mul, map_inv, MulAut.apply_inv_self]
      group
    have h1 : g * (φ g)⁻¹ = 1 := ih (g * (φ g)⁻¹) ⁅a, b⁆ e h
    exact (mul_inv_eq_one.mp h1).symm

end Aux

theorem OMA.solution : OMA.R_mo_129185_R1.H2 := by
  intro G _ H nil fixed cen
  obtain ⟨n, hn⟩ := nil.nilpotent'
  apply Subgroup.disjoint_def.mpr
  rintro φ hφ ⟨g, rfl⟩
  have e := Aux.eq_one_of_conj_mem_upperCentralSeries fixed cen n g ⟨MulAut.conj g, hφ⟩ rfl
    (by rw [hn]; exact Subgroup.mem_top _)
  rw [e, map_one]
