import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
In the 4-by-4 cross mask, the set S is exactly the sixteen edges G i j between rows 0..3
and columns 4..7. Given two column stars 4 and 5 in an exact cover t of S of size at least
six, every other block of t is a disjoint pair covering one edge of column 6 and one of
column 7 with different rows. Pairing row i of column 6 with row d i of column 7 gives a
derangement d, and uniqueness of the cover makes d injective and hence bijective.
-/

open Finset

namespace Aux

abbrev Q := {e : Fin 8 × Fin 8 // e.1 < e.2}
abbrev P := (Q ⊕ (Fin 8 × Fin 4)) ⊕ Fin 51

def S : Finset P :=
  ((Finset.univ : Finset Q).filter (fun e =>
    (0xfc02187 : ℕ).testBit (e.1.1.val * (15-e.1.1.val)/2+e.1.2.val-e.1.1.val-1) = false)).image
    (fun e => (Sum.inl (Sum.inl e) : P))

def A (a : Fin 8) : Finset P :=
  S.filter fun p => Sum.elim (Sum.elim
    (fun e : Q => decide (a=e.1.1 ∨ a=e.1.2))
    (fun t : Fin 8 × Fin 4 => decide (a=t.1))) (fun _ => false) p = true

def C : Finset (Finset P) :=
  S.powersetCard 2 \ (Finset.univ : Finset (Fin 8)).biUnion fun a => (A a).powersetCard 2

abbrev L := Fin 8 ⊕ ↥C

def R : L → Finset P := Sum.elim A Subtype.val

def G (i j : Fin 4) : P :=
  Sum.inl (Sum.inl ⟨(⟨i.val, by omega⟩, ⟨j.val+4, by omega⟩), by simp [Fin.lt_def]; omega⟩)

def E : Finset P := S \ (A (4 : Fin 8) ∪ A (5 : Fin 8))

theorem g_mem_S : ∀ i j : Fin 4, G i j ∈ S := by decide +kernel

theorem g_mem_A_iff : ∀ (a : Fin 8) (i j : Fin 4),
    G i j ∈ A a ↔ a.val = i.val ∨ a.val = j.val + 4 := by decide +kernel

theorem mask_false : ∀ (i j : Fin 8), i < j →
    ((0xfc02187 : ℕ).testBit (i.val * (15 - i.val) / 2 + j.val - i.val - 1) = false ↔
      i.val < 4 ∧ 4 ≤ j.val) := by decide +kernel

theorem mem_S_iff {p : P} : p ∈ S ↔ ∃ i j : Fin 4, p = G i j := by
  constructor
  · intro hp
    rw [S] at hp
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
    rw [Finset.mem_filter] at he
    have hchar := (mask_false e.1.1 e.1.2 e.2).mp he.2
    let i4 : Fin 4 := ⟨e.1.1.val, hchar.1⟩
    let j4 : Fin 4 := ⟨e.1.2.val - 4, by have := e.1.2.isLt; omega⟩
    refine ⟨i4, j4, ?_⟩
    apply congrArg (fun x => (Sum.inl (Sum.inl x) : P))
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      simp [i4]
    · apply Fin.ext
      simp [j4]
      omega
  · rintro ⟨i, j, rfl⟩
    exact g_mem_S i j

theorem g2_not_A45 : ∀ i : Fin 4,
    G i 2 ∉ A (4 : Fin 8) ∧ G i 2 ∉ A (5 : Fin 8) := by
  intro i
  constructor
  · intro h
    have hi := i.isLt
    rcases (g_mem_A_iff (4 : Fin 8) i 2).mp h with h4 | h4 <;> omega
  · intro h
    have hi := i.isLt
    rcases (g_mem_A_iff (5 : Fin 8) i 2).mp h with h5 | h5 <;> omega

theorem g3_not_A45 : ∀ i : Fin 4,
    G i 3 ∉ A (4 : Fin 8) ∧ G i 3 ∉ A (5 : Fin 8) := by
  intro i
  constructor
  · intro h
    have hi := i.isLt
    rcases (g_mem_A_iff (4 : Fin 8) i 3).mp h with h4 | h4 <;> omega
  · intro h
    have hi := i.isLt
    rcases (g_mem_A_iff (5 : Fin 8) i 3).mp h with h5 | h5 <;> omega

theorem mem_E_iff {p : P} :
    p ∈ E ↔ ∃ i : Fin 4, p = G i 2 ∨ p = G i 3 := by
  constructor
  · intro hp
    rw [E, Finset.mem_sdiff, Finset.mem_union] at hp
    obtain ⟨hpS, hpnot⟩ := hp
    have hno4 : p ∉ A (4 : Fin 8) := fun h => hpnot (Or.inl h)
    have hno5 : p ∉ A (5 : Fin 8) := fun h => hpnot (Or.inr h)
    obtain ⟨i, j, hij⟩ := mem_S_iff.mp hpS
    rw [hij] at hno4 hno5
    have h4not : ¬ ((4 : Fin 8).val = i.val ∨ (4 : Fin 8).val = j.val + 4) :=
      fun h => hno4 ((g_mem_A_iff (4 : Fin 8) i j).mpr h)
    have h5not : ¬ ((5 : Fin 8).val = i.val ∨ (5 : Fin 8).val = j.val + 4) :=
      fun h => hno5 ((g_mem_A_iff (5 : Fin 8) i j).mpr h)
    have hj0 : j.val ≠ 0 := by
      intro h0
      exact h4not (Or.inr (by simp [h0]))
    have hj1 : j.val ≠ 1 := by
      intro h1
      exact h5not (Or.inr (by simp [h1]))
    have hjv : j.val = 2 ∨ j.val = 3 := by
      have := j.isLt
      omega
    rcases hjv with hj2 | hj3
    · have hj : j = (2 : Fin 4) := Fin.ext hj2
      refine ⟨i, Or.inl ?_⟩
      rw [hij, hj]
    · have hj : j = (3 : Fin 4) := Fin.ext hj3
      refine ⟨i, Or.inr ?_⟩
      rw [hij, hj]
  · rintro ⟨i, h | h⟩
    · rw [h]
      refine Finset.mem_sdiff.mpr ⟨g_mem_S i 2, ?_⟩
      intro h45
      rcases Finset.mem_union.mp h45 with h4 | h5
      · exact (g2_not_A45 i).1 h4
      · exact (g2_not_A45 i).2 h5
    · rw [h]
      refine Finset.mem_sdiff.mpr ⟨g_mem_S i 3, ?_⟩
      intro h45
      rcases Finset.mem_union.mp h45 with h4 | h5
      · exact (g3_not_A45 i).1 h4
      · exact (g3_not_A45 i).2 h5

theorem G_inj : ∀ (i j i' j' : Fin 4), G i j = G i' j' → i = i' ∧ j = j' := by
  decide +kernel

theorem A_card : ∀ a : Fin 8, (A a).card = 4 := by decide +kernel

theorem mem_C_iff {c : Finset P} :
    c ∈ C ↔ c ⊆ S ∧ c.card = 2 ∧ ∀ a : Fin 8, ¬ c ⊆ A a := by
  rw [C]
  simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · intro h
    have hp := Finset.mem_powersetCard.mp h.1
    refine ⟨hp.1, hp.2, ?_⟩
    intro a hsub
    exact h.2 ⟨a, Finset.mem_powersetCard.mpr ⟨hsub, hp.2⟩⟩
  · rintro ⟨hsub, hcard, hnone⟩
    refine ⟨Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩, ?_⟩
    rintro ⟨a, ha⟩
    exact hnone a (Finset.mem_powersetCard.mp ha).1

theorem C_pair_no_shared {c : Finset P} (hc : c ∈ C)
    {x y : P} (hx : x ∈ c) (hy : y ∈ c) (hxy : x ≠ y)
    {a : Fin 8} (hax : x ∈ A a) (hay : y ∈ A a) : False := by
  have hC := mem_C_iff.mp hc
  apply hC.2.2 a
  have hpair : c = {x, y} := by
    have hsub : ({x, y} : Finset P) ⊆ c := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have h2 : (c : Finset P).card ≤ ({x, y} : Finset P).card := by
      rw [Finset.card_pair hxy, hC.2.1]
    exact (Finset.eq_of_subset_of_card_le hsub h2).symm
  rw [hpair]
  intro z hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl <;> assumption

theorem pair_of_C_sub_E {c : ↥C} (hsub : c.val ⊆ E) :
    ∃ i j : Fin 4, i ≠ j ∧ c.val = {G i 2, G j 3} := by
  have hc := mem_C_iff.mp c.2
  obtain ⟨x, y, hxy, hceq⟩ := Finset.card_eq_two.mp hc.2.1
  have hxE : x ∈ E := hsub (by rw [hceq]; simp)
  have hyE : y ∈ E := hsub (by rw [hceq]; simp)
  have hxC : x ∈ c.val := by rw [hceq]; exact Finset.mem_insert_self x {y}
  have hyC : y ∈ c.val := by rw [hceq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
  obtain ⟨i, hi⟩ := mem_E_iff.mp hxE
  obtain ⟨k, hk⟩ := mem_E_iff.mp hyE
  have hx2 : G i 2 ∈ A (6 : Fin 8) := (g_mem_A_iff (6 : Fin 8) i 2).mpr (Or.inr rfl)
  have hx3 : G i 3 ∈ A (7 : Fin 8) := (g_mem_A_iff (7 : Fin 8) i 3).mpr (Or.inr rfl)
  have hy2 : G k 2 ∈ A (6 : Fin 8) := (g_mem_A_iff (6 : Fin 8) k 2).mpr (Or.inr rfl)
  have hy3 : G k 3 ∈ A (7 : Fin 8) := (g_mem_A_iff (7 : Fin 8) k 3).mpr (Or.inr rfl)
  rcases hi with hix | hix <;> rcases hk with hky | hky
  · exfalso
    exact C_pair_no_shared c.2 (hix ▸ hxC) (hky ▸ hyC) hxy (hix ▸ hx2) (hky ▸ hy2)
  · by_cases hik : i = k
    · subst k
      exfalso
      have hxi : G i 2 ∈ A ⟨i.val, by omega⟩ :=
        (g_mem_A_iff ⟨i.val, by omega⟩ i 2).mpr (Or.inl rfl)
      have hyi : G i 3 ∈ A ⟨i.val, by omega⟩ :=
        (g_mem_A_iff ⟨i.val, by omega⟩ i 3).mpr (Or.inl rfl)
      exact C_pair_no_shared c.2 (hix ▸ hxC) (hky ▸ hyC) hxy (hix ▸ hxi) (hky ▸ hyi)
    · refine ⟨i, k, hik, ?_⟩
      rw [hceq, hix, hky]
  · by_cases hki : k = i
    · subst i
      exfalso
      have hxk : G k 3 ∈ A ⟨k.val, by omega⟩ :=
        (g_mem_A_iff ⟨k.val, by omega⟩ k 3).mpr (Or.inl rfl)
      have hyk : G k 2 ∈ A ⟨k.val, by omega⟩ :=
        (g_mem_A_iff ⟨k.val, by omega⟩ k 2).mpr (Or.inl rfl)
      exact C_pair_no_shared c.2 (hix ▸ hxC) (hky ▸ hyC) hxy (hix ▸ hxk) (hky ▸ hyk)
    · refine ⟨k, i, hki, ?_⟩
      rw [hceq, hix, hky]
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> intro hz
      · rcases hz with hz | hz <;> [right; left] <;> exact hz
      · rcases hz with hz | hz <;> [right; left] <;> exact hz
  · exfalso
    exact C_pair_no_shared c.2 (hix ▸ hxC) (hky ▸ hyC) hxy (hix ▸ hx3) (hky ▸ hy3)

theorem local_match :
    ∀ t : Finset L, 6 ≤ t.card →
      (∀ s ∈ S, ∃! l, l ∈ t ∧ s ∈ R l) →
      (Sum.inl (4 : Fin 8) : L) ∈ t →
      (Sum.inl (5 : Fin 8) : L) ∈ t →
      ∃ d : Fin 4 → Fin 4, Function.Bijective d ∧ (∀ i, d i ≠ i) ∧
        ∀ i, ∃ c : ↥C, (Sum.inr c : L) ∈ t ∧ c.val = {G i 2, G (d i) 3} := by
  intro t hcard hcov h4 h5
  have cover_unique : ∀ {s : P} {l1 l2 : L}, s ∈ S →
      l1 ∈ t → s ∈ R l1 → l2 ∈ t → s ∈ R l2 → l1 = l2 := by
    intro s l1 l2 hsS hl1 hs1 hl2 hs2
    obtain ⟨l0, ⟨hl0, hsl0⟩, huniq⟩ := hcov s hsS
    exact (huniq l1 ⟨hl1, hs1⟩).trans (huniq l2 ⟨hl2, hs2⟩).symm
  have R_sub_S : ∀ l : L, R l ⊆ S := by
    intro l
    cases l with
    | inl a => exact Finset.filter_subset _ _
    | inr c => exact (mem_C_iff.mp c.2).1
  have R_sub_E : ∀ l : L, l ∈ t → l ≠ Sum.inl (4 : Fin 8) → l ≠ Sum.inl (5 : Fin 8) →
      R l ⊆ E := by
    intro l hlt hne4 hne5 s hs
    have hsS : s ∈ S := R_sub_S l hs
    have hno4 : s ∉ A (4 : Fin 8) := by
      intro hsa
      exact hne4 (cover_unique hsS hlt hs h4 (by simpa [R] using hsa))
    have hno5 : s ∉ A (5 : Fin 8) := by
      intro hsa
      exact hne5 (cover_unique hsS hlt hs h5 (by simpa [R] using hsa))
    refine Finset.mem_sdiff.mpr ⟨hsS, ?_⟩
    intro h45
    rcases Finset.mem_union.mp h45 with h4 | h5
    · exact hno4 h4
    · exact hno5 h5
  have no_row : ∀ (a : Fin 8) (ha : a.val < 4), (Sum.inl a : L) ∉ t := by
    intro a ha hmem
    let i : Fin 4 := ⟨a.val, ha⟩
    have hS : G i 0 ∈ S := g_mem_S i 0
    have hAa : G i 0 ∈ A a := (g_mem_A_iff a i 0).mpr (Or.inl rfl)
    have hA4 : G i 0 ∈ A (4 : Fin 8) := (g_mem_A_iff (4 : Fin 8) i 0).mpr (Or.inr rfl)
    have heq : (Sum.inl a : L) = Sum.inl (4 : Fin 8) :=
      cover_unique hS hmem (by simpa [R] using hAa) h4 (by simpa [R] using hA4)
    have hav : a.val = 4 := congrArg Fin.val (Sum.inl.inj heq)
    omega
  have no_col_star : ∀ (a b : Fin 8), ((a = 6 ∧ b = 7) ∨ (a = 7 ∧ b = 6)) →
      (Sum.inl a : L) ∉ t := by
    intro a b hab hmem
    have hform : ∀ m ∈ t, ∃ x : Fin 8, m = Sum.inl x ∧
        (x.val = 4 ∨ x.val = 5 ∨ x.val = 6 ∨ x.val = 7) := by
      intro m hmt
      cases m with
      | inl x =>
        by_cases hx : x.val < 4
        · exact (no_row x hx hmt).elim
        · have hxv : x.val = 4 ∨ x.val = 5 ∨ x.val = 6 ∨ x.val = 7 := by omega
          exact ⟨x, rfl, hxv⟩
      | inr c =>
        exfalso
        have hm4 : (Sum.inr c : L) ≠ Sum.inl (4 : Fin 8) := by simp
        have hm5 : (Sum.inr c : L) ≠ Sum.inl (5 : Fin 8) := by simp
        have hma : (Sum.inr c : L) ≠ Sum.inl a := by simp
        have hsubE : R (Sum.inr c) ⊆ E := R_sub_E (Sum.inr c) hmt hm4 hm5
        have havoid : ∀ s ∈ R (Sum.inr c), s ∉ A a := by
          intro s hsm hsa
          have hsS : s ∈ S := R_sub_S (Sum.inr c) hsm
          have heq := cover_unique hsS hmt hsm hmem (by simpa [R] using hsa)
          exact hma heq
        have hsubAb : c.val ⊆ A b := by
          intro s hsvg
          have hsm : s ∈ R (Sum.inr c) := by simpa [R] using hsvg
          have hE := hsubE hsm
          obtain ⟨i, hi⟩ := mem_E_iff.mp hE
          have hsa := havoid s hsm
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases hi with h | h
            · subst h
              exact (hsa ((g_mem_A_iff (6 : Fin 8) i 2).mpr (Or.inr rfl))).elim
            · subst h
              exact (g_mem_A_iff (7 : Fin 8) i 3).mpr (Or.inr rfl)
          · rcases hi with h | h
            · subst h
              exact (g_mem_A_iff (6 : Fin 8) i 2).mpr (Or.inr rfl)
            · subst h
              exact (hsa ((g_mem_A_iff (7 : Fin 8) i 3).mpr (Or.inr rfl))).elim
        exact (mem_C_iff.mp c.2).2.2 b hsubAb
    let code : L → Fin 4 := fun l =>
      match l with
      | Sum.inl x =>
          if x.val = 4 then 0 else if x.val = 5 then 1 else if x.val = 6 then 2 else 3
      | Sum.inr _ => 0
    have hcode : ∀ x : Fin 8, 4 ≤ x.val → x.val ≤ 7 →
        code (Sum.inl x) = ⟨x.val - 4, by omega⟩ := by
      intro x h4 h7
      have hv : x.val = 4 ∨ x.val = 5 ∨ x.val = 6 ∨ x.val = 7 := by omega
      rcases hv with h | h | h | h <;>
        (rw [Fin.ext_iff]; simp [code, h])
    have hinjOn : Set.InjOn code (↑t : Set L) := by
      intro m1 hm1 m2 hm2 heq
      obtain ⟨x1, rfl, hx1⟩ := hform m1 hm1
      obtain ⟨x2, rfl, hx2⟩ := hform m2 hm2
      have hx1lo : 4 ≤ x1.val := by rcases hx1 with h | h | h | h <;> omega
      have hx1hi : x1.val ≤ 7 := by rcases hx1 with h | h | h | h <;> omega
      have hx2lo : 4 ≤ x2.val := by rcases hx2 with h | h | h | h <;> omega
      have hx2hi : x2.val ≤ 7 := by rcases hx2 with h | h | h | h <;> omega
      rw [hcode x1 hx1lo hx1hi, hcode x2 hx2lo hx2hi] at heq
      have hval : x1.val - 4 = x2.val - 4 := congrArg Fin.val heq
      have hxeq : x1 = x2 := Fin.ext (by omega)
      rw [hxeq]
    have hmaps : Set.MapsTo code (↑t : Set L)
        (↑(Finset.univ : Finset (Fin 4)) : Set (Fin 4)) := by
      intro m hm
      simp
    have hle := Finset.card_le_card_of_injOn code hmaps hinjOn
    have hle4 : t.card ≤ 4 := by simpa using hle
    omega
  have no_star : ∀ (a : Fin 8), (Sum.inl a : L) ∈ t → a = 4 ∨ a = 5 := by
    intro a hmt
    by_cases ha4 : a = (4 : Fin 8)
    · exact Or.inl ha4
    by_cases ha5 : a = (5 : Fin 8)
    · exact Or.inr ha5
    exfalso
    by_cases hlt : a.val < 4
    · exact no_row a hlt hmt
    · have h4v : a.val ≠ 4 := fun h => ha4 (Fin.ext h)
      have h5v : a.val ≠ 5 := fun h => ha5 (Fin.ext h)
      have hv : a.val = 6 ∨ a.val = 7 := by omega
      rcases hv with h6 | h7
      · have ha6 : a = (6 : Fin 8) := Fin.ext h6
        subst a
        exact no_col_star (6 : Fin 8) (7 : Fin 8) (Or.inl ⟨rfl, rfl⟩) hmt
      · have ha7 : a = (7 : Fin 8) := Fin.ext h7
        subst a
        exact no_col_star (7 : Fin 8) (6 : Fin 8) (Or.inr ⟨rfl, rfl⟩) hmt
  have only_pairs : ∀ l : L, l ∈ t → l ≠ Sum.inl (4 : Fin 8) → l ≠ Sum.inl (5 : Fin 8) →
      ∃ c : ↥C, l = Sum.inr c := by
    intro l hlt hne4 hne5
    cases l with
    | inl a =>
      rcases no_star a hlt with ha | ha
      · subst a
        exact (hne4 rfl).elim
      · subst a
        exact (hne5 rfl).elim
    | inr c => exact ⟨c, rfl⟩
  have hpair_i : ∀ i : Fin 4, ∃ j : Fin 4, ∃ c : ↥C,
      (Sum.inr c : L) ∈ t ∧ c.val = {G i 2, G j 3} := by
    intro i
    have hsS : G i 2 ∈ S := g_mem_S i 2
    obtain ⟨l, ⟨hlt, hsl⟩, huniq⟩ := hcov (G i 2) hsS
    have hl4 : l ≠ Sum.inl (4 : Fin 8) := by
      intro heq
      subst l
      have hmemA : G i 2 ∈ A (4 : Fin 8) := by simpa [R] using hsl
      rcases (g_mem_A_iff (4 : Fin 8) i 2).mp hmemA with h | h <;> omega
    have hl5 : l ≠ Sum.inl (5 : Fin 8) := by
      intro heq
      subst l
      have hmemA : G i 2 ∈ A (5 : Fin 8) := by simpa [R] using hsl
      rcases (g_mem_A_iff (5 : Fin 8) i 2).mp hmemA with h | h <;> omega
    obtain ⟨c, hlc⟩ := only_pairs l hlt hl4 hl5
    have hct : (Sum.inr c : L) ∈ t := by rw [← hlc]; exact hlt
    have hsubE : c.val ⊆ E := by
      have hsub := R_sub_E l hlt hl4 hl5
      rw [hlc] at hsub
      simpa [R] using hsub
    obtain ⟨r, k, hrk, hval⟩ := pair_of_C_sub_E hsubE
    have hslc : G i 2 ∈ c.val := by
      have hmem : G i 2 ∈ R l := hsl
      rw [hlc] at hmem
      simpa [R] using hmem
    have hcases : G i 2 = G r 2 ∨ G i 2 = G k 3 := by
      have hmem : G i 2 ∈ ({G r 2, G k 3} : Finset P) := by rw [← hval]; exact hslc
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
    rcases hcases with hsame | hsame
    · have hir : i = r := (G_inj i 2 r 2 hsame).1
      subst r
      exact ⟨k, c, hct, hval⟩
    · have h23 : (2 : Fin 4) = 3 := (G_inj i 2 k 3 hsame).2
      exact absurd h23 (by decide)
  classical
  let d : Fin 4 → Fin 4 := fun i => Classical.choose (hpair_i i)
  have hd_exists : ∀ i, ∃ c : ↥C,
      (Sum.inr c : L) ∈ t ∧ c.val = {G i 2, G (d i) 3} := by
    intro i
    have hspec := Classical.choose_spec (hpair_i i)
    simpa only [d] using hspec
  have hder : ∀ i, d i ≠ i := by
    intro i hdi
    obtain ⟨c, hct, hval⟩ := hd_exists i
    have hx : G i 2 ∈ c.val := by rw [hval]; simp
    have hy : G i 3 ∈ c.val := by rw [hval, hdi]; simp
    have hne : G i 2 ≠ G i 3 := by
      intro h
      have h23 : (2 : Fin 4) = 3 := (G_inj i 2 i 3 h).2
      exact absurd h23 (by decide)
    exact C_pair_no_shared c.2 hx hy hne
      ((g_mem_A_iff ⟨i.val, by omega⟩ i 2).mpr (Or.inl rfl))
      ((g_mem_A_iff ⟨i.val, by omega⟩ i 3).mpr (Or.inl rfl))
  have hinj : Function.Injective d := by
    intro i1 i2 hsame
    obtain ⟨c1, hc1t, hc1val⟩ := hd_exists i1
    obtain ⟨c2, hc2t, hc2val⟩ := hd_exists i2
    have hmem1 : G (d i1) 3 ∈ c1.val := by rw [hc1val]; simp
    have hmem2 : G (d i1) 3 ∈ c2.val := by rw [hc2val, hsame]; simp
    have hsS : G (d i1) 3 ∈ S := g_mem_S (d i1) 3
    have hR1 : G (d i1) 3 ∈ R (Sum.inr c1) := by simpa [R] using hmem1
    have hR2 : G (d i1) 3 ∈ R (Sum.inr c2) := by simpa [R] using hmem2
    have heqL := cover_unique hsS hc1t hR1 hc2t hR2
    have heqc : c1 = c2 := Sum.inr.inj heqL
    have hc2' : c2.val = {G i2 2, G (d i1) 3} := by rw [hc2val, hsame]
    have hvalEq : ({G i1 2, G (d i1) 3} : Finset P) = {G i2 2, G (d i1) 3} := by
      rw [← hc1val, ← hc2', heqc]
    have hmem : G i1 2 ∈ ({G i2 2, G (d i1) 3} : Finset P) := by
      rw [← hvalEq]; simp
    have hcases : G i1 2 = G i2 2 ∨ G i1 2 = G (d i1) 3 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
    rcases hcases with h | h
    · exact (G_inj i1 2 i2 2 h).1
    · have h23 : (2 : Fin 4) = 3 := (G_inj i1 2 (d i1) 3 h).2
      exact absurd h23 (by decide)
  have hbij : Function.Bijective d := hinj.bijective_of_finite
  exact ⟨d, hbij, hder, hd_exists⟩

end Aux

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1
  dsimp only
  exact Aux.local_match
