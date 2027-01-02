import OMAReductions.R_oeis_a229005_R2_H3_R1

/-!
Prove the finite routing lemma H1.  Let X=A\C, Y=C\A and Z=A∩C.
If k <= |Z| use k distinct common vertices.  Otherwise the cut
hypothesis applied to X and Y gives |C| >= k; after adding d = |A|-k
dummy neighbours in X, Hall's theorem matches all of X into Y union
those dummies.  At most d vertices go to dummies, so at least k-|Z|
X-Y edges remain; together with Z they give the required k disjoint pairs.
-/

private lemma disjoint_pairs {V : Type} [DecidableEq V] {a b c d : V}
    (h1 : a ≠ c) (h2 : a ≠ d) (h3 : b ≠ c) (h4 : b ≠ d) :
    Disjoint ({a, b} : Finset V) ({c, d} : Finset V) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
  rcases hx with rfl | rfl <;> rcases hx' with rfl | rfl
  · exact h1 rfl
  · exact h2 rfl
  · exact h3 rfl
  · exact h4 rfl

theorem OMA.solution : OMA.R_oeis_a229005_R2_H3_R1.H1 := by
  intro V inst E A C k hk hcut
  classical
  let X : Finset V := A \ C
  let Y : Finset V := C \ A
  let Z : Finset V := A ∩ C
  have hXsub : X ⊆ A := Finset.sdiff_subset
  have hYsub : Y ⊆ C := Finset.sdiff_subset
  have hZsubA : Z ⊆ A := Finset.inter_subset_left
  have hZsubC : Z ⊆ C := Finset.inter_subset_right
  have hZX : Disjoint Z X := by
    rw [Finset.disjoint_left]
    intro v hvZ hvX
    exact (Finset.mem_sdiff.mp hvX).2 (Finset.mem_inter.mp hvZ).2
  have hZY : Disjoint Z Y := by
    rw [Finset.disjoint_left]
    intro v hvZ hvY
    exact (Finset.mem_sdiff.mp hvY).2 (Finset.mem_inter.mp hvZ).1
  have hXY : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro v hvX hvY
    exact (Finset.mem_sdiff.mp hvX).2 (Finset.mem_sdiff.mp hvY).1
  have hAsum : X.card + Z.card = A.card := by
    simpa [X, Z] using Finset.card_sdiff_add_card_inter A C
  have hCsum : Y.card + Z.card = C.card := by
    have h := Finset.card_sdiff_add_card_inter C A
    have hZeq : C ∩ A = Z := by
      ext v
      simp [Z, and_comm]
    simpa [Y, hZeq] using h
  have hunion : (A ∪ C).card = X.card + Y.card + Z.card := by
    have h := Finset.card_union_add_card_inter A C
    have hZeq : A ∩ C = Z := rfl
    rw [hZeq] at h
    omega
  have hCge : k ≤ C.card := by
    have h := hcut X (by intro v hv; exact hv) ∅ (Finset.empty_subset _)
      (by simp)
    omega
  by_cases hkZ : k ≤ Z.card
  · obtain ⟨Z0, hZ0sub, hZ0card⟩ := Finset.exists_subset_card_eq hkZ
    let e : Fin k ≃ Z0 := (Finset.equivFinOfCardEq hZ0card).symm
    let f : Fin k → V := fun i => (e i).1
    let g : Fin k → V := fun i => (e i).1
    refine ⟨f, g, ?_, ?_⟩
    · intro i
      have hmemZ : (e i).1 ∈ Z := hZ0sub (e i).2
      refine ⟨hZsubA hmemZ, Or.inl rfl, hZsubC hmemZ⟩
    · intro i j hij
      have hne : (e i).1 ≠ (e j).1 := by
        intro h
        apply hij
        apply e.injective
        exact Subtype.ext h
      have hfi : f i = (e i).1 := rfl
      have hgi : g i = (e i).1 := rfl
      have hfj : f j = (e j).1 := rfl
      have hgj : g j = (e j).1 := rfl
      simp only [hfi, hgi, hfj, hgj]
      have hdisj := disjoint_pairs (a := (e i).1) (b := (e i).1)
        (c := (e j).1) (d := (e j).1) hne hne hne hne
      simpa using hdisj
  · have hzlt : Z.card < k := by omega
    set m : ℕ := k - Z.card with hmdef
    set d : ℕ := A.card - k with hddef
    have hmX : m ≤ X.card := by omega
    have hmY : m ≤ Y.card := by omega
    have hdX : d ≤ X.card := by omega
    obtain ⟨D, hDX, hDcard⟩ := Finset.exists_subset_card_eq hdX
    let t : {x // x ∈ X} → Finset V := fun u => (Y.filter (fun y => E u.1 y)) ∪ D
    have hHall : ∀ s : Finset {x // x ∈ X}, s.card ≤ (s.biUnion t).card := by
      intro s
      by_cases hs : s = ∅
      · subst hs
        simp
      · have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
        let S : Finset V := s.image Subtype.val
        have hScard : S.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
        let Ns : Finset V := s.biUnion (fun u => Y.filter (fun y => E u.1 y))
        have hNsY : Ns ⊆ Y := by
          intro y hy
          simp only [Ns, Finset.mem_biUnion, Finset.mem_filter] at hy
          obtain ⟨u, hu, hyY, _⟩ := hy
          exact hyY
        let T : Finset V := Y \ Ns
        have hTY : T ⊆ Y := Finset.sdiff_subset
        have hTsub : T ⊆ C \ A := by
          intro v hv
          have hvY := hTY hv
          simpa [Y] using hvY
        have hSsub : S ⊆ A \ C := by
          intro v hv
          simp only [S, Finset.mem_image] at hv
          obtain ⟨u, hu, rfl⟩ := hv
          exact u.2
        have hAnti : ∀ u ∈ S, ∀ v ∈ T, ¬ E u v := by
          intro u hu v hv he
          have hvT : v ∉ Ns := (Finset.mem_sdiff.mp hv).2
          have hvY : v ∈ Y := hTY hv
          have hu_s : ∃ u0 ∈ s, u0.1 = u := by
            simp only [S, Finset.mem_image] at hu
            obtain ⟨u0, hu0, hval⟩ := hu
            exact ⟨u0, hu0, hval⟩
          obtain ⟨u0, hu0, hval⟩ := hu_s
          apply hvT
          simp only [Ns, Finset.mem_biUnion, Finset.mem_filter]
          exact ⟨u0, hu0, hvY, by simpa [hval] using he⟩
        have hcutS := hcut S hSsub T hTsub hAnti
        have hTadd : T.card + Ns.card = Y.card :=
          Finset.card_sdiff_add_card_eq_card hNsY
        have hun : s.biUnion t = Ns ∪ D := by
          ext y
          simp only [t, Ns, Finset.mem_biUnion, Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hy
            obtain ⟨u, hu, hyu⟩ := hy
            rcases hyu with ⟨hyY, hyE⟩ | hyD
            · exact Or.inl ⟨u, hu, hyY, hyE⟩
            · exact Or.inr hyD
          · intro hy
            rcases hy with ⟨u, hu, hyY, hyE⟩ | hyD
            · exact ⟨u, hu, Or.inl ⟨hyY, hyE⟩⟩
            · obtain ⟨u0, hu0⟩ := hsne
              exact ⟨u0, hu0, Or.inr hyD⟩
        have hndisj : Disjoint Ns D := by
          rw [Finset.disjoint_left]
          intro y hyN hyD
          exact Finset.disjoint_left.mp hXY (hDX hyD) (hNsY hyN)
        have hcardun : (Ns ∪ D).card = Ns.card + d := by
          rw [Finset.card_union_of_disjoint hndisj, hDcard]
        have hbound : s.card ≤ Ns.card + d := by
          omega
        rw [hun, hcardun]
        exact hbound
    obtain ⟨φ, hφinj, hφmem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' (t := t)).mp hHall
    let Good : Finset {x // x ∈ X} := Finset.univ.filter (fun u => φ u ∈ Y)
    let Bad : Finset {x // x ∈ X} := Finset.univ \ Good
    have hBad_le : Bad.card ≤ d := by
      have himg_sub : Bad.image φ ⊆ D := by
        intro y hy
        simp only [Finset.mem_image] at hy
        obtain ⟨u, huBad, rfl⟩ := hy
        have huNotGood : u ∉ Good := (Finset.mem_sdiff.mp huBad).2
        have hnotY : φ u ∉ Y := by
          intro hY
          exact huNotGood (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hY⟩)
        have hmem := hφmem u
        simp only [t, Finset.mem_union, Finset.mem_filter] at hmem
        rcases hmem with ⟨hY, _⟩ | hD
        · exact absurd hY hnotY
        · exact hD
      have himgcard : (Bad.image φ).card = Bad.card :=
        Finset.card_image_of_injective Bad hφinj
      calc Bad.card = (Bad.image φ).card := himgcard.symm
        _ ≤ D.card := Finset.card_le_card himg_sub
        _ = d := hDcard
    have hpart : Bad.card + Good.card = X.card := by
      have h := Finset.card_sdiff_add_card_eq_card
        (s := Good) (t := (Finset.univ : Finset {x // x ∈ X}))
        (by intro u hu; exact Finset.mem_attach X u)
      simpa [Bad, Fintype.card_coe] using h
    have hGood_ge : m ≤ Good.card := by
      omega
    obtain ⟨S0, hS0sub, hS0card⟩ := Finset.exists_subset_card_eq hGood_ge
    have hS0Y : ∀ u ∈ S0, φ u ∈ Y := fun u hu =>
      (Finset.mem_filter.mp (hS0sub hu)).2
    have hS0E : ∀ u ∈ S0, E u.1 (φ u) := by
      intro u hu
      have hmem := hφmem u
      simp only [t, Finset.mem_union, Finset.mem_filter] at hmem
      rcases hmem with ⟨_, hE⟩ | hDXu
      · exact hE
      · exact absurd hDXu (fun hD =>
          Finset.disjoint_left.mp hXY (hDX hD) (hS0Y u hu))
    let W := {z // z ∈ Z} ⊕ {u // u ∈ S0}
    have hWcard : Fintype.card W = k := by
      simp only [W, Fintype.card_sum, Fintype.card_coe]
      omega
    let e0 : W ≃ Fin k := Fintype.equivFinOfCardEq hWcard
    let e : Fin k ≃ W := e0.symm
    let f : Fin k → V := fun i =>
      match e i with
      | Sum.inl z => z.1
      | Sum.inr u => u.1.1
    let g : Fin k → V := fun i =>
      match e i with
      | Sum.inl z => z.1
      | Sum.inr u => φ u.1
    refine ⟨f, g, ?_, ?_⟩
    · intro i
      cases h : e i with
      | inl z =>
        have hf : f i = z.1 := by simp [f, h]
        have hg : g i = z.1 := by simp [g, h]
        rw [hf, hg]
        have hA : z.1 ∈ A := (Finset.mem_inter.mp z.2).1
        have hC : z.1 ∈ C := (Finset.mem_inter.mp z.2).2
        exact ⟨hA, Or.inl rfl, hC⟩
      | inr u =>
        have hf : f i = u.1.1 := by simp [f, h]
        have hg : g i = φ u.1 := by simp [g, h]
        rw [hf, hg]
        refine ⟨(Finset.mem_sdiff.mp u.1.2).1, Or.inr (hS0E u.1 u.2),
          (Finset.mem_sdiff.mp (hS0Y u.1 u.2)).1⟩
    · intro i j hij
      have hene : e i ≠ e j := by
        intro h
        apply hij
        exact e.injective h
      cases hi : e i with
      | inl zi =>
        cases hj : e j with
        | inl zj =>
          have hfi : f i = zi.1 := by simp [f, hi]
          have hgi : g i = zi.1 := by simp [g, hi]
          have hfj : f j = zj.1 := by simp [f, hj]
          have hgj : g j = zj.1 := by simp [g, hj]
          rw [hfi, hgi, hfj, hgj]
          have hneq : zi.1 ≠ zj.1 := by
            intro hv
            apply hene
            rw [hi, hj]
            congr 1
            exact Subtype.ext hv
          exact disjoint_pairs hneq hneq hneq hneq
        | inr uj =>
          have hfi : f i = zi.1 := by simp [f, hi]
          have hgi : g i = zi.1 := by simp [g, hi]
          have hfj : f j = uj.1.1 := by simp [f, hj]
          have hgj : g j = φ uj.1 := by simp [g, hj]
          rw [hfi, hgi, hfj, hgj]
          have h1 : zi.1 ≠ uj.1.1 := by
            intro hv
            exact Finset.disjoint_left.mp hZX zi.2 (by
              rw [hv]; exact uj.1.2)
          have h2 : zi.1 ≠ φ uj.1 := by
            intro hv
            exact Finset.disjoint_left.mp hZY zi.2 (by
              rw [hv]; exact hS0Y uj.1 uj.2)
          exact disjoint_pairs h1 h2 h1 h2
      | inr ui =>
        cases hj : e j with
        | inl zj =>
          have hfi : f i = ui.1.1 := by simp [f, hi]
          have hgi : g i = φ ui.1 := by simp [g, hi]
          have hfj : f j = zj.1 := by simp [f, hj]
          have hgj : g j = zj.1 := by simp [g, hj]
          rw [hfi, hgi, hfj, hgj]
          have h1 : ui.1.1 ≠ zj.1 := by
            intro hv
            exact Finset.disjoint_left.mp hZX zj.2 (by
              rw [← hv]; exact ui.1.2)
          have h2 : φ ui.1 ≠ zj.1 := by
            intro hv
            exact Finset.disjoint_left.mp hZY zj.2 (by
              rw [← hv]; exact hS0Y ui.1 ui.2)
          exact disjoint_pairs h1 h1 h2 h2
        | inr uj =>
          have hfi : f i = ui.1.1 := by simp [f, hi]
          have hgi : g i = φ ui.1 := by simp [g, hi]
          have hfj : f j = uj.1.1 := by simp [f, hj]
          have hgj : g j = φ uj.1 := by simp [g, hj]
          rw [hfi, hgi, hfj, hgj]
          have h1 : ui.1.1 ≠ uj.1.1 := by
            intro hv
            apply hene
            rw [hi, hj]
            congr 1
            apply Subtype.ext
            apply Subtype.ext
            exact hv
          have h2 : ui.1.1 ≠ φ uj.1 := by
            intro hv
            exact Finset.disjoint_left.mp hXY ui.1.2 (by
              rw [hv]; exact hS0Y uj.1 uj.2)
          have h3 : φ ui.1 ≠ uj.1.1 := by
            intro hv
            exact Finset.disjoint_left.mp hXY uj.1.2 (by
              rw [← hv]; exact hS0Y ui.1 ui.2)
          have h4 : φ ui.1 ≠ φ uj.1 := by
            intro hv
            apply hene
            rw [hi, hj]
            congr 1
            exact Subtype.ext (hφinj hv)
          exact disjoint_pairs h1 h2 h3 h4
