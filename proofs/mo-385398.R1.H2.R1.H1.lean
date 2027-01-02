import OMAReductions.R_mo_385398_R1_H2_R1
import Mathlib

/-!
Regroup the coefficient sum over permutation pairs as a sum over the
successive deletion orders of two copies of {0,...,2k}. Suffix-sum
differences force every carry and inversion parities match deletion ranks,
so both sides satisfy the same recursion over the remaining finite sets.
-/

namespace Aux
open Finset

def cN {n : ℕ} (a : ℕ) (f : Fin n → ℕ) : Fin (n+1) → ℕ := Fin.cons a f

def sufS {n : ℕ} (a : Fin n → ℕ) (i : Fin n) : ℕ :=
  ∑ j : Fin n, if i ≤ j then a j else 0

def rankS {n : ℕ} (a : Fin n → ℕ) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun j : Fin n => i < j ∧ a j < a i)).card

def cardLess {n : ℕ} (f : Fin n → ℕ) (a : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => f i < a)).card

def pairTerm {n : ℕ} (a b : Fin n → ℕ) : ℤ :=
  if (∃ i : Fin n, sufS a i < sufS b i) then 0 else
    ∏ i : Fin n,
      let h := sufS a i - sufS b i
      if h ≤ a i ∧ a i ≤ b i + h then
        (-1 : ℤ) ^ (h + rankS a i + rankS b i) * (a i).choose h
      else 0

def eraseToA (A : Finset ℕ) (a : A) (y : A.erase a) : A :=
  ⟨y.1, (Finset.mem_erase.mp y.2).2⟩

lemma eraseToA_ne (A : Finset ℕ) (a : A) (y : A.erase a) :
    eraseToA A a y ≠ a := by
  intro h
  have h1 : (y : ℕ) = (a : ℕ) := congrArg (fun z : A => (z : ℕ)) h
  exact (Finset.mem_erase.mp y.2).1 h1

noncomputable def eraseEqv (A : Finset ℕ) (a : A) :
    {x : A // x ≠ a} ≃ A.erase a := by
  refine Equiv.ofBijective
    (fun x => ⟨x.1.1, Finset.mem_erase.mpr ⟨?_, x.1.2⟩⟩) ⟨?_, ?_⟩
  · intro h
    exact x.2 (Subtype.ext h)
  · intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : A.erase a => (z : ℕ)) h
  · intro y
    refine ⟨⟨⟨y.1, (Finset.mem_erase.mp y.2).2⟩, ?_⟩, ?_⟩
    · intro h
      have h' := congrArg (fun z : A => (z : ℕ)) h
      exact (Finset.mem_erase.mp y.2).1 h'
    · apply Subtype.ext
      rfl

noncomputable def tailEqv {A : Finset ℕ} {n : ℕ} (f : Fin (n+1) ≃ A) :
    Fin n ≃ A.erase (f 0) := by
  let a : A := f 0
  let g : Fin n → A.erase a := fun i =>
    ⟨(f i.succ).1, Finset.mem_erase.mpr ⟨by
      intro h
      exact (Fin.succ_ne_zero i) (f.injective (Subtype.ext h)), (f i.succ).2⟩⟩
  refine Equiv.ofBijective g ?_
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro i j hij
    apply Fin.succ_injective
    apply f.injective
    apply Subtype.ext
    exact congrArg (fun z : A.erase a => (z : ℕ)) hij
  · simp only [Fintype.card_fin]
    have hc1 : #(A.erase (f 0)) = #A - 1 := Finset.card_erase_of_mem (f 0).2
    have hA : Fintype.card A = n + 1 := by
      rw [← Fintype.card_congr f, Fintype.card_fin]
    have hA' : #A = n + 1 := by
      rw [← Fintype.card_coe A]
      exact hA
    rw [Fintype.card_coe]
    omega

noncomputable def consEqv {A : Finset ℕ} {n : ℕ} (a : A) (q : Fin n ≃ A.erase a) :
    Fin (n+1) ≃ A := by
  let g : Fin (n+1) → A := fun i =>
    Fin.cases a (fun j => eraseToA A a (q j)) i
  refine Equiv.ofBijective g ?_
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => rfl
      | succ k =>
        exfalso
        have h : eraseToA A a (q k) = a := hij.symm
        exact eraseToA_ne A a (q k) h
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        exfalso
        have h : eraseToA A a (q i) = a := hij
        exact eraseToA_ne A a (q i) h
      | succ k =>
        have hval : (q i : ℕ) = (q k : ℕ) := by
          have := congrArg (fun z : A => (z : ℕ)) hij
          simpa [g, eraseToA] using this
        have hq : q i = q k := Subtype.ext hval
        exact congrArg Fin.succ (q.injective hq)
  · simp only [Fintype.card_fin]
    have hqc : Fintype.card (A.erase a) = n := by
      rw [← Fintype.card_congr q, Fintype.card_fin]
    have hc1 : #(A.erase a) = n := by
      rw [← Fintype.card_coe (A.erase a)]
      exact hqc
    have hc2 : #(A.erase a) + 1 = #A := Finset.card_erase_add_one a.2
    rw [Fintype.card_coe]
    omega

noncomputable def splitEqv (A : Finset ℕ) (n : ℕ) :
    (Fin (n+1) ≃ A) ≃ (Σ a : A, (Fin n ≃ A.erase a)) where
  toFun f := ⟨f 0, tailEqv f⟩
  invFun s := consEqv s.1 s.2
  left_inv f := by
    apply Equiv.ext
    intro i
    change (consEqv (f 0) (tailEqv f) : Fin (n+1) → A) i = f i
    induction i using Fin.cases with
    | zero => rfl
    | succ i =>
      simp only [consEqv]
      change eraseToA A (f 0)
        (⟨(f i.succ).1, _⟩ : A.erase (f 0)) = f i.succ
      exact Subtype.ext rfl
  right_inv s := by
    obtain ⟨a, q⟩ := s
    change (⟨a, tailEqv (consEqv a q)⟩ : Σ a : A, (Fin n ≃ A.erase a)) = ⟨a, q⟩
    congr 1
    apply Equiv.ext
    intro i
    apply Subtype.ext
    rfl

lemma cN_zero {n : ℕ} (a : ℕ) (f : Fin n → ℕ) : cN a f 0 = a := rfl
lemma cN_succ {n : ℕ} (a : ℕ) (f : Fin n → ℕ) (i : Fin n) : cN a f i.succ = f i := rfl

lemma sufS_cons_zero {n : ℕ} (a : ℕ) (f : Fin n → ℕ) :
    sufS (cN a f) 0 = a + ∑ i, f i := by
  unfold sufS
  rw [Fin.sum_univ_succ]
  simp [cN_zero, cN_succ]

lemma sufS_cons_succ {n : ℕ} (a : ℕ) (f : Fin n → ℕ) (i : Fin n) :
    sufS (cN a f) i.succ = sufS f i := by
  unfold sufS
  rw [Fin.sum_univ_succ]
  simp [cN_zero, cN_succ, Fin.succ_le_succ_iff]

lemma rankS_cons_zero {n : ℕ} (a : ℕ) (f : Fin n → ℕ) :
    rankS (cN a f) 0 = cardLess f a := by
  unfold rankS cardLess
  refine Finset.card_bij (fun j hj => Fin.pred j ?_) ?_ ?_ ?_
  · have h : (0 : Fin (n+1)) < j := (Finset.mem_filter.mp hj).2.1
    intro h0
    rw [h0] at h
    exact Fin.not_lt_zero _ h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have h0 : (0 : Fin (n+1)) < j := hj.1
    have hne : j ≠ 0 := by intro h; rw [h] at h0; exact Fin.not_lt_zero _ h0
    have hval : cN a f j < a := by
      simpa [cN_zero] using hj.2
    have hval2 : cN a f (Fin.succ (Fin.pred j hne)) < a := by
      rw [Fin.succ_pred j hne]; exact hval
    rw [← cN_succ (a := a) (f := f) (i := Fin.pred j hne)]
    exact hval2
  · intro j1 hj1 j2 hj2 heq
    have h1 : (0 : Fin (n+1)) < j1 := (Finset.mem_filter.mp hj1).2.1
    have h2 : (0 : Fin (n+1)) < j2 := (Finset.mem_filter.mp hj2).2.1
    have hn1 : j1 ≠ 0 := by intro h; rw [h] at h1; exact Fin.not_lt_zero _ h1
    have hn2 : j2 ≠ 0 := by intro h; rw [h] at h2; exact Fin.not_lt_zero _ h2
    have := congrArg Fin.succ heq
    simpa [Fin.succ_pred j1 hn1, Fin.succ_pred j2 hn2] using this
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨i.succ, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact Fin.succ_pos i
      · simpa [cN_succ, cN_zero] using hi
    · exact Fin.pred_succ i

lemma rankS_cons_succ {n : ℕ} (a : ℕ) (f : Fin n → ℕ) (i : Fin n) :
    rankS (cN a f) i.succ = rankS f i := by
  unfold rankS
  refine Finset.card_bij (fun j hj => Fin.pred j ?_) ?_ ?_ ?_
  · have hle : i.succ < j := (Finset.mem_filter.mp hj).2.1
    intro h0
    rw [h0] at hle
    exact Fin.not_lt_zero _ hle
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have hle : i.succ < j := hj.1
    have hne : j ≠ 0 := by intro h0; rw [h0] at hle; exact Fin.not_lt_zero _ hle
    constructor
    · rw [← Fin.succ_lt_succ_iff, Fin.succ_pred j hne]
      exact hle
    · have hval : cN a f j < cN a f i.succ := hj.2
      have hval2 : cN a f (Fin.succ (Fin.pred j hne)) < cN a f i.succ := by
        rw [Fin.succ_pred j hne]; exact hval
      rw [← cN_succ (a := a) (f := f) (i := Fin.pred j hne),
        ← cN_succ (a := a) (f := f) (i := i)]
      exact hval2
  · intro j1 hj1 j2 hj2 heq
    have hne1 : j1 ≠ 0 := by
      have hle : i.succ < j1 := (Finset.mem_filter.mp hj1).2.1
      intro h0; rw [h0] at hle; exact Fin.not_lt_zero _ hle
    have hne2 : j2 ≠ 0 := by
      have hle : i.succ < j2 := (Finset.mem_filter.mp hj2).2.1
      intro h0; rw [h0] at hle; exact Fin.not_lt_zero _ hle
    have := congrArg Fin.succ heq
    simpa [Fin.succ_pred j1 hne1, Fin.succ_pred j2 hne2] using this
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨k.succ, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rw [Fin.succ_lt_succ_iff]; exact hk.1
      · simp [cN_succ, hk.2]
    · exact Fin.pred_succ k

lemma pairTerm_cons {n : ℕ} (a b : ℕ) (f g : Fin n → ℕ) :
    pairTerm (cN a f) (cN b g) =
      if a + (∑ i : Fin n, f i) < b + (∑ i : Fin n, g i) then 0 else
        let h := (a + ∑ i : Fin n, f i) - (b + ∑ i : Fin n, g i)
        if h ≤ a ∧ a ≤ b + h then
          (-1 : ℤ) ^ (h + cardLess f a + cardLess g b) * (a.choose h : ℤ) *
            pairTerm f g
        else 0 := by
  unfold pairTerm
  have hex : (∃ i : Fin (n+1), sufS (cN a f) i < sufS (cN b g) i) ↔
      (a + ∑ i : Fin n, f i < b + ∑ i : Fin n, g i) ∨
        (∃ i : Fin n, sufS f i < sufS g i) := by
    constructor
    · rintro ⟨i, hi⟩
      induction i using Fin.cases with
      | zero =>
        left
        simpa [cN_zero, sufS_cons_zero] using hi
      | succ j =>
        right
        exact ⟨j, by simpa [cN_succ, sufS_cons_succ] using hi⟩
    · rintro (h | ⟨j, hj⟩)
      · exact ⟨0, by simpa [cN_zero, sufS_cons_zero] using h⟩
      · exact ⟨j.succ, by simpa [cN_succ, sufS_cons_succ] using hj⟩
  by_cases htop : a + (∑ i : Fin n, f i) < b + (∑ i : Fin n, g i)
  · have hP : (∃ i : Fin (n+1), sufS (cN a f) i < sufS (cN b g) i) := by
      rw [hex]; exact Or.inl htop
    simp [hP, htop]
  · by_cases htail : ∃ i : Fin n, sufS f i < sufS g i
    · have hP : (∃ i : Fin (n+1), sufS (cN a f) i < sufS (cN b g) i) := by
        rw [hex]; exact Or.inr htail
      simp [hP, htop, htail]
    · have hP : ¬ (∃ i : Fin (n+1), sufS (cN a f) i < sufS (cN b g) i) := by
        rw [hex]; simp [htop, htail]
      rw [if_neg hP, if_neg htop, if_neg htail, Fin.prod_univ_succ]
      simp only [cN_zero, cN_succ, sufS_cons_zero, sufS_cons_succ,
        rankS_cons_zero, rankS_cons_succ]
      split_ifs <;> ring

def Frec : ℕ → Finset ℕ → Finset ℕ → ℤ
  | 0, _, _ => 1
  | n + 1, A, B =>
      let u := ∑ a ∈ A, a
      let v := ∑ b ∈ B, b
      let h := u - v
      if u < v then 0 else
        ∑ a ∈ A, ∑ b ∈ B,
          if h ≤ a ∧ a ≤ b + h then
            (-1 : ℤ) ^ (h + (A.filter (· < a)).card + (B.filter (· < b)).card) *
              (a.choose h : ℤ) * Frec n (A.erase a) (B.erase b)
          else 0

def G (n : ℕ) (A B : Finset ℕ) : ℤ :=
  ∑ q : Fin n ≃ A, ∑ r : Fin n ≃ B,
    pairTerm (fun i => (q i : ℕ)) (fun i => (r i : ℕ))

lemma consEqv_val {A : Finset ℕ} {n : ℕ} (a : A) (q : Fin n ≃ A.erase a) :
    (fun i : Fin (n+1) => ((consEqv a q i : A) : ℕ)) =
      cN (a : ℕ) (fun i : Fin n => ((q i : A.erase a) : ℕ)) := by
  funext i
  induction i using Fin.cases with
  | zero => rfl
  | succ j => rfl

lemma sum_erase_val {A : Finset ℕ} (a : A) :
    (a : ℕ) + ∑ x ∈ A.erase a, x = ∑ x ∈ A, x :=
  Finset.add_sum_erase A (fun x : ℕ => x) a.2

lemma sum_q_vals {A : Finset ℕ} {n : ℕ} (a : A) (q : Fin n ≃ A.erase a) :
    ∑ i : Fin n, ((q i : A.erase a) : ℕ) = ∑ x ∈ A.erase a, x := by
  calc
    ∑ i : Fin n, ((q i : A.erase a) : ℕ) = ∑ x : A.erase a, (x : ℕ) :=
      Equiv.sum_comp q (fun x : A.erase a => (x : ℕ))
    _ = ∑ x ∈ A.erase a, x := by
      refine Finset.sum_bij (fun (x : A.erase a) _ => (x : ℕ)) ?_ ?_ ?_ ?_
      · intro x _; exact x.2
      · intro x1 _ x2 _ h; exact Subtype.ext h
      · intro y hy; exact ⟨⟨y, hy⟩, Finset.mem_univ _, rfl⟩
      · intro x _; rfl

lemma sum_consEqv_vals {A : Finset ℕ} {n : ℕ} (a : A) (q : Fin n ≃ A.erase a) :
    (a : ℕ) + ∑ i : Fin n, ((q i : A.erase a) : ℕ) = ∑ x ∈ A, x := by
  rw [sum_q_vals a q, sum_erase_val a]

lemma cardLess_consEqv {A : Finset ℕ} {n : ℕ} (a : A) (q : Fin n ≃ A.erase a) :
    cardLess (fun i : Fin n => ((q i : A.erase a) : ℕ)) (a : ℕ) =
      (A.filter (· < (a : ℕ))).card := by
  unfold cardLess
  refine Finset.card_bij (fun i hi => ((q i : A.erase a) : ℕ)) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (q i).2).2, hi⟩
  · intro i1 hi1 i2 hi2 heq
    apply q.injective
    exact Subtype.ext heq
  · intro x hx
    simp only [Finset.mem_filter] at hx
    have hxne : x ≠ (a : ℕ) := by
      intro h
      rw [h] at hx
      exact (lt_irrefl _ hx.2)
    refine ⟨q.symm ⟨x, Finset.mem_erase.mpr ⟨hxne, hx.1⟩⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa using hx.2
    · simp

lemma sum_split (A : Finset ℕ) (n : ℕ) (φ : (Fin (n+1) ≃ A) → ℤ) :
    (∑ f : Fin (n+1) ≃ A, φ f) =
      ∑ a : A, ∑ q : Fin n ≃ A.erase a, φ (consEqv a q) := by
  calc
    (∑ f : Fin (n+1) ≃ A, φ f)
        = ∑ s : (Σ a : A, (Fin n ≃ A.erase a)), φ ((splitEqv A n).symm s) :=
          (Equiv.sum_comp (splitEqv A n).symm φ).symm
    _ = ∑ a : A, ∑ q : Fin n ≃ A.erase a, φ (consEqv a q) := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro q _
      simp [splitEqv]

lemma pairTerm_consEqv {A B : Finset ℕ} {n : ℕ} (a : A) (b : B)
    (q : Fin n ≃ A.erase a) (r : Fin n ≃ B.erase b) :
    pairTerm (fun i => ((consEqv a q i : A) : ℕ))
      (fun i => ((consEqv b r i : B) : ℕ)) =
      if (∑ x ∈ A, x) < (∑ y ∈ B, y) then 0 else
        let h := (∑ x ∈ A, x) - (∑ y ∈ B, y)
        if h ≤ (a : ℕ) ∧ (a : ℕ) ≤ (b : ℕ) + h then
          (-1 : ℤ) ^ (h + (A.filter (· < (a : ℕ))).card +
              (B.filter (· < (b : ℕ))).card) *
            ((a : ℕ).choose h : ℤ) *
              pairTerm (fun i => ((q i : A.erase a) : ℕ))
                (fun i => ((r i : B.erase b) : ℕ))
        else 0 := by
  rw [consEqv_val a q, consEqv_val b r, pairTerm_cons,
    sum_consEqv_vals a q, sum_consEqv_vals b r,
    cardLess_consEqv a q, cardLess_consEqv b r]

lemma G_eq_Frec : ∀ n (A B : Finset ℕ), A.card = n → B.card = n →
    G n A B = Frec n A B := by
  intro n
  induction n with
  | zero =>
    intro A B hA hB
    have hA0 : A = ∅ := Finset.card_eq_zero.mp hA
    have hB0 : B = ∅ := Finset.card_eq_zero.mp hB
    subst A
    subst B
    haveI : Unique (Fin 0 ≃ (∅ : Finset ℕ)) :=
      { default := Equiv.equivOfIsEmpty _ _
        uniq := fun e => Equiv.ext fun i => Fin.elim0 i }
    simp [G, Frec, pairTerm, sufS]
  | succ n ih =>
    intro A B hA hB
    have hAc : A.card = n + 1 := hA
    have hBc : B.card = n + 1 := hB
    let headW (a : A) (b : B) : ℤ :=
      if (∑ x ∈ A, x) < (∑ y ∈ B, y) then 0 else
        let h := (∑ x ∈ A, x) - (∑ y ∈ B, y)
        if h ≤ (a : ℕ) ∧ (a : ℕ) ≤ (b : ℕ) + h then
          (-1 : ℤ) ^ (h + (A.filter (· < (a : ℕ))).card +
              (B.filter (· < (b : ℕ))).card) *
            ((a : ℕ).choose h : ℤ)
        else 0
    have hterm (a : A) (b : B) (q : Fin n ≃ A.erase a) (r : Fin n ≃ B.erase b) :
        pairTerm (fun i => ((consEqv a q i : A) : ℕ))
          (fun i => ((consEqv b r i : B) : ℕ)) =
          headW a b * pairTerm (fun i => ((q i : A.erase a) : ℕ))
            (fun i => ((r i : B.erase b) : ℕ)) := by
      rw [pairTerm_consEqv]
      by_cases htop : (∑ x ∈ A, x) < (∑ y ∈ B, y)
      · rw [if_pos htop]
        unfold headW
        rw [if_pos htop, zero_mul]
      · rw [if_neg htop]
        dsimp only
        by_cases hcond : ((∑ x ∈ A, x) - (∑ y ∈ B, y)) ≤ (a : ℕ) ∧
            (a : ℕ) ≤ (b : ℕ) + ((∑ x ∈ A, x) - (∑ y ∈ B, y))
        · rw [if_pos hcond]
          unfold headW
          rw [if_neg htop, if_pos hcond]
        · rw [if_neg hcond]
          unfold headW
          rw [if_neg htop, if_neg hcond, zero_mul]
    calc
      G (n+1) A B
          = ∑ a : A, ∑ q : Fin n ≃ A.erase a,
              ∑ r : Fin (n+1) ≃ B,
                pairTerm (fun i => ((consEqv a q i : A) : ℕ)) (fun i => (r i : ℕ)) := by
            unfold G
            exact sum_split A n (fun q => ∑ r : Fin (n+1) ≃ B,
              pairTerm (fun i => (q i : ℕ)) (fun i => (r i : ℕ)))
      _ = ∑ a : A, ∑ q : Fin n ≃ A.erase a, ∑ b : B,
              ∑ r : Fin n ≃ B.erase b,
                pairTerm (fun i => ((consEqv a q i : A) : ℕ))
                  (fun i => ((consEqv b r i : B) : ℕ)) := by
            apply Finset.sum_congr rfl
            intro a _
            apply Finset.sum_congr rfl
            intro q _
            exact sum_split B n (fun r =>
              pairTerm (fun i => ((consEqv a q i : A) : ℕ)) (fun i => (r i : ℕ)))
      _ = ∑ a : A, ∑ b : B,
              headW a b * G n (A.erase a) (B.erase b) := by
            apply Finset.sum_congr rfl
            intro a _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro b _
            have hinner : (∑ q : Fin n ≃ A.erase a, ∑ r : Fin n ≃ B.erase b,
                pairTerm (fun i => ((consEqv a q i : A) : ℕ))
                  (fun i => ((consEqv b r i : B) : ℕ))) =
                headW a b * G n (A.erase a) (B.erase b) := by
              calc
                (∑ q : Fin n ≃ A.erase a, ∑ r : Fin n ≃ B.erase b,
                    pairTerm (fun i => ((consEqv a q i : A) : ℕ))
                      (fun i => ((consEqv b r i : B) : ℕ)))
                    = ∑ q : Fin n ≃ A.erase a, ∑ r : Fin n ≃ B.erase b,
                        headW a b * pairTerm (fun i => ((q i : A.erase a) : ℕ))
                          (fun i => ((r i : B.erase b) : ℕ)) := by
                      apply Finset.sum_congr rfl; intro q _
                      apply Finset.sum_congr rfl; intro r _
                      exact hterm a b q r
                _ = headW a b * ∑ q : Fin n ≃ A.erase a,
                      ∑ r : Fin n ≃ B.erase b,
                        pairTerm (fun i => ((q i : A.erase a) : ℕ))
                          (fun i => ((r i : B.erase b) : ℕ)) := by
                      rw [Finset.mul_sum]
                      apply Finset.sum_congr rfl; intro q _
                      rw [Finset.mul_sum]
                _ = headW a b * G n (A.erase a) (B.erase b) := rfl
            rw [hinner]
      _ = Frec (n+1) A B := by
            rw [Frec]
            by_cases htop : (∑ x ∈ A, x) < (∑ y ∈ B, y)
            · rw [if_pos htop]
              apply Finset.sum_eq_zero
              intro a _
              apply Finset.sum_eq_zero
              intro b _
              simp [headW, htop]
            · rw [if_neg htop]
              rw [← Finset.sum_coe_sort (s := A)]
              apply Finset.sum_congr rfl
              intro a _
              rw [← Finset.sum_coe_sort (s := B)]
              apply Finset.sum_congr rfl
              intro b _
              rw [ih (A.erase a) (B.erase b)]
              · by_cases hcond : ((∑ x ∈ A, x) - (∑ y ∈ B, y)) ≤ (a : ℕ) ∧
                    (a : ℕ) ≤ (b : ℕ) + ((∑ x ∈ A, x) - (∑ y ∈ B, y))
                · rw [if_pos hcond]
                  unfold headW
                  rw [if_neg htop, if_pos hcond]
                · rw [if_neg hcond]
                  unfold headW
                  rw [if_neg htop, if_neg hcond, zero_mul]
              · rw [Finset.card_erase_of_mem a.2, hAc]; omega
              · rw [Finset.card_erase_of_mem b.2, hBc]; omega

noncomputable def rangeFinEquiv (d : ℕ) : Fin d ≃ Finset.range d where
  toFun i := ⟨(i : ℕ), Finset.mem_range.mpr i.2⟩
  invFun x := ⟨x.1, Finset.mem_range.mp x.2⟩
  left_inv i := rfl
  right_inv x := rfl

noncomputable def permRangeEquiv (d : ℕ) :
    Equiv.Perm (Fin d) ≃ (Fin d ≃ Finset.range d) where
  toFun e := e.trans (rangeFinEquiv d)
  invFun f := f.trans (rangeFinEquiv d).symm
  left_inv e := by ext i; rfl
  right_inv f := by ext i; rfl

lemma sufS_perm {d : ℕ} (p : Equiv.Perm (Fin d)) (i : Fin d) :
    sufS (fun j => (p j : ℕ)) i = ∑ j ∈ Finset.Ici i, (p j : ℕ) := by
  unfold sufS
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp [Finset.mem_Ici]

lemma sufS_zero_perm {d : ℕ} (hd : 0 < d) (p : Equiv.Perm (Fin d)) :
    sufS (fun j => (p j : ℕ)) (⟨0, hd⟩ : Fin d) = ∑ i : Fin d, (i : ℕ) := by
  rw [sufS_perm]
  have h : Finset.Ici (⟨0, hd⟩ : Fin d) = Finset.univ := by
    ext j
    simp only [Finset.mem_Ici, Finset.mem_univ, iff_true]
    exact Fin.le_def.mpr (Nat.zero_le j.1)
  rw [h]
  exact Equiv.sum_comp p (fun i : Fin d => (i : ℕ))

lemma sign_eq_rank_prod {d : ℕ} (p : Equiv.Perm (Fin d)) :
    (p.sign : ℤ) = ∏ i : Fin d, (-1 : ℤ) ^ rankS (fun j => (p j : ℕ)) i := by
  have hsign : ((p.sign : ℤ)) = ∏ i : Fin d, ∏ j ∈ Finset.Ioi i,
      (if p i < p j then (1 : ℤ) else -1) := by
    have h := congrArg (fun u : ℤˣ => (u : ℤ)) p.sign_eq_prod_prod_Ioi
    calc
      ((p.sign : ℤ)) = ((∏ i : Fin d, ∏ j ∈ Finset.Ioi i,
          (if p i < p j then (1 : ℤˣ) else -1) : ℤˣ) : ℤ) := h
      _ = ∏ i : Fin d, ((∏ j ∈ Finset.Ioi i,
          (if p i < p j then (1 : ℤˣ) else -1) : ℤˣ) : ℤ) := by
            exact map_prod (Units.coeHom ℤ) _ _
      _ = ∏ i : Fin d, ∏ j ∈ Finset.Ioi i,
          (if p i < p j then (1 : ℤ) else -1) := by
            apply Finset.prod_congr rfl
            intro i _
            change Units.coeHom ℤ (∏ j ∈ Finset.Ioi i,
              (if p i < p j then (1 : ℤˣ) else -1)) = _
            rw [map_prod]
            apply Finset.prod_congr rfl
            intro j _
            split_ifs <;> simp
  rw [hsign]
  apply Finset.prod_congr rfl
  intro i _
  have hfac : (∏ j ∈ Finset.Ioi i, (if p i < p j then (1 : ℤ) else -1)) =
      ∏ j ∈ Finset.Ioi i, (-1 : ℤ) ^ (if (p j : ℕ) < (p i : ℕ) then 1 else 0) := by
    apply Finset.prod_congr rfl
    intro j hj
    have hij : i < j := Finset.mem_Ioi.mp hj
    have hneij : i ≠ j := ne_of_lt hij
    have hne : (p i : ℕ) ≠ (p j : ℕ) := fun h => hneij (p.injective (Fin.ext h))
    by_cases h : (p j : ℕ) < (p i : ℕ)
    · have h2 : ¬ (p i < p j) := by
        intro hlt
        have hltn : (p i : ℕ) < (p j : ℕ) := Fin.lt_def.mp hlt
        omega
      simp [h, h2]
    · have h2 : (p i < p j) := by
        apply Fin.lt_def.mpr
        omega
      simp [h, h2]
  rw [hfac]
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  have hrank : rankS (fun j => (p j : ℕ)) i =
      ((Finset.Ioi i).filter (fun j : Fin d => (p j : ℕ) < (p i : ℕ))).card := by
    unfold rankS
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi]
  rw [hrank]
  rw [← Finset.card_filter]

lemma sufS_eq_sum_Ici {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    sufS a i = ∑ j ∈ Finset.Ici i, a j := by
  unfold sufS
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp [Finset.mem_Ici]

lemma sufS_last {n : ℕ} (a : Fin (n+1) → ℕ) :
    sufS a (Fin.last n) = a (Fin.last n) := by
  rw [sufS_eq_sum_Ici]
  have h : Finset.Ici (Fin.last n) = {Fin.last n} := by
    ext j
    simp only [Finset.mem_Ici, Finset.mem_singleton]
    constructor
    · intro hj
      exact Fin.le_antisymm (Fin.le_last j) hj
    · intro h; rw [h]
  rw [h, Finset.sum_singleton]

lemma sufS_castSucc {n : ℕ} (a : Fin (n+1) → ℕ) (i : Fin n) :
    sufS a i.castSucc = a i.castSucc + sufS a i.succ := by
  rw [sufS_eq_sum_Ici, sufS_eq_sum_Ici]
  have h : Finset.Ici i.castSucc = insert i.castSucc (Finset.Ici i.succ) := by
    ext j
    rw [Finset.mem_Ici, Finset.mem_insert, Finset.mem_Ici]
    have hc : (i.castSucc : Fin (n+1)).val = i.val := rfl
    have hs : (i.succ : Fin (n+1)).val = i.val + 1 := rfl
    constructor
    · intro hj
      by_cases hji : j = i.castSucc
      · exact Or.inl hji
      · right
        rw [Fin.le_def] at hj ⊢
        have hne : j.val ≠ i.val := fun he => hji (Fin.ext he)
        omega
    · intro hj
      rcases hj with rfl | hj
      · exact Fin.le_refl _
      · rw [Fin.le_def] at hj ⊢
        omega
  have hnot : i.castSucc ∉ Finset.Ici i.succ := by
    rw [Finset.mem_Ici, Fin.le_def]
    have hc : (i.castSucc : Fin (n+1)).val = i.val := rfl
    have hs : (i.succ : Fin (n+1)).val = i.val + 1 := rfl
    omega
  rw [h, Finset.sum_insert hnot]


lemma cond_iff {k : ℕ} (p q : Equiv.Perm (Fin (2*k+1))) :
    let a : Fin (2*k+1) → ℕ := fun j => (p j : ℕ)
    let b : Fin (2*k+1) → ℕ := fun j => (q j : ℕ)
    let h : Fin (2*k+1) → ℕ := fun i =>
      (∑ j ∈ Finset.Ici i, a j) - ∑ j ∈ Finset.Ici i, b j
    let t : Fin (2*k+1) → ℕ := Fin.snoc (fun i : Fin (2*k) => h i.succ) 0
    ((h ∈ Fintype.piFinset (fun i => Finset.range (a i + 1))) ∧
        (∀ i, a i - h i + t i = b i)) ↔
      (¬ ∃ i, sufS a i < sufS b i) ∧
        (∀ i, h i ≤ a i ∧ a i ≤ b i + h i) := by
  intro a b h t
  have hdef : ∀ i, h i = sufS a i - sufS b i := by
    intro i
    rw [sufS_eq_sum_Ici a i, sufS_eq_sum_Ici b i]
  constructor
  · rintro ⟨hmem, hC2⟩
    have hle : ∀ i, h i ≤ a i := by
      intro i
      have hi : h i ∈ Finset.range (a i + 1) := (Fintype.mem_piFinset.mp hmem) i
      simp only [Finset.mem_range] at hi
      omega
    have hd0 : 0 < 2*k+1 := by omega
    have hGE : ∀ i : Fin (2*k+1), sufS b i ≤ sufS a i := by
      intro i
      induction i using Fin.induction with
      | zero =>
        have hb0 := sufS_zero_perm hd0 q
        have ha0 := sufS_zero_perm hd0 p
        change sufS (fun j => (q j : ℕ)) (⟨0, hd0⟩ : Fin (2*k+1)) ≤
          sufS (fun j => (p j : ℕ)) (⟨0, hd0⟩ : Fin (2*k+1))
        rw [sufS_zero_perm hd0 q, sufS_zero_perm hd0 p]
      | succ j ih =>
        have hA := sufS_castSucc a j
        have hB := sufS_castSucc b j
        have ht : t j.castSucc = h j.succ := by simp [t]
        have hc2 := hC2 j.castSucc
        rw [ht, hdef j.castSucc, hdef j.succ] at hc2
        have hlej := hle j.castSucc
        rw [hdef j.castSucc] at hlej
        rw [hA, hB] at ih hc2
        by_contra hgoal
        have hlt : sufS a j.succ < sufS b j.succ := Nat.lt_of_not_ge hgoal
        have hz : sufS a j.succ - sufS b j.succ = 0 :=
          Nat.sub_eq_zero_of_le (le_of_lt hlt)
        rw [hz, add_zero] at hc2
        omega
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi⟩
      have := hGE i
      omega
    · intro i
      refine ⟨hle i, ?_⟩
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have ht : t (Fin.last (2*k)) = 0 := by simp [t]
        have hc2 := hC2 (Fin.last (2*k))
        rw [ht, add_zero, hdef (Fin.last (2*k))] at hc2
        have hlej := hle (Fin.last (2*k))
        rw [hdef (Fin.last (2*k))] at hlej
        have hpa := sufS_last a
        have hqb := sufS_last b
        have hle := hGE (Fin.last (2*k))
        rw [hpa, hqb] at hle
        rw [hdef (Fin.last (2*k)), hpa, hqb]
        rw [Nat.add_sub_of_le hle]
      · have ht : t j.castSucc = h j.succ := by simp [t]
        have hc2 := hC2 j.castSucc
        rw [ht, hdef j.castSucc, hdef j.succ] at hc2
        have hlej := hle j.castSucc
        rw [hdef j.castSucc] at hlej
        rw [hdef j.castSucc]
        have hA := sufS_castSucc a j
        have hB := sufS_castSucc b j
        rw [hA, hB] at hc2
        omega
  · rintro ⟨hno, hpair⟩
    have hmem : h ∈ Fintype.piFinset (fun i => Finset.range (a i + 1)) := by
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_range]
      have := (hpair i).1
      omega
    refine ⟨hmem, ?_⟩
    intro i
    have hGE : ∀ i, sufS b i ≤ sufS a i := by
      intro j
      by_contra hj
      exact hno ⟨j, Nat.lt_of_not_ge hj⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have ht : t (Fin.last (2*k)) = 0 := by simp [t]
      rw [ht, add_zero, hdef (Fin.last (2*k))]
      have hpa := sufS_last a
      have hqb := sufS_last b
      have hle := hGE (Fin.last (2*k))
      rw [hpa, hqb] at hle ⊢
      exact Nat.sub_sub_self hle
    · have ht : t j.castSucc = h j.succ := by simp [t]
      rw [ht, hdef j.castSucc, hdef j.succ]
      have hA := sufS_castSucc a j
      have hB := sufS_castSucc b j
      have hp := (hpair j.castSucc).1
      have hp2 := (hpair j.castSucc).2
      have hi := hGE j.castSucc
      have hsb := hGE j.succ
      rw [hdef j.castSucc] at hp hp2
      rw [hA, hB] at hi
      omega

lemma permRangeEquiv_val (d : ℕ) (p : Equiv.Perm (Fin d)) (i : Fin d) :
    ((permRangeEquiv d p i : Finset.range d) : ℕ) = (p i : ℕ) := rfl

lemma G_range_eq_perm (d : ℕ) :
    G d (Finset.range d) (Finset.range d) =
      ∑ p : Equiv.Perm (Fin d), ∑ q : Equiv.Perm (Fin d),
        pairTerm (fun i => (p i : ℕ)) (fun i => (q i : ℕ)) := by
  unfold G
  rw [← Equiv.sum_comp (permRangeEquiv d) (fun e : Fin d ≃ Finset.range d =>
    ∑ r : Fin d ≃ Finset.range d,
      pairTerm (fun i => (e i : ℕ)) (fun i => (r i : ℕ)))]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Equiv.sum_comp (permRangeEquiv d) (fun r : Fin d ≃ Finset.range d =>
    pairTerm (fun i => ((permRangeEquiv d p) i : ℕ)) (fun i => (r i : ℕ)))]
  apply Finset.sum_congr rfl
  intro q _
  simp [permRangeEquiv_val]

lemma perm_summand_eq {k : ℕ} (p q : Equiv.Perm (Fin (2*k+1))) :
    let a : Fin (2*k+1) → ℕ := fun j => (p j : ℕ)
    let b : Fin (2*k+1) → ℕ := fun j => (q j : ℕ)
    let h : Fin (2*k+1) → ℕ := fun i =>
      (∑ j ∈ Finset.Ici i, a j) - ∑ j ∈ Finset.Ici i, b j
    let t : Fin (2*k+1) → ℕ := Fin.snoc (fun i : Fin (2*k) => h i.succ) 0
    (p.sign : ℤ) *
      (if h ∈ Fintype.piFinset (fun i => Finset.range (a i + 1)) then
        ((0 : ℤ) ^ (h 0) * ∏ i, (-1 : ℤ) ^ (h i) * ((a i).choose (h i) : ℤ)) *
          (if ∀ i, a i - h i + t i = b i then (q.sign : ℤ) else 0)
      else 0) = pairTerm a b := by
  intro a b h t
  have hdef : ∀ i, h i = sufS a i - sufS b i := by
    intro i
    rw [sufS_eq_sum_Ici a i, sufS_eq_sum_Ici b i]
  by_cases hp : (¬ ∃ i, sufS a i < sufS b i) ∧ ∀ i, h i ≤ a i ∧ a i ≤ b i + h i
  · have hc := (cond_iff p q).mpr hp
    rcases hc with ⟨hmem, hcond⟩
    have h0 : h 0 = 0 := by
      have hd0 : 0 < 2*k+1 := by omega
      have hp0 := sufS_zero_perm hd0 p
      have hq0 := sufS_zero_perm hd0 q
      rw [hdef 0]
      change sufS (fun j => (p j : ℕ)) (⟨0, hd0⟩ : Fin (2*k+1)) -
        sufS (fun j => (q j : ℕ)) (⟨0, hd0⟩ : Fin (2*k+1)) = 0
      rw [hp0, hq0, Nat.sub_self]
    rw [if_pos hmem, if_pos hcond, h0]
    simp only [pow_zero, one_mul]
    rw [pairTerm, if_neg hp.1]
    rw [sign_eq_rank_prod p, sign_eq_rank_prod q]
    have hprod : (∏ i : Fin (2*k+1), (-1 : ℤ) ^ rankS (fun j => (p j : ℕ)) i) *
        ((∏ i : Fin (2*k+1), (-1 : ℤ) ^ (h i) * ((a i).choose (h i) : ℤ)) *
          (∏ i : Fin (2*k+1), (-1 : ℤ) ^ rankS (fun j => (q j : ℕ)) i))
        = ∏ i : Fin (2*k+1),
            (-1 : ℤ) ^ (h i + rankS (fun j => (p j : ℕ)) i + rankS (fun j => (q j : ℕ)) i) *
              ((a i).choose (h i) : ℤ) := by
      calc
        (∏ i : Fin (2*k+1), (-1 : ℤ) ^ rankS (fun j => (p j : ℕ)) i) *
            ((∏ i : Fin (2*k+1), (-1 : ℤ) ^ (h i) * ((a i).choose (h i) : ℤ)) *
              (∏ i : Fin (2*k+1), (-1 : ℤ) ^ rankS (fun j => (q j : ℕ)) i))
            = (∏ i : Fin (2*k+1), (-1 : ℤ) ^ rankS (fun j => (p j : ℕ)) i) *
                (∏ i : Fin (2*k+1),
                  ((-1 : ℤ) ^ (h i) * ((a i).choose (h i) : ℤ)) *
                    (-1 : ℤ) ^ rankS (fun j => (q j : ℕ)) i) := by
              congr 1
              exact (Finset.prod_mul_distrib).symm
        _ = ∏ i : Fin (2*k+1),
              ((-1 : ℤ) ^ rankS (fun j => (p j : ℕ)) i) *
                (((-1 : ℤ) ^ (h i) * ((a i).choose (h i) : ℤ)) *
                  (-1 : ℤ) ^ rankS (fun j => (q j : ℕ)) i) :=
              (Finset.prod_mul_distrib).symm
        _ = ∏ i : Fin (2*k+1),
            (-1 : ℤ) ^ (h i + rankS (fun j => (p j : ℕ)) i + rankS (fun j => (q j : ℕ)) i) *
              ((a i).choose (h i) : ℤ) := by
              apply Finset.prod_congr rfl
              intro i _
              rw [pow_add, pow_add]
              ring
    rw [hprod]
    apply Finset.prod_congr rfl
    intro i _
    rw [← hdef i, if_pos (hp.2 i)]
  · have hmemcond : ¬ (h ∈ Fintype.piFinset (fun i => Finset.range (a i + 1)) ∧
        ∀ i, a i - h i + t i = b i) :=
      fun hc => hp ((cond_iff p q).mp hc)
    rw [pairTerm]
    by_cases hno : ∃ i, sufS a i < sufS b i
    · rw [if_pos hno]
      by_cases hmem : h ∈ Fintype.piFinset (fun i => Finset.range (a i + 1))
      · have hcond : ¬ ∀ i, a i - h i + t i = b i :=
          fun hc => hmemcond ⟨hmem, hc⟩
        simp [hmem, hcond]
      · simp [hmem]
    · rw [if_neg hno]
      have hfail : ¬ ∀ i, h i ≤ a i ∧ a i ≤ b i + h i :=
        fun hall => hp ⟨hno, hall⟩
      have hzero : (∏ i : Fin (2*k+1),
          let h' := sufS a i - sufS b i
          if h' ≤ a i ∧ a i ≤ b i + h' then
            (-1 : ℤ) ^ (h' + rankS a i + rankS b i) * ((a i).choose h' : ℤ)
          else 0) = 0 := by
        have hfail' : ¬ ∀ i : Fin (2*k+1),
            sufS a i - sufS b i ≤ a i ∧ a i ≤ b i + (sufS a i - sufS b i) := by
          intro hall
          apply hfail
          intro i
          have hi := hall i
          rw [← hdef i] at hi
          exact hi
        have hnotall : ∃ i, ¬ (sufS a i - sufS b i ≤ a i ∧
            a i ≤ b i + (sufS a i - sufS b i)) := not_forall.mp hfail'
        rcases hnotall with ⟨i, hi⟩
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        by_cases h1 : sufS a i - sufS b i ≤ a i ∧
            a i ≤ b i + (sufS a i - sufS b i)
        · exact absurd h1 hi
        · rw [if_neg h1]
      rw [hzero]
      by_cases hmem : h ∈ Fintype.piFinset (fun i => Finset.range (a i + 1))
      · have hcond : ¬ ∀ i, a i - h i + t i = b i :=
          fun hc => hmemcond ⟨hmem, hc⟩
        simp [hmem, hcond]
      · simp [hmem]

lemma Frec_natrec (n : ℕ) :
    Nat.rec (motive := fun _ => Finset ℕ → Finset ℕ → ℤ)
      (fun _ _ => 1)
      (fun _ f A B =>
        let u := ∑ a ∈ A, a
        let v := ∑ b ∈ B, b
        let h := u - v
        if u < v then 0 else
          ∑ a ∈ A, ∑ b ∈ B,
            if h ≤ a ∧ a ≤ b + h then
              (-1 : ℤ) ^ (h + (A.filter (· < a)).card + (B.filter (· < b)).card) *
                (a.choose h : ℤ) * f (A.erase a) (B.erase b)
            else 0) n = Frec n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      funext A B
      rw [Frec]
      simp only [ih]

lemma Frec_succ (n : ℕ) (A B : Finset ℕ) :
    Frec (n+1) A B =
      (if (∑ a ∈ A, a) < (∑ b ∈ B, b) then 0 else
        ∑ a ∈ A, ∑ b ∈ B,
          if (∑ a ∈ A, a) - (∑ b ∈ B, b) ≤ a ∧
              a ≤ b + ((∑ a ∈ A, a) - (∑ b ∈ B, b)) then
            (-1 : ℤ) ^ ((∑ a ∈ A, a) - (∑ b ∈ B, b) +
                (A.filter (· < a)).card + (B.filter (· < b)).card) *
              (a.choose ((∑ a ∈ A, a) - (∑ b ∈ B, b)) : ℤ) *
                Frec n (A.erase a) (B.erase b)
          else 0) := by
  rw [Frec]

end Aux

open Aux

theorem OMA.solution : OMA.R_mo_385398_R1_H2_R1.H1 := by
  intro k hk
  dsimp only
  rw [Frec_natrec]
  rw [← Frec_succ (2*k)]
  rw [← G_eq_Frec (2*k+1) (Finset.range (2*k+1)) (Finset.range (2*k+1)) (by simp) (by simp),
    G_range_eq_perm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  exact perm_summand_eq p q
