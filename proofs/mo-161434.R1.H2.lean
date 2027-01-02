import OMAReductions.R_mo_161434_R1
import Mathlib

/-!
Given a computable listing F of the isolated paths of a PAC tree, let D be the set of
first-occurrence indices of F.  D is c.e. (finitely many inequalities of total computable
functions), so a computable total sequence h enumerates D (pairing with the always-present
index 0 as fallback).  Setting G k = F (h k) keeps the same range, and F is injective on D;
hence G u.1 = G u.2 is decidable via h u.1 = h u.2, and in particular recursively enumerable.
-/

namespace Aux

def diffAt (F : ℕ → ℕ → Bool) (j i n : ℕ) : Bool :=
  !(F j n == F i n)

def seen (F : ℕ → ℕ → Bool) (p : ℕ × ℕ) (s : ℕ) : Bool :=
  Nat.rec false (fun n acc => diffAt F p.1 p.2 n || acc) s

def stage (F : ℕ → ℕ → Bool) (i s : ℕ) : Bool :=
  Nat.rec true (fun j acc => acc && seen F (j, i) s) i

def enum (F : ℕ → ℕ → Bool) (k : ℕ) : ℕ :=
  if decide (k.unpair.2 ≤ k.unpair.1) && stage F k.unpair.2 k.unpair.1
  then k.unpair.2 else 0

def D (F : ℕ → ℕ → Bool) (i : ℕ) : Prop :=
  ∀ j < i, F j ≠ F i

lemma seen_succ (F : ℕ → ℕ → Bool) (p : ℕ × ℕ) (s : ℕ) :
    seen F p (s + 1) = (diffAt F p.1 p.2 s || seen F p s) := by
  unfold seen
  rw [Nat.rec_add_one]

lemma seen_eq_true (F : ℕ → ℕ → Bool) (j i s : ℕ) :
    seen F (j, i) s = true ↔ ∃ n < s, F j n ≠ F i n := by
  induction s with
  | zero => simp [seen]
  | succ s ih =>
    rw [seen_succ F (j, i) s]
    rw [Bool.or_eq_true]
    constructor
    · rintro (hd | hs)
      · refine ⟨s, Nat.lt_succ_self s, ?_⟩
        unfold diffAt at hd
        simpa using hd
      · obtain ⟨n, hn, hne⟩ := ih.mp hs
        exact ⟨n, Nat.lt_succ_of_lt hn, hne⟩
    · rintro ⟨n, hn, hne⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hn | rfl
      · exact Or.inr (ih.mpr ⟨n, hn, hne⟩)
      · left
        unfold diffAt
        simp [hne]

lemma stage_rec_succ (F : ℕ → ℕ → Bool) (t s k : ℕ) :
    Nat.rec true (fun j acc => acc && seen F (j, t) s) (Nat.succ k) =
      (Nat.rec true (fun j acc => acc && seen F (j, t) s) k && seen F (k, t) s) := rfl

lemma stage_aux_eq_true (F : ℕ → ℕ → Bool) (t s : ℕ) :
    ∀ k, Nat.rec true (fun j acc => acc && seen F (j, t) s) k = true ↔
      ∀ j < k, seen F (j, t) s = true := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [stage_rec_succ F t s k, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact h1 j hj
      · exact h2
    · intro h
      exact ⟨fun j hj => h j (Nat.lt_succ_of_lt hj), h k (Nat.lt_succ_self k)⟩

lemma stage_eq_true (F : ℕ → ℕ → Bool) (i s : ℕ) :
    stage F i s = true ↔ ∀ j < i, seen F (j, i) s = true := by
  unfold stage
  exact stage_aux_eq_true F i s i

lemma exists_bound_lt (P : ℕ → ℕ → Prop) :
    ∀ i, (∀ j < i, ∃ n, P j n) → ∃ s, ∀ j < i, ∃ n < s, P j n := by
  intro i
  induction i with
  | zero => intro _; exact ⟨0, by intro j hj; omega⟩
  | succ i ih =>
    intro h
    obtain ⟨s, hs⟩ := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    obtain ⟨n, hn⟩ := h i (Nat.lt_succ_self i)
    refine ⟨max s (n + 1), ?_⟩
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · obtain ⟨m, hm, hP⟩ := hs j hj
      exact ⟨m, Nat.lt_of_lt_of_le hm (Nat.le_max_left _ _), hP⟩
    · exact ⟨n, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_max_right _ _), hn⟩

lemma D_iff_stage (F : ℕ → ℕ → Bool) (i : ℕ) :
    D F i ↔ ∃ s, stage F i s = true := by
  constructor
  · intro hD
    have hne : ∀ j < i, ∃ n, F j n ≠ F i n := by
      intro j hj
      by_contra h
      push_neg at h
      exact hD j hj (funext h)
    obtain ⟨s, hs⟩ := exists_bound_lt (fun j n => F j n ≠ F i n) i hne
    refine ⟨s, (stage_eq_true F i s).mpr ?_⟩
    intro j hj
    exact (seen_eq_true F j i s).mpr (hs j hj)
  · rintro ⟨s, hs⟩ j hj
    have h := (stage_eq_true F i s).mp hs j hj
    obtain ⟨n, _, hne⟩ := (seen_eq_true F j i s).mp h
    intro heq
    exact hne (by rw [heq])

lemma stage_mono (F : ℕ → ℕ → Bool) {i s t : ℕ} (hst : s ≤ t)
    (h : stage F i s = true) : stage F i t = true := by
  rw [stage_eq_true] at h ⊢
  intro j hj
  obtain ⟨n, hn, hne⟩ := (seen_eq_true F j i s).mp (h j hj)
  exact (seen_eq_true F j i t).mpr ⟨n, Nat.lt_of_lt_of_le hn hst, hne⟩

lemma enum_mem_D (F : ℕ → ℕ → Bool) (k : ℕ) : D F (enum F k) := by
  unfold enum
  split_ifs with h
  · rw [Bool.and_eq_true] at h
    exact (D_iff_stage F _).mpr ⟨k.unpair.1, h.2⟩
  · intro j hj
    omega

lemma enum_cover (F : ℕ → ℕ → Bool) {i : ℕ} (hi : D F i) :
    ∃ k, enum F k = i := by
  obtain ⟨s, hs⟩ := (D_iff_stage F i).mp hi
  refine ⟨Nat.pair (max i s) i, ?_⟩
  unfold enum
  rw [Nat.unpair_pair]
  have hle : i ≤ max i s := Nat.le_max_left i s
  have hst : stage F i (max i s) = true :=
    stage_mono F (Nat.le_max_right i s) hs
  simp [hle, hst]

lemma enum_D_injective (F : ℕ → ℕ → Bool) {a b : ℕ}
    (ha : D F a) (hb : D F b) (heq : F a = F b) : a = b := by
  rcases lt_trichotomy a b with hlt | heqab | hgt
  · exact False.elim (hb a hlt heq)
  · exact heqab
  · exact False.elim (ha b hgt heq.symm)

lemma computable_diff (F : ℕ → ℕ → Bool) (hF : Computable₂ F) :
    Computable (fun z : ((ℕ × ℕ) × ℕ) => diffAt F z.1.1 z.1.2 z.2) := by
  have hj : Computable (fun z : ((ℕ × ℕ) × ℕ) => z.1.1) :=
    Computable.fst.comp Computable.fst
  have hi : Computable (fun z : ((ℕ × ℕ) × ℕ) => z.1.2) :=
    Computable.snd.comp Computable.fst
  have hn : Computable (fun z : ((ℕ × ℕ) × ℕ) => z.2) := Computable.snd
  have h1 : Computable (fun z : ((ℕ × ℕ) × ℕ) => F z.1.1 z.2) :=
    hF.comp hj hn
  have h2 : Computable (fun z : ((ℕ × ℕ) × ℕ) => F z.1.2 z.2) :=
    hF.comp hi hn
  have hbeq : Computable (fun z : ((ℕ × ℕ) × ℕ) => F z.1.1 z.2 == F z.1.2 z.2) :=
    (Primrec.beq.to_comp (α := Bool) (β := Bool)).comp h1 h2
  exact Primrec.not.to_comp.comp hbeq

lemma computable_seen (F : ℕ → ℕ → Bool) (hF : Computable₂ F) :
    Computable₂ (seen F) := by
  have hf : Computable (fun a : (ℕ × ℕ) × ℕ => a.2) := Computable.snd
  have hg : Computable (fun _ : (ℕ × ℕ) × ℕ => false) := Computable.const false
  have hstep : Computable₂ (fun (a : (ℕ × ℕ) × ℕ) (q : ℕ × Bool) =>
      diffAt F a.1.1 a.1.2 q.1 || q.2) := by
    have hj : Computable (fun z : ((ℕ × ℕ) × ℕ) × (ℕ × Bool) => z.1.1.1) :=
      Computable.fst.comp (Computable.fst.comp Computable.fst)
    have hi : Computable (fun z : ((ℕ × ℕ) × ℕ) × (ℕ × Bool) => z.1.1.2) :=
      Computable.snd.comp (Computable.fst.comp Computable.fst)
    have hn : Computable (fun z : ((ℕ × ℕ) × ℕ) × (ℕ × Bool) => z.2.1) :=
      Computable.fst.comp Computable.snd
    have hacc : Computable (fun z : ((ℕ × ℕ) × ℕ) × (ℕ × Bool) => z.2.2) :=
      Computable.snd.comp Computable.snd
    have hd : Computable (fun z : ((ℕ × ℕ) × ℕ) × (ℕ × Bool) =>
        !(F z.1.1.1 z.2.1 == F z.1.1.2 z.2.1)) := by
      have hb : Computable (fun z : ((ℕ × ℕ) × ℕ) × (ℕ × Bool) =>
          F z.1.1.1 z.2.1 == F z.1.1.2 z.2.1) :=
        (Primrec.beq.to_comp (α := Bool) (β := Bool)).comp
          (hF.comp hj hn) (hF.comp hi hn)
      exact Primrec.not.to_comp.comp hb
    have ho : Computable (fun z : ((ℕ × ℕ) × ℕ) × (ℕ × Bool) =>
        (!(F z.1.1.1 z.2.1 == F z.1.1.2 z.2.1)) || z.2.2) :=
      (Primrec.or.to_comp (α := Bool) (β := Bool)).comp hd hacc
    exact ho.to₂
  have hres := Computable.nat_rec (α := (ℕ × ℕ) × ℕ) (σ := Bool)
    (f := fun a => a.2) (g := fun _ => false)
    (h := fun a q => diffAt F a.1.1 a.1.2 q.1 || q.2) hf hg hstep
  exact hres.to₂

lemma computable_stage (F : ℕ → ℕ → Bool) (hF : Computable₂ F) :
    Computable₂ (stage F) := by
  have hf : Computable (fun a : ℕ × ℕ => a.1) := Computable.fst
  have hg : Computable (fun _ : ℕ × ℕ => true) := Computable.const true
  have hstep : Computable₂ (fun (a : ℕ × ℕ) (q : ℕ × Bool) =>
      q.2 && seen F (q.1, a.1) a.2) := by
    have hseen : Computable (fun z : (ℕ × ℕ) × (ℕ × Bool) =>
        seen F (z.2.1, z.1.1) z.1.2) := by
      have hA : Computable (fun z : (ℕ × ℕ) × (ℕ × Bool) => z.2.1) :=
        Computable.fst.comp Computable.snd
      have hB : Computable (fun z : (ℕ × ℕ) × (ℕ × Bool) => z.1.1) :=
        Computable.fst.comp Computable.fst
      have hC : Computable (fun z : (ℕ × ℕ) × (ℕ × Bool) => z.1.2) :=
        Computable.snd.comp Computable.fst
      exact (computable_seen F hF).comp (hA.pair hB) hC
    have hacc : Computable (fun z : (ℕ × ℕ) × (ℕ × Bool) => z.2.2) :=
      Computable.snd.comp Computable.snd
    have hand : Computable (fun z : (ℕ × ℕ) × (ℕ × Bool) =>
        z.2.2 && seen F (z.2.1, z.1.1) z.1.2) :=
      (Primrec.and.to_comp (α := Bool) (β := Bool)).comp hacc hseen
    exact hand.to₂
  have hres := Computable.nat_rec (α := ℕ × ℕ) (σ := Bool)
    (f := fun a => a.1) (g := fun _ => true)
    (h := fun a q => q.2 && seen F (q.1, a.1) a.2) hf hg hstep
  exact hres.to₂

lemma computable_enum (F : ℕ → ℕ → Bool) (hF : Computable₂ F) :
    Computable (enum F) := by
  have ht : Computable (fun k : ℕ => k.unpair.1) :=
    Computable.fst.comp Computable.unpair
  have hi : Computable (fun k : ℕ => k.unpair.2) :=
    Computable.snd.comp Computable.unpair
  have hle : Computable (fun k : ℕ => decide (k.unpair.2 ≤ k.unpair.1)) := by
    have hb : Computable₂ (fun a b : ℕ => decide (a ≤ b)) :=
      Primrec.nat_le.decide.to_comp
    exact hb.comp hi ht
  have hstage : Computable (fun k : ℕ => stage F k.unpair.2 k.unpair.1) :=
    (computable_stage F hF).comp hi ht
  have hc : Computable (fun k : ℕ =>
      decide (k.unpair.2 ≤ k.unpair.1) && stage F k.unpair.2 k.unpair.1) :=
    (Primrec.and.to_comp (α := Bool) (β := Bool)).comp hle hstage
  have hres := Computable.cond (α := ℕ) (σ := ℕ) hc hi (Computable.const 0)
  exact hres.of_eq fun k => by
    unfold enum
    by_cases h : (decide (k.unpair.2 ≤ k.unpair.1) && stage F k.unpair.2 k.unpair.1) = true
    · simp [h]
    · simp [h]

end Aux

theorem OMA.solution : OMA.R_mo_161434_R1.H2 := by
  intro T hT listing
  obtain ⟨F, hF, hpaths, hcover⟩ := listing
  classical
  let h := Aux.enum F
  have hh : Computable h := Aux.computable_enum F hF
  let G : ℕ → ℕ → Bool := fun k n => F (h k) n
  have hG : Computable₂ G := by
    have : Computable (fun z : ℕ × ℕ => F (h z.1) z.2) :=
      hF.comp (hh.comp Computable.fst) Computable.snd
    exact this.to₂
  have hpathsG : ∀ k, OMA.S_mo_161434.IsIsolatedPath T (G k) := by
    intro k
    simpa [G] using hpaths (h k)
  have hcoverG : ∀ p, OMA.S_mo_161434.IsIsolatedPath T p → ∃ k, G k = p := by
    intro p hp
    have hex : ∃ i, F i = p := hcover p hp
    have hi0 : F (Nat.find hex) = p := Nat.find_spec hex
    have hDi : Aux.D F (Nat.find hex) := by
      intro j hj hjeq
      exact Nat.find_min hex hj (hjeq.trans hi0)
    obtain ⟨k, hk⟩ := Aux.enum_cover F hDi
    refine ⟨k, ?_⟩
    funext n
    simp [G, h, hk, hi0]
  have heqiff : ∀ u : ℕ × ℕ, G u.1 = G u.2 ↔ h u.1 = h u.2 := by
    intro u
    constructor
    · intro heq
      exact Aux.enum_D_injective F (Aux.enum_mem_D F _) (Aux.enum_mem_D F _) heq
    · intro heq
      simp [G, heq]
  have hpred : ComputablePred (fun u : ℕ × ℕ => h u.1 = h u.2) := by
    have hbeq : Computable (fun u : ℕ × ℕ => h u.1 == h u.2) :=
      (Primrec.beq.to_comp (α := ℕ) (β := ℕ)).comp
        (hh.comp Computable.fst) (hh.comp Computable.snd)
    refine ComputablePred.computable_iff.mpr ⟨fun u : ℕ × ℕ => h u.1 == h u.2, hbeq, ?_⟩
    funext u
    apply propext
    simp [beq_iff_eq]
  have hdecG : ComputablePred (fun u : ℕ × ℕ => G u.1 = G u.2) :=
    hpred.of_eq (fun u => (heqiff u).symm)
  exact ⟨G, hG, hpathsG, hcoverG, hdecG.to_re⟩
