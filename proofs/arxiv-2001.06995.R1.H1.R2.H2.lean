import OMAReductions.R_arxiv_2001_06995_R1_H1_R2

-- Parts of this file are adapted from proofs/arxiv-2001.06995.R1.H1.R2.H1.lean
-- by @tyagishubham177: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2001.06995.R1.H1.R2.H1.lean
-- Credit: @tyagishubham177

/-!
For a cyclic Steiner triple system on ZMod v with v prime and v % 6 = 1,
distinct translation orbits have disjoint difference classes, and every orbit
gives a sorted triple a < b < c <= v/2 with c = min (a + b) (v - (a + b)).
Taking, in each of the v/6 orbits, the representative {0, a, a + b} or its
negative that lies in the system gives the required a, b, c and B.
-/

open Finset OMA.S_arxiv_2001_06995
open scoped Classical

namespace Aux

lemma mem_translate {v : ℕ} (a x : ZMod v) (B : Finset (ZMod v)) :
    x ∈ translate a B ↔ ∃ y ∈ B, y + a = x :=
  Finset.mem_map (f := (Equiv.addRight a).toEmbedding) (s := B) (b := x)

lemma translate_add {v : ℕ} (a b : ZMod v) (B : Finset (ZMod v)) :
    translate b (translate a B) = translate (a + b) B := by
  ext x
  simp only [mem_translate]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, (add_assoc z a b).symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z + a, ⟨z, hz, rfl⟩, add_assoc z a b⟩

lemma translate_zero {v : ℕ} (B : Finset (ZMod v)) :
    translate (0 : ZMod v) B = B := by
  ext x
  simp only [mem_translate]
  constructor
  · rintro ⟨y, hy, h⟩
    rw [← h]
    simpa using hy
  · intro hx
    exact ⟨x, hx, by simp⟩

lemma translate_sub_eq {v : ℕ} {B C : Finset (ZMod v)} {a b : ZMod v}
    (h : translate a B = translate b C) : translate (a - b) B = C := by
  have h2 := congrArg (OMA.S_arxiv_2001_06995.translate (-b)) h
  rw [translate_add a (-b), translate_add b (-b), add_neg_cancel, translate_zero] at h2
  simpa [sub_eq_add_neg] using h2

lemma translate_eq_self_zero {v : ℕ} [Fact v.Prime] [NeZero v] (hv : 3 < v)
    {B : Finset (ZMod v)} (hcard : B.card = 3) {d : ZMod v}
    (h : translate d B = B) : d = 0 := by
  by_contra hd
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hx⟩ := hBne
  have shift_mul : ∀ n : ℕ, translate ((n : ZMod v) * d) B = B := by
    intro n
    induction n with
    | zero => simpa using translate_zero B
    | succ n ih =>
        have hcast : (((n + 1 : ℕ) : ZMod v) * d) = (n : ZMod v) * d + d := by
          push_cast; ring
        rw [hcast, ← translate_add ((n : ZMod v) * d) d B, ih, h]
  have huniv : B = Finset.univ := by
    ext t
    simp only [Finset.mem_univ, iff_true]
    have hmem : x + (t - x) ∈ translate (t - x) B := by
      rw [mem_translate]
      exact ⟨x, hx, by ring⟩
    let s : ZMod v := (t - x) * d⁻¹
    have hs : ((s.val : ℕ) : ZMod v) * d = t - x := by
      rw [ZMod.natCast_zmod_val]
      dsimp [s]
      field_simp
    have htr : translate (t - x) B = B := by
      have := shift_mul s.val
      rw [hs] at this
      exact this
    rw [htr] at hmem
    have : x + (t - x) = t := by ring
    simpa [this] using hmem
  have hcarduniv : B.card = v := by
    rw [huniv, Finset.card_univ, ZMod.card]
  omega

def crep {v : ℕ} (x : ZMod v) : ℕ := min x.val (v - x.val)

lemma crep_le_half {v : ℕ} [NeZero v] (x : ZMod v) : crep x ≤ v / 2 := by
  unfold crep
  have hx := ZMod.val_lt x
  by_cases h : x.val ≤ v / 2
  · exact le_trans (min_le_left _ _) h
  · exact le_trans (min_le_right _ _) (by omega)

lemma crep_pos {v : ℕ} [NeZero v] {x : ZMod v} (hx : x ≠ 0) : 0 < crep x := by
  unfold crep
  rw [Nat.lt_min]
  have hval : 0 < x.val := Nat.pos_of_ne_zero (by
    intro h0
    exact hx ((ZMod.val_eq_zero x).mp h0))
  have hlt := ZMod.val_lt x
  constructor <;> omega

lemma crep_eq_zero_iff {v : ℕ} [NeZero v] (x : ZMod v) : crep x = 0 ↔ x = 0 := by
  constructor
  · intro h
    unfold crep at h
    have hlt := ZMod.val_lt x
    rw [Nat.min_eq_zero_iff] at h
    rcases h with h0 | h0
    · exact ZMod.val_eq_zero x |>.mp h0
    · have : x.val = v := by omega
      omega
  · rintro rfl
    simp [crep]

lemma crep_neg {v : ℕ} [NeZero v] (x : ZMod v) : crep (-x) = crep x := by
  by_cases hx : x = 0
  · subst hx; simp
  · haveI : NeZero x := ⟨hx⟩
    have hlt := ZMod.val_lt x
    unfold crep
    rw [ZMod.val_neg_of_ne_zero x]
    have : v - (v - x.val) = x.val := by omega
    rw [this, min_comm]

lemma crep_sign {v : ℕ} [NeZero v] (x : ZMod v) :
    ((crep x : ℕ) : ZMod v) = x ∨ ((crep x : ℕ) : ZMod v) = -x := by
  by_cases hx : x = 0
  · subst hx
    left
    have h0 : crep (0 : ZMod v) = 0 := by simp [crep]
    rw [h0]
    simp
  · have hlt := ZMod.val_lt x
    unfold crep
    by_cases h : x.val ≤ v - x.val
    · left
      rw [min_eq_left h, ZMod.natCast_zmod_val]
    · right
      have hle : v - x.val ≤ x.val := le_of_lt (lt_of_not_ge h)
      rw [min_eq_right hle]
      have hcast : ((v - x.val : ℕ) : ZMod v) = -(x.val : ZMod v) := by
        rw [Nat.cast_sub (le_of_lt hlt)]
        simp [ZMod.natCast_self]
      rw [hcast, ZMod.natCast_zmod_val]

lemma crep_sign_eq {v : ℕ} [NeZero v] {x y : ZMod v}
    (hx : x ≠ 0) (hy : y ≠ 0) (h : crep x = crep y) : y = x ∨ y = -x := by
  have hxs := crep_sign x
  have hys := crep_sign y
  rw [h] at hxs
  rcases hxs with hx1 | hx1 <;> rcases hys with hy1 | hy1
  · left; exact hy1.symm.trans hx1
  · right
    have hyx : y = -((crep y : ℕ) : ZMod v) := by
      simpa using (congrArg Neg.neg hy1).symm
    rw [← hx1]
    exact hyx
  · right; exact hy1.symm.trans hx1
  · left
    have hxneg : x = -((crep y : ℕ) : ZMod v) := by
      simpa using (congrArg Neg.neg hx1).symm
    have hyneg : y = -((crep y : ℕ) : ZMod v) := by
      simpa using (congrArg Neg.neg hy1).symm
    exact hyneg.trans hxneg.symm

lemma crep_natCast_of_lt {v a : ℕ} [NeZero v] (ha : a < v) :
    crep (a : ZMod v) = min a (v - a) := by
  unfold crep
  rw [ZMod.val_natCast_of_lt ha]

lemma crep_natCast_small {v a : ℕ} [NeZero v] (h0 : 0 < a) (ha : a ≤ v / 2) :
    crep (a : ZMod v) = a := by
  have hav : a < v := by omega
  rw [crep_natCast_of_lt hav]
  have hle : a ≤ v - a := by omega
  exact min_eq_left hle

lemma crep_sub_or_sum {v : ℕ} [NeZero v] (hvodd : v % 2 = 1)
    {p q : ℕ} {x y : ZMod v}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p ≠ q)
    (hple : p ≤ v / 2) (hqle : q ≤ v / 2)
    (hx : crep x = p) (hy : crep y = q) :
    crep (y - x) = (if p ≤ q then q - p else p - q) ∨
      crep (y - x) = min (p + q) (v - (p + q)) := by
  have hpq_lt : p < v := by omega
  have hq_lt : q < v := by omega
  have hsum_lt : p + q < v := by omega
  have hxs := crep_sign x
  have hys := crep_sign y
  rw [hx] at hxs
  rw [hy] at hys
  have hxform : x = ((p : ℕ) : ZMod v) ∨ x = -((p : ℕ) : ZMod v) := by
    rcases hxs with h | h
    · left; exact h.symm
    · right; simpa using (congrArg Neg.neg h).symm
  have hyform : y = ((q : ℕ) : ZMod v) ∨ y = -((q : ℕ) : ZMod v) := by
    rcases hys with h | h
    · left; exact h.symm
    · right; simpa using (congrArg Neg.neg h).symm
  rcases hxform with hx2 | hx2 <;> rcases hyform with hy2 | hy2
  · by_cases hpq : p ≤ q
    · left
      rw [if_pos hpq]
      have hyx : y - x = ((q - p : ℕ) : ZMod v) := by
        rw [hx2, hy2, Nat.cast_sub hpq]
      rw [hyx]
      exact crep_natCast_small (by omega) (by omega)
    · left
      rw [if_neg hpq]
      have hqp : q ≤ p := le_of_lt (lt_of_not_ge hpq)
      have hyx : y - x = -(((p - q : ℕ)) : ZMod v) := by
        rw [hx2, hy2, Nat.cast_sub hqp]; ring
      rw [hyx, crep_neg]
      exact crep_natCast_small (by omega) (by omega)
  · right
    have hyx : y - x = -(((p + q : ℕ)) : ZMod v) := by
      rw [hx2, hy2]; push_cast; ring
    rw [hyx, crep_neg, crep_natCast_of_lt hsum_lt]
  · right
    have hyx : y - x = (((p + q : ℕ)) : ZMod v) := by
      rw [hx2, hy2]; push_cast; ring
    rw [hyx, crep_natCast_of_lt hsum_lt]
  · by_cases hpq : p ≤ q
    · left
      rw [if_pos hpq]
      have hyx : y - x = -(((q - p : ℕ)) : ZMod v) := by
        rw [hx2, hy2, Nat.cast_sub hpq]; ring
      rw [hyx, crep_neg]
      exact crep_natCast_small (by omega) (by omega)
    · left
      rw [if_neg hpq]
      have hqp : q ≤ p := le_of_lt (lt_of_not_ge hpq)
      have hyx : y - x = ((p - q : ℕ) : ZMod v) := by
        rw [hx2, hy2, Nat.cast_sub hqp]; ring
      rw [hyx]
      exact crep_natCast_small (by omega) (by omega)

lemma two_class_eq_false {v : ℕ} [Fact v.Prime] [NeZero v] (hv : 3 < v)
    {blocks : Finset (Finset (ZMod v))} (hsts : IsCyclicSteinerTripleSystem blocks)
    {B : Finset (ZMod v)} (hB : B ∈ blocks)
    {x y z : ZMod v} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hBset : B = {x, y, z})
    (hcls : crep (y - x) = crep (z - x)) : False := by
  have hyx : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hzx : z - x ≠ 0 := sub_ne_zero.mpr hxz.symm
  obtain h | h := crep_sign_eq hyx hzx hcls
  · have hzy : z = y := by
      simpa using congrArg (fun t => t + x) h
    exact hyz hzy.symm
  · have hxmem : x ∈ B := by rw [hBset]; simp
    have hymem : y ∈ B := by rw [hBset]; simp
    have hzmem : z ∈ B := by rw [hBset]; simp
    let d : ZMod v := y - x
    have hd : y - x ≠ 0 := hyx
    have hzd : z + d = x := by
      dsimp [d]
      linear_combination h
    have hxT : x ∈ translate d B :=
      (mem_translate d x B).mpr ⟨z, hzmem, hzd⟩
    have hyT : y ∈ translate d B :=
      (mem_translate d y B).mpr ⟨x, hxmem, by dsimp [d]; ring⟩
    obtain ⟨C, _, huniq⟩ := hsts.2.1 x y hxy
    have hBprop : B ∈ blocks ∧ x ∈ B ∧ y ∈ B := ⟨hB, hxmem, hymem⟩
    have hTprop : translate d B ∈ blocks ∧ x ∈ translate d B ∧ y ∈ translate d B :=
      ⟨hsts.2.2 B hB d, hxT, hyT⟩
    have hBC : B = C := huniq B hBprop
    have hTC : translate d B = C := huniq (translate d B) hTprop
    have hTB : translate d B = B := hTC.trans hBC.symm
    have hd0 : d = 0 := translate_eq_self_zero hv (hsts.1 B hB) hTB
    exact hd hd0

lemma sorted_relation {v : ℕ} [NeZero v] (hvodd : v % 2 = 1)
    {p q r a b c : ℕ}
    (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p ≠ q)
    (hple : p ≤ v / 2) (hqle : q ≤ v / 2)
    (hpqr : r = (if p ≤ q then q - p else p - q) ∨
      r = min (p + q) (v - (p + q)))
    (hab : a < b) (hbc : b < c)
    (hset : ({a, b, c} : Finset ℕ) = {p, q, r}) :
    c ≤ v / 2 ∧ c = min (a + b) (v - (a + b)) := by
  have ha_mem : a = p ∨ a = q ∨ a = r := by
    have : a ∈ ({p, q, r} : Finset ℕ) := by rw [← hset]; simp
    simpa using this
  have hb_mem : b = p ∨ b = q ∨ b = r := by
    have : b ∈ ({p, q, r} : Finset ℕ) := by rw [← hset]; simp
    simpa using this
  have hc_mem : c = p ∨ c = q ∨ c = r := by
    have : c ∈ ({p, q, r} : Finset ℕ) := by rw [← hset]; simp
    simpa using this
  have hp_mem : p = a ∨ p = b ∨ p = c := by
    have : p ∈ ({a, b, c} : Finset ℕ) := by rw [hset]; simp
    simpa using this
  have hq_mem : q = a ∨ q = b ∨ q = c := by
    have : q ∈ ({a, b, c} : Finset ℕ) := by rw [hset]; simp
    simpa using this
  have hr_mem : r = a ∨ r = b ∨ r = c := by
    have : r ∈ ({a, b, c} : Finset ℕ) := by rw [hset]; simp
    simpa using this
  by_cases hpqle : p ≤ q
  · rw [if_pos hpqle] at hpqr
    rcases hpqr with hpqr | hpqr
    · have hrc : r < q := by omega
      have hc_q : c = q := by omega
      have hab_eq : a + b = q := by omega
      have hmin : min (a + b) (v - (a + b)) = c := by
        rw [hc_q, hab_eq]
        exact min_eq_left (by omega)
      rw [hmin]
      constructor <;> omega
    · by_cases hmin : p + q ≤ v - (p + q)
      · rw [min_eq_left hmin] at hpqr
        constructor
        · omega
        · by_cases hsum : a + b ≤ v - (a + b)
          · rw [min_eq_left hsum]; omega
          · rw [min_eq_right (le_of_lt (lt_of_not_ge hsum))]; omega
      · have hminle : v - (p + q) ≤ p + q := le_of_lt (lt_of_not_ge hmin)
        rw [min_eq_right hminle] at hpqr
        constructor
        · omega
        · by_cases hsum : a + b ≤ v - (a + b)
          · rw [min_eq_left hsum]; omega
          · rw [min_eq_right (le_of_lt (lt_of_not_ge hsum))]; omega
  · have hqlp : q < p := lt_of_not_ge hpqle
    rw [if_neg hpqle] at hpqr
    rcases hpqr with hpqr | hpqr
    · have hrc : r < p := by omega
      have hc_p : c = p := by omega
      have hab_eq : a + b = p := by omega
      rw [hc_p, hab_eq]
      have hmin : min p (v - p) = p := min_eq_left (by omega)
      rw [hmin]
      constructor <;> omega
    · by_cases hmin : p + q ≤ v - (p + q)
      · rw [min_eq_left hmin] at hpqr
        constructor
        · omega
        · by_cases hsum : a + b ≤ v - (a + b)
          · rw [min_eq_left hsum]; omega
          · rw [min_eq_right (le_of_lt (lt_of_not_ge hsum))]; omega
      · have hminle : v - (p + q) ≤ p + q := le_of_lt (lt_of_not_ge hmin)
        rw [min_eq_right hminle] at hpqr
        constructor
        · omega
        · by_cases hsum : a + b ≤ v - (a + b)
          · rw [min_eq_left hsum]; omega
          · rw [min_eq_right (le_of_lt (lt_of_not_ge hsum))]; omega

lemma translate_triple {v : ℕ} (t x y z : ZMod v) :
    translate t ({x, y, z} : Finset (ZMod v)) = {x + t, y + t, z + t} := by
  ext u
  simp only [mem_translate, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases hw with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · intro hu
    rcases hu with rfl | rfl | rfl
    · exact ⟨x, Or.inl rfl, rfl⟩
    · exact ⟨y, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨z, Or.inr (Or.inr rfl), rfl⟩

lemma block_classes_distinct {v : ℕ} [Fact v.Prime] [NeZero v] (hv : 3 < v)
    {blocks : Finset (Finset (ZMod v))} (hsts : IsCyclicSteinerTripleSystem blocks)
    {B : Finset (ZMod v)} (hB : B ∈ blocks)
    {x y z : ZMod v} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hBset : B = {x, y, z}) :
    crep (y - x) ≠ crep (z - x) ∧ crep (y - x) ≠ crep (z - y) ∧
      crep (z - x) ≠ crep (z - y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact two_class_eq_false hv hsts hB hxy hxz hyz hBset h
  · intro h
    have h' : crep (x - y) = crep (z - y) := by
      rw [show x - y = -(y - x) by ring, crep_neg, h]
    have hBy : B = {y, x, z} := by
      rw [hBset]
      ext t
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact two_class_eq_false (x := y) (y := x) (z := z) hv hsts hB hxy.symm hyz hxz hBy h'
  · intro h
    have h' : crep (x - z) = crep (y - z) := by
      rw [show x - z = -(z - x) by ring, crep_neg, show y - z = -(z - y) by ring,
        crep_neg, h]
    have hBz : B = {z, x, y} := by
      rw [hBset]
      ext t
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact two_class_eq_false (x := z) (y := x) (z := y) hv hsts hB hxz.symm hyz.symm hxy hBz h'

lemma shape_w {v : ℕ} [Fact v.Prime] [NeZero v] (hvodd : v % 2 = 1)
    {a b c : ℕ} (ha0 : 0 < a) (hab : a < b) (hbc : b < c)
    (hcle : c ≤ v / 2)
    (hrel : c = min (a + b) (v - (a + b)))
    {w : ZMod v}
    (hq : crep w = b ∨ crep w = c)
    (hr : crep (w - (a : ZMod v)) = b ∨ crep (w - (a : ZMod v)) = c)
    (hne : crep w ≠ crep (w - (a : ZMod v))) :
    w = ((a + b : ℕ) : ZMod v) ∨ w = -((b : ℕ) : ZMod v) := by
  have sign_of : ∀ k : ℕ, crep w = k →
      w = ((k : ℕ) : ZMod v) ∨ w = -((k : ℕ) : ZMod v) := by
    intro k hk
    have h := crep_sign w
    rw [hk] at h
    rcases h with h1 | h1
    · left; exact h1.symm
    · right; simpa using (congrArg Neg.neg h1).symm
  have hac_lt : a + c < v := by omega
  have aab_lt : a + b < v := by omega
  have hclt : c < v := by omega
  have hb_lt : b < v := by omega
  have ha_lt : a < v := by omega
  rcases hq with hqb | hqc
  · rcases sign_of b hqb with hw | hw
    · exfalso
      have hcalc : crep (w - (a : ZMod v)) = b - a := by
        rw [hw]
        have hcast : ((b : ℕ) : ZMod v) - ((a : ℕ) : ZMod v) =
            ((b - a : ℕ) : ZMod v) := by
          rw [Nat.cast_sub (le_of_lt hab)]
        rw [hcast]
        exact crep_natCast_small (by omega) (by omega)
      rw [hcalc] at hr
      omega
    · right; exact hw
  · rcases sign_of c hqc with hw | hw
    · left
      have hcalc : crep (w - (a : ZMod v)) = c - a := by
        rw [hw]
        have hcast : ((c : ℕ) : ZMod v) - ((a : ℕ) : ZMod v) =
            ((c - a : ℕ) : ZMod v) := by
          rw [Nat.cast_sub (le_of_lt (lt_trans hab hbc))]
        rw [hcast]
        exact crep_natCast_small (by omega) (by omega)
      rw [hcalc] at hr
      rcases hr with hr1 | hr1
      · have hceq : c = a + b := by omega
        rw [hw, hceq]
      · omega
    · left
      have hnc : crep (w - (a : ZMod v)) ≠ c := by
        intro hh
        exact hne (hqc.trans hh.symm)
      have hrb : crep (w - (a : ZMod v)) = b := by
        rcases hr with h | h
        · exact h
        · exact False.elim (hnc h)
      have hcalc : crep (w - (a : ZMod v)) = min (a + c) (v - (a + c)) := by
        rw [hw]
        have hcast : -((c : ℕ) : ZMod v) - ((a : ℕ) : ZMod v) =
            -(((a + c : ℕ)) : ZMod v) := by
          push_cast; ring
        rw [hcast, crep_neg, crep_natCast_of_lt hac_lt]
      rw [hcalc] at hrb
      by_cases hsum : a + c ≤ v - (a + c)
      · rw [min_eq_left hsum] at hrb
        omega
      · have hsumle : v - (a + c) ≤ a + c := le_of_lt (lt_of_not_ge hsum)
        rw [min_eq_right hsumle] at hrb
        have hsumv : (a + b) + c = v := by omega
        have hzero : ((((a + b) + c : ℕ)) : ZMod v) = 0 := by
          rw [show (a + b) + c = v from hsumv, ZMod.natCast_self]
        have hcast : ((a + b : ℕ) : ZMod v) + ((c : ℕ) : ZMod v) = 0 := by
          simpa [Nat.cast_add] using hzero
        rw [hw]
        have h1 : ((a + b : ℕ) : ZMod v) = -((c : ℕ) : ZMod v) :=
          eq_neg_of_add_eq_zero_left hcast
        exact h1.symm

lemma finish_C {v : ℕ} [Fact v.Prime] [NeZero v] (hvodd : v % 2 = 1)
    {a b c : ℕ} (ha0 : 0 < a) (hab : a < b) (hbc : b < c)
    (hcle : c ≤ v / 2)
    (hrel : c = min (a + b) (v - (a + b)))
    {C : Finset (ZMod v)} {w : ZMod v}
    (hCeq : C = {(0 : ZMod v), (a : ZMod v), w})
    (hqbc : crep w = b ∨ crep w = c)
    (hrbc : crep (w - (a : ZMod v)) = b ∨ crep (w - (a : ZMod v)) = c)
    (hne : crep w ≠ crep (w - (a : ZMod v))) :
    C = {(0 : ZMod v), (a : ZMod v), (a : ZMod v) + (b : ZMod v)} ∨
      translate (-(a : ZMod v)) C =
        ({(0 : ZMod v), (a : ZMod v), (a : ZMod v) + (b : ZMod v)} :
          Finset (ZMod v)).image (fun x => -x) := by
  have hsw := shape_w hvodd ha0 hab hbc hcle hrel hqbc hrbc hne
  have hAb : ((a : ℕ) : ZMod v) + ((b : ℕ) : ZMod v) = ((a + b : ℕ) : ZMod v) := by
    push_cast; ring
  rcases hsw with hw | hw
  · left
    rw [hCeq, hw, hAb]
  · right
    rw [hCeq, hw]
    ext y
    simp only [mem_translate, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases hz with rfl | rfl | rfl
      · exact ⟨(a : ZMod v), Or.inr (Or.inl rfl), by ring⟩
      · exact ⟨(0 : ZMod v), Or.inl rfl, by ring⟩
      · refine ⟨(a : ZMod v) + (b : ZMod v), Or.inr (Or.inr rfl), ?_⟩
        ring
    · rintro ⟨x, hx, rfl⟩
      rcases hx with rfl | rfl | rfl
      · exact ⟨(a : ZMod v), Or.inr (Or.inl rfl), by ring⟩
      · exact ⟨(0 : ZMod v), Or.inl rfl, by ring⟩
      · exact ⟨-((b : ℕ) : ZMod v), Or.inr (Or.inr rfl), by ring⟩

lemma block_orientation {v : ℕ} [Fact v.Prime] [NeZero v] (hv : 3 < v)
    (hvodd : v % 2 = 1)
    {blocks : Finset (Finset (ZMod v))} (hsts : IsCyclicSteinerTripleSystem blocks)
    {B : Finset (ZMod v)} (hB : B ∈ blocks)
    {x y z : ZMod v} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hBset : B = {x, y, z})
    {p q r a b c : ℕ}
    (hp : p = crep (y - x)) (hq : q = crep (z - x)) (hr : r = crep (z - y))
    (hset : ({a, b, c} : Finset ℕ) = {p, q, r})
    (ha0 : 0 < a) (hab : a < b) (hbc : b < c)
    (hcle : c ≤ v / 2)
    (hrel : c = min (a + b) (v - (a + b))) :
    ∃ t : ZMod v,
      translate t B = {(0 : ZMod v), (a : ZMod v), (a : ZMod v) + (b : ZMod v)} ∨
      translate t B = ({(0 : ZMod v), (a : ZMod v), (a : ZMod v) + (b : ZMod v)} :
        Finset (ZMod v)).image (fun x => -x) := by
  have hbcd := block_classes_distinct hv hsts hB hxy hxz hyz hBset
  have hd1 : p ≠ q := by rw [hp, hq]; exact hbcd.1
  have hd2 : p ≠ r := by rw [hp, hr]; exact hbcd.2.1
  have hd3 : q ≠ r := by rw [hq, hr]; exact hbcd.2.2
  have hcl : ∀ {C : Finset (ZMod v)}, C ∈ blocks → ∀ t : ZMod v,
      translate t C ∈ blocks := fun hC t => hsts.2.2 _ hC t
  have to_bc : ∀ {q' : ℕ}, (q' = p ∨ q' = q ∨ q' = r) → q' ≠ a →
      q' = b ∨ q' = c := by
    intro q' hm hne
    have hm2 : q' ∈ ({a, b, c} : Finset ℕ) := by
      rw [hset]
      simpa [Finset.mem_insert, Finset.mem_singleton] using hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm2
    rcases hm2 with h | h | h
    · exact False.elim (hne h)
    · exact Or.inl h
    · exact Or.inr h
  have finish : ∀ {t w : ZMod v},
      translate t B = {(0 : ZMod v), (a : ZMod v), w} →
      (crep w = b ∨ crep w = c) →
      (crep (w - (a : ZMod v)) = b ∨ crep (w - (a : ZMod v)) = c) →
      crep w ≠ crep (w - (a : ZMod v)) →
      ∃ u : ZMod v,
        translate u B = {(0 : ZMod v), (a : ZMod v), (a : ZMod v) + (b : ZMod v)} ∨
        translate u B = ({(0 : ZMod v), (a : ZMod v), (a : ZMod v) + (b : ZMod v)} :
          Finset (ZMod v)).image (fun x => -x) := by
    intro t w hCeq hqbc hrbc hne
    have hfin := finish_C (C := translate t B) hvodd ha0 hab hbc hcle hrel hCeq hqbc hrbc hne
    rcases hfin with h1 | h1
    · exact ⟨t, Or.inl h1⟩
    · refine ⟨t - (a : ZMod v), Or.inr ?_⟩
      rw [translate_add t (-(a : ZMod v))] at h1
      simpa [sub_eq_add_neg] using h1
  have ha_mem : a = p ∨ a = q ∨ a = r := by
    have : a ∈ ({p, q, r} : Finset ℕ) := by rw [← hset]; simp
    simpa using this
  rcases ha_mem with ha | ha | ha
  · -- a = p, use pair x,y
    have hsign := crep_sign (y - x)
    rw [← hp, ← ha] at hsign
    rcases hsign with hcast | hcast
    · -- AZ = y - x
      have hcastA : (a : ZMod v) = y - x := hcast
      let t : ZMod v := -x
      let w : ZMod v := z - x
      have hx0 : x + t = (0 : ZMod v) := by dsimp [t]; ring
      have hya : y + t = (a : ZMod v) := by dsimp [t]; rw [hcastA]; ring
      have hzw : z + t = w := by dsimp [t, w]; ring
      have hCeq : translate t B = {(0 : ZMod v), (a : ZMod v), w} := by
        rw [hBset, translate_triple, hx0, hya, hzw]
      have hqw : crep w = q := by dsimp [w]; exact hq.symm
      have hsub : w - (a : ZMod v) = z - y := by
        dsimp [w]; rw [hcastA]; ring
      have hrw : crep (w - (a : ZMod v)) = r := by rw [hsub]; exact hr.symm
      have qne : q ≠ a := by rw [ha]; exact hd1.symm
      have rne : r ≠ a := by rw [ha]; exact hd2.symm
      exact finish hCeq (by rw [hqw]; exact to_bc (Or.inr (Or.inl rfl)) qne)
        (by rw [hrw]; exact to_bc (Or.inr (Or.inr rfl)) rne)
        (by rw [hqw, hrw]; exact hd3)
    · -- AZ = x - y
      have hcastA : (a : ZMod v) = x - y := by
        simpa only [neg_sub] using hcast
      let t : ZMod v := (a : ZMod v) - x
      let w : ZMod v := z - y
      have hxa : x + t = (a : ZMod v) := by dsimp [t]; ring
      have hy0 : y + t = (0 : ZMod v) := by
        dsimp [t]; rw [hcastA]; ring
      have hzw : z + t = w := by dsimp [t, w]; rw [hcastA]; ring
      have hCeq : translate t B = {(0 : ZMod v), (a : ZMod v), w} := by
        rw [hBset, translate_triple, hxa, hy0, hzw]
        ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have hqw : crep w = r := by dsimp [w]; exact hr.symm
      have hsub : w - (a : ZMod v) = z - x := by
        dsimp [w]; rw [hcastA]; ring
      have hrw : crep (w - (a : ZMod v)) = q := by rw [hsub]; exact hq.symm
      have qne : q ≠ a := by rw [ha]; exact hd1.symm
      have rne : r ≠ a := by rw [ha]; exact hd2.symm
      exact finish hCeq (by rw [hqw]; exact to_bc (Or.inr (Or.inr rfl)) rne)
        (by rw [hrw]; exact to_bc (Or.inr (Or.inl rfl)) qne)
        (by rw [hqw, hrw]; exact hd3.symm)
  · -- a = q, use pair x,z
    have hsign := crep_sign (z - x)
    rw [← hq, ← ha] at hsign
    rcases hsign with hcast | hcast
    · -- AZ = z - x
      have hcastA : (a : ZMod v) = z - x := hcast
      let t : ZMod v := -x
      let w : ZMod v := y - x
      have hx0 : x + t = (0 : ZMod v) := by dsimp [t]; ring
      have hza : z + t = (a : ZMod v) := by dsimp [t]; rw [hcastA]; ring
      have hyw : y + t = w := by dsimp [t, w]; ring
      have hCeq : translate t B = {(0 : ZMod v), (a : ZMod v), w} := by
        rw [hBset, translate_triple, hx0, hza, hyw]
        ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have hqw : crep w = p := by
        dsimp [w]; exact hp.symm
      have hsub : w - (a : ZMod v) = y - z := by
        dsimp [w]; rw [hcastA]; ring
      have hrw : crep (w - (a : ZMod v)) = r := by
        rw [hsub, show y - z = -(z - y) by ring, crep_neg]; exact hr.symm
      have pne : p ≠ a := by rw [ha]; exact hd1
      have rne : r ≠ a := by rw [ha]; exact hd3.symm
      exact finish hCeq (by rw [hqw]; exact to_bc (Or.inl rfl) pne)
        (by rw [hrw]; exact to_bc (Or.inr (Or.inr rfl)) rne)
        (by rw [hqw, hrw]; exact hd2)
    · -- AZ = x - z
      have hcastA : (a : ZMod v) = x - z := by
        simpa only [neg_sub] using hcast
      let t : ZMod v := (a : ZMod v) - x
      let w : ZMod v := y - z
      have hxa : x + t = (a : ZMod v) := by dsimp [t]; ring
      have hz0 : z + t = (0 : ZMod v) := by
        dsimp [t]; rw [hcastA]; ring
      have hyw : y + t = w := by dsimp [t, w]; rw [hcastA]; ring
      have hCeq : translate t B = {(0 : ZMod v), (a : ZMod v), w} := by
        rw [hBset, translate_triple, hxa, hz0, hyw]
        ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have hqw : crep w = r := by
        dsimp [w]; rw [show y - z = -(z - y) by ring, crep_neg]; exact hr.symm
      have hsub : w - (a : ZMod v) = y - x := by
        dsimp [w]; rw [hcastA]; ring
      have hrw : crep (w - (a : ZMod v)) = p := by
        rw [hsub]; exact hp.symm
      have pne : p ≠ a := by rw [ha]; exact hd1
      have rne : r ≠ a := by rw [ha]; exact hd3.symm
      exact finish hCeq (by rw [hqw]; exact to_bc (Or.inr (Or.inr rfl)) rne)
        (by rw [hrw]; exact to_bc (Or.inl rfl) pne)
        (by rw [hqw, hrw]; exact hd2.symm)
  · -- a = r, use pair y,z
    have hsign := crep_sign (z - y)
    rw [← hr, ← ha] at hsign
    rcases hsign with hcast | hcast
    · -- AZ = z - y
      have hcastA : (a : ZMod v) = z - y := hcast
      let t : ZMod v := -y
      let w : ZMod v := x - y
      have hy0 : y + t = (0 : ZMod v) := by dsimp [t]; ring
      have hza : z + t = (a : ZMod v) := by dsimp [t]; rw [hcastA]; ring
      have hxw : x + t = w := by dsimp [t, w]; ring
      have hCeq : translate t B = {(0 : ZMod v), (a : ZMod v), w} := by
        rw [hBset, translate_triple, hy0, hza, hxw]
        ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have hqw : crep w = p := by
        dsimp [w]; rw [show x - y = -(y - x) by ring, crep_neg]; exact hp.symm
      have hsub : w - (a : ZMod v) = x - z := by
        dsimp [w]; rw [hcastA]; ring
      have hrw : crep (w - (a : ZMod v)) = q := by
        rw [hsub, show x - z = -(z - x) by ring, crep_neg]; exact hq.symm
      have pne : p ≠ a := by rw [ha]; exact hd2
      have qne : q ≠ a := by rw [ha]; exact hd3
      exact finish hCeq (by rw [hqw]; exact to_bc (Or.inl rfl) pne)
        (by rw [hrw]; exact to_bc (Or.inr (Or.inl rfl)) qne)
        (by rw [hqw, hrw]; exact hd1)
    · -- AZ = y - z
      have hcastA : (a : ZMod v) = y - z := by
        simpa only [neg_sub] using hcast
      let t : ZMod v := (a : ZMod v) - y
      let w : ZMod v := x - z
      have hya : y + t = (a : ZMod v) := by dsimp [t]; ring
      have hz0 : z + t = (0 : ZMod v) := by
        dsimp [t]; rw [hcastA]; ring
      have hxw : x + t = w := by dsimp [t, w]; rw [hcastA]; ring
      have hCeq : translate t B = {(0 : ZMod v), (a : ZMod v), w} := by
        rw [hBset, translate_triple, hya, hz0, hxw]
        ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have hqw : crep w = q := by
        dsimp [w]; rw [show x - z = -(z - x) by ring, crep_neg]; exact hq.symm
      have hsub : w - (a : ZMod v) = x - y := by
        dsimp [w]; rw [hcastA]; ring
      have hrw : crep (w - (a : ZMod v)) = p := by
        rw [hsub, show x - y = -(y - x) by ring, crep_neg]; exact hp.symm
      have pne : p ≠ a := by rw [ha]; exact hd2
      have qne : q ≠ a := by rw [ha]; exact hd3
      exact finish hCeq (by rw [hqw]; exact to_bc (Or.inr (Or.inl rfl)) qne)
        (by rw [hrw]; exact to_bc (Or.inl rfl) pne)
        (by rw [hqw, hrw]; exact hd1.symm)


lemma same_class_orbit {v : ℕ} [NeZero v]
    {blocks : Finset (Finset (ZMod v))} (hsts : IsCyclicSteinerTripleSystem blocks)
    {B C : Finset (ZMod v)} (hB : B ∈ blocks) (hC : C ∈ blocks)
    {x y u w : ZMod v} (hxy : x ≠ y) (huw : u ≠ w)
    (hxB : x ∈ B) (hyB : y ∈ B) (huC : u ∈ C) (hwC : w ∈ C)
    (hcl : crep (y - x) = crep (w - u)) :
    ∃ t : ZMod v, translate t C = B := by
  have hd1 : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hd2 : w - u ≠ 0 := sub_ne_zero.mpr huw.symm
  obtain hsame | hneg := crep_sign_eq hd1 hd2 hcl
  · let t : ZMod v := x - u
    have hxt : x ∈ translate t C :=
      (mem_translate t x C).mpr ⟨u, huC, by dsimp [t]; ring⟩
    have hyt : y ∈ translate t C :=
      (mem_translate t y C).mpr ⟨w, hwC, by dsimp [t]; linear_combination hsame⟩
    obtain ⟨D, _, huniq⟩ := hsts.2.1 x y hxy
    have hBp : B ∈ blocks ∧ x ∈ B ∧ y ∈ B := ⟨hB, hxB, hyB⟩
    have hTp : translate t C ∈ blocks ∧ x ∈ translate t C ∧ y ∈ translate t C :=
      ⟨hsts.2.2 C hC t, hxt, hyt⟩
    have hBeq : B = D := huniq B hBp
    have hTeq : translate t C = D := huniq (translate t C) hTp
    exact ⟨t, hTeq.trans hBeq.symm⟩
  · let t : ZMod v := y - u
    have hyt : y ∈ translate t C :=
      (mem_translate t y C).mpr ⟨u, huC, by dsimp [t]; ring⟩
    have hxt : x ∈ translate t C :=
      (mem_translate t x C).mpr ⟨w, hwC, by dsimp [t]; linear_combination hneg⟩
    obtain ⟨D, _, huniq⟩ := hsts.2.1 x y hxy
    have hBp : B ∈ blocks ∧ x ∈ B ∧ y ∈ B := ⟨hB, hxB, hyB⟩
    have hTp : translate t C ∈ blocks ∧ x ∈ translate t C ∧ y ∈ translate t C :=
      ⟨hsts.2.2 C hC t, hxt, hyt⟩
    have hBeq : B = D := huniq B hBp
    have hTeq : translate t C = D := huniq (translate t C) hTp
    exact ⟨t, hTeq.trans hBeq.symm⟩

end Aux


theorem OMA.solution : OMA.R_arxiv_2001_06995_R1_H1_R2.H2 := by
  classical
  intro v hv hmod hp blocks hsts
  have hvodd : v % 2 = 1 := by omega
  have hv3 : 3 < v := by omega
  letI : Fact v.Prime := ⟨hp⟩
  letI : NeZero v := ⟨hp.ne_zero⟩
  let Orbit : Finset (ZMod v) → Finset (ZMod v) → Prop :=
    fun A B => ∃ a : ZMod v, translate a A = B
  have orbit_equiv : Equivalence Orbit := by
    constructor
    · intro A; exact ⟨0, Aux.translate_zero A⟩
    · intro A B h
      rcases h with ⟨a, ha⟩
      refine ⟨-a, ?_⟩
      rw [← ha, Aux.translate_add a (-a), add_neg_cancel, Aux.translate_zero]
    · intro A B C h1 h2
      rcases h1 with ⟨a, ha⟩
      rcases h2 with ⟨b, hb⟩
      refine ⟨a + b, ?_⟩
      rw [← hb, ← ha]
      exact (Aux.translate_add a b A).symm
  let os : Setoid (Finset (ZMod v)) := ⟨Orbit, orbit_equiv⟩
  let qm : Finset (ZMod v) → Quotient os := fun B => Quotient.mk os B
  have hcl : ∀ {C : Finset (ZMod v)}, C ∈ blocks → ∀ t : ZMod v,
      translate t C ∈ blocks := fun hC t => hsts.2.2 _ hC t
  have out_mem : ∀ {B : Finset (ZMod v)}, B ∈ blocks →
      Quotient.out (qm B) ∈ blocks := by
    intro B hB
    have hq : Quotient.mk os (Quotient.out (qm B)) = qm B := Quotient.out_eq (qm B)
    have hrel : os.r (Quotient.out (qm B)) B := Quotient.exact hq
    rcases hrel with ⟨a, ha⟩
    have hout : translate (-a) B = Quotient.out (qm B) := by
      calc translate (-a) B
          = translate (-a) (translate a (Quotient.out (qm B))) := by rw [ha]
        _ = Quotient.out (qm B) := by
              rw [Aux.translate_add a (-a), add_neg_cancel, Aux.translate_zero]
    rw [← hout]
    exact hcl hB (-a)
  let T : Finset (Finset (ZMod v)) := blocks.image (fun B => Quotient.out (qm B))
  have hT_sub : ∀ R ∈ T, R ∈ blocks := by
    intro R hR
    simp only [T, Finset.mem_image] at hR
    rcases hR with ⟨B, hB, rfl⟩
    exact out_mem hB
  have hT_out : ∀ R ∈ T, Quotient.out (qm R) = R := by
    intro R hR
    simp only [T, Finset.mem_image] at hR
    rcases hR with ⟨B, hB, hR⟩
    rw [← hR]
    have hq : Quotient.mk os (Quotient.out (qm B)) = qm B := Quotient.out_eq (qm B)
    dsimp [qm] at hq ⊢
    rw [hq]
  have hT_unique : ∀ R ∈ T, ∀ S ∈ T, Orbit R S → R = S := by
    intro R hR S hS hrel
    have hqR : Quotient.out (qm R) = R := hT_out R hR
    have hqS : Quotient.out (qm S) = S := hT_out S hS
    have hq : qm R = qm S := Quotient.sound hrel
    rw [← hqR, ← hqS, hq]
  let OF : Finset (ZMod v) → Finset (Finset (ZMod v)) :=
    fun R => blocks.filter (fun C => Orbit R C)
  have hOF_card : ∀ R ∈ T, (OF R).card = v := by
    intro R hR
    have hRb := hT_sub R hR
    have himg : (Finset.univ : Finset (ZMod v)).image (fun a => translate a R) = OF R := by
      ext C
      simp only [Finset.mem_image, Finset.mem_univ, true_and, OF, Finset.mem_filter, Orbit]
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨hsts.2.2 R hRb a, ⟨a, rfl⟩⟩
      · rintro ⟨hC, a, ha⟩
        exact ⟨a, ha⟩
    have hinj : Function.Injective (fun a : ZMod v => translate a R) := by
      intro a b hab
      have hsub : translate (a - b) R = R := Aux.translate_sub_eq (B := R) (C := R) hab
      have hzero : a - b = 0 := Aux.translate_eq_self_zero hv3 (hsts.1 R hRb) hsub
      exact sub_eq_zero.mp hzero
    rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]
  have hcoverT : blocks = T.biUnion OF := by
    ext C
    constructor
    · intro hC
      refine Finset.mem_biUnion.mpr ⟨Quotient.out (qm C), ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨C, hC, rfl⟩
      · simp only [OF, Finset.mem_filter, Orbit]
        refine ⟨hC, ?_⟩
        exact Quotient.exact (Quotient.out_eq (qm C))
    · intro hC
      rw [Finset.mem_biUnion] at hC
      rcases hC with ⟨R, hR, hCR⟩
      simp only [OF, Finset.mem_filter, Orbit] at hCR
      exact hCR.1
  have hdisjT : ∀ R ∈ T, ∀ S ∈ T, R ≠ S → Disjoint (OF R) (OF S) := by
    intro R hR S hS hRS
    apply Finset.disjoint_left.mpr
    intro C hCR hCS
    simp only [OF, Finset.mem_filter, Orbit] at hCR hCS
    have hrel : Orbit R S := by
      rcases hCR.2 with ⟨a, ha⟩
      rcases hCS.2 with ⟨b, hb⟩
      have hRc : translate (-a) C = R := by
        rw [← ha, Aux.translate_add a (-a), add_neg_cancel, Aux.translate_zero]
      have hSc : translate (-b) C = S := by
        rw [← hb, Aux.translate_add b (-b), add_neg_cancel, Aux.translate_zero]
      refine ⟨a - b, ?_⟩
      calc translate (a - b) R = translate ((-b) + a) R := by congr 1; ring
        _ = translate (-b) (translate a R) := by
              rw [Aux.translate_add a (-b)]; congr 1; ring
        _ = translate (-b) C := by rw [ha]
        _ = S := hSc
    exact hRS (hT_unique R hR S hS hrel)
  have hcard_T : blocks.card = T.card * v := by
    rw [hcoverT, Finset.card_biUnion hdisjT]
    calc ∑ R ∈ T, (OF R).card = ∑ R ∈ T, v := by
          apply Finset.sum_congr rfl
          intro R hR
          exact hOF_card R hR
      _ = T.card * v := by simp
  have hcard_blocks : 6 * blocks.card = v * (v - 1) := by
    let AllP : Finset ((ZMod v) × (ZMod v)) := (Finset.univ : Finset (ZMod v)).offDiag
    have hcoverP : AllP = blocks.biUnion (fun B => B.offDiag) := by
      ext p
      constructor
      · intro hp
        have hpne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
        obtain ⟨B, hBp, _⟩ := hsts.2.1 p.1 p.2 hpne
        refine Finset.mem_biUnion.mpr ⟨B, hBp.1, ?_⟩
        exact Finset.mem_offDiag.mpr ⟨hBp.2.1, hBp.2.2, hpne⟩
      · intro hp
        rw [Finset.mem_biUnion] at hp
        rcases hp with ⟨B, hB, hpB⟩
        exact Finset.mem_offDiag.mpr
          ⟨Finset.mem_univ _, Finset.mem_univ _, (Finset.mem_offDiag.mp hpB).2.2⟩
    have hdisjP : ∀ B ∈ blocks, ∀ C ∈ blocks, B ≠ C →
        Disjoint (B.offDiag) (C.offDiag) := by
      intro B hB C hC hne
      apply Finset.disjoint_left.mpr
      intro p hpB hpC
      have h1 := Finset.mem_offDiag.mp hpB
      have h2 := Finset.mem_offDiag.mp hpC
      obtain ⟨D, _, huniq⟩ := hsts.2.1 p.1 p.2 h1.2.2
      have hBp : B ∈ blocks ∧ p.1 ∈ B ∧ p.2 ∈ B := ⟨hB, h1.1, h1.2.1⟩
      have hCp : C ∈ blocks ∧ p.1 ∈ C ∧ p.2 ∈ C := ⟨hC, h2.1, h2.2.1⟩
      exact hne ((huniq B hBp).trans (huniq C hCp).symm)
    have hsumP : ∑ B ∈ blocks, (B.offDiag).card = blocks.card * 6 := by
      calc ∑ B ∈ blocks, (B.offDiag).card = ∑ B ∈ blocks, 6 := by
            apply Finset.sum_congr rfl
            intro B hB
            rw [Finset.offDiag_card, hsts.1 B hB]
          _ = blocks.card * 6 := by simp
    have hcardAll : AllP.card = v * (v - 1) := by
      dsimp [AllP]
      rw [Finset.offDiag_card, Finset.card_univ, ZMod.card]
      rw [Nat.mul_comm v (v - 1)]
      have hsm := Nat.sub_mul v 1 v
      simpa using hsm.symm
    calc 6 * blocks.card = blocks.card * 6 := by ring
      _ = (blocks.biUnion (fun B => B.offDiag)).card := by
            rw [Finset.card_biUnion hdisjP, hsumP]
      _ = AllP.card := by rw [hcoverP]
      _ = v * (v - 1) := hcardAll
  have hTcard : T.card = v / 6 := by
    have hmul : 6 * (T.card * v) = v * (v - 1) := by
      rw [← hcard_T]
      exact hcard_blocks
    have hmul2 : (6 * T.card) * v = (v - 1) * v := by
      calc (6 * T.card) * v = 6 * (T.card * v) := by ring
        _ = v * (v - 1) := hmul
        _ = (v - 1) * v := by ring
    have h6 : 6 * T.card = v - 1 := by
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < v) hmul2
    have hv6 : 6 * (v / 6) + 1 = v := by
      have := Nat.div_add_mod v 6
      omega
    omega
  let Tt := {x : Finset (ZMod v) // x ∈ T}
  have hTtcard : Fintype.card Tt = v / 6 := by
    dsimp [Tt]
    rw [Fintype.card_coe]
    exact hTcard
  let e : Fin (v / 6) ≃ Tt := (Fintype.equivFinOfCardEq hTtcard).symm
  let R : Fin (v / 6) → Finset (ZMod v) := fun i => (e i).1
  have hR_T : ∀ i, R i ∈ T := fun i => (e i).2
  have hR_blocks : ∀ i, R i ∈ blocks := fun i => hT_sub _ (hR_T i)
  have hR_inj : Function.Injective R := by
    intro i j hij
    have hsub : e i = e j := Subtype.ext hij
    exact e.injective hsub
  have htriple : ∀ i, ∃ (aa bb cc : ℕ) (x y z : ZMod v),
      0 < aa ∧ aa < bb ∧ bb < cc ∧ cc ≤ v / 2 ∧
      cc = min (aa + bb) (v - (aa + bb)) ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ R i = {x, y, z} ∧
      ({aa, bb, cc} : Finset ℕ) = {Aux.crep (y - x), Aux.crep (z - x), Aux.crep (z - y)} := by
    intro i
    have hRi := hR_blocks i
    obtain ⟨x, y, z, hxy, hxz, hyz, hRset⟩ :=
      Finset.card_eq_three.mp (hsts.1 (R i) hRi)
    let p := Aux.crep (y - x)
    let q := Aux.crep (z - x)
    let r := Aux.crep (z - y)
    have hbcd := Aux.block_classes_distinct hv3 hsts hRi hxy hxz hyz hRset
    have hp0 : 0 < p := Aux.crep_pos (sub_ne_zero.mpr hxy.symm)
    have hq0 : 0 < q := Aux.crep_pos (sub_ne_zero.mpr hxz.symm)
    have hpq : p ≠ q := hbcd.1
    have hpr : p ≠ r := hbcd.2.1
    have hqr : q ≠ r := hbcd.2.2
    have hple : p ≤ v / 2 := Aux.crep_le_half (y - x)
    have hqle : q ≤ v / 2 := Aux.crep_le_half (z - x)
    have hrelpair : r = (if p ≤ q then q - p else p - q) ∨
        r = min (p + q) (v - (p + q)) := by
      have hcp := Aux.crep_sub_or_sum (v := v) hvodd (p := p) (q := q)
        (x := y - x) (y := z - x) hp0 hq0 hpq hple hqle rfl rfl
      have hsub : (z - x) - (y - x) = z - y := by ring
      rw [hsub] at hcp
      exact hcp
    let S : Finset ℕ := {p, q, r}
    have hScard : S.card = 3 := by
      dsimp [S]
      rw [Finset.card_eq_three]
      exact ⟨p, q, r, hpq, hpr, hqr, rfl⟩
    let iso := S.orderIsoOfFin hScard
    let aa : ℕ := (iso (0 : Fin 3)).1
    let bb : ℕ := (iso (1 : Fin 3)).1
    let cc : ℕ := (iso (2 : Fin 3)).1
    have hab : aa < bb := iso.strictMono (by decide : (0 : Fin 3) < (1 : Fin 3))
    have hbc : bb < cc := iso.strictMono (by decide : (1 : Fin 3) < (2 : Fin 3))
    have hset : ({aa, bb, cc} : Finset ℕ) = {p, q, r} := by
      ext t
      constructor
      · intro ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact (iso (0 : Fin 3)).2
        · exact (iso (1 : Fin 3)).2
        · exact (iso (2 : Fin 3)).2
      · intro ht
        have htS : t ∈ S := by simpa [S] using ht
        obtain ⟨j, hj⟩ := iso.surjective ⟨t, htS⟩
        have hjval : (iso j).1 = t := congrArg Subtype.val hj
        fin_cases j
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          left; simpa [aa] using hjval.symm
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          right; left; simpa [bb] using hjval.symm
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          right; right; simpa [cc] using hjval.symm
    have hsr := Aux.sorted_relation (v := v) hvodd hp0 hq0 hpq hple hqle hrelpair hab hbc hset
    have haa0 : 0 < aa := by
      have : aa ∈ S := (iso (0 : Fin 3)).2
      dsimp [S] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h | h
      · rw [h]; exact hp0
      · rw [h]; exact hq0
      · rw [h]; exact Aux.crep_pos (sub_ne_zero.mpr hyz.symm)
    exact ⟨aa, bb, cc, x, y, z, haa0, hab, hbc, hsr.1, hsr.2,
      hxy, hxz, hyz, hRset, hset⟩
  choose a b c xf yf zf ha0 hab hbc hcle hcrel hxyf hxzf hyzf hRsetf hsetf using htriple
  have horient : ∀ i, ∃ t : ZMod v,
      translate t (R i) = {(0 : ZMod v), (a i : ZMod v), (a i : ZMod v) + (b i : ZMod v)} ∨
      translate t (R i) = ({(0 : ZMod v), (a i : ZMod v), (a i : ZMod v) + (b i : ZMod v)} :
        Finset (ZMod v)).image (fun x => -x) := by
    intro i
    exact Aux.block_orientation hv3 hvodd hsts (hR_blocks i) (hxyf i) (hxzf i) (hyzf i) (hRsetf i)
      (p := Aux.crep (yf i - xf i)) (q := Aux.crep (zf i - xf i)) (r := Aux.crep (zf i - yf i))
      rfl rfl rfl (hsetf i) (ha0 i) (hab i) (hbc i) (hcle i) (hcrel i)
  let A : Fin (v / 6) → Finset (ZMod v) := fun i =>
    {(0 : ZMod v), (a i : ZMod v), (a i : ZMod v) + (b i : ZMod v)}
  let B : Fin (v / 6) → Finset (ZMod v) := fun i =>
    if ∃ t : ZMod v, translate t (R i) = A i then A i else (A i).image (fun x => -x)
  have hB_mem : ∀ i, B i ∈ blocks := by
    intro i
    by_cases h : ∃ t : ZMod v, translate t (R i) = A i
    · have hBi : B i = A i := by dsimp [B]; simp [h]
      rw [hBi]
      rcases h with ⟨t, ht⟩
      rw [← ht]
      exact hcl (hR_blocks i) t
    · have hBi : B i = (A i).image (fun x => -x) := by dsimp [B]; simp [h]
      rw [hBi]
      rcases horient i with ⟨t, ht⟩
      rcases ht with htA | htN
      · exact False.elim (h ⟨t, htA⟩)
      · rw [← htN]
        exact hcl (hR_blocks i) t
  have hB_orbit : ∀ i, Orbit (R i) (B i) := by
    intro i
    by_cases h : ∃ t : ZMod v, translate t (R i) = A i
    · have hBi : B i = A i := by dsimp [B]; simp [h]
      rw [hBi]
      exact h
    · have hBi : B i = (A i).image (fun x => -x) := by dsimp [B]; simp [h]
      rw [hBi]
      rcases horient i with ⟨t, ht⟩
      rcases ht with htA | htN
      · exact False.elim (h ⟨t, htA⟩)
      · exact ⟨t, htN⟩
  have hB_shape : ∀ i, B i = A i ∨ ∀ x ∈ B i, -x ∈ A i := by
    intro i
    by_cases h : ∃ t : ZMod v, translate t (R i) = A i
    · left; dsimp [B]; simp [h]
    · right
      have hBi : B i = (A i).image (fun x => -x) := by dsimp [B]; simp [h]
      intro x hx
      rw [hBi] at hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨y, hy, rfl⟩
      simpa using hy
  have hB_unique : ∀ C ∈ blocks, ∃! i, ∃ u : ZMod v, translate u (B i) = C := by
    intro C hC
    let R0 : Finset (ZMod v) := Quotient.out (qm C)
    have hR0T : R0 ∈ T := by
      simp only [T, Finset.mem_image]
      exact ⟨C, hC, rfl⟩
    obtain ⟨i, hi⟩ := e.surjective ⟨R0, hR0T⟩
    have hRi : R i = R0 := congrArg Subtype.val hi
    have hrelC : Orbit R0 C := Quotient.exact (Quotient.out_eq (qm C))
    rcases hB_orbit i with ⟨t, ht⟩
    have hR_B : translate (-t) (B i) = R i := by
      rw [← ht, Aux.translate_add t (-t), add_neg_cancel, Aux.translate_zero]
    rcases hrelC with ⟨u0, hu0⟩
    have hcomp : translate (u0 - t) (B i) = C := by
      calc translate (u0 - t) (B i) = translate ((-t) + u0) (B i) := by congr 1; ring
        _ = translate u0 (translate (-t) (B i)) := (Aux.translate_add (-t) u0 (B i)).symm
        _ = translate u0 (R i) := by rw [hR_B]
        _ = translate u0 R0 := by rw [hRi]
        _ = C := hu0
    refine ⟨i, ⟨u0 - t, hcomp⟩, ?_⟩
    intro j hj
    rcases hj with ⟨w, hw⟩
    have hrelij : Orbit (B i) (B j) := by
      refine ⟨(u0 - t) - w, ?_⟩
      exact Aux.translate_sub_eq (hcomp.trans hw.symm)
    have hO1 : Orbit (R i) (B i) := hB_orbit i
    have hO3 : Orbit (B j) (R j) := by
      rcases hB_orbit j with ⟨s, hs⟩
      refine ⟨-s, ?_⟩
      rw [← hs, Aux.translate_add s (-s), add_neg_cancel, Aux.translate_zero]
    have hRij : Orbit (R i) (R j) :=
      orbit_equiv.trans (orbit_equiv.trans hO1 hrelij) hO3
    have heqR := hT_unique (R i) (hR_T i) (R j) (hR_T j) hRij
    exact (hR_inj heqR).symm
  refine ⟨a, b, c, ⟨?_, ?_⟩, ?_⟩
  · intro i
    exact ⟨ha0 i, hab i, hbc i, hcle i, hcrel i⟩
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro d hdi hdj
    have hpair : ∀ {k : Fin (v / 6)} {dd : ℕ}, dd ∈ ({a k, b k, c k} : Finset ℕ) →
        ∃ p q : ZMod v, p ∈ R k ∧ q ∈ R k ∧ p ≠ q ∧ Aux.crep (q - p) = dd := by
      intro k dd hd
      rw [hsetf k] at hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with h | h | h
      · refine ⟨xf k, yf k, ?_, ?_, hxyf k, h.symm⟩
        · rw [hRsetf k]; simp
        · rw [hRsetf k]; simp
      · refine ⟨xf k, zf k, ?_, ?_, hxzf k, h.symm⟩
        · rw [hRsetf k]; simp
        · rw [hRsetf k]; simp
      · refine ⟨yf k, zf k, ?_, ?_, hyzf k, h.symm⟩
        · rw [hRsetf k]; simp
        · rw [hRsetf k]; simp
    obtain ⟨p1, q1, hp1, hq1, hne1, hc1⟩ := hpair hdi
    obtain ⟨p2, q2, hp2, hq2, hne2, hc2⟩ := hpair hdj
    obtain ⟨t, ht⟩ := Aux.same_class_orbit hsts (hR_blocks i) (hR_blocks j)
      hne1 hne2 hp1 hq1 hp2 hq2 (hc1.trans hc2.symm)
    have horbit_ij : Orbit (R i) (R j) := by
      refine ⟨-t, ?_⟩
      rw [← ht, Aux.translate_add t (-t), add_neg_cancel, Aux.translate_zero]
    exact hij (hR_inj (hT_unique (R i) (hR_T i) (R j) (hR_T j) horbit_ij))
  · exact ⟨B, hB_mem, hB_unique, hB_shape⟩
