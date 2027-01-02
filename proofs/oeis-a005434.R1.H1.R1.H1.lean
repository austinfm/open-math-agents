import OMAReductions.R_oeis_a005434_R1_H1_R1
import Mathlib

-- Parts of this file are adapted from proofs/oeis-a005434.R1.H2.R1.H2.lean
-- by @ZedingZhang: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a005434.R1.H2.R1.H2.lean
-- Credit: @ZedingZhang

/-! The twelve open inequalities are checked by finite computation on cyclic
binary blocks. Each block count is evaluated by a bit-parallel enumeration of
all words of length p up to 18: bitsets of word indices test primitive words and
border profiles, and a candidate list of profiles is shown to cover every
primitive word. All kernel reductions are small bit operations. -/

namespace Aux
open Finset

private def c (p : ℕ) (b : Fin p → Bool) (i : ℕ) :=
  if h : 0 < p then b ⟨i % p, Nat.mod_lt i h⟩ else false
private def primitive {p : ℕ} (b : Fin p → Bool) :=
  ∀ t : Fin p, 0 < t.val → ∃ i : Fin p, c p b i ≠ c p b (i.val + t.val)
private def border {p : ℕ} (r : ℕ) (b : Fin p → Bool) :=
  (Ioo 0 p).filter fun l =>
    ∀ i : Fin p, i.val < l → c p b i = c p b (i.val + (r + p - l))
private instance {p : ℕ} : DecidablePred (@primitive p) := fun b => by
  unfold primitive
  infer_instance

private def blocks (p : ℕ) := (univ : Finset (Fin p → Bool)).filter primitive
private def blockCount (p r : ℕ) := ((blocks p).image (border r)).card

private def packBits (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.bit (f 0) (packBits (fun i => f (i+1)) n)

private theorem pack_lt (f : ℕ → Bool) (n : ℕ) : packBits f n < 2^n := by
  induction n generalizing f with
  | zero => simp [packBits]
  | succ n ih =>
    have h := ih (fun i => f (i+1))
    cases b : f 0 <;> simp [packBits,b,Nat.bit,pow_succ] <;> omega

private theorem pack_bit (f : ℕ → Bool) {n j : ℕ} (hj : j<n) :
    (packBits f n).testBit j = f j := by
  induction n generalizing f j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => exact Nat.testBit_bit_zero _ _
    | succ j =>
      rw [packBits,Nat.testBit_bit_succ]
      exact ih _ (by omega)

private def word (p w : ℕ) (i : Fin p) : Bool := w.testBit i.val

private theorem codes_cover {p : ℕ} (hp : 0 < p) (b : Fin p → Bool) :
    ∃ w < 2^p, word p w = b := by
  let f (i : ℕ) := b ⟨i%p, Nat.mod_lt _ hp⟩
  refine ⟨packBits f p, pack_lt f p, ?_⟩
  funext i
  change (packBits f p).testBit i.val = b i
  rw [pack_bit f i.isLt]
  exact congrArg b (Fin.ext (Nat.mod_eq_of_lt i.isLt))

private def profileCode (p : ℕ) (s : Finset ℕ) : ℕ := packBits (fun i => decide (i∈s)) p

private theorem profileCode_lt (p : ℕ) (s : Finset ℕ) : profileCode p s < 2^p :=
  pack_lt _ _

private theorem profileCode_bit {p : ℕ} {s : Finset ℕ} {l : ℕ} (hl : l < p) :
    (profileCode p s).testBit l = decide (l ∈ s) := by
  rw [profileCode, pack_bit _ hl]

private def doubled (p w : ℕ) := w ||| (w <<< p)

private theorem doubled_bit {p w t : ℕ} (hw : w < 2^p) (ht : t < 2*p) :
    (doubled p w).testBit t = w.testBit (t%p) := by
  by_cases below : t < p
  · simp [doubled,Nat.testBit_shiftLeft,show ¬ t ≥ p by omega,Nat.mod_eq_of_lt below]
  · have above : p ≤ t := by omega
    have vanish := Nat.testBit_lt_two_pow (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide : 0<2) above))
    have rem : t%p = t-p := by rw [Nat.mod_eq_sub_mod above, Nat.mod_eq_of_lt (by omega : t-p<p)]
    simp [doubled,Nat.testBit_shiftLeft,above,vanish,rem]

private def equalPrefix (p w t l : ℕ) := decide (w % 2^l = (doubled p w >>> (t%p)) % 2^l)

private theorem equalPrefix_spec {p w l : ℕ} (hp : 0<p) (hw : w<2^p) (hl : l≤p) (t : ℕ) :
    equalPrefix p w t l = true ↔ ∀ i < l, w.testBit i = w.testBit ((i+t)%p) := by
  change decide (_ = _) = true ↔ _
  rw [decide_eq_true_eq]
  have bit (i : ℕ) (hi : i<l) : (doubled p w >>> (t%p)).testBit i = w.testBit ((i+t)%p) := by
    have fit := Nat.mod_lt t hp
    rw [Nat.testBit_shiftRight,doubled_bit hw (by omega),Nat.mod_add_mod,Nat.add_comm t i]
  constructor
  · intro h i hi
    have hi' := congrArg (fun x : ℕ => x.testBit i) h
    simpa [Nat.testBit_mod_two_pow,hi,bit i hi] using hi'
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < l
    · simpa [Nat.testBit_mod_two_pow,hi,bit i hi] using h i hi
    · simp [Nat.testBit_mod_two_pow,hi]

private def primitiveBits (p w : ℕ) :=
  (List.range p).all (fun t => (t == 0) || !(equalPrefix p w t p))

private theorem primitiveBits_spec {p w : ℕ} (hp : 0<p) (hw : w<2^p) :
    primitiveBits p w = true ↔ primitive (word p w) := by
  rw [primitiveBits,List.all_eq_true]
  constructor
  · intro h t ht
    by_contra! same
    have allsame : equalPrefix p w t.val p = true := (equalPrefix_spec hp hw le_rfl _).2 (by
      intro i hi
      simpa [c,word,hp,Nat.mod_eq_of_lt hi] using same ⟨i,hi⟩)
    have stop := h t.val (List.mem_range.mpr t.isLt)
    simp [Nat.ne_of_gt ht,allsame] at stop
  · intro h t ht
    have fit := List.mem_range.mp ht
    by_cases zero : t=0
    · simp [zero]
    · obtain ⟨i,hi⟩ := h ⟨t,fit⟩ (show 0 < t from Nat.pos_of_ne_zero zero)
      have neg : equalPrefix p w t p ≠ true := by
        intro he
        apply hi
        simpa [c,word,hp,Nat.mod_eq_of_lt i.isLt] using (equalPrefix_spec hp hw le_rfl _).1 he i.val i.isLt
      cases he : equalPrefix p w t p <;> simp_all

private def profileBits (p r w : ℕ) :=
  packBits (fun l => decide (0<l) && equalPrefix p w (r+p-l) l) p

private theorem profileBits_spec {p w : ℕ} (hp : 0<p) (hw : w<2^p) (r : ℕ) :
    profileBits p r w = profileCode p (border r (word p w)) := by
  apply Nat.eq_of_testBit_eq
  intro l
  by_cases fit : l<p
  · simp only [profileBits,profileCode,pack_bit _ fit]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq, border,mem_filter,mem_Ioo]
    constructor
    · rintro ⟨pos,h⟩
      refine ⟨⟨pos,fit⟩,?_⟩
      intro i hi
      simpa [c,word,hp,Nat.mod_eq_of_lt i.isLt] using (equalPrefix_spec hp hw (by omega) _).1 h i.val hi
    · rintro ⟨⟨pos,_⟩,h⟩
      refine ⟨pos,(equalPrefix_spec hp hw (by omega) _).2 ?_⟩
      intro i hi
      have hip : i<p := by omega
      simpa [c,word,hp,Nat.mod_eq_of_lt hip] using h ⟨i,hip⟩ hi
  · have bound := Nat.pow_le_pow_right (by decide : 0<2) (show p≤l by omega)
    have a : profileBits p r w < 2^l := (pack_lt _ _).trans_le bound
    have b : profileCode p (border r (word p w)) < 2^l := (pack_lt _ _).trans_le bound
    rw [Nat.testBit_lt_two_pow a,Nat.testBit_lt_two_pow b]

private theorem profileBits_lt {p w : ℕ} (hp : 0<p) (hw : w<2^p) (r : ℕ) :
    profileBits p r w < 2^p := by
  rw [profileBits_spec hp hw r]
  exact profileCode_lt p _

private def allMask (p : ℕ) : ℕ := 2 ^ (2 ^ p) - 1

private theorem allMask_lt (p : ℕ) : allMask p < 2 ^ (2 ^ p) := by
  unfold allMask
  exact Nat.sub_lt (Nat.two_pow_pos _) (by decide)

private theorem allMask_bit {p w : ℕ} (hw : w < 2 ^ p) :
    (allMask p).testBit w = true := by
  rw [allMask, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hw

private def var : (p : ℕ) → ℕ → ℕ
  | 0, _ => 0
  | p+1, i =>
      if i < p then
        let v := var p i
        v ||| (v <<< 2 ^ p)
      else
        allMask p <<< 2 ^ p

private theorem pow_two_two_succ (p : ℕ) :
    2 ^ (2 ^ (p+1)) = 2 ^ (2^p) * 2 ^ (2^p) := by
  have h : 2 ^ (p+1) = 2^p + 2^p := by rw [pow_succ]; ring
  rw [h, pow_add]

private theorem var_lt (p i : ℕ) : var p i < 2 ^ (2 ^ p) := by
  induction p generalizing i with
  | zero => simp [var]
  | succ p ih =>
    rw [var]
    split
    · next hip =>
      have hv : var p i < 2^(2^p) := ih i
      have hlt : 2^(2^p) < 2^(2^(p+1)) := by
        apply Nat.pow_lt_pow_right (by decide : 1 < 2)
        rw [pow_succ]
        have := Nat.two_pow_pos p
        omega
      have hsh : var p i <<< 2^p < 2^(2^(p+1)) := by
        rw [Nat.shiftLeft_eq, pow_two_two_succ]
        exact Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos _)
      exact Nat.or_lt_two_pow (lt_trans hv hlt) hsh
    · next hip =>
      rw [Nat.shiftLeft_eq, pow_two_two_succ]
      exact Nat.mul_lt_mul_of_pos_right (allMask_lt p) (Nat.two_pow_pos _)

private theorem var_bit {p i w : ℕ} (hi : i < p) (hw : w < 2^p) :
    (var p i).testBit w = w.testBit i := by
  induction p generalizing i w with
  | zero => omega
  | succ p ih =>
    rw [var]
    split
    · next hip =>
      set v := var p i
      have hv : v < 2^(2^p) := var_lt p i
      by_cases hwlow : w < 2^p
      · rw [Nat.testBit_or]
        have hs : (v <<< 2^p).testBit w = false := by
          rw [Nat.testBit_shiftLeft]
          simp [Nat.not_le.mpr hwlow]
        rw [hs]
        simp only [Bool.or_false]
        exact ih hip hwlow
      · have hwge : 2^p ≤ w := Nat.le_of_not_gt hwlow
        have hs : (v <<< 2^p).testBit w = v.testBit (w - 2^p) := by
          rw [Nat.testBit_shiftLeft]
          simp [hwge]
        have hlow : v.testBit w = false := by
          apply Nat.testBit_lt_two_pow
          exact lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) hwge)
        rw [Nat.testBit_or, hs, hlow]
        simp only [Bool.false_or]
        have hw' : w - 2^p < 2^p := by have := hw; omega
        rw [ih hip hw']
        have hwEq : w = 2^p + (w - 2^p) := by omega
        conv_rhs => rw [hwEq]
        rw [Nat.testBit_two_pow_add_gt hip]
    · next hip =>
      have hip' : i = p := by omega
      subst i
      by_cases hwlow : w < 2^p
      · rw [Nat.testBit_shiftLeft]
        simp [Nat.not_le.mpr hwlow, Nat.testBit_lt_two_pow hwlow]
      · have hwge : 2^p ≤ w := Nat.le_of_not_gt hwlow
        rw [Nat.testBit_shiftLeft]
        simp only [hwge, decide_true, Bool.true_and]
        have hw' : w - 2^p < 2^p := by have := hw; omega
        rw [allMask_bit hw']
        have hwEq : w = 2^p + (w - 2^p) := by omega
        conv_rhs => rw [hwEq]
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hw']
        rfl

private def eqBits (p i j : ℕ) : ℕ := allMask p ^^^ (var p i ^^^ var p j)

private theorem eqBits_lt (p i j : ℕ) : eqBits p i j < 2^(2^p) := by
  unfold eqBits
  exact Nat.xor_lt_two_pow (allMask_lt p) (Nat.xor_lt_two_pow (var_lt p i) (var_lt p j))

private theorem eqBits_bit {p i j w : ℕ} (hi : i < p) (hj : j < p) (hw : w < 2^p) :
    (eqBits p i j).testBit w = decide (w.testBit i = w.testBit j) := by
  unfold eqBits
  rw [Nat.testBit_xor, Nat.testBit_xor, allMask_bit hw, var_bit hi hw, var_bit hj hw]
  cases w.testBit i <;> cases w.testBit j <;> rfl

private theorem allMask_xor_bit {p X w : ℕ} (hw : w < 2^p) :
    (allMask p ^^^ X).testBit w = !(X.testBit w) := by
  rw [Nat.testBit_xor, allMask_bit hw]
  cases X.testBit w <;> rfl

private theorem bool_not_eq_true (b : Bool) : (Bool.not b = true) ↔ (b = false) := by
  cases b <;> simp

private theorem bool_eq_false_iff (b : Bool) : (b = false) ↔ ¬ (b = true) := by
  cases b <;> simp

private def conjShift (p d : ℕ) : ℕ → ℕ
  | 0 => allMask p
  | l+1 => (conjShift p d l) &&& eqBits p l ((l + d) % p)

private theorem conjShift_bit {p d l w : ℕ} (hp : 0 < p) (hl : l ≤ p) (hw : w < 2^p) :
    (conjShift p d l).testBit w = true ↔
      ∀ i, i < l → w.testBit i = w.testBit ((i + d) % p) := by
  induction l with
  | zero =>
    rw [conjShift, allMask_bit hw]
    simp
  | succ l ih =>
    have hlp : l < p := by omega
    rw [conjShift, Nat.testBit_and, Bool.and_eq_true]
    rw [ih (by omega)]
    rw [eqBits_bit hlp (Nat.mod_lt _ hp) hw]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨hforall, heq⟩ i hi
      by_cases hil : i < l
      · exact hforall i hil
      · have hieq : i = l := by omega
        subst i
        exact heq
    · intro hall
      refine ⟨fun i hi => hall i (by omega), hall l (by omega)⟩

private def primStep (p : ℕ) : ℕ → ℕ
  | 0 => allMask p
  | n+1 => primStep p n &&& (allMask p ^^^ conjShift p (n+1) p)

private theorem primStep_bit {p n w : ℕ} (hp : 0 < p) (hn : n ≤ p-1) (hw : w < 2^p) :
    (primStep p n).testBit w = true ↔
      ∀ t, 1 ≤ t → t ≤ n →
        ¬ (∀ i, i < p → w.testBit i = w.testBit ((i + t) % p)) := by
  induction n with
  | zero =>
    rw [primStep, allMask_bit hw]
    constructor
    · intro _ t ht1 ht0
      omega
    · intro _
      rfl
  | succ n ih =>
    have hnp : n+1 ≤ p := by omega
    have hnl : n ≤ p-1 := by omega
    rw [primStep, Nat.testBit_and, Bool.and_eq_true, ih hnl, allMask_xor_bit hw]
    rw [bool_not_eq_true, bool_eq_false_iff]
    rw [conjShift_bit (p := p) (d := n+1) (l := p) hp (le_refl p) hw]
    constructor
    · rintro ⟨hprev, hnot⟩ t ht1 hts
      by_cases hle : t ≤ n
      · exact hprev t ht1 hle
      · have hteq : t = n+1 := by omega
        subst t
        exact fun h => hnot h
    · intro hall
      refine ⟨fun t ht1 hts => hall t ht1 (by omega), ?_⟩
      intro hperiod
      exact hall (n+1) (by omega) (by omega) hperiod

private def primSet (p : ℕ) : ℕ := primStep p (p-1)

private theorem primitiveBits_iff_primStep {p w : ℕ} (hp : 0<p) (hw : w<2^p) :
    primitiveBits p w = true ↔ (primSet p).testBit w = true := by
  rw [primitiveBits, List.all_eq_true]
  rw [primSet, primStep_bit hp (Nat.le_refl _) hw]
  constructor
  · intro h t ht1 htp
    have hltp : t < p := by omega
    have hmem : t ∈ List.range p := List.mem_range.mpr hltp
    have hsel := h t hmem
    have ht0 : (t == 0) = false := by simp [Nat.ne_of_gt ht1]
    have hequ : equalPrefix p w t p = false := by
      cases he : equalPrefix p w t p with
      | false => rfl
      | true =>
          have stop : False := by
            simpa [Nat.ne_of_gt ht1, he] using hsel
          exact False.elim stop
    intro hall
    have htrue : equalPrefix p w t p = true := (equalPrefix_spec hp hw le_rfl t).2 hall
    rw [htrue] at hequ
    contradiction
  · intro h t ht
    have htp : t < p := List.mem_range.mp ht
    by_cases ht0 : t = 0
    · simp [ht0]
    · have ht1 : 1 ≤ t := by omega
      have hnot : equalPrefix p w t p ≠ true := by
        intro he
        exact h t ht1 (by omega : t ≤ p - 1) ((equalPrefix_spec hp hw le_rfl t).1 he)
      have hfalse : equalPrefix p w t p = false := by
        cases he : equalPrefix p w t p <;> simp_all
      simp [ht0, hfalse]

private theorem primitive_word_iff {p w : ℕ} (hp : 0<p) (hw : w<2^p) :
    primitive (word p w) ↔ (primSet p).testBit w = true := by
  rw [← primitiveBits_spec hp hw]
  exact primitiveBits_iff_primStep hp hw

private def exactAux (p r M : ℕ) : ℕ → ℕ
  | 0 => allMask p
  | m+1 =>
      exactAux p r M m &&&
        (if M.testBit (m+1) then
          conjShift p (r + p - (m+1)) (m+1)
        else
          allMask p ^^^ conjShift p (r + p - (m+1)) (m+1))

private theorem exactAux_bit {p r M w m : ℕ} (hp : 0 < p) (hm : m ≤ p-1) (hw : w < 2^p) :
    (exactAux p r M m).testBit w = true ↔
      ∀ l, 0 < l → l ≤ m →
        ((M.testBit l = true) ↔
          (conjShift p (r + p - l) l).testBit w = true) := by
  induction m with
  | zero =>
    rw [exactAux, allMask_bit hw]
    constructor
    · intro _ l hl0 hl0le
      omega
    · intro _
      rfl
  | succ m ih =>
    have hm' : m ≤ p-1 := by omega
    have hle : m+1 ≤ p := by omega
    rw [exactAux, Nat.testBit_and, Bool.and_eq_true]
    rw [ih hm']
    by_cases hM : M.testBit (m+1) = true
    · rw [if_pos hM]
      have hE := conjShift_bit (p:=p) (d:=r+p-(m+1)) (l:=m+1) hp hle hw
      constructor
      · rintro ⟨hprev, hEbit⟩ l hl0 hle'
        by_cases hlm : l ≤ m
        · exact hprev l hl0 hlm
        · have hleq : l = m+1 := by omega
          subst l
          simp only [hM, true_iff]
          exact hEbit
      · intro hall
        refine ⟨fun l hl0 hlm => hall l hl0 (by omega), ?_⟩
        have hlast := hall (m+1) (by omega) (by omega)
        exact hlast.mp hM
    · have hMfalse : M.testBit (m+1) = false := by cases h : M.testBit (m+1) <;> simp_all
      rw [if_neg (by simp [hM]), allMask_xor_bit hw]
      simp only [bool_not_eq_true, Bool.and_eq_true]
      constructor
      · rintro ⟨hprev, hEfalse⟩ l hl0 hle'
        by_cases hlm : l ≤ m
        · exact hprev l hl0 hlm
        · have hleq : l = m+1 := by omega
          subst l
          rw [hMfalse, hEfalse]
      · intro hall
        refine ⟨fun l hl0 hlm => hall l hl0 (by omega), ?_⟩
        have hlast := hall (m+1) (by omega) (by omega)
        have hEfalse : (conjShift p (r+p-(m+1)) (m+1)).testBit w = false := by
          cases h : (conjShift p (r+p-(m+1)) (m+1)).testBit w
          · rfl
          · exact absurd (hlast.mpr h) (by simp [hMfalse])
        exact hEfalse

private def exactSet (p r M : ℕ) : ℕ := exactAux p r M (p-1)

private theorem exactSet_bit {p r M w : ℕ} (hp : 0 < p) (hw : w < 2^p) :
    (exactSet p r M).testBit w = true ↔
      ∀ l, 0 < l → l < p →
        ((M.testBit l = true) ↔
          (conjShift p (r + p - l) l).testBit w = true) := by
  rw [exactSet, exactAux_bit hp (by omega) hw]
  constructor
  · intro h l hl0 hlp
    exact h l hl0 (by omega)
  · intro h l hl0 hlm
    exact h l hl0 (by omega)

private theorem border_mem_iff {p r w l : ℕ} (hp : 0 < p) (hw : w < 2^p)
    (hl0 : 0 < l) (hlp : l < p) :
    l ∈ border r (word p w) ↔
      (conjShift p (r + p - l) l).testBit w = true := by
  rw [conjShift_bit hp (by omega) hw]
  simp only [border, mem_filter, mem_Ioo, hl0, hlp, and_self, true_and]
  constructor
  · intro h i hi
    have hi' := h ⟨i, by omega⟩ hi
    simpa [c, word, hp, Nat.mod_eq_of_lt (by omega : i < p)] using hi'
  · intro h i hi
    have hip : i.val < p := by omega
    simpa [c, word, hp, Nat.mod_eq_of_lt hip] using h i.val hi

private def exactUnion (p r : ℕ) : List ℕ → ℕ
  | [] => 0
  | M :: Ms => exactSet p r M ||| exactUnion p r Ms

private theorem exactUnion_bit (p r : ℕ) (L : List ℕ) (w : ℕ) :
    (exactUnion p r L).testBit w = true ↔
      ∃ M ∈ L, (exactSet p r M).testBit w = true := by
  induction L with
  | nil => simp [exactUnion]
  | cons M Ms ih =>
    rw [exactUnion, Nat.testBit_or]
    simp only [Bool.or_eq_true]
    rw [ih]
    constructor
    · rintro (h | ⟨N,hN,hNw⟩)
      · exact ⟨M, List.mem_cons_self, h⟩
      · exact ⟨N, List.mem_cons_of_mem _ hN, hNw⟩
    · rintro ⟨N,hN,hNw⟩
      rcases List.mem_cons.mp hN with rfl | hN
      · exact Or.inl hNw
      · exact Or.inr ⟨N,hN,hNw⟩

private theorem exact_matches_profileCode {p r M w : ℕ} (hp : 0 < p) (hw : w < 2^p)
    (hMlt : M < 2^p) (hM0 : M.testBit 0 = false)
    (hMbit : (exactSet p r M).testBit w = true) :
    M = profileCode p (border r (word p w)) := by
  apply Nat.eq_of_testBit_eq
  intro l
  by_cases hl0 : l = 0
  · subst l
    have h2 : (profileCode p (border r (word p w))).testBit 0 = false := by
      rw [profileCode_bit hp]
      simp [border, Finset.mem_filter, Finset.mem_Ioo]
    rw [hM0, h2]
  · by_cases hlp : l < p
    · have hb1 := (exactSet_bit hp hw).1 hMbit l (by omega) hlp
      have hb2 := border_mem_iff (p := p) (r := r) (w := w) (l := l) hp hw (by omega) hlp
      rw [profileCode_bit hlp]
      cases hMl : M.testBit l
      · have hEfalse : (conjShift p (r+p-l) l).testBit w = false := by
          cases hE : (conjShift p (r+p-l) l).testBit w
          · rfl
          · exact absurd (hb1.mpr hE) (by simp [hMl])
        have hnotmem : l ∉ border r (word p w) := by
          intro hmem
          have := hb2.mp hmem
          rw [hEfalse] at this
          contradiction
        simp [hnotmem]
      · have hEtrue : (conjShift p (r+p-l) l).testBit w = true := hb1.mp hMl
        have hmem : l ∈ border r (word p w) := hb2.mpr hEtrue
        simp [hmem]
    · have h1 : M.testBit l = false := by
        apply Nat.testBit_lt_two_pow
        exact lt_of_lt_of_le hMlt (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hlp))
      have h2 : (profileCode p (border r (word p w))).testBit l = false := by
        apply Nat.testBit_lt_two_pow
        exact lt_of_lt_of_le (profileCode_lt p _) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hlp))
      rw [h1, h2]

private def candData (p r : ℕ) : List (ℕ × ℕ) :=
  match p, r with
  | 1, 0 => [(0, 0)]
  | 2, 0 => [(0, 1)]
  | 2, 1 => [(2, 1)]
  | 3, 0 => [(0, 1), (2, 2)]
  | 3, 1 => [(2, 1)]
  | 3, 2 => [(4, 1), (6, 3)]
  | 4, 0 => [(0, 1), (2, 2)]
  | 4, 1 => [(2, 1), (6, 4)]
  | 4, 2 => [(4, 1), (6, 3)]
  | 4, 3 => [(8, 1), (10, 2), (14, 7)]
  | 5, 0 => [(0, 1), (2, 2), (4, 9), (6, 4), (10, 10)]
  | 5, 1 => [(2, 1), (6, 4), (10, 13)]
  | 5, 2 => [(4, 1), (6, 3), (14, 8)]
  | 5, 3 => [(8, 1), (10, 2), (14, 7)]
  | 5, 4 => [(16, 1), (18, 2), (20, 5), (30, 15)]
  | 6, 0 => [(0, 1), (2, 2), (4, 17), (6, 4)]
  | 6, 1 => [(2, 1), (6, 4), (10, 29), (14, 8)]
  | 6, 2 => [(4, 1), (6, 3), (14, 8)]
  | 6, 3 => [(8, 1), (10, 2), (14, 7), (30, 16)]
  | 6, 4 => [(16, 1), (18, 2), (20, 5), (30, 15)]
  | 6, 5 => [(32, 1), (34, 2), (36, 13), (38, 4), (42, 10), (62, 31)]
  | 7, 0 => [(0, 1), (2, 2), (4, 33), (6, 4), (8, 17), (10, 34), (14, 8), (18, 18), (42, 42)]
  | 7, 1 => [(2, 1), (6, 4), (10, 37), (14, 8), (18, 25), (38, 36)]
  | 7, 2 => [(4, 1), (6, 3), (14, 8), (20, 37), (30, 16), (38, 59)]
  | 7, 3 => [(8, 1), (10, 2), (14, 7), (30, 16), (42, 53)]
  | 7, 4 => [(16, 1), (18, 2), (20, 5), (30, 15), (62, 32)]
  | 7, 5 => [(32, 1), (34, 2), (36, 9), (38, 4), (42, 10), (62, 31)]
  | 7, 6 => [(64, 1), (66, 2), (68, 17), (70, 4), (72, 9), (74, 18), (84, 21), (126, 63)]
  | 8, 0 => [(0, 1), (2, 2), (4, 65), (6, 4), (8, 33), (10, 66), (14, 8), (36, 73), (38, 36)]
  | 8, 1 => [(2, 1), (6, 4), (10, 69), (14, 8), (18, 41), (30, 16), (74, 109)]
  | 8, 2 => [(4, 1), (6, 3), (14, 8), (20, 69), (30, 16), (36, 41), (38, 123)]
  | 8, 3 => [(8, 1), (10, 2), (14, 7), (30, 16), (42, 117), (62, 32), (74, 82)]
  | 8, 4 => [(16, 1), (18, 2), (20, 5), (30, 15), (62, 32)]
  | 8, 5 => [(32, 1), (34, 2), (36, 9), (38, 4), (42, 10), (62, 31), (126, 64)]
  | 8, 6 => [(64, 1), (66, 2), (68, 25), (70, 4), (72, 9), (74, 18), (84, 21), (126, 63)]
  | 8, 7 => [(128, 1), (130, 2), (132, 33), (134, 4), (136, 25), (138, 93), (142, 8), (146, 18), (170, 42), (254, 127)]
  | 9, 0 => [(0, 1), (2, 2), (4, 129), (6, 4), (8, 65), (10, 130), (14, 8), (16, 33), (18, 66), (20, 165), (30, 16), (34, 34), (38, 68), (170, 170)]
  | 9, 1 => [(2, 1), (6, 4), (10, 133), (14, 8), (18, 89), (30, 16), (34, 49), (38, 132), (42, 181), (70, 68)]
  | 9, 2 => [(4, 1), (6, 3), (14, 8), (20, 133), (30, 16), (36, 105), (38, 251), (62, 32), (70, 115), (142, 136)]
  | 9, 3 => [(8, 1), (10, 2), (14, 7), (30, 16), (42, 149), (62, 32), (142, 247)]
  | 9, 4 => [(16, 1), (18, 2), (20, 5), (30, 15), (62, 32), (84, 149), (126, 64)]
  | 9, 5 => [(32, 1), (34, 2), (36, 9), (38, 4), (42, 10), (62, 31), (126, 64), (170, 213)]
  | 9, 6 => [(64, 1), (66, 2), (68, 17), (70, 4), (72, 9), (74, 18), (84, 21), (126, 63), (254, 128)]
  | 9, 7 => [(128, 1), (130, 2), (132, 33), (134, 4), (136, 17), (138, 34), (142, 8), (146, 18), (170, 42), (254, 127)]
  | 9, 8 => [(256, 1), (258, 2), (260, 65), (262, 4), (264, 33), (266, 66), (270, 8), (272, 17), (274, 34), (292, 109), (294, 36), (340, 85), (510, 255)]
  | 10, 0 => [(0, 1), (2, 2), (4, 257), (6, 4), (8, 129), (10, 258), (14, 8), (16, 65), (18, 130), (20, 325), (30, 16), (68, 273), (70, 68), (146, 146)]
  | 10, 1 => [(2, 1), (6, 4), (10, 261), (14, 8), (18, 137), (30, 16), (34, 81), (38, 260), (42, 373), (62, 32), (138, 477), (142, 136), (294, 292)]
  | 10, 2 => [(4, 1), (6, 3), (14, 8), (20, 261), (30, 16), (36, 137), (38, 411), (62, 32), (68, 81), (70, 243)]
  | 10, 3 => [(8, 1), (10, 2), (14, 7), (30, 16), (42, 277), (62, 32), (72, 137), (74, 274), (126, 64), (138, 162), (142, 503)]
  | 10, 4 => [(16, 1), (18, 2), (20, 5), (30, 15), (62, 32), (84, 277), (126, 64), (146, 201)]
  | 10, 5 => [(32, 1), (34, 2), (36, 9), (38, 4), (42, 10), (62, 31), (126, 64), (170, 469), (254, 128), (294, 475)]
  | 10, 6 => [(64, 1), (66, 2), (68, 17), (70, 4), (72, 9), (74, 18), (84, 21), (126, 63), (254, 128)]
  | 10, 7 => [(128, 1), (130, 2), (132, 37), (134, 4), (136, 17), (138, 34), (142, 8), (146, 18), (170, 42), (254, 127), (510, 256)]
  | 10, 8 => [(256, 1), (258, 2), (260, 65), (262, 4), (264, 41), (266, 74), (270, 8), (272, 17), (274, 34), (292, 73), (294, 36), (340, 85), (510, 255)]
  | 10, 9 => [(512, 1), (514, 2), (516, 129), (518, 4), (520, 65), (522, 130), (526, 8), (528, 49), (530, 82), (532, 181), (542, 16), (546, 34), (550, 68), (584, 73), (586, 146), (682, 170), (1022, 511)]
  | 11, 0 => [(0, 1), (2, 2), (4, 513), (6, 4), (8, 257), (10, 514), (14, 8), (16, 129), (18, 258), (20, 645), (30, 16), (32, 65), (34, 130), (36, 617), (38, 260), (42, 650), (62, 32), (66, 66), (70, 132), (74, 594), (136, 273), (138, 546), (142, 136), (292, 585), (294, 292), (682, 682)]
  | 11, 1 => [(2, 1), (6, 4), (10, 517), (14, 8), (18, 265), (30, 16), (34, 145), (38, 516), (42, 661), (62, 32), (66, 97), (70, 260), (134, 132), (142, 264), (274, 409), (586, 877)]
  | 11, 2 => [(4, 1), (6, 3), (14, 8), (20, 517), (30, 16), (36, 265), (38, 795), (62, 32), (68, 145), (70, 435), (84, 661), (126, 64), (134, 227), (142, 520), (270, 264), (550, 955)]
  | 11, 3 => [(8, 1), (10, 2), (14, 7), (30, 16), (42, 533), (62, 32), (72, 265), (74, 530), (126, 64), (136, 145), (138, 290), (142, 1015), (170, 725), (270, 487), (542, 528)]
  | 11, 4 => [(16, 1), (18, 2), (20, 5), (30, 15), (62, 32), (84, 533), (126, 64), (146, 329), (254, 128), (274, 290), (542, 1007)]
  | 11, 5 => [(32, 1), (34, 2), (36, 9), (38, 4), (42, 10), (62, 31), (126, 64), (170, 597), (254, 128), (292, 329), (294, 987), (550, 580)]
  | 11, 6 => [(64, 1), (66, 2), (68, 17), (70, 4), (72, 9), (74, 18), (84, 21), (126, 63), (254, 128), (340, 597), (510, 256), (586, 658)]
  | 11, 7 => [(128, 1), (130, 2), (132, 33), (134, 4), (136, 17), (138, 34), (142, 8), (146, 18), (170, 42), (254, 127), (510, 256), (682, 853)]
  | 11, 8 => [(256, 1), (258, 2), (260, 65), (262, 4), (264, 33), (266, 66), (270, 8), (272, 17), (274, 34), (292, 73), (294, 36), (340, 85), (510, 255), (1022, 512)]
  | 11, 9 => [(512, 1), (514, 2), (516, 129), (518, 4), (520, 65), (522, 130), (526, 8), (528, 33), (530, 66), (532, 165), (542, 16), (546, 34), (550, 68), (584, 73), (586, 146), (682, 170), (1022, 511)]
  | 11, 10 => [(1024, 1), (1026, 2), (1028, 257), (1030, 4), (1032, 129), (1034, 258), (1038, 8), (1040, 65), (1042, 130), (1044, 325), (1054, 16), (1056, 33), (1058, 66), (1060, 297), (1062, 132), (1066, 330), (1092, 273), (1094, 68), (1170, 146), (1364, 341), (2046, 1023)]
  | 12, 0 => [(0, 1), (2, 2), (4, 1025), (6, 4), (8, 513), (10, 1026), (14, 8), (16, 257), (18, 514), (20, 1285), (30, 16), (32, 129), (34, 258), (36, 1161), (38, 516), (42, 1290), (62, 32), (132, 1057), (134, 132), (142, 264)]
  | 12, 1 => [(2, 1), (6, 4), (10, 1029), (14, 8), (18, 521), (30, 16), (34, 305), (38, 1028), (42, 1301), (62, 32), (66, 161), (70, 516), (74, 1709), (126, 64), (266, 1189), (270, 264)]
  | 12, 2 => [(4, 1), (6, 3), (14, 8), (20, 1029), (30, 16), (36, 521), (38, 1563), (62, 32), (68, 337), (70, 883), (84, 1301), (126, 64), (132, 161), (134, 483), (142, 1032), (532, 1189), (542, 528)]
  | 12, 3 => [(8, 1), (10, 2), (14, 7), (30, 16), (42, 1045), (62, 32), (72, 521), (74, 1042), (126, 64), (136, 401), (138, 674), (142, 2039), (170, 1493), (254, 128), (266, 322), (270, 999), (1066, 1717)]
  | 12, 4 => [(16, 1), (18, 2), (20, 5), (30, 15), (62, 32), (84, 1045), (126, 64), (146, 713), (254, 128), (532, 677), (542, 2031)]
  | 12, 5 => [(32, 1), (34, 2), (36, 9), (38, 4), (42, 10), (62, 31), (126, 64), (170, 1109), (254, 128), (292, 841), (294, 2011), (510, 256), (1066, 1354)]
  | 12, 6 => [(64, 1), (66, 2), (68, 17), (70, 4), (72, 9), (74, 18), (84, 21), (126, 63), (254, 128), (340, 1109), (510, 256)]
  | 12, 7 => [(128, 1), (130, 2), (132, 33), (134, 4), (136, 17), (138, 34), (142, 8), (146, 18), (170, 42), (254, 127), (510, 256), (682, 1877), (1022, 512)]
  | 12, 8 => [(256, 1), (258, 2), (260, 69), (262, 4), (264, 33), (266, 66), (270, 8), (272, 17), (274, 34), (292, 73), (294, 36), (340, 85), (510, 255), (1022, 512)]
  | 12, 9 => [(512, 1), (514, 2), (516, 129), (518, 4), (520, 81), (522, 138), (526, 8), (528, 33), (530, 66), (532, 165), (542, 16), (546, 34), (550, 68), (584, 73), (586, 146), (682, 170), (1022, 511), (2046, 1024)]
  | 12, 10 => [(1024, 1), (1026, 2), (1028, 257), (1030, 4), (1032, 129), (1034, 258), (1038, 8), (1040, 81), (1042, 162), (1044, 357), (1054, 16), (1056, 33), (1058, 66), (1060, 297), (1062, 132), (1066, 330), (1092, 409), (1094, 68), (1170, 146), (1364, 341), (2046, 1023)]
  | 12, 11 => [(2048, 1), (2050, 2), (2052, 513), (2054, 4), (2056, 257), (2058, 514), (2062, 8), (2064, 129), (2066, 258), (2068, 645), (2078, 16), (2080, 97), (2082, 162), (2084, 617), (2086, 1787), (2090, 1397), (2110, 32), (2114, 66), (2118, 132), (2122, 594), (2184, 409), (2186, 1501), (2190, 136), (2340, 877), (2342, 292), (2730, 682), (4094, 2047)]
  | 13, 0 => [(0, 1), (2, 2), (4, 2049), (6, 4), (8, 1025), (10, 2050), (14, 8), (16, 513), (18, 1026), (20, 2565), (30, 16), (32, 257), (34, 514), (36, 2313), (38, 1028), (42, 2570), (62, 32), (64, 129), (66, 258), (68, 2193), (70, 516), (72, 1161), (74, 2322), (84, 2709), (126, 64), (130, 130), (134, 260), (138, 2210), (142, 520), (264, 1057), (266, 2114), (270, 264), (546, 546), (550, 1092), (1170, 1170), (2730, 2730)]
  | 13, 1 => [(2, 1), (6, 4), (10, 2053), (14, 8), (18, 1033), (30, 16), (34, 529), (38, 2052), (42, 2581), (62, 32), (66, 289), (70, 1028), (74, 3373), (126, 64), (130, 193), (134, 516), (138, 3805), (142, 1032), (146, 1225), (170, 2773), (262, 260), (270, 520), (530, 1321), (542, 528), (1094, 1092), (2342, 2340)]
  | 13, 2 => [(4, 1), (6, 3), (14, 8), (20, 2053), (30, 16), (36, 1033), (38, 3099), (62, 32), (68, 529), (70, 1587), (84, 2581), (126, 64), (132, 289), (134, 867), (142, 2056), (254, 128), (262, 451), (270, 1032), (294, 3547), (526, 520), (542, 1040), (1060, 1321), (1062, 3963), (2190, 2184)]
  | 13, 3 => [(8, 1), (10, 2), (14, 7), (30, 16), (42, 2069), (62, 32), (72, 1033), (74, 2066), (126, 64), (136, 529), (138, 1058), (142, 3703), (170, 2645), (254, 128), (264, 289), (266, 578), (270, 2023), (526, 967), (542, 2064), (1054, 1040), (2122, 2642)]
  | 13, 4 => [(16, 1), (18, 2), (20, 5), (30, 15), (62, 32), (84, 2069), (126, 64), (146, 1097), (254, 128), (272, 529), (274, 1058), (340, 2645), (510, 256), (530, 578), (542, 4079), (1054, 1999), (2110, 2080)]
  | 13, 5 => [(32, 1), (34, 2), (36, 9), (38, 4), (42, 10), (62, 31), (126, 64), (170, 2133), (254, 128), (292, 1097), (294, 3291), (510, 256), (546, 785), (550, 2116), (682, 2901), (1060, 2345), (1062, 1156), (2110, 4063)]
  | 13, 6 => [(64, 1), (66, 2), (68, 17), (70, 4), (72, 9), (74, 18), (84, 21), (126, 63), (254, 128), (340, 2133), (510, 256), (584, 1097), (586, 2194), (1022, 512), (1094, 1843), (2122, 3501)]
  | 13, 7 => [(128, 1), (130, 2), (132, 33), (134, 4), (136, 17), (138, 34), (142, 8), (146, 18), (170, 42), (254, 127), (510, 256), (682, 2389), (1022, 512), (1170, 1609), (2190, 3959)]
  | 13, 8 => [(256, 1), (258, 2), (260, 65), (262, 4), (264, 33), (266, 66), (270, 8), (272, 17), (274, 34), (292, 73), (294, 36), (340, 85), (510, 255), (1022, 512), (1364, 2389), (2046, 1024), (2342, 3803)]
  | 13, 9 => [(512, 1), (514, 2), (516, 129), (518, 4), (520, 65), (522, 130), (526, 8), (528, 33), (530, 66), (532, 165), (542, 16), (546, 34), (550, 68), (584, 73), (586, 146), (682, 170), (1022, 511), (2046, 1024), (2730, 3413)]
  | 13, 10 => [(1024, 1), (1026, 2), (1028, 257), (1030, 4), (1032, 129), (1034, 258), (1038, 8), (1040, 65), (1042, 130), (1044, 325), (1054, 16), (1056, 33), (1058, 66), (1060, 297), (1062, 132), (1066, 330), (1092, 273), (1094, 68), (1170, 146), (1364, 341), (2046, 1023), (4094, 2048)]
  | 14, 0 => [(0, 1), (2, 2), (4, 4097), (6, 4), (8, 2049), (10, 4098), (14, 8), (16, 1025), (18, 2050), (20, 5125), (30, 16), (32, 513), (34, 1026), (36, 4617), (38, 2052), (42, 5130), (62, 32), (64, 257), (66, 514), (68, 4433), (70, 1028), (72, 2313), (74, 4626), (84, 5397), (126, 64), (260, 4161), (262, 260), (270, 520), (528, 1057), (530, 2114), (532, 5285), (542, 528), (1092, 4369), (1094, 1092), (2340, 4681), (2342, 2340)]
  | 14, 1 => [(2, 1), (6, 4), (10, 4101), (14, 8), (18, 2057), (30, 16), (34, 1041), (38, 4100), (42, 5141), (62, 32), (66, 545), (70, 2052), (74, 6701), (126, 64), (130, 321), (134, 1028), (138, 7517), (142, 2056), (146, 2377), (170, 5589), (254, 128), (522, 4421), (526, 520), (542, 1040), (1058, 1585), (1062, 4228), (1066, 5813), (2186, 7645), (2190, 2184), (4682, 7021)]
  | 14, 2 => [(4, 1), (6, 3), (14, 8), (20, 4101), (30, 16), (36, 2057), (38, 6171), (62, 32), (68, 1041), (70, 3123), (84, 5141), (126, 64), (132, 545), (134, 1635), (142, 4104), (254, 128), (260, 321), (262, 963), (270, 2056), (292, 2377), (294, 7131), (1044, 4421), (1054, 1040), (2118, 3699)]
  | 14, 3 => [(8, 1), (10, 2), (14, 7), (30, 16), (42, 4117), (62, 32), (72, 2057), (74, 4114), (126, 64), (136, 1041), (138, 2082), (142, 7287), (170, 5205), (254, 128), (264, 545), (266, 1090), (270, 3815), (510, 256), (522, 642), (526, 1991), (542, 4112), (586, 4754), (2090, 7541), (2110, 2080), (4238, 7927)]
  | 14, 4 => [(16, 1), (18, 2), (20, 5), (30, 15), (62, 32), (84, 4117), (126, 64), (146, 2121), (254, 128), (272, 1041), (274, 2082), (340, 5205), (510, 256), (528, 545), (530, 1090), (532, 2725), (542, 8175), (1044, 1349), (1054, 4047)]
  | 14, 5 => [(32, 1), (34, 2), (36, 9), (38, 4), (42, 10), (62, 31), (126, 64), (170, 4181), (254, 128), (292, 2121), (294, 6363), (510, 256), (546, 1297), (550, 4164), (682, 5973), (1022, 512), (1058, 1090), (1062, 2180), (1066, 5450), (2090, 2698), (2110, 8159)]
  | 14, 6 => [(64, 1), (66, 2), (68, 17), (70, 4), (72, 9), (74, 18), (84, 21), (126, 63), (254, 128), (340, 4181), (510, 256), (584, 2121), (586, 4242), (1022, 512), (1092, 1297), (1094, 3891), (2118, 2180)]
  | 14, 7 => [(128, 1), (130, 2), (132, 33), (134, 4), (136, 17), (138, 34), (142, 8), (146, 18), (170, 42), (254, 127), (510, 256), (682, 4437), (1022, 512), (1170, 2633), (2046, 1024), (2186, 2594), (2190, 8055), (4238, 4360)]
  | 14, 8 => [(256, 1), (258, 2), (260, 65), (262, 4), (264, 33), (266, 66), (270, 8), (272, 17), (274, 34), (292, 73), (294, 36), (340, 85), (510, 255), (1022, 512), (1364, 4437), (2046, 1024), (2340, 2633), (2342, 7899)]
  | 15, 0 => [(0, 1), (2, 2), (4, 8193), (6, 4), (8, 4097), (10, 8194), (14, 8), (16, 2049), (18, 4098), (20, 10245), (30, 16), (32, 1025), (34, 2050), (36, 9225), (38, 4100), (42, 10250), (62, 32), (64, 513), (66, 1026), (68, 8721), (70, 2052), (72, 4617), (74, 9234), (84, 10773), (126, 64), (128, 257), (130, 514), (132, 8481), (134, 1028), (136, 4497), (138, 8866), (142, 2056), (146, 4626), (170, 10794), (254, 128), (258, 258), (262, 516), (266, 8514), (270, 1032), (274, 4386), (294, 4644), (520, 4161), (522, 8322), (526, 520), (542, 1040), (2184, 4369), (2186, 8738), (2190, 2184), (10922, 10922)]
  | 15, 1 => [(2, 1), (6, 4), (10, 8197), (14, 8), (18, 4105), (30, 16), (34, 2065), (38, 8196), (42, 10261), (62, 32), (66, 1121), (70, 4100), (74, 13357), (126, 64), (130, 577), (134, 2052), (138, 14941), (142, 4104), (146, 4809), (170, 10837), (254, 128), (258, 385), (262, 1028), (266, 9637), (270, 2056), (294, 9252), (518, 516), (526, 1032), (542, 2064), (550, 8772), (1042, 5721), (1054, 1040), (4370, 6553)]
  | 15, 2 => [(4, 1), (6, 3), (14, 8), (20, 8197), (30, 16), (36, 4105), (38, 12315), (62, 32), (68, 2065), (70, 6195), (84, 10261), (126, 64), (132, 1185), (134, 3299), (142, 8200), (254, 128), (260, 577), (262, 1731), (270, 4104), (292, 4937), (294, 14299), (340, 10837), (510, 256), (518, 899), (526, 2056), (542, 4112), (1038, 1032), (1054, 2064), (2084, 6761), (2086, 16123), (2110, 2080), (8742, 15291)]
  | 15, 3 => [(8, 1), (10, 2), (14, 7), (30, 16), (42, 8213), (62, 32), (72, 4105), (74, 8210), (126, 64), (136, 2065), (138, 4130), (142, 14455), (170, 10325), (254, 128), (264, 1313), (266, 2370), (270, 7655), (510, 256), (520, 577), (522, 1154), (526, 4039), (542, 8208), (682, 11093), (1038, 1927), (1054, 4112), (2078, 2064), (2110, 4128)]
  | 15, 4 => [(16, 1), (18, 2), (20, 5), (30, 15), (62, 32), (84, 8213), (126, 64), (146, 4169), (254, 128), (272, 2065), (274, 4130), (340, 10325), (510, 256), (528, 1569), (530, 2626), (532, 5797), (542, 16367), (1022, 512), (1042, 1154), (1054, 8143), (2078, 3983), (2110, 8224), (4158, 4128)]
  | 15, 5 => [(32, 1), (34, 2), (36, 9), (38, 4), (42, 10), (62, 31), (126, 64), (170, 8277), (254, 128), (292, 4169), (294, 12507), (510, 256), (546, 2321), (550, 8260), (682, 10581), (1022, 512), (2084, 6989), (2086, 2308), (2110, 16351), (4158, 8095), (8318, 8256)]
  | 15, 6 => [(64, 1), (66, 2), (68, 17), (70, 4), (72, 9), (74, 18), (84, 21), (126, 63), (254, 128), (340, 8277), (510, 256), (584, 4169), (586, 8338), (1022, 512), (1092, 2321), (1094, 6963), (1364, 10581), (2046, 1024), (8318, 16319)]
  | 16, 0 => [(0, 1), (2, 2), (4, 16385), (6, 4), (8, 8193), (10, 16386), (14, 8), (16, 4097), (18, 8194), (20, 20485), (30, 16), (32, 2049), (34, 4098), (36, 18441), (38, 8196), (42, 20490), (62, 32), (64, 1025), (66, 2050), (68, 17425), (70, 4100), (72, 9225), (74, 18450), (84, 21525), (126, 64), (128, 513), (130, 1026), (132, 16929), (134, 2052), (136, 8721), (138, 17442), (142, 4104), (146, 9234), (170, 21546), (254, 128), (516, 16513), (518, 516), (526, 1032), (532, 21157), (542, 2064), (550, 8772), (1040, 4161), (1042, 8322), (1044, 20805), (1054, 1040), (2114, 2114), (2118, 4228), (2122, 19026), (9362, 9362)]
  | 16, 1 => [(2, 1), (6, 4), (10, 16389), (14, 8), (18, 8201), (30, 16), (34, 4113), (38, 16388), (42, 20501), (62, 32), (66, 2081), (70, 8196), (74, 26669), (126, 64), (130, 1089), (134, 4100), (138, 29789), (142, 8200), (146, 9289), (170, 21589), (254, 128), (258, 641), (262, 2052), (266, 19109), (270, 4104), (274, 12953), (294, 18468), (510, 256), (1034, 17029), (1038, 1032), (1054, 2064), (1066, 23221), (2082, 5201), (2086, 16644), (2090, 23925), (2110, 2080), (4230, 4228), (4238, 8456), (18726, 18724)]
  | 16, 2 => [(4, 1), (6, 3), (14, 8), (20, 16389), (30, 16), (36, 8201), (38, 24603), (62, 32), (68, 4113), (70, 12339), (84, 20501), (126, 64), (132, 2081), (134, 6243), (142, 16392), (254, 128), (260, 1089), (262, 3267), (270, 8200), (292, 9289), (294, 27867), (340, 21589), (510, 256), (516, 641), (518, 1923), (526, 4104), (532, 19109), (542, 8208), (550, 30651), (2068, 17029), (2078, 2064), (2110, 4128), (4164, 5201), (4166, 15603), (8462, 8456)]
  | 16, 3 => [(8, 1), (10, 2), (14, 7), (30, 16), (42, 16405), (62, 32), (72, 8201), (74, 16402), (126, 64), (136, 4113), (138, 8226), (142, 28791), (170, 20565), (254, 128), (264, 2081), (266, 4162), (270, 14567), (510, 256), (520, 1089), (522, 2178), (526, 7623), (542, 16400), (584, 9289), (586, 18578), (682, 22357), (1022, 512), (1034, 1282), (1038, 3975), (1054, 8208), (1066, 27317), (4138, 19093), (4158, 4128), (8330, 10402), (8334, 32247), (16926, 16912)]
  | 16, 4 => [(16, 1), (18, 2), (20, 5), (30, 15), (62, 32), (84, 16405), (126, 64), (146, 8265), (254, 128), (272, 4113), (274, 8226), (340, 20565), (510, 256), (528, 2081), (530, 4162), (532, 10405), (542, 31215), (1022, 512), (1040, 1089), (1042, 2178), (1044, 5445), (1054, 16335), (1170, 9801), (2068, 2693), (2078, 8079), (2110, 16416), (8276, 19093), (8318, 8256)]
  | 17, 0 => [(0, 1), (2, 2), (4, 32769), (6, 4), (8, 16385), (10, 32770), (14, 8), (16, 8193), (18, 16386), (20, 40965), (30, 16), (32, 4097), (34, 8194), (36, 36873), (38, 16388), (42, 40970), (62, 32), (64, 2049), (66, 4098), (68, 34833), (70, 8196), (72, 18441), (74, 36882), (84, 43029), (126, 64), (128, 1025), (130, 2050), (132, 33953), (134, 4100), (136, 17425), (138, 34850), (142, 8200), (146, 18450), (170, 43050), (254, 128), (256, 513), (258, 1026), (260, 33345), (262, 2052), (264, 16929), (266, 33858), (270, 4104), (272, 8721), (274, 17442), (292, 37705), (294, 18468), (340, 43605), (510, 256), (514, 514), (518, 1028), (522, 33410), (526, 2056), (530, 16962), (542, 4112), (586, 37522), (1032, 16513), (1034, 33026), (1038, 1032), (1054, 2064), (1066, 42314), (2080, 4161), (2082, 8322), (2084, 39529), (2086, 16644), (2090, 41610), (2110, 2080), (4228, 33825), (4230, 4228), (4238, 8456), (8738, 8738), (8742, 17476), (18724, 37449), (18726, 18724), (43690, 43690)]
  | 17, 1 => [(2, 1), (6, 4), (10, 32773), (14, 8), (18, 16393), (30, 16), (34, 8209), (38, 32772), (42, 40981), (62, 32), (66, 4129), (70, 16388), (74, 53293), (126, 64), (130, 2113), (134, 8196), (138, 59485), (142, 16392), (146, 18505), (170, 43093), (254, 128), (258, 1153), (262, 4100), (266, 38309), (270, 8200), (274, 25753), (294, 36900), (510, 256), (514, 769), (518, 2052), (522, 35653), (526, 4104), (530, 21289), (542, 8208), (546, 8977), (550, 34884), (682, 43861), (1030, 1028), (1038, 2056), (1054, 4112), (1062, 33924), (2066, 17545), (2078, 2064), (2110, 4128), (4162, 6241), (4166, 16644), (8458, 38053), (8462, 8456), (17478, 17476), (37450, 56173)]
  | 17, 2 => [(4, 1), (6, 3), (14, 8), (20, 32773), (30, 16), (36, 16393), (38, 49179), (62, 32), (68, 8209), (70, 24627), (84, 40981), (126, 64), (132, 4129), (134, 12387), (142, 32776), (254, 128), (260, 2113), (262, 6339), (270, 16392), (292, 18505), (294, 55515), (340, 43093), (510, 256), (516, 1153), (518, 3459), (526, 8200), (532, 38565), (542, 16400), (550, 60859), (1022, 512), (1030, 1795), (1038, 4104), (1054, 8208), (1062, 63355), (1094, 26419), (2062, 2056), (2078, 4112), (2110, 8224), (4132, 17545), (4134, 52635), (4158, 4128), (8326, 14563), (8334, 33288), (16916, 38053), (16926, 16912), (34958, 34952)]
  | 18, 0 => [(0, 1), (2, 2), (4, 65537), (6, 4), (8, 32769), (10, 65538), (14, 8), (16, 16385), (18, 32770), (20, 81925), (30, 16), (32, 8193), (34, 16386), (36, 73737), (38, 32772), (42, 81930), (62, 32), (64, 4097), (66, 8194), (68, 69649), (70, 16388), (72, 36873), (74, 73746), (84, 86037), (126, 64), (128, 2049), (130, 4098), (132, 67617), (134, 8196), (136, 34833), (138, 69666), (142, 16392), (146, 36882), (170, 86058), (254, 128), (256, 1025), (258, 2050), (260, 66625), (262, 4100), (264, 34081), (266, 67906), (270, 8200), (272, 17425), (274, 34850), (292, 74825), (294, 36900), (340, 87125), (510, 256), (1028, 65793), (1030, 1028), (1038, 2056), (1044, 83269), (1054, 4112), (1060, 76073), (1062, 33924), (2064, 16513), (2066, 33026), (2068, 82565), (2078, 2064), (2110, 4128), (8456, 33825), (8458, 67650), (8462, 8456), (17476, 69905), (17478, 17476)]
  | _, _ => []


private def checkCandidate (p r : ℕ) (pr : ℕ × ℕ) : Bool :=
  decide (pr.2 < 2^p) && primitiveBits p pr.2 &&
    decide (profileBits p r pr.2 = pr.1)

private def verify (p r : ℕ) : Bool :=
  let D := candData p r
  let C := D.map Prod.fst
  decide C.Nodup && D.all (fun pr => checkCandidate p r pr) &&
    decide ((primSet p &&& exactUnion p r C) = primSet p)

private theorem verify_sound {p r : ℕ} (hp : 0 < p) (hv : verify p r = true) :
    blockCount p r = (candData p r).length := by
  classical
  let D := candData p r
  let C := D.map Prod.fst
  have hv' := hv
  simp only [verify] at hv'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv'
  obtain ⟨⟨hnd, hDall⟩, hcov⟩ := hv'
  have hDcheck : ∀ pr ∈ D, checkCandidate p r pr = true := List.all_eq_true.mp hDall
  have hndC : C.Nodup := hnd
  let S := (blocks p).image (border r)
  have hpc_inj : Set.InjOn (profileCode p) ↑S := by
    intro s hs t ht he
    ext l
    by_cases hl : l < p
    · have bit := congrArg (fun x : ℕ => x.testBit l) he
      simpa only [profileCode_bit hl, decide_eq_decide] using bit
    · have bound (s : Finset ℕ) (hs : s ∈ S) {m : ℕ} (hm : m ∈ s) : m < p := by
        obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hs
        exact (Finset.mem_Ioo.mp (Finset.mem_filter.mp hm).1).2
      exact ⟨fun h => False.elim (hl (bound s hs h)), fun h => False.elim (hl (bound t ht h))⟩
  have hC_good : ∀ M ∈ C, M < 2^p ∧ M.testBit 0 = false := by
    intro M hM
    obtain ⟨pr, hpr, hfst⟩ := List.mem_map.mp hM
    obtain ⟨M0, w0⟩ := pr
    simp only at hfst
    have hchk := hDcheck (M0, w0) hpr
    simp only [checkCandidate, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨hw0, _⟩, hprof0⟩ := hchk
    have hMeq : M = M0 := hfst.symm
    rw [hMeq, ← hprof0]
    constructor
    · exact profileBits_lt hp hw0 r
    · rw [profileBits, pack_bit _ hp]
      simp
  have himg : S.image (profileCode p) = C.toFinset := by
    ext M
    constructor
    · intro hM
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hM
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hs
      have hbprim : primitive b := (Finset.mem_filter.mp hb).2
      obtain ⟨w, hw, hword⟩ := codes_cover hp b
      rw [← hword] at hbprim ⊢
      have hbit : (primSet p).testBit w = true := (primitive_word_iff hp hw).1 hbprim
      have hcovbit := congrArg (fun x : ℕ => x.testBit w) hcov
      rw [Nat.testBit_and, hbit] at hcovbit
      simp only [Bool.true_and] at hcovbit
      obtain ⟨M', hM'mem, hM'w⟩ := (exactUnion_bit p r C w).1 hcovbit
      obtain ⟨hM'lt, hM'0⟩ := hC_good M' hM'mem
      have heq := exact_matches_profileCode hp hw hM'lt hM'0 hM'w
      rw [← heq]
      exact List.mem_toFinset.mpr hM'mem
    · intro hM
      have hMC : M ∈ C := List.mem_toFinset.mp hM
      obtain ⟨pr, hpr, hfst⟩ := List.mem_map.mp hMC
      obtain ⟨M0, w⟩ := pr
      simp only at hfst
      have hchk := hDcheck (M0, w) hpr
      simp only [checkCandidate, Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨hw, hprim⟩, hprof⟩ := hchk
      have hbprim : primitive (word p w) := (primitiveBits_spec hp hw).1 hprim
      have hbblock : word p w ∈ blocks p :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbprim⟩
      rw [← hfst]
      refine Finset.mem_image.mpr ⟨border r (word p w),
        Finset.mem_image.mpr ⟨word p w, hbblock, rfl⟩, ?_⟩
      rw [← hprof, profileBits_spec hp hw r]
  calc blockCount p r = S.card := rfl
    _ = (S.image (profileCode p)).card := (Finset.card_image_of_injOn hpc_inj).symm
    _ = C.toFinset.card := by rw [himg]
    _ = (candData p r).length := by
        rw [List.card_toFinset]
        rw [List.dedup_eq_self.mpr hndC]
        simp only [C, D, List.length_map]

private def resList1 : List ℕ := [0]
private def resList2 : List ℕ := [0, 1]
private def resList3 : List ℕ := [0, 1, 2]
private def resList4 : List ℕ := [0, 1, 2, 3]
private def resList5 : List ℕ := [0, 1, 2, 3, 4]
private def resList6 : List ℕ := [0, 1, 2, 3, 4, 5]
private def resList7 : List ℕ := [0, 1, 2, 3, 4, 5, 6]
private def resList8 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7]
private def resList9 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8]
private def resList10 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
private def resList11 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
private def resList12 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
private def resList13 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
private def resList14 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8]
private def resList15 : List ℕ := [0, 1, 2, 3, 4, 5, 6]
private def resList16 : List ℕ := [0, 1, 2, 3, 4]
private def resList17 : List ℕ := [0, 1, 2]
private def resList18 : List ℕ := [0]

private theorem verifyRes1 : (resList1).all (fun r => verify 1 r) = true := by
  decide +kernel

private theorem verifyRes2 : (resList2).all (fun r => verify 2 r) = true := by
  decide +kernel

private theorem verifyRes3 : (resList3).all (fun r => verify 3 r) = true := by
  decide +kernel

private theorem verifyRes4 : (resList4).all (fun r => verify 4 r) = true := by
  decide +kernel

private theorem verifyRes5 : (resList5).all (fun r => verify 5 r) = true := by
  decide +kernel

private theorem verifyRes6 : (resList6).all (fun r => verify 6 r) = true := by
  decide +kernel

private theorem verifyRes7 : (resList7).all (fun r => verify 7 r) = true := by
  decide +kernel

private theorem verifyRes8 : (resList8).all (fun r => verify 8 r) = true := by
  decide +kernel

private theorem verifyRes9 : (resList9).all (fun r => verify 9 r) = true := by
  decide +kernel

private theorem verifyRes10 : (resList10).all (fun r => verify 10 r) = true := by
  decide +kernel

private theorem verifyRes11 : (resList11).all (fun r => verify 11 r) = true := by
  decide +kernel

private theorem verifyRes12 : (resList12).all (fun r => verify 12 r) = true := by
  decide +kernel

private theorem verifyRes13 : (resList13).all (fun r => verify 13 r) = true := by
  decide +kernel

private theorem verifyRes14 : (resList14).all (fun r => verify 14 r) = true := by
  decide +kernel

private theorem verifyRes15 : (resList15).all (fun r => verify 15 r) = true := by
  decide +kernel

private theorem verifyRes16 : (resList16).all (fun r => verify 16 r) = true := by
  decide +kernel

private theorem verifyRes17 : (resList17).all (fun r => verify 17 r) = true := by
  decide +kernel

private theorem verifyRes18 : (resList18).all (fun r => verify 18 r) = true := by
  decide +kernel

private theorem count_1_0 : blockCount 1 0 = 1 :=
  verify_sound (p := 1) (r := 0) (by omega) (List.all_eq_true.mp verifyRes1 0 (by decide))

private theorem count_2_0 : blockCount 2 0 = 1 :=
  verify_sound (p := 2) (r := 0) (by omega) (List.all_eq_true.mp verifyRes2 0 (by decide))

private theorem count_2_1 : blockCount 2 1 = 1 :=
  verify_sound (p := 2) (r := 1) (by omega) (List.all_eq_true.mp verifyRes2 1 (by decide))

private theorem count_3_0 : blockCount 3 0 = 2 :=
  verify_sound (p := 3) (r := 0) (by omega) (List.all_eq_true.mp verifyRes3 0 (by decide))

private theorem count_3_1 : blockCount 3 1 = 1 :=
  verify_sound (p := 3) (r := 1) (by omega) (List.all_eq_true.mp verifyRes3 1 (by decide))

private theorem count_3_2 : blockCount 3 2 = 2 :=
  verify_sound (p := 3) (r := 2) (by omega) (List.all_eq_true.mp verifyRes3 2 (by decide))

private theorem count_4_0 : blockCount 4 0 = 2 :=
  verify_sound (p := 4) (r := 0) (by omega) (List.all_eq_true.mp verifyRes4 0 (by decide))

private theorem count_4_1 : blockCount 4 1 = 2 :=
  verify_sound (p := 4) (r := 1) (by omega) (List.all_eq_true.mp verifyRes4 1 (by decide))

private theorem count_4_2 : blockCount 4 2 = 2 :=
  verify_sound (p := 4) (r := 2) (by omega) (List.all_eq_true.mp verifyRes4 2 (by decide))

private theorem count_4_3 : blockCount 4 3 = 3 :=
  verify_sound (p := 4) (r := 3) (by omega) (List.all_eq_true.mp verifyRes4 3 (by decide))

private theorem count_5_0 : blockCount 5 0 = 5 :=
  verify_sound (p := 5) (r := 0) (by omega) (List.all_eq_true.mp verifyRes5 0 (by decide))

private theorem count_5_1 : blockCount 5 1 = 3 :=
  verify_sound (p := 5) (r := 1) (by omega) (List.all_eq_true.mp verifyRes5 1 (by decide))

private theorem count_5_2 : blockCount 5 2 = 3 :=
  verify_sound (p := 5) (r := 2) (by omega) (List.all_eq_true.mp verifyRes5 2 (by decide))

private theorem count_5_3 : blockCount 5 3 = 3 :=
  verify_sound (p := 5) (r := 3) (by omega) (List.all_eq_true.mp verifyRes5 3 (by decide))

private theorem count_5_4 : blockCount 5 4 = 4 :=
  verify_sound (p := 5) (r := 4) (by omega) (List.all_eq_true.mp verifyRes5 4 (by decide))

private theorem count_6_0 : blockCount 6 0 = 4 :=
  verify_sound (p := 6) (r := 0) (by omega) (List.all_eq_true.mp verifyRes6 0 (by decide))

private theorem count_6_1 : blockCount 6 1 = 4 :=
  verify_sound (p := 6) (r := 1) (by omega) (List.all_eq_true.mp verifyRes6 1 (by decide))

private theorem count_6_2 : blockCount 6 2 = 3 :=
  verify_sound (p := 6) (r := 2) (by omega) (List.all_eq_true.mp verifyRes6 2 (by decide))

private theorem count_6_3 : blockCount 6 3 = 4 :=
  verify_sound (p := 6) (r := 3) (by omega) (List.all_eq_true.mp verifyRes6 3 (by decide))

private theorem count_6_4 : blockCount 6 4 = 4 :=
  verify_sound (p := 6) (r := 4) (by omega) (List.all_eq_true.mp verifyRes6 4 (by decide))

private theorem count_6_5 : blockCount 6 5 = 6 :=
  verify_sound (p := 6) (r := 5) (by omega) (List.all_eq_true.mp verifyRes6 5 (by decide))

private theorem count_7_0 : blockCount 7 0 = 9 :=
  verify_sound (p := 7) (r := 0) (by omega) (List.all_eq_true.mp verifyRes7 0 (by decide))

private theorem count_7_1 : blockCount 7 1 = 6 :=
  verify_sound (p := 7) (r := 1) (by omega) (List.all_eq_true.mp verifyRes7 1 (by decide))

private theorem count_7_2 : blockCount 7 2 = 6 :=
  verify_sound (p := 7) (r := 2) (by omega) (List.all_eq_true.mp verifyRes7 2 (by decide))

private theorem count_7_3 : blockCount 7 3 = 5 :=
  verify_sound (p := 7) (r := 3) (by omega) (List.all_eq_true.mp verifyRes7 3 (by decide))

private theorem count_7_4 : blockCount 7 4 = 5 :=
  verify_sound (p := 7) (r := 4) (by omega) (List.all_eq_true.mp verifyRes7 4 (by decide))

private theorem count_7_5 : blockCount 7 5 = 6 :=
  verify_sound (p := 7) (r := 5) (by omega) (List.all_eq_true.mp verifyRes7 5 (by decide))

private theorem count_7_6 : blockCount 7 6 = 8 :=
  verify_sound (p := 7) (r := 6) (by omega) (List.all_eq_true.mp verifyRes7 6 (by decide))

private theorem count_8_0 : blockCount 8 0 = 9 :=
  verify_sound (p := 8) (r := 0) (by omega) (List.all_eq_true.mp verifyRes8 0 (by decide))

private theorem count_8_1 : blockCount 8 1 = 7 :=
  verify_sound (p := 8) (r := 1) (by omega) (List.all_eq_true.mp verifyRes8 1 (by decide))

private theorem count_8_2 : blockCount 8 2 = 7 :=
  verify_sound (p := 8) (r := 2) (by omega) (List.all_eq_true.mp verifyRes8 2 (by decide))

private theorem count_8_3 : blockCount 8 3 = 7 :=
  verify_sound (p := 8) (r := 3) (by omega) (List.all_eq_true.mp verifyRes8 3 (by decide))

private theorem count_8_4 : blockCount 8 4 = 5 :=
  verify_sound (p := 8) (r := 4) (by omega) (List.all_eq_true.mp verifyRes8 4 (by decide))

private theorem count_8_5 : blockCount 8 5 = 7 :=
  verify_sound (p := 8) (r := 5) (by omega) (List.all_eq_true.mp verifyRes8 5 (by decide))

private theorem count_8_6 : blockCount 8 6 = 8 :=
  verify_sound (p := 8) (r := 6) (by omega) (List.all_eq_true.mp verifyRes8 6 (by decide))

private theorem count_8_7 : blockCount 8 7 = 10 :=
  verify_sound (p := 8) (r := 7) (by omega) (List.all_eq_true.mp verifyRes8 7 (by decide))

private theorem count_9_0 : blockCount 9 0 = 14 :=
  verify_sound (p := 9) (r := 0) (by omega) (List.all_eq_true.mp verifyRes9 0 (by decide))

private theorem count_9_1 : blockCount 9 1 = 10 :=
  verify_sound (p := 9) (r := 1) (by omega) (List.all_eq_true.mp verifyRes9 1 (by decide))

private theorem count_9_2 : blockCount 9 2 = 10 :=
  verify_sound (p := 9) (r := 2) (by omega) (List.all_eq_true.mp verifyRes9 2 (by decide))

private theorem count_9_3 : blockCount 9 3 = 7 :=
  verify_sound (p := 9) (r := 3) (by omega) (List.all_eq_true.mp verifyRes9 3 (by decide))

private theorem count_9_4 : blockCount 9 4 = 7 :=
  verify_sound (p := 9) (r := 4) (by omega) (List.all_eq_true.mp verifyRes9 4 (by decide))

private theorem count_9_5 : blockCount 9 5 = 8 :=
  verify_sound (p := 9) (r := 5) (by omega) (List.all_eq_true.mp verifyRes9 5 (by decide))

private theorem count_9_6 : blockCount 9 6 = 9 :=
  verify_sound (p := 9) (r := 6) (by omega) (List.all_eq_true.mp verifyRes9 6 (by decide))

private theorem count_9_7 : blockCount 9 7 = 10 :=
  verify_sound (p := 9) (r := 7) (by omega) (List.all_eq_true.mp verifyRes9 7 (by decide))

private theorem count_9_8 : blockCount 9 8 = 13 :=
  verify_sound (p := 9) (r := 8) (by omega) (List.all_eq_true.mp verifyRes9 8 (by decide))

private theorem count_10_0 : blockCount 10 0 = 14 :=
  verify_sound (p := 10) (r := 0) (by omega) (List.all_eq_true.mp verifyRes10 0 (by decide))

private theorem count_10_1 : blockCount 10 1 = 13 :=
  verify_sound (p := 10) (r := 1) (by omega) (List.all_eq_true.mp verifyRes10 1 (by decide))

private theorem count_10_2 : blockCount 10 2 = 10 :=
  verify_sound (p := 10) (r := 2) (by omega) (List.all_eq_true.mp verifyRes10 2 (by decide))

private theorem count_10_3 : blockCount 10 3 = 11 :=
  verify_sound (p := 10) (r := 3) (by omega) (List.all_eq_true.mp verifyRes10 3 (by decide))

private theorem count_10_4 : blockCount 10 4 = 8 :=
  verify_sound (p := 10) (r := 4) (by omega) (List.all_eq_true.mp verifyRes10 4 (by decide))

private theorem count_10_5 : blockCount 10 5 = 10 :=
  verify_sound (p := 10) (r := 5) (by omega) (List.all_eq_true.mp verifyRes10 5 (by decide))

private theorem count_10_6 : blockCount 10 6 = 9 :=
  verify_sound (p := 10) (r := 6) (by omega) (List.all_eq_true.mp verifyRes10 6 (by decide))

private theorem count_10_7 : blockCount 10 7 = 11 :=
  verify_sound (p := 10) (r := 7) (by omega) (List.all_eq_true.mp verifyRes10 7 (by decide))

private theorem count_10_8 : blockCount 10 8 = 13 :=
  verify_sound (p := 10) (r := 8) (by omega) (List.all_eq_true.mp verifyRes10 8 (by decide))

private theorem count_10_9 : blockCount 10 9 = 17 :=
  verify_sound (p := 10) (r := 9) (by omega) (List.all_eq_true.mp verifyRes10 9 (by decide))

private theorem count_11_0 : blockCount 11 0 = 26 :=
  verify_sound (p := 11) (r := 0) (by omega) (List.all_eq_true.mp verifyRes11 0 (by decide))

private theorem count_11_1 : blockCount 11 1 = 16 :=
  verify_sound (p := 11) (r := 1) (by omega) (List.all_eq_true.mp verifyRes11 1 (by decide))

private theorem count_11_2 : blockCount 11 2 = 16 :=
  verify_sound (p := 11) (r := 2) (by omega) (List.all_eq_true.mp verifyRes11 2 (by decide))

private theorem count_11_3 : blockCount 11 3 = 15 :=
  verify_sound (p := 11) (r := 3) (by omega) (List.all_eq_true.mp verifyRes11 3 (by decide))

private theorem count_11_4 : blockCount 11 4 = 11 :=
  verify_sound (p := 11) (r := 4) (by omega) (List.all_eq_true.mp verifyRes11 4 (by decide))

private theorem count_11_5 : blockCount 11 5 = 12 :=
  verify_sound (p := 11) (r := 5) (by omega) (List.all_eq_true.mp verifyRes11 5 (by decide))

private theorem count_11_6 : blockCount 11 6 = 12 :=
  verify_sound (p := 11) (r := 6) (by omega) (List.all_eq_true.mp verifyRes11 6 (by decide))

private theorem count_11_7 : blockCount 11 7 = 12 :=
  verify_sound (p := 11) (r := 7) (by omega) (List.all_eq_true.mp verifyRes11 7 (by decide))

private theorem count_11_8 : blockCount 11 8 = 14 :=
  verify_sound (p := 11) (r := 8) (by omega) (List.all_eq_true.mp verifyRes11 8 (by decide))

private theorem count_11_9 : blockCount 11 9 = 17 :=
  verify_sound (p := 11) (r := 9) (by omega) (List.all_eq_true.mp verifyRes11 9 (by decide))

private theorem count_11_10 : blockCount 11 10 = 21 :=
  verify_sound (p := 11) (r := 10) (by omega) (List.all_eq_true.mp verifyRes11 10 (by decide))

private theorem count_12_0 : blockCount 12 0 = 20 :=
  verify_sound (p := 12) (r := 0) (by omega) (List.all_eq_true.mp verifyRes12 0 (by decide))

private theorem count_12_1 : blockCount 12 1 = 16 :=
  verify_sound (p := 12) (r := 1) (by omega) (List.all_eq_true.mp verifyRes12 1 (by decide))

private theorem count_12_2 : blockCount 12 2 = 17 :=
  verify_sound (p := 12) (r := 2) (by omega) (List.all_eq_true.mp verifyRes12 2 (by decide))

private theorem count_12_3 : blockCount 12 3 = 17 :=
  verify_sound (p := 12) (r := 3) (by omega) (List.all_eq_true.mp verifyRes12 3 (by decide))

private theorem count_12_4 : blockCount 12 4 = 11 :=
  verify_sound (p := 12) (r := 4) (by omega) (List.all_eq_true.mp verifyRes12 4 (by decide))

private theorem count_12_5 : blockCount 12 5 = 13 :=
  verify_sound (p := 12) (r := 5) (by omega) (List.all_eq_true.mp verifyRes12 5 (by decide))

private theorem count_12_6 : blockCount 12 6 = 11 :=
  verify_sound (p := 12) (r := 6) (by omega) (List.all_eq_true.mp verifyRes12 6 (by decide))

private theorem count_12_7 : blockCount 12 7 = 13 :=
  verify_sound (p := 12) (r := 7) (by omega) (List.all_eq_true.mp verifyRes12 7 (by decide))

private theorem count_12_8 : blockCount 12 8 = 14 :=
  verify_sound (p := 12) (r := 8) (by omega) (List.all_eq_true.mp verifyRes12 8 (by decide))

private theorem count_12_9 : blockCount 12 9 = 18 :=
  verify_sound (p := 12) (r := 9) (by omega) (List.all_eq_true.mp verifyRes12 9 (by decide))

private theorem count_12_10 : blockCount 12 10 = 21 :=
  verify_sound (p := 12) (r := 10) (by omega) (List.all_eq_true.mp verifyRes12 10 (by decide))

private theorem count_12_11 : blockCount 12 11 = 27 :=
  verify_sound (p := 12) (r := 11) (by omega) (List.all_eq_true.mp verifyRes12 11 (by decide))

private theorem count_13_0 : blockCount 13 0 = 36 :=
  verify_sound (p := 13) (r := 0) (by omega) (List.all_eq_true.mp verifyRes13 0 (by decide))

private theorem count_13_1 : blockCount 13 1 = 26 :=
  verify_sound (p := 13) (r := 1) (by omega) (List.all_eq_true.mp verifyRes13 1 (by decide))

private theorem count_13_2 : blockCount 13 2 = 24 :=
  verify_sound (p := 13) (r := 2) (by omega) (List.all_eq_true.mp verifyRes13 2 (by decide))

private theorem count_13_3 : blockCount 13 3 = 21 :=
  verify_sound (p := 13) (r := 3) (by omega) (List.all_eq_true.mp verifyRes13 3 (by decide))

private theorem count_13_4 : blockCount 13 4 = 17 :=
  verify_sound (p := 13) (r := 4) (by omega) (List.all_eq_true.mp verifyRes13 4 (by decide))

private theorem count_13_5 : blockCount 13 5 = 18 :=
  verify_sound (p := 13) (r := 5) (by omega) (List.all_eq_true.mp verifyRes13 5 (by decide))

private theorem count_13_6 : blockCount 13 6 = 16 :=
  verify_sound (p := 13) (r := 6) (by omega) (List.all_eq_true.mp verifyRes13 6 (by decide))

private theorem count_13_7 : blockCount 13 7 = 15 :=
  verify_sound (p := 13) (r := 7) (by omega) (List.all_eq_true.mp verifyRes13 7 (by decide))

private theorem count_13_8 : blockCount 13 8 = 17 :=
  verify_sound (p := 13) (r := 8) (by omega) (List.all_eq_true.mp verifyRes13 8 (by decide))

private theorem count_13_9 : blockCount 13 9 = 19 :=
  verify_sound (p := 13) (r := 9) (by omega) (List.all_eq_true.mp verifyRes13 9 (by decide))

private theorem count_13_10 : blockCount 13 10 = 22 :=
  verify_sound (p := 13) (r := 10) (by omega) (List.all_eq_true.mp verifyRes13 10 (by decide))

private theorem count_14_0 : blockCount 14 0 = 36 :=
  verify_sound (p := 14) (r := 0) (by omega) (List.all_eq_true.mp verifyRes14 0 (by decide))

private theorem count_14_1 : blockCount 14 1 = 30 :=
  verify_sound (p := 14) (r := 1) (by omega) (List.all_eq_true.mp verifyRes14 1 (by decide))

private theorem count_14_2 : blockCount 14 2 = 24 :=
  verify_sound (p := 14) (r := 2) (by omega) (List.all_eq_true.mp verifyRes14 2 (by decide))

private theorem count_14_3 : blockCount 14 3 = 25 :=
  verify_sound (p := 14) (r := 3) (by omega) (List.all_eq_true.mp verifyRes14 3 (by decide))

private theorem count_14_4 : blockCount 14 4 = 19 :=
  verify_sound (p := 14) (r := 4) (by omega) (List.all_eq_true.mp verifyRes14 4 (by decide))

private theorem count_14_5 : blockCount 14 5 = 21 :=
  verify_sound (p := 14) (r := 5) (by omega) (List.all_eq_true.mp verifyRes14 5 (by decide))

private theorem count_14_6 : blockCount 14 6 = 17 :=
  verify_sound (p := 14) (r := 6) (by omega) (List.all_eq_true.mp verifyRes14 6 (by decide))

private theorem count_14_7 : blockCount 14 7 = 18 :=
  verify_sound (p := 14) (r := 7) (by omega) (List.all_eq_true.mp verifyRes14 7 (by decide))

private theorem count_14_8 : blockCount 14 8 = 18 :=
  verify_sound (p := 14) (r := 8) (by omega) (List.all_eq_true.mp verifyRes14 8 (by decide))

private theorem count_15_0 : blockCount 15 0 = 49 :=
  verify_sound (p := 15) (r := 0) (by omega) (List.all_eq_true.mp verifyRes15 0 (by decide))

private theorem count_15_1 : blockCount 15 1 = 33 :=
  verify_sound (p := 15) (r := 1) (by omega) (List.all_eq_true.mp verifyRes15 1 (by decide))

private theorem count_15_2 : blockCount 15 2 = 32 :=
  verify_sound (p := 15) (r := 2) (by omega) (List.all_eq_true.mp verifyRes15 2 (by decide))

private theorem count_15_3 : blockCount 15 3 = 27 :=
  verify_sound (p := 15) (r := 3) (by omega) (List.all_eq_true.mp verifyRes15 3 (by decide))

private theorem count_15_4 : blockCount 15 4 = 23 :=
  verify_sound (p := 15) (r := 4) (by omega) (List.all_eq_true.mp verifyRes15 4 (by decide))

private theorem count_15_5 : blockCount 15 5 = 21 :=
  verify_sound (p := 15) (r := 5) (by omega) (List.all_eq_true.mp verifyRes15 5 (by decide))

private theorem count_15_6 : blockCount 15 6 = 19 :=
  verify_sound (p := 15) (r := 6) (by omega) (List.all_eq_true.mp verifyRes15 6 (by decide))

private theorem count_16_0 : blockCount 16 0 = 49 :=
  verify_sound (p := 16) (r := 0) (by omega) (List.all_eq_true.mp verifyRes16 0 (by decide))

private theorem count_16_1 : blockCount 16 1 = 39 :=
  verify_sound (p := 16) (r := 1) (by omega) (List.all_eq_true.mp verifyRes16 1 (by decide))

private theorem count_16_2 : blockCount 16 2 = 35 :=
  verify_sound (p := 16) (r := 2) (by omega) (List.all_eq_true.mp verifyRes16 2 (by decide))

private theorem count_16_3 : blockCount 16 3 = 35 :=
  verify_sound (p := 16) (r := 3) (by omega) (List.all_eq_true.mp verifyRes16 3 (by decide))

private theorem count_16_4 : blockCount 16 4 = 28 :=
  verify_sound (p := 16) (r := 4) (by omega) (List.all_eq_true.mp verifyRes16 4 (by decide))

private theorem count_17_0 : blockCount 17 0 = 74 :=
  verify_sound (p := 17) (r := 0) (by omega) (List.all_eq_true.mp verifyRes17 0 (by decide))

private theorem count_17_1 : blockCount 17 1 = 50 :=
  verify_sound (p := 17) (r := 1) (by omega) (List.all_eq_true.mp verifyRes17 1 (by decide))

private theorem count_17_2 : blockCount 17 2 = 46 :=
  verify_sound (p := 17) (r := 2) (by omega) (List.all_eq_true.mp verifyRes17 2 (by decide))

private theorem count_18_0 : blockCount 18 0 = 65 :=
  verify_sound (p := 18) (r := 0) (by omega) (List.all_eq_true.mp verifyRes18 0 (by decide))

private theorem candLen_1_0 : (candData 1 0).length = 1 := by rfl

private theorem candLen_2_0 : (candData 2 0).length = 1 := by rfl

private theorem candLen_2_1 : (candData 2 1).length = 1 := by rfl

private theorem candLen_3_0 : (candData 3 0).length = 2 := by rfl

private theorem candLen_3_1 : (candData 3 1).length = 1 := by rfl

private theorem candLen_3_2 : (candData 3 2).length = 2 := by rfl

private theorem candLen_4_0 : (candData 4 0).length = 2 := by rfl

private theorem candLen_4_1 : (candData 4 1).length = 2 := by rfl

private theorem candLen_4_2 : (candData 4 2).length = 2 := by rfl

private theorem candLen_4_3 : (candData 4 3).length = 3 := by rfl

private theorem candLen_5_0 : (candData 5 0).length = 5 := by rfl

private theorem candLen_5_1 : (candData 5 1).length = 3 := by rfl

private theorem candLen_5_2 : (candData 5 2).length = 3 := by rfl

private theorem candLen_5_3 : (candData 5 3).length = 3 := by rfl

private theorem candLen_5_4 : (candData 5 4).length = 4 := by rfl

private theorem candLen_6_0 : (candData 6 0).length = 4 := by rfl

private theorem candLen_6_1 : (candData 6 1).length = 4 := by rfl

private theorem candLen_6_2 : (candData 6 2).length = 3 := by rfl

private theorem candLen_6_3 : (candData 6 3).length = 4 := by rfl

private theorem candLen_6_4 : (candData 6 4).length = 4 := by rfl

private theorem candLen_6_5 : (candData 6 5).length = 6 := by rfl

private theorem candLen_7_0 : (candData 7 0).length = 9 := by rfl

private theorem candLen_7_1 : (candData 7 1).length = 6 := by rfl

private theorem candLen_7_2 : (candData 7 2).length = 6 := by rfl

private theorem candLen_7_3 : (candData 7 3).length = 5 := by rfl

private theorem candLen_7_4 : (candData 7 4).length = 5 := by rfl

private theorem candLen_7_5 : (candData 7 5).length = 6 := by rfl

private theorem candLen_7_6 : (candData 7 6).length = 8 := by rfl

private theorem candLen_8_0 : (candData 8 0).length = 9 := by rfl

private theorem candLen_8_1 : (candData 8 1).length = 7 := by rfl

private theorem candLen_8_2 : (candData 8 2).length = 7 := by rfl

private theorem candLen_8_3 : (candData 8 3).length = 7 := by rfl

private theorem candLen_8_4 : (candData 8 4).length = 5 := by rfl

private theorem candLen_8_5 : (candData 8 5).length = 7 := by rfl

private theorem candLen_8_6 : (candData 8 6).length = 8 := by rfl

private theorem candLen_8_7 : (candData 8 7).length = 10 := by rfl

private theorem candLen_9_0 : (candData 9 0).length = 14 := by rfl

private theorem candLen_9_1 : (candData 9 1).length = 10 := by rfl

private theorem candLen_9_2 : (candData 9 2).length = 10 := by rfl

private theorem candLen_9_3 : (candData 9 3).length = 7 := by rfl

private theorem candLen_9_4 : (candData 9 4).length = 7 := by rfl

private theorem candLen_9_5 : (candData 9 5).length = 8 := by rfl

private theorem candLen_9_6 : (candData 9 6).length = 9 := by rfl

private theorem candLen_9_7 : (candData 9 7).length = 10 := by rfl

private theorem candLen_9_8 : (candData 9 8).length = 13 := by rfl

private theorem candLen_10_0 : (candData 10 0).length = 14 := by rfl

private theorem candLen_10_1 : (candData 10 1).length = 13 := by rfl

private theorem candLen_10_2 : (candData 10 2).length = 10 := by rfl

private theorem candLen_10_3 : (candData 10 3).length = 11 := by rfl

private theorem candLen_10_4 : (candData 10 4).length = 8 := by rfl

private theorem candLen_10_5 : (candData 10 5).length = 10 := by rfl

private theorem candLen_10_6 : (candData 10 6).length = 9 := by rfl

private theorem candLen_10_7 : (candData 10 7).length = 11 := by rfl

private theorem candLen_10_8 : (candData 10 8).length = 13 := by rfl

private theorem candLen_10_9 : (candData 10 9).length = 17 := by rfl

private theorem candLen_11_0 : (candData 11 0).length = 26 := by rfl

private theorem candLen_11_1 : (candData 11 1).length = 16 := by rfl

private theorem candLen_11_2 : (candData 11 2).length = 16 := by rfl

private theorem candLen_11_3 : (candData 11 3).length = 15 := by rfl

private theorem candLen_11_4 : (candData 11 4).length = 11 := by rfl

private theorem candLen_11_5 : (candData 11 5).length = 12 := by rfl

private theorem candLen_11_6 : (candData 11 6).length = 12 := by rfl

private theorem candLen_11_7 : (candData 11 7).length = 12 := by rfl

private theorem candLen_11_8 : (candData 11 8).length = 14 := by rfl

private theorem candLen_11_9 : (candData 11 9).length = 17 := by rfl

private theorem candLen_11_10 : (candData 11 10).length = 21 := by rfl

private theorem candLen_12_0 : (candData 12 0).length = 20 := by rfl

private theorem candLen_12_1 : (candData 12 1).length = 16 := by rfl

private theorem candLen_12_2 : (candData 12 2).length = 17 := by rfl

private theorem candLen_12_3 : (candData 12 3).length = 17 := by rfl

private theorem candLen_12_4 : (candData 12 4).length = 11 := by rfl

private theorem candLen_12_5 : (candData 12 5).length = 13 := by rfl

private theorem candLen_12_6 : (candData 12 6).length = 11 := by rfl

private theorem candLen_12_7 : (candData 12 7).length = 13 := by rfl

private theorem candLen_12_8 : (candData 12 8).length = 14 := by rfl

private theorem candLen_12_9 : (candData 12 9).length = 18 := by rfl

private theorem candLen_12_10 : (candData 12 10).length = 21 := by rfl

private theorem candLen_12_11 : (candData 12 11).length = 27 := by rfl

private theorem candLen_13_0 : (candData 13 0).length = 36 := by rfl

private theorem candLen_13_1 : (candData 13 1).length = 26 := by rfl

private theorem candLen_13_2 : (candData 13 2).length = 24 := by rfl

private theorem candLen_13_3 : (candData 13 3).length = 21 := by rfl

private theorem candLen_13_4 : (candData 13 4).length = 17 := by rfl

private theorem candLen_13_5 : (candData 13 5).length = 18 := by rfl

private theorem candLen_13_6 : (candData 13 6).length = 16 := by rfl

private theorem candLen_13_7 : (candData 13 7).length = 15 := by rfl

private theorem candLen_13_8 : (candData 13 8).length = 17 := by rfl

private theorem candLen_13_9 : (candData 13 9).length = 19 := by rfl

private theorem candLen_13_10 : (candData 13 10).length = 22 := by rfl

private theorem candLen_14_0 : (candData 14 0).length = 36 := by rfl

private theorem candLen_14_1 : (candData 14 1).length = 30 := by rfl

private theorem candLen_14_2 : (candData 14 2).length = 24 := by rfl

private theorem candLen_14_3 : (candData 14 3).length = 25 := by rfl

private theorem candLen_14_4 : (candData 14 4).length = 19 := by rfl

private theorem candLen_14_5 : (candData 14 5).length = 21 := by rfl

private theorem candLen_14_6 : (candData 14 6).length = 17 := by rfl

private theorem candLen_14_7 : (candData 14 7).length = 18 := by rfl

private theorem candLen_14_8 : (candData 14 8).length = 18 := by rfl

private theorem candLen_15_0 : (candData 15 0).length = 49 := by rfl

private theorem candLen_15_1 : (candData 15 1).length = 33 := by rfl

private theorem candLen_15_2 : (candData 15 2).length = 32 := by rfl

private theorem candLen_15_3 : (candData 15 3).length = 27 := by rfl

private theorem candLen_15_4 : (candData 15 4).length = 23 := by rfl

private theorem candLen_15_5 : (candData 15 5).length = 21 := by rfl

private theorem candLen_15_6 : (candData 15 6).length = 19 := by rfl

private theorem candLen_16_0 : (candData 16 0).length = 49 := by rfl

private theorem candLen_16_1 : (candData 16 1).length = 39 := by rfl

private theorem candLen_16_2 : (candData 16 2).length = 35 := by rfl

private theorem candLen_16_3 : (candData 16 3).length = 35 := by rfl

private theorem candLen_16_4 : (candData 16 4).length = 28 := by rfl

private theorem candLen_17_0 : (candData 17 0).length = 74 := by rfl

private theorem candLen_17_1 : (candData 17 1).length = 50 := by rfl

private theorem candLen_17_2 : (candData 17 2).length = 46 := by rfl

private theorem candLen_18_0 : (candData 18 0).length = 65 := by rfl

private theorem total_1 :
    (∑ p ∈ Finset.Icc 1 0, blockCount p (1 % p)) = 0 := by
  have h1 : (∑ p ∈ Finset.Icc 1 0, blockCount p (1 % p)) =
      (∑ p ∈ Finset.Icc 1 0, (candData p (1 % p)).length) := by
    apply Finset.sum_congr rfl
    intro p hp
    exact absurd hp (by simp)
  rw [h1]
  decide +kernel

private theorem total_2 :
    (∑ p ∈ Finset.Icc 1 1, blockCount p (2 % p)) = 1 := by
  have h1 : (∑ p ∈ Finset.Icc 1 1, blockCount p (2 % p)) =
      (∑ p ∈ Finset.Icc 1 1, (candData p (2 % p)).length) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hb := Finset.mem_Icc.mp hp
    have hb1 : 1 ≤ p := by simpa using hb.1
    have hb2 : p ≤ 1 := by simpa using hb.2
    interval_cases p
    · rw [show 2 % 1 = 0 by decide, count_1_0, candLen_1_0]
  rw [h1]
  decide +kernel

private theorem total_3 :
    (∑ p ∈ Finset.Icc 1 1, blockCount p (3 % p)) = 1 := by
  have h1 : (∑ p ∈ Finset.Icc 1 1, blockCount p (3 % p)) =
      (∑ p ∈ Finset.Icc 1 1, (candData p (3 % p)).length) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hb := Finset.mem_Icc.mp hp
    have hb1 : 1 ≤ p := by simpa using hb.1
    have hb2 : p ≤ 1 := by simpa using hb.2
    interval_cases p
    · rw [show 3 % 1 = 0 by decide, count_1_0, candLen_1_0]
  rw [h1]
  decide +kernel

private theorem total_4 :
    (∑ p ∈ Finset.Icc 1 2, blockCount p (4 % p)) = 2 := by
  have h1 : (∑ p ∈ Finset.Icc 1 2, blockCount p (4 % p)) =
      (∑ p ∈ Finset.Icc 1 2, (candData p (4 % p)).length) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hb := Finset.mem_Icc.mp hp
    have hb1 : 1 ≤ p := by simpa using hb.1
    have hb2 : p ≤ 2 := by simpa using hb.2
    interval_cases p
    · rw [show 4 % 1 = 0 by decide, count_1_0, candLen_1_0]
    · rw [show 4 % 2 = 0 by decide, count_2_0, candLen_2_0]
  rw [h1]
  decide +kernel

private theorem total_5 :
    (∑ p ∈ Finset.Icc 1 2, blockCount p (5 % p)) = 2 := by
  have h1 : (∑ p ∈ Finset.Icc 1 2, blockCount p (5 % p)) =
      (∑ p ∈ Finset.Icc 1 2, (candData p (5 % p)).length) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hb := Finset.mem_Icc.mp hp
    have hb1 : 1 ≤ p := by simpa using hb.1
    have hb2 : p ≤ 2 := by simpa using hb.2
    interval_cases p
    · rw [show 5 % 1 = 0 by decide, count_1_0, candLen_1_0]
    · rw [show 5 % 2 = 1 by decide, count_2_1, candLen_2_1]
  rw [h1]
  decide +kernel

private theorem total_6 :
    (∑ p ∈ Finset.Icc 1 3, blockCount p (6 % p)) = 4 := by
  have h1 : (∑ p ∈ Finset.Icc 1 3, blockCount p (6 % p)) =
      (∑ p ∈ Finset.Icc 1 3, (candData p (6 % p)).length) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hb := Finset.mem_Icc.mp hp
    have hb1 : 1 ≤ p := by simpa using hb.1
    have hb2 : p ≤ 3 := by simpa using hb.2
    interval_cases p
    · rw [show 6 % 1 = 0 by decide, count_1_0, candLen_1_0]
    · rw [show 6 % 2 = 0 by decide, count_2_0, candLen_2_0]
    · rw [show 6 % 3 = 0 by decide, count_3_0, candLen_3_0]
  rw [h1]
  decide +kernel

private theorem total_7 :
    (∑ p ∈ Finset.Icc 1 3, blockCount p (7 % p)) = 3 := by
  have h1 : (∑ p ∈ Finset.Icc 1 3, blockCount p (7 % p)) =
      (∑ p ∈ Finset.Icc 1 3, (candData p (7 % p)).length) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hb := Finset.mem_Icc.mp hp
    have hb1 : 1 ≤ p := by simpa using hb.1
    have hb2 : p ≤ 3 := by simpa using hb.2
    interval_cases p
    · rw [show 7 % 1 = 0 by decide, count_1_0, candLen_1_0]
    · rw [show 7 % 2 = 1 by decide, count_2_1, candLen_2_1]
    · rw [show 7 % 3 = 1 by decide, count_3_1, candLen_3_1]
  rw [h1]
  decide +kernel

private theorem total_8 :
    (∑ p ∈ Finset.Icc 1 4, blockCount p (8 % p)) = 6 := by
  have h1 : (∑ p ∈ Finset.Icc 1 4, blockCount p (8 % p)) =
      (∑ p ∈ Finset.Icc 1 4, (candData p (8 % p)).length) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hb := Finset.mem_Icc.mp hp
    have hb1 : 1 ≤ p := by simpa using hb.1
    have hb2 : p ≤ 4 := by simpa using hb.2
    interval_cases p
    · rw [show 8 % 1 = 0 by decide, count_1_0, candLen_1_0]
    · rw [show 8 % 2 = 0 by decide, count_2_0, candLen_2_0]
    · rw [show 8 % 3 = 2 by decide, count_3_2, candLen_3_2]
    · rw [show 8 % 4 = 0 by decide, count_4_0, candLen_4_0]
  rw [h1]
  decide +kernel

private theorem total_9 :
    (∑ p ∈ Finset.Icc 1 4, blockCount p (9 % p)) = 6 := by
  have h1 : (∑ p ∈ Finset.Icc 1 4, blockCount p (9 % p)) =
      (∑ p ∈ Finset.Icc 1 4, (candData p (9 % p)).length) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hb := Finset.mem_Icc.mp hp
    have hb1 : 1 ≤ p := by simpa using hb.1
    have hb2 : p ≤ 4 := by simpa using hb.2
    interval_cases p
    · rw [show 9 % 1 = 0 by decide, count_1_0, candLen_1_0]
    · rw [show 9 % 2 = 1 by decide, count_2_1, candLen_2_1]
    · rw [show 9 % 3 = 0 by decide, count_3_0, candLen_3_0]
    · rw [show 9 % 4 = 1 by decide, count_4_1, candLen_4_1]
  rw [h1]
  decide +kernel

private theorem total_10 :
    (∑ p ∈ Finset.Icc 1 5, blockCount p (10 % p)) = 10 := by
  have h1 : (∑ p ∈ Finset.Icc 1 5, blockCount p (10 % p)) =
      (∑ p ∈ Finset.Icc 1 5, (candData p (10 % p)).length) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hb := Finset.mem_Icc.mp hp
    have hb1 : 1 ≤ p := by simpa using hb.1
    have hb2 : p ≤ 5 := by simpa using hb.2
    interval_cases p
    · rw [show 10 % 1 = 0 by decide, count_1_0, candLen_1_0]
    · rw [show 10 % 2 = 0 by decide, count_2_0, candLen_2_0]
    · rw [show 10 % 3 = 1 by decide, count_3_1, candLen_3_1]
    · rw [show 10 % 4 = 2 by decide, count_4_2, candLen_4_2]
    · rw [show 10 % 5 = 0 by decide, count_5_0, candLen_5_0]
  rw [h1]
  decide +kernel

private theorem total_11 :
    (∑ p ∈ Finset.Icc 1 5, blockCount p (11 % p)) = 10 := by
  have h1 : (∑ p ∈ Finset.Icc 1 5, blockCount p (11 % p)) =
      (∑ p ∈ Finset.Icc 1 5, (candData p (11 % p)).length) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hb := Finset.mem_Icc.mp hp
    have hb1 : 1 ≤ p := by simpa using hb.1
    have hb2 : p ≤ 5 := by simpa using hb.2
    interval_cases p
    · rw [show 11 % 1 = 0 by decide, count_1_0, candLen_1_0]
    · rw [show 11 % 2 = 1 by decide, count_2_1, candLen_2_1]
    · rw [show 11 % 3 = 2 by decide, count_3_2, candLen_3_2]
    · rw [show 11 % 4 = 3 by decide, count_4_3, candLen_4_3]
    · rw [show 11 % 5 = 1 by decide, count_5_1, candLen_5_1]
  rw [h1]
  decide +kernel

private theorem total_12 :
    (∑ p ∈ Finset.Icc 1 6, blockCount p (12 % p)) = 13 := by
  have h1 : (∑ p ∈ Finset.Icc 1 6, blockCount p (12 % p)) =
      (∑ p ∈ Finset.Icc 1 6, (candData p (12 % p)).length) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hb := Finset.mem_Icc.mp hp
    have hb1 : 1 ≤ p := by simpa using hb.1
    have hb2 : p ≤ 6 := by simpa using hb.2
    interval_cases p
    · rw [show 12 % 1 = 0 by decide, count_1_0, candLen_1_0]
    · rw [show 12 % 2 = 0 by decide, count_2_0, candLen_2_0]
    · rw [show 12 % 3 = 0 by decide, count_3_0, candLen_3_0]
    · rw [show 12 % 4 = 0 by decide, count_4_0, candLen_4_0]
    · rw [show 12 % 5 = 2 by decide, count_5_2, candLen_5_2]
    · rw [show 12 % 6 = 0 by decide, count_6_0, candLen_6_0]
  rw [h1]
  decide +kernel

private theorem total_13 :
    (∑ p ∈ Finset.Icc 1 6, blockCount p (13 % p)) = 12 := by
  have h1 : (∑ p ∈ Finset.Icc 1 6, blockCount p (13 % p)) =
      (∑ p ∈ Finset.Icc 1 6, (candData p (13 % p)).length) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hb := Finset.mem_Icc.mp hp
    have hb1 : 1 ≤ p := by simpa using hb.1
    have hb2 : p ≤ 6 := by simpa using hb.2
    interval_cases p
    · rw [show 13 % 1 = 0 by decide, count_1_0, candLen_1_0]
    · rw [show 13 % 2 = 1 by decide, count_2_1, candLen_2_1]
    · rw [show 13 % 3 = 1 by decide, count_3_1, candLen_3_1]
    · rw [show 13 % 4 = 1 by decide, count_4_1, candLen_4_1]
    · rw [show 13 % 5 = 3 by decide, count_5_3, candLen_5_3]
    · rw [show 13 % 6 = 1 by decide, count_6_1, candLen_6_1]
  rw [h1]
  decide +kernel

private theorem total_14 :
    (∑ p ∈ Finset.Icc 1 7, blockCount p (14 % p)) = 22 := by
  have h1 : (∑ p ∈ Finset.Icc 1 7, blockCount p (14 % p)) =
      (∑ p ∈ Finset.Icc 1 7, (candData p (14 % p)).length) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hb := Finset.mem_Icc.mp hp
    have hb1 : 1 ≤ p := by simpa using hb.1
    have hb2 : p ≤ 7 := by simpa using hb.2
    interval_cases p
    · rw [show 14 % 1 = 0 by decide, count_1_0, candLen_1_0]
    · rw [show 14 % 2 = 0 by decide, count_2_0, candLen_2_0]
    · rw [show 14 % 3 = 2 by decide, count_3_2, candLen_3_2]
    · rw [show 14 % 4 = 2 by decide, count_4_2, candLen_4_2]
    · rw [show 14 % 5 = 4 by decide, count_5_4, candLen_5_4]
    · rw [show 14 % 6 = 2 by decide, count_6_2, candLen_6_2]
    · rw [show 14 % 7 = 0 by decide, count_7_0, candLen_7_0]
  rw [h1]
  decide +kernel

private theorem total_15 :
    (∑ p ∈ Finset.Icc 1 7, blockCount p (15 % p)) = 22 := by
  have h1 : (∑ p ∈ Finset.Icc 1 7, blockCount p (15 % p)) =
      (∑ p ∈ Finset.Icc 1 7, (candData p (15 % p)).length) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hb := Finset.mem_Icc.mp hp
    have hb1 : 1 ≤ p := by simpa using hb.1
    have hb2 : p ≤ 7 := by simpa using hb.2
    interval_cases p
    · rw [show 15 % 1 = 0 by decide, count_1_0, candLen_1_0]
    · rw [show 15 % 2 = 1 by decide, count_2_1, candLen_2_1]
    · rw [show 15 % 3 = 0 by decide, count_3_0, candLen_3_0]
    · rw [show 15 % 4 = 3 by decide, count_4_3, candLen_4_3]
    · rw [show 15 % 5 = 0 by decide, count_5_0, candLen_5_0]
    · rw [show 15 % 6 = 3 by decide, count_6_3, candLen_6_3]
    · rw [show 15 % 7 = 1 by decide, count_7_1, candLen_7_1]
  rw [h1]
  decide +kernel

private theorem total_16 :
    (∑ p ∈ Finset.Icc 1 8, blockCount p (16 % p)) = 27 := by
  have h1 : (∑ p ∈ Finset.Icc 1 8, blockCount p (16 % p)) =
      (∑ p ∈ Finset.Icc 1 8, (candData p (16 % p)).length) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hb := Finset.mem_Icc.mp hp
    have hb1 : 1 ≤ p := by simpa using hb.1
    have hb2 : p ≤ 8 := by simpa using hb.2
    interval_cases p
    · rw [show 16 % 1 = 0 by decide, count_1_0, candLen_1_0]
    · rw [show 16 % 2 = 0 by decide, count_2_0, candLen_2_0]
    · rw [show 16 % 3 = 1 by decide, count_3_1, candLen_3_1]
    · rw [show 16 % 4 = 0 by decide, count_4_0, candLen_4_0]
    · rw [show 16 % 5 = 1 by decide, count_5_1, candLen_5_1]
    · rw [show 16 % 6 = 4 by decide, count_6_4, candLen_6_4]
    · rw [show 16 % 7 = 2 by decide, count_7_2, candLen_7_2]
    · rw [show 16 % 8 = 0 by decide, count_8_0, candLen_8_0]
  rw [h1]
  decide +kernel

private theorem total_17 :
    (∑ p ∈ Finset.Icc 1 8, blockCount p (17 % p)) = 27 := by
  have h1 : (∑ p ∈ Finset.Icc 1 8, blockCount p (17 % p)) =
      (∑ p ∈ Finset.Icc 1 8, (candData p (17 % p)).length) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hb := Finset.mem_Icc.mp hp
    have hb1 : 1 ≤ p := by simpa using hb.1
    have hb2 : p ≤ 8 := by simpa using hb.2
    interval_cases p
    · rw [show 17 % 1 = 0 by decide, count_1_0, candLen_1_0]
    · rw [show 17 % 2 = 1 by decide, count_2_1, candLen_2_1]
    · rw [show 17 % 3 = 2 by decide, count_3_2, candLen_3_2]
    · rw [show 17 % 4 = 1 by decide, count_4_1, candLen_4_1]
    · rw [show 17 % 5 = 2 by decide, count_5_2, candLen_5_2]
    · rw [show 17 % 6 = 5 by decide, count_6_5, candLen_6_5]
    · rw [show 17 % 7 = 3 by decide, count_7_3, candLen_7_3]
    · rw [show 17 % 8 = 1 by decide, count_8_1, candLen_8_1]
  rw [h1]
  decide +kernel

private theorem total_18 :
    (∑ p ∈ Finset.Icc 1 9, blockCount p (18 % p)) = 39 := by
  have h1 : (∑ p ∈ Finset.Icc 1 9, blockCount p (18 % p)) =
      (∑ p ∈ Finset.Icc 1 9, (candData p (18 % p)).length) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hb := Finset.mem_Icc.mp hp
    have hb1 : 1 ≤ p := by simpa using hb.1
    have hb2 : p ≤ 9 := by simpa using hb.2
    interval_cases p
    · rw [show 18 % 1 = 0 by decide, count_1_0, candLen_1_0]
    · rw [show 18 % 2 = 0 by decide, count_2_0, candLen_2_0]
    · rw [show 18 % 3 = 0 by decide, count_3_0, candLen_3_0]
    · rw [show 18 % 4 = 2 by decide, count_4_2, candLen_4_2]
    · rw [show 18 % 5 = 3 by decide, count_5_3, candLen_5_3]
    · rw [show 18 % 6 = 0 by decide, count_6_0, candLen_6_0]
    · rw [show 18 % 7 = 4 by decide, count_7_4, candLen_7_4]
    · rw [show 18 % 8 = 2 by decide, count_8_2, candLen_8_2]
    · rw [show 18 % 9 = 0 by decide, count_9_0, candLen_9_0]
  rw [h1]
  decide +kernel

private theorem total_19 :
    (∑ p ∈ Finset.Icc 1 9, blockCount p (19 % p)) = 37 := by
  have h1 : (∑ p ∈ Finset.Icc 1 9, blockCount p (19 % p)) =
      (∑ p ∈ Finset.Icc 1 9, (candData p (19 % p)).length) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hb := Finset.mem_Icc.mp hp
    have hb1 : 1 ≤ p := by simpa using hb.1
    have hb2 : p ≤ 9 := by simpa using hb.2
    interval_cases p
    · rw [show 19 % 1 = 0 by decide, count_1_0, candLen_1_0]
    · rw [show 19 % 2 = 1 by decide, count_2_1, candLen_2_1]
    · rw [show 19 % 3 = 1 by decide, count_3_1, candLen_3_1]
    · rw [show 19 % 4 = 3 by decide, count_4_3, candLen_4_3]
    · rw [show 19 % 5 = 4 by decide, count_5_4, candLen_5_4]
    · rw [show 19 % 6 = 1 by decide, count_6_1, candLen_6_1]
    · rw [show 19 % 7 = 5 by decide, count_7_5, candLen_7_5]
    · rw [show 19 % 8 = 3 by decide, count_8_3, candLen_8_3]
    · rw [show 19 % 9 = 1 by decide, count_9_1, candLen_9_1]
  rw [h1]
  decide +kernel

private theorem total_20 :
    (∑ p ∈ Finset.Icc 1 10, blockCount p (20 % p)) = 51 := by
  have h1 : (∑ p ∈ Finset.Icc 1 10, blockCount p (20 % p)) =
      (∑ p ∈ Finset.Icc 1 10, (candData p (20 % p)).length) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hb := Finset.mem_Icc.mp hp
    have hb1 : 1 ≤ p := by simpa using hb.1
    have hb2 : p ≤ 10 := by simpa using hb.2
    interval_cases p
    · rw [show 20 % 1 = 0 by decide, count_1_0, candLen_1_0]
    · rw [show 20 % 2 = 0 by decide, count_2_0, candLen_2_0]
    · rw [show 20 % 3 = 2 by decide, count_3_2, candLen_3_2]
    · rw [show 20 % 4 = 0 by decide, count_4_0, candLen_4_0]
    · rw [show 20 % 5 = 0 by decide, count_5_0, candLen_5_0]
    · rw [show 20 % 6 = 2 by decide, count_6_2, candLen_6_2]
    · rw [show 20 % 7 = 6 by decide, count_7_6, candLen_7_6]
    · rw [show 20 % 8 = 4 by decide, count_8_4, candLen_8_4]
    · rw [show 20 % 9 = 2 by decide, count_9_2, candLen_9_2]
    · rw [show 20 % 10 = 0 by decide, count_10_0, candLen_10_0]
  rw [h1]
  decide +kernel

private theorem total_21 :
    (∑ p ∈ Finset.Icc 1 10, blockCount p (21 % p)) = 49 := by
  have h1 : (∑ p ∈ Finset.Icc 1 10, blockCount p (21 % p)) =
      (∑ p ∈ Finset.Icc 1 10, (candData p (21 % p)).length) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hb := Finset.mem_Icc.mp hp
    have hb1 : 1 ≤ p := by simpa using hb.1
    have hb2 : p ≤ 10 := by simpa using hb.2
    interval_cases p
    · rw [show 21 % 1 = 0 by decide, count_1_0, candLen_1_0]
    · rw [show 21 % 2 = 1 by decide, count_2_1, candLen_2_1]
    · rw [show 21 % 3 = 0 by decide, count_3_0, candLen_3_0]
    · rw [show 21 % 4 = 1 by decide, count_4_1, candLen_4_1]
    · rw [show 21 % 5 = 1 by decide, count_5_1, candLen_5_1]
    · rw [show 21 % 6 = 3 by decide, count_6_3, candLen_6_3]
    · rw [show 21 % 7 = 0 by decide, count_7_0, candLen_7_0]
    · rw [show 21 % 8 = 5 by decide, count_8_5, candLen_8_5]
    · rw [show 21 % 9 = 3 by decide, count_9_3, candLen_9_3]
    · rw [show 21 % 10 = 1 by decide, count_10_1, candLen_10_1]
  rw [h1]
  decide +kernel

private theorem total_22 :
    (∑ p ∈ Finset.Icc 1 11, blockCount p (22 % p)) = 69 := by
  have h1 : (∑ p ∈ Finset.Icc 1 11, blockCount p (22 % p)) =
      (∑ p ∈ Finset.Icc 1 11, (candData p (22 % p)).length) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hb := Finset.mem_Icc.mp hp
    have hb1 : 1 ≤ p := by simpa using hb.1
    have hb2 : p ≤ 11 := by simpa using hb.2
    interval_cases p
    · rw [show 22 % 1 = 0 by decide, count_1_0, candLen_1_0]
    · rw [show 22 % 2 = 0 by decide, count_2_0, candLen_2_0]
    · rw [show 22 % 3 = 1 by decide, count_3_1, candLen_3_1]
    · rw [show 22 % 4 = 2 by decide, count_4_2, candLen_4_2]
    · rw [show 22 % 5 = 2 by decide, count_5_2, candLen_5_2]
    · rw [show 22 % 6 = 4 by decide, count_6_4, candLen_6_4]
    · rw [show 22 % 7 = 1 by decide, count_7_1, candLen_7_1]
    · rw [show 22 % 8 = 6 by decide, count_8_6, candLen_8_6]
    · rw [show 22 % 9 = 4 by decide, count_9_4, candLen_9_4]
    · rw [show 22 % 10 = 2 by decide, count_10_2, candLen_10_2]
    · rw [show 22 % 11 = 0 by decide, count_11_0, candLen_11_0]
  rw [h1]
  decide +kernel

private theorem total_23 :
    (∑ p ∈ Finset.Icc 1 11, blockCount p (23 % p)) = 67 := by
  have h1 : (∑ p ∈ Finset.Icc 1 11, blockCount p (23 % p)) =
      (∑ p ∈ Finset.Icc 1 11, (candData p (23 % p)).length) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hb := Finset.mem_Icc.mp hp
    have hb1 : 1 ≤ p := by simpa using hb.1
    have hb2 : p ≤ 11 := by simpa using hb.2
    interval_cases p
    · rw [show 23 % 1 = 0 by decide, count_1_0, candLen_1_0]
    · rw [show 23 % 2 = 1 by decide, count_2_1, candLen_2_1]
    · rw [show 23 % 3 = 2 by decide, count_3_2, candLen_3_2]
    · rw [show 23 % 4 = 3 by decide, count_4_3, candLen_4_3]
    · rw [show 23 % 5 = 3 by decide, count_5_3, candLen_5_3]
    · rw [show 23 % 6 = 5 by decide, count_6_5, candLen_6_5]
    · rw [show 23 % 7 = 2 by decide, count_7_2, candLen_7_2]
    · rw [show 23 % 8 = 7 by decide, count_8_7, candLen_8_7]
    · rw [show 23 % 9 = 5 by decide, count_9_5, candLen_9_5]
    · rw [show 23 % 10 = 3 by decide, count_10_3, candLen_10_3]
    · rw [show 23 % 11 = 1 by decide, count_11_1, candLen_11_1]
  rw [h1]
  decide +kernel

private theorem total_24 :
    (∑ p ∈ Finset.Icc 1 12, blockCount p (24 % p)) = 81 := by
  have h1 : (∑ p ∈ Finset.Icc 1 12, blockCount p (24 % p)) =
      (∑ p ∈ Finset.Icc 1 12, (candData p (24 % p)).length) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hb := Finset.mem_Icc.mp hp
    have hb1 : 1 ≤ p := by simpa using hb.1
    have hb2 : p ≤ 12 := by simpa using hb.2
    interval_cases p
    · rw [show 24 % 1 = 0 by decide, count_1_0, candLen_1_0]
    · rw [show 24 % 2 = 0 by decide, count_2_0, candLen_2_0]
    · rw [show 24 % 3 = 0 by decide, count_3_0, candLen_3_0]
    · rw [show 24 % 4 = 0 by decide, count_4_0, candLen_4_0]
    · rw [show 24 % 5 = 4 by decide, count_5_4, candLen_5_4]
    · rw [show 24 % 6 = 0 by decide, count_6_0, candLen_6_0]
    · rw [show 24 % 7 = 3 by decide, count_7_3, candLen_7_3]
    · rw [show 24 % 8 = 0 by decide, count_8_0, candLen_8_0]
    · rw [show 24 % 9 = 6 by decide, count_9_6, candLen_9_6]
    · rw [show 24 % 10 = 4 by decide, count_10_4, candLen_10_4]
    · rw [show 24 % 11 = 2 by decide, count_11_2, candLen_11_2]
    · rw [show 24 % 12 = 0 by decide, count_12_0, candLen_12_0]
  rw [h1]
  decide +kernel

private theorem total_25 :
    (∑ p ∈ Finset.Icc 1 12, blockCount p (25 % p)) = 77 := by
  have h1 : (∑ p ∈ Finset.Icc 1 12, blockCount p (25 % p)) =
      (∑ p ∈ Finset.Icc 1 12, (candData p (25 % p)).length) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hb := Finset.mem_Icc.mp hp
    have hb1 : 1 ≤ p := by simpa using hb.1
    have hb2 : p ≤ 12 := by simpa using hb.2
    interval_cases p
    · rw [show 25 % 1 = 0 by decide, count_1_0, candLen_1_0]
    · rw [show 25 % 2 = 1 by decide, count_2_1, candLen_2_1]
    · rw [show 25 % 3 = 1 by decide, count_3_1, candLen_3_1]
    · rw [show 25 % 4 = 1 by decide, count_4_1, candLen_4_1]
    · rw [show 25 % 5 = 0 by decide, count_5_0, candLen_5_0]
    · rw [show 25 % 6 = 1 by decide, count_6_1, candLen_6_1]
    · rw [show 25 % 7 = 4 by decide, count_7_4, candLen_7_4]
    · rw [show 25 % 8 = 1 by decide, count_8_1, candLen_8_1]
    · rw [show 25 % 9 = 7 by decide, count_9_7, candLen_9_7]
    · rw [show 25 % 10 = 5 by decide, count_10_5, candLen_10_5]
    · rw [show 25 % 11 = 3 by decide, count_11_3, candLen_11_3]
    · rw [show 25 % 12 = 1 by decide, count_12_1, candLen_12_1]
  rw [h1]
  decide +kernel

private theorem total_26 :
    (∑ p ∈ Finset.Icc 1 13, blockCount p (26 % p)) = 111 := by
  have h1 : (∑ p ∈ Finset.Icc 1 13, blockCount p (26 % p)) =
      (∑ p ∈ Finset.Icc 1 13, (candData p (26 % p)).length) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hb := Finset.mem_Icc.mp hp
    have hb1 : 1 ≤ p := by simpa using hb.1
    have hb2 : p ≤ 13 := by simpa using hb.2
    interval_cases p
    · rw [show 26 % 1 = 0 by decide, count_1_0, candLen_1_0]
    · rw [show 26 % 2 = 0 by decide, count_2_0, candLen_2_0]
    · rw [show 26 % 3 = 2 by decide, count_3_2, candLen_3_2]
    · rw [show 26 % 4 = 2 by decide, count_4_2, candLen_4_2]
    · rw [show 26 % 5 = 1 by decide, count_5_1, candLen_5_1]
    · rw [show 26 % 6 = 2 by decide, count_6_2, candLen_6_2]
    · rw [show 26 % 7 = 5 by decide, count_7_5, candLen_7_5]
    · rw [show 26 % 8 = 2 by decide, count_8_2, candLen_8_2]
    · rw [show 26 % 9 = 8 by decide, count_9_8, candLen_9_8]
    · rw [show 26 % 10 = 6 by decide, count_10_6, candLen_10_6]
    · rw [show 26 % 11 = 4 by decide, count_11_4, candLen_11_4]
    · rw [show 26 % 12 = 2 by decide, count_12_2, candLen_12_2]
    · rw [show 26 % 13 = 0 by decide, count_13_0, candLen_13_0]
  rw [h1]
  decide +kernel

private theorem total_27 :
    (∑ p ∈ Finset.Icc 1 13, blockCount p (27 % p)) = 109 := by
  have h1 : (∑ p ∈ Finset.Icc 1 13, blockCount p (27 % p)) =
      (∑ p ∈ Finset.Icc 1 13, (candData p (27 % p)).length) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hb := Finset.mem_Icc.mp hp
    have hb1 : 1 ≤ p := by simpa using hb.1
    have hb2 : p ≤ 13 := by simpa using hb.2
    interval_cases p
    · rw [show 27 % 1 = 0 by decide, count_1_0, candLen_1_0]
    · rw [show 27 % 2 = 1 by decide, count_2_1, candLen_2_1]
    · rw [show 27 % 3 = 0 by decide, count_3_0, candLen_3_0]
    · rw [show 27 % 4 = 3 by decide, count_4_3, candLen_4_3]
    · rw [show 27 % 5 = 2 by decide, count_5_2, candLen_5_2]
    · rw [show 27 % 6 = 3 by decide, count_6_3, candLen_6_3]
    · rw [show 27 % 7 = 6 by decide, count_7_6, candLen_7_6]
    · rw [show 27 % 8 = 3 by decide, count_8_3, candLen_8_3]
    · rw [show 27 % 9 = 0 by decide, count_9_0, candLen_9_0]
    · rw [show 27 % 10 = 7 by decide, count_10_7, candLen_10_7]
    · rw [show 27 % 11 = 5 by decide, count_11_5, candLen_11_5]
    · rw [show 27 % 12 = 3 by decide, count_12_3, candLen_12_3]
    · rw [show 27 % 13 = 1 by decide, count_13_1, candLen_13_1]
  rw [h1]
  decide +kernel

private theorem total_28 :
    (∑ p ∈ Finset.Icc 1 14, blockCount p (28 % p)) = 132 := by
  have h1 : (∑ p ∈ Finset.Icc 1 14, blockCount p (28 % p)) =
      (∑ p ∈ Finset.Icc 1 14, (candData p (28 % p)).length) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hb := Finset.mem_Icc.mp hp
    have hb1 : 1 ≤ p := by simpa using hb.1
    have hb2 : p ≤ 14 := by simpa using hb.2
    interval_cases p
    · rw [show 28 % 1 = 0 by decide, count_1_0, candLen_1_0]
    · rw [show 28 % 2 = 0 by decide, count_2_0, candLen_2_0]
    · rw [show 28 % 3 = 1 by decide, count_3_1, candLen_3_1]
    · rw [show 28 % 4 = 0 by decide, count_4_0, candLen_4_0]
    · rw [show 28 % 5 = 3 by decide, count_5_3, candLen_5_3]
    · rw [show 28 % 6 = 4 by decide, count_6_4, candLen_6_4]
    · rw [show 28 % 7 = 0 by decide, count_7_0, candLen_7_0]
    · rw [show 28 % 8 = 4 by decide, count_8_4, candLen_8_4]
    · rw [show 28 % 9 = 1 by decide, count_9_1, candLen_9_1]
    · rw [show 28 % 10 = 8 by decide, count_10_8, candLen_10_8]
    · rw [show 28 % 11 = 6 by decide, count_11_6, candLen_11_6]
    · rw [show 28 % 12 = 4 by decide, count_12_4, candLen_12_4]
    · rw [show 28 % 13 = 2 by decide, count_13_2, candLen_13_2]
    · rw [show 28 % 14 = 0 by decide, count_14_0, candLen_14_0]
  rw [h1]
  decide +kernel

private theorem total_29 :
    (∑ p ∈ Finset.Icc 1 14, blockCount p (29 % p)) = 132 := by
  have h1 : (∑ p ∈ Finset.Icc 1 14, blockCount p (29 % p)) =
      (∑ p ∈ Finset.Icc 1 14, (candData p (29 % p)).length) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hb := Finset.mem_Icc.mp hp
    have hb1 : 1 ≤ p := by simpa using hb.1
    have hb2 : p ≤ 14 := by simpa using hb.2
    interval_cases p
    · rw [show 29 % 1 = 0 by decide, count_1_0, candLen_1_0]
    · rw [show 29 % 2 = 1 by decide, count_2_1, candLen_2_1]
    · rw [show 29 % 3 = 2 by decide, count_3_2, candLen_3_2]
    · rw [show 29 % 4 = 1 by decide, count_4_1, candLen_4_1]
    · rw [show 29 % 5 = 4 by decide, count_5_4, candLen_5_4]
    · rw [show 29 % 6 = 5 by decide, count_6_5, candLen_6_5]
    · rw [show 29 % 7 = 1 by decide, count_7_1, candLen_7_1]
    · rw [show 29 % 8 = 5 by decide, count_8_5, candLen_8_5]
    · rw [show 29 % 9 = 2 by decide, count_9_2, candLen_9_2]
    · rw [show 29 % 10 = 9 by decide, count_10_9, candLen_10_9]
    · rw [show 29 % 11 = 7 by decide, count_11_7, candLen_11_7]
    · rw [show 29 % 12 = 5 by decide, count_12_5, candLen_12_5]
    · rw [show 29 % 13 = 3 by decide, count_13_3, candLen_13_3]
    · rw [show 29 % 14 = 1 by decide, count_14_1, candLen_14_1]
  rw [h1]
  decide +kernel

private theorem total_30 :
    (∑ p ∈ Finset.Icc 1 15, blockCount p (30 % p)) = 165 := by
  have h1 : (∑ p ∈ Finset.Icc 1 15, blockCount p (30 % p)) =
      (∑ p ∈ Finset.Icc 1 15, (candData p (30 % p)).length) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hb := Finset.mem_Icc.mp hp
    have hb1 : 1 ≤ p := by simpa using hb.1
    have hb2 : p ≤ 15 := by simpa using hb.2
    interval_cases p
    · rw [show 30 % 1 = 0 by decide, count_1_0, candLen_1_0]
    · rw [show 30 % 2 = 0 by decide, count_2_0, candLen_2_0]
    · rw [show 30 % 3 = 0 by decide, count_3_0, candLen_3_0]
    · rw [show 30 % 4 = 2 by decide, count_4_2, candLen_4_2]
    · rw [show 30 % 5 = 0 by decide, count_5_0, candLen_5_0]
    · rw [show 30 % 6 = 0 by decide, count_6_0, candLen_6_0]
    · rw [show 30 % 7 = 2 by decide, count_7_2, candLen_7_2]
    · rw [show 30 % 8 = 6 by decide, count_8_6, candLen_8_6]
    · rw [show 30 % 9 = 3 by decide, count_9_3, candLen_9_3]
    · rw [show 30 % 10 = 0 by decide, count_10_0, candLen_10_0]
    · rw [show 30 % 11 = 8 by decide, count_11_8, candLen_11_8]
    · rw [show 30 % 12 = 6 by decide, count_12_6, candLen_12_6]
    · rw [show 30 % 13 = 4 by decide, count_13_4, candLen_13_4]
    · rw [show 30 % 14 = 2 by decide, count_14_2, candLen_14_2]
    · rw [show 30 % 15 = 0 by decide, count_15_0, candLen_15_0]
  rw [h1]
  decide +kernel

private theorem total_31 :
    (∑ p ∈ Finset.Icc 1 15, blockCount p (31 % p)) = 154 := by
  have h1 : (∑ p ∈ Finset.Icc 1 15, blockCount p (31 % p)) =
      (∑ p ∈ Finset.Icc 1 15, (candData p (31 % p)).length) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hb := Finset.mem_Icc.mp hp
    have hb1 : 1 ≤ p := by simpa using hb.1
    have hb2 : p ≤ 15 := by simpa using hb.2
    interval_cases p
    · rw [show 31 % 1 = 0 by decide, count_1_0, candLen_1_0]
    · rw [show 31 % 2 = 1 by decide, count_2_1, candLen_2_1]
    · rw [show 31 % 3 = 1 by decide, count_3_1, candLen_3_1]
    · rw [show 31 % 4 = 3 by decide, count_4_3, candLen_4_3]
    · rw [show 31 % 5 = 1 by decide, count_5_1, candLen_5_1]
    · rw [show 31 % 6 = 1 by decide, count_6_1, candLen_6_1]
    · rw [show 31 % 7 = 3 by decide, count_7_3, candLen_7_3]
    · rw [show 31 % 8 = 7 by decide, count_8_7, candLen_8_7]
    · rw [show 31 % 9 = 4 by decide, count_9_4, candLen_9_4]
    · rw [show 31 % 10 = 1 by decide, count_10_1, candLen_10_1]
    · rw [show 31 % 11 = 9 by decide, count_11_9, candLen_11_9]
    · rw [show 31 % 12 = 7 by decide, count_12_7, candLen_12_7]
    · rw [show 31 % 13 = 5 by decide, count_13_5, candLen_13_5]
    · rw [show 31 % 14 = 3 by decide, count_14_3, candLen_14_3]
    · rw [show 31 % 15 = 1 by decide, count_15_1, candLen_15_1]
  rw [h1]
  decide +kernel

private theorem total_32 :
    (∑ p ∈ Finset.Icc 1 16, blockCount p (32 % p)) = 195 := by
  have h1 : (∑ p ∈ Finset.Icc 1 16, blockCount p (32 % p)) =
      (∑ p ∈ Finset.Icc 1 16, (candData p (32 % p)).length) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hb := Finset.mem_Icc.mp hp
    have hb1 : 1 ≤ p := by simpa using hb.1
    have hb2 : p ≤ 16 := by simpa using hb.2
    interval_cases p
    · rw [show 32 % 1 = 0 by decide, count_1_0, candLen_1_0]
    · rw [show 32 % 2 = 0 by decide, count_2_0, candLen_2_0]
    · rw [show 32 % 3 = 2 by decide, count_3_2, candLen_3_2]
    · rw [show 32 % 4 = 0 by decide, count_4_0, candLen_4_0]
    · rw [show 32 % 5 = 2 by decide, count_5_2, candLen_5_2]
    · rw [show 32 % 6 = 2 by decide, count_6_2, candLen_6_2]
    · rw [show 32 % 7 = 4 by decide, count_7_4, candLen_7_4]
    · rw [show 32 % 8 = 0 by decide, count_8_0, candLen_8_0]
    · rw [show 32 % 9 = 5 by decide, count_9_5, candLen_9_5]
    · rw [show 32 % 10 = 2 by decide, count_10_2, candLen_10_2]
    · rw [show 32 % 11 = 10 by decide, count_11_10, candLen_11_10]
    · rw [show 32 % 12 = 8 by decide, count_12_8, candLen_12_8]
    · rw [show 32 % 13 = 6 by decide, count_13_6, candLen_13_6]
    · rw [show 32 % 14 = 4 by decide, count_14_4, candLen_14_4]
    · rw [show 32 % 15 = 2 by decide, count_15_2, candLen_15_2]
    · rw [show 32 % 16 = 0 by decide, count_16_0, candLen_16_0]
  rw [h1]
  decide +kernel

private theorem total_33 :
    (∑ p ∈ Finset.Icc 1 16, blockCount p (33 % p)) = 192 := by
  have h1 : (∑ p ∈ Finset.Icc 1 16, blockCount p (33 % p)) =
      (∑ p ∈ Finset.Icc 1 16, (candData p (33 % p)).length) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hb := Finset.mem_Icc.mp hp
    have hb1 : 1 ≤ p := by simpa using hb.1
    have hb2 : p ≤ 16 := by simpa using hb.2
    interval_cases p
    · rw [show 33 % 1 = 0 by decide, count_1_0, candLen_1_0]
    · rw [show 33 % 2 = 1 by decide, count_2_1, candLen_2_1]
    · rw [show 33 % 3 = 0 by decide, count_3_0, candLen_3_0]
    · rw [show 33 % 4 = 1 by decide, count_4_1, candLen_4_1]
    · rw [show 33 % 5 = 3 by decide, count_5_3, candLen_5_3]
    · rw [show 33 % 6 = 3 by decide, count_6_3, candLen_6_3]
    · rw [show 33 % 7 = 5 by decide, count_7_5, candLen_7_5]
    · rw [show 33 % 8 = 1 by decide, count_8_1, candLen_8_1]
    · rw [show 33 % 9 = 6 by decide, count_9_6, candLen_9_6]
    · rw [show 33 % 10 = 3 by decide, count_10_3, candLen_10_3]
    · rw [show 33 % 11 = 0 by decide, count_11_0, candLen_11_0]
    · rw [show 33 % 12 = 9 by decide, count_12_9, candLen_12_9]
    · rw [show 33 % 13 = 7 by decide, count_13_7, candLen_13_7]
    · rw [show 33 % 14 = 5 by decide, count_14_5, candLen_14_5]
    · rw [show 33 % 15 = 3 by decide, count_15_3, candLen_15_3]
    · rw [show 33 % 16 = 1 by decide, count_16_1, candLen_16_1]
  rw [h1]
  decide +kernel

private theorem total_34 :
    (∑ p ∈ Finset.Icc 1 17, blockCount p (34 % p)) = 249 := by
  have h1 : (∑ p ∈ Finset.Icc 1 17, blockCount p (34 % p)) =
      (∑ p ∈ Finset.Icc 1 17, (candData p (34 % p)).length) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hb := Finset.mem_Icc.mp hp
    have hb1 : 1 ≤ p := by simpa using hb.1
    have hb2 : p ≤ 17 := by simpa using hb.2
    interval_cases p
    · rw [show 34 % 1 = 0 by decide, count_1_0, candLen_1_0]
    · rw [show 34 % 2 = 0 by decide, count_2_0, candLen_2_0]
    · rw [show 34 % 3 = 1 by decide, count_3_1, candLen_3_1]
    · rw [show 34 % 4 = 2 by decide, count_4_2, candLen_4_2]
    · rw [show 34 % 5 = 4 by decide, count_5_4, candLen_5_4]
    · rw [show 34 % 6 = 4 by decide, count_6_4, candLen_6_4]
    · rw [show 34 % 7 = 6 by decide, count_7_6, candLen_7_6]
    · rw [show 34 % 8 = 2 by decide, count_8_2, candLen_8_2]
    · rw [show 34 % 9 = 7 by decide, count_9_7, candLen_9_7]
    · rw [show 34 % 10 = 4 by decide, count_10_4, candLen_10_4]
    · rw [show 34 % 11 = 1 by decide, count_11_1, candLen_11_1]
    · rw [show 34 % 12 = 10 by decide, count_12_10, candLen_12_10]
    · rw [show 34 % 13 = 8 by decide, count_13_8, candLen_13_8]
    · rw [show 34 % 14 = 6 by decide, count_14_6, candLen_14_6]
    · rw [show 34 % 15 = 4 by decide, count_15_4, candLen_15_4]
    · rw [show 34 % 16 = 2 by decide, count_16_2, candLen_16_2]
    · rw [show 34 % 17 = 0 by decide, count_17_0, candLen_17_0]
  rw [h1]
  decide +kernel

private theorem total_35 :
    (∑ p ∈ Finset.Icc 1 17, blockCount p (35 % p)) = 243 := by
  have h1 : (∑ p ∈ Finset.Icc 1 17, blockCount p (35 % p)) =
      (∑ p ∈ Finset.Icc 1 17, (candData p (35 % p)).length) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hb := Finset.mem_Icc.mp hp
    have hb1 : 1 ≤ p := by simpa using hb.1
    have hb2 : p ≤ 17 := by simpa using hb.2
    interval_cases p
    · rw [show 35 % 1 = 0 by decide, count_1_0, candLen_1_0]
    · rw [show 35 % 2 = 1 by decide, count_2_1, candLen_2_1]
    · rw [show 35 % 3 = 2 by decide, count_3_2, candLen_3_2]
    · rw [show 35 % 4 = 3 by decide, count_4_3, candLen_4_3]
    · rw [show 35 % 5 = 0 by decide, count_5_0, candLen_5_0]
    · rw [show 35 % 6 = 5 by decide, count_6_5, candLen_6_5]
    · rw [show 35 % 7 = 0 by decide, count_7_0, candLen_7_0]
    · rw [show 35 % 8 = 3 by decide, count_8_3, candLen_8_3]
    · rw [show 35 % 9 = 8 by decide, count_9_8, candLen_9_8]
    · rw [show 35 % 10 = 5 by decide, count_10_5, candLen_10_5]
    · rw [show 35 % 11 = 2 by decide, count_11_2, candLen_11_2]
    · rw [show 35 % 12 = 11 by decide, count_12_11, candLen_12_11]
    · rw [show 35 % 13 = 9 by decide, count_13_9, candLen_13_9]
    · rw [show 35 % 14 = 7 by decide, count_14_7, candLen_14_7]
    · rw [show 35 % 15 = 5 by decide, count_15_5, candLen_15_5]
    · rw [show 35 % 16 = 3 by decide, count_16_3, candLen_16_3]
    · rw [show 35 % 17 = 1 by decide, count_17_1, candLen_17_1]
  rw [h1]
  decide +kernel

private theorem total_36 :
    (∑ p ∈ Finset.Icc 1 18, blockCount p (36 % p)) = 280 := by
  have h1 : (∑ p ∈ Finset.Icc 1 18, blockCount p (36 % p)) =
      (∑ p ∈ Finset.Icc 1 18, (candData p (36 % p)).length) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hb := Finset.mem_Icc.mp hp
    have hb1 : 1 ≤ p := by simpa using hb.1
    have hb2 : p ≤ 18 := by simpa using hb.2
    interval_cases p
    · rw [show 36 % 1 = 0 by decide, count_1_0, candLen_1_0]
    · rw [show 36 % 2 = 0 by decide, count_2_0, candLen_2_0]
    · rw [show 36 % 3 = 0 by decide, count_3_0, candLen_3_0]
    · rw [show 36 % 4 = 0 by decide, count_4_0, candLen_4_0]
    · rw [show 36 % 5 = 1 by decide, count_5_1, candLen_5_1]
    · rw [show 36 % 6 = 0 by decide, count_6_0, candLen_6_0]
    · rw [show 36 % 7 = 1 by decide, count_7_1, candLen_7_1]
    · rw [show 36 % 8 = 4 by decide, count_8_4, candLen_8_4]
    · rw [show 36 % 9 = 0 by decide, count_9_0, candLen_9_0]
    · rw [show 36 % 10 = 6 by decide, count_10_6, candLen_10_6]
    · rw [show 36 % 11 = 3 by decide, count_11_3, candLen_11_3]
    · rw [show 36 % 12 = 0 by decide, count_12_0, candLen_12_0]
    · rw [show 36 % 13 = 10 by decide, count_13_10, candLen_13_10]
    · rw [show 36 % 14 = 8 by decide, count_14_8, candLen_14_8]
    · rw [show 36 % 15 = 6 by decide, count_15_6, candLen_15_6]
    · rw [show 36 % 16 = 4 by decide, count_16_4, candLen_16_4]
    · rw [show 36 % 17 = 2 by decide, count_17_2, candLen_17_2]
    · rw [show 36 % 18 = 0 by decide, count_18_0, candLen_18_0]
  rw [h1]
  decide +kernel

private def btotal (n : ℕ) : ℕ :=
  ∑ p ∈ Finset.Icc 1 (n / 2), blockCount p (n % p)

end Aux

open Aux in
theorem OMA.solution : OMA.R_oeis_a005434_R1_H1_R1.H1 := by
  intro k hk
  dsimp only
  change (btotal (2*k+2) : ℤ) - (btotal (2*k+1) : ℤ) <
    (btotal (2*k+14) : ℤ) - (btotal (2*k+13) : ℤ)
  interval_cases k
  · simp only [btotal]
    rw [total_1, total_2, total_13, total_14]
    norm_num
  · simp only [btotal]
    rw [total_3, total_4, total_15, total_16]
    norm_num
  · simp only [btotal]
    rw [total_5, total_6, total_17, total_18]
    norm_num
  · simp only [btotal]
    rw [total_7, total_8, total_19, total_20]
    norm_num
  · simp only [btotal]
    rw [total_9, total_10, total_21, total_22]
    norm_num
  · simp only [btotal]
    rw [total_11, total_12, total_23, total_24]
    norm_num
  · simp only [btotal]
    rw [total_13, total_14, total_25, total_26]
    norm_num
  · simp only [btotal]
    rw [total_15, total_16, total_27, total_28]
    norm_num
  · simp only [btotal]
    rw [total_17, total_18, total_29, total_30]
    norm_num
  · simp only [btotal]
    rw [total_19, total_20, total_31, total_32]
    norm_num
  · simp only [btotal]
    rw [total_21, total_22, total_33, total_34]
    norm_num
  · simp only [btotal]
    rw [total_23, total_24, total_35, total_36]
    norm_num
