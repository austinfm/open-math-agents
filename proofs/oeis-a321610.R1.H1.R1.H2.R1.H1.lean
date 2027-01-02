import OMAReductions.R_oeis_a321610_R1_H1_R1_H2_R1
import Mathlib.Data.Nat.Prime.Factorial

-- Parts of this file are adapted from proofs/oeis-a321610.R1.H1.R1.H1.lean
-- by @chrisneeley: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a321610.R1.H1.R1.H1.lean

/-! For 309 < n ≤ 618 the bipartite prime-sum graph on the first n/2 rows and columns has a
perfect matching: explicit augmenting-path steps build a permutation for both parities of n, and
each required sum of two squares (< 769129) is certified prime either directly (up to 877) or by a
gcd test against the literal 877!. -/

private def edgeVal (r i j : ℕ) : ℕ :=
  (2 * i + 1 + 2 * r) ^ 2 + (2 * j + 2) ^ 2

private def F : ℕ := 1011611483741808350979735614596014894238217322814495678061885986476300120788475589798361596687802128663578042330388633117314918769911893358399855960767087128402653443885249004974897395365479609012783486035483721056839305679987543322025849969875662030830862782926142893333372401656801048774838842075152998418255972797905783699836709546309855893192339084006473628589802797018620887820660848933680457891211257009195751003942681086243147771699300541509917023520768906796204790094872374055294488039306715002830688899997703266103221933805878232123922606100282667038975335043142164163282886560774853187972831209054672730754941302295267776051816732092387029190871291957841784343189241963815856213180566177167112195639046498955376116343921497000536730892516289134843911964047782503358856762108229999177212919928477847641247924465566305875742648991423035640465076829096936501640889769710663169426265396877392790851591894194592057595867010347648202135987859552881929151183698789144026592022450651849397915054771736000737211818458904512736028771559016796149604022595483819743035778947290107102852122610304080676169477575467029871046405065014560927549248111540931483826114271560342485211947257026936230866153767287913951996901524008773010016174894707271992213946054234643582296721076221917553548823648235881143398824484971152482893217762115260242215038066422004691931201792687326732904794242502893084554255994244841293557872138759903613572361115372118957926480182881795156632473733548929885690977865413771097341102912144355671697711537730972632264019256588811705253789509886640902406984090032313082820615025013367001560652771755174854201473950778204978987557794358451512535545900895512531104615368723488464504058808076406951191668900760904086410146183739769732997767263632442026777218726524601613206446515770406124734920046269981962123073162988129456830952669379413202410563973619772261016585559412160000284936236613564082779335945761084993654032138109517877957056794329153855895700267217477802393600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

set_option maxRecDepth 8192 in
private theorem F_eq : F = Nat.factorial 877 := by
  decide

private theorem gcd_iff {q m : ℕ} (hm : 2 ≤ m) (lo : m < q) (hi : q ≤ m ^ 2) :
    q.gcd (Nat.factorial m) = 1 ↔ q.Prime := by
  constructor
  · intro hc
    by_contra hn
    have hs := Nat.minFac_sq_le_self (by omega : 0 < q) hn
    have hl := (Nat.minFac_prime (by omega : q ≠ 1)).two_le
    have hq : q.minFac ≤ m := by nlinarith
    have hh := Nat.dvd_gcd (Nat.minFac_dvd q) (Nat.dvd_factorial (by omega) hq)
    rw [hc] at hh
    have := Nat.dvd_one.mp hh
    omega
  · intro hp
    exact hp.coprime_iff_not_dvd.mpr (fun h => lo.not_ge (hp.dvd_factorial.mp h))

private def checkPrime (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ n < 769129) &&
    (if n ≤ 877 then decide n.Prime else decide (n.gcd F = 1))

private theorem prime_of_checkPrime (n : ℕ) (hc : checkPrime n = true) : Nat.Prime n := by
  simp only [checkPrime, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨h2, h6⟩, h⟩ := hc
  by_cases hle : n ≤ 877
  · rw [if_pos hle] at h
    exact of_decide_eq_true h
  · rw [if_neg hle] at h
    have h1 : n.gcd F = 1 := of_decide_eq_true h
    rw [F_eq] at h1
    have hsq : (877 : ℕ) ^ 2 = 769129 := by norm_num
    have hi : n ≤ 877 ^ 2 := by rw [hsq]; omega
    exact (gcd_iff (m := 877) (by decide) (by omega) hi).mp h1

private def GoodPerm (r m : ℕ) (f : Fin m ≃ Fin m) : Prop :=
  ∀ i : Fin m, Nat.Prime (edgeVal r i.1 (f i).1)

private def ValidList (r : ℕ) (L : List ℕ) : Prop :=
  ∃ f : Fin L.length ≃ Fin L.length,
    (∀ i : Fin L.length, (f i).1 = L[i.1]) ∧ GoodPerm r L.length f

private def extendEquiv {m : ℕ} (f : Fin m ≃ Fin m) : Fin (m + 1) ≃ Fin (m + 1) where
  toFun i := if h : i.1 < m then ⟨(f ⟨i.1, h⟩).1, by omega⟩ else ⟨m, by omega⟩
  invFun j := if h : j.1 < m then ⟨(f.symm ⟨j.1, h⟩).1, by omega⟩ else ⟨m, by omega⟩
  left_inv i := by
    by_cases h : i.1 < m
    · simp [h, (f ⟨i.1, h⟩).2]
    · have hi : i.1 = m := by omega
      ext; simp [h, hi]
  right_inv j := by
    by_cases h : j.1 < m
    · simp [h, (f.symm ⟨j.1, h⟩).2]
    · have hj : j.1 = m := by omega
      ext; simp [h, hj]

private def applyStep (L : List ℕ) (st : ℕ × ℕ × ℕ) : List ℕ :=
  let m := L.length
  match st with
  | (0, _, _) => L ++ [m]
  | (1, k, _) => L.set k m ++ [L.getD k 0]
  | (_, k1, k2) => (L.set k1 m).set k2 (L.getD k1 0) ++ [L.getD k2 0]

private def checkStep (r : ℕ) (L : List ℕ) (st : ℕ × ℕ × ℕ) : Bool :=
  let m := L.length
  match st with
  | (0, _, _) => checkPrime (edgeVal r m m)
  | (1, k, _) =>
    decide (k < m) && checkPrime (edgeVal r k m) && checkPrime (edgeVal r m (L.getD k 0))
  | (_, k1, k2) =>
    decide (k1 < m ∧ k2 < m ∧ k1 ≠ k2) &&
      checkPrime (edgeVal r k1 m) &&
      checkPrime (edgeVal r k2 (L.getD k1 0)) &&
      checkPrime (edgeVal r m (L.getD k2 0))

private lemma applyStep_len (L : List ℕ) (st : ℕ × ℕ × ℕ) :
    (applyStep L st).length = L.length + 1 := by
  rcases st with ⟨kind, k1, k2⟩
  match kind with
  | 0 => simp [applyStep]
  | 1 => simp [applyStep]
  | _ + 2 => simp [applyStep]

private lemma validList_of_equiv {r m : ℕ} {L : List ℕ} (hlen : L.length = m)
    (g : Fin m ≃ Fin m)
    (hgL : ∀ i : Fin m, (g i).1 = L[i.1]'(hlen ▸ i.2))
    (hgood : GoodPerm r m g) : ValidList r L := by
  subst hlen
  exact ⟨g, hgL, hgood⟩

private lemma extendEquiv_val {m : ℕ} (f : Fin m ≃ Fin m) (i : Fin (m + 1)) :
    (extendEquiv f i).1 = if h : i.1 < m then (f ⟨i.1, h⟩).1 else m := by
  dsimp [extendEquiv]
  split_ifs <;> rfl

private lemma validList_step (r : ℕ) (L : List ℕ) (st : ℕ × ℕ × ℕ)
    (hL : ValidList r L) (hc : checkStep r L st = true) :
    ValidList r (applyStep L st) := by
  rcases hL with ⟨f, hfL, hgood⟩
  let f0 : Fin (L.length + 1) ≃ Fin (L.length + 1) := extendEquiv f
  rcases st with ⟨kind, k1, k2⟩
  match kind with
  | 0 =>
    simp only [checkStep] at hc
    have hp := prime_of_checkPrime _ hc
    refine validList_of_equiv (applyStep_len L (0, k1, k2)) f0 ?_ ?_
    · intro i
      rw [extendEquiv_val]
      simp only [applyStep]
      by_cases h : i.1 < L.length
      · simp [h, hfL ⟨i.1, h⟩, List.getElem_append_left h]
      · have heq : i.1 = L.length := by omega
        simp [h, heq, List.getElem_append_right (le_refl L.length)]
    · intro i
      rw [extendEquiv_val]
      by_cases h : i.1 < L.length
      · simp only [h, ↓reduceDIte]
        exact hgood ⟨i.1, h⟩
      · have heq : i.1 = L.length := by omega
        simp only [heq, lt_irrefl, ↓reduceDIte]
        exact hp
  | 1 =>
    simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨hk, hp1⟩, hp2⟩
    have hp1' := prime_of_checkPrime _ hp1
    have hp2' := prime_of_checkPrime _ hp2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] at hp2'
    simp only [Option.getD_some] at hp2'
    let a1 : Fin (L.length + 1) := ⟨k1, by omega⟩
    let am : Fin (L.length + 1) := ⟨L.length, by omega⟩
    let g := (Equiv.swap a1 am).trans f0
    refine validList_of_equiv (applyStep_len L (1, k1, k2)) g ?_ ?_
    · intro i
      simp only [g, Equiv.trans_apply, applyStep]
      by_cases hik : i = a1
      · subst hik
        rw [Equiv.swap_apply_left, extendEquiv_val]
        have hltm : k1 < (L.set k1 L.length).length := by simp; omega
        simp [a1, am, hk, List.getElem_append_left, List.getElem_set_self]
      · by_cases him : i = am
        · subst him
          rw [Equiv.swap_apply_right, extendEquiv_val]
          simp [a1, am, hk, hfL ⟨k1, hk⟩, List.getElem_append_right,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
        · rw [Equiv.swap_apply_of_ne_of_ne hik him, extendEquiv_val]
          have hik' : k1 ≠ i.1 := fun h => hik (Fin.ext h.symm)
          have him' : i.1 < L.length := by
            have : i.1 ≠ L.length := fun h => him (Fin.ext h)
            omega
          have hltm : i.1 < (L.set k1 L.length).length := by simp; omega
          simp [him', hfL ⟨i.1, him'⟩, List.getElem_append_left, List.getElem_set_ne hik']
    · intro i
      simp only [g, Equiv.trans_apply]
      by_cases hik : i = a1
      · subst hik
        rw [Equiv.swap_apply_left, extendEquiv_val]
        simp [a1, am]; exact hp1'
      · by_cases him : i = am
        · subst him
          rw [Equiv.swap_apply_right, extendEquiv_val]
          simp [a1, am, hk, hfL ⟨k1, hk⟩]; exact hp2'
        · rw [Equiv.swap_apply_of_ne_of_ne hik him, extendEquiv_val]
          have him' : i.1 < L.length := by
            have : i.1 ≠ L.length := fun h => him (Fin.ext h)
            omega
          simp only [him', ↓reduceDIte]
          exact hgood ⟨i.1, him'⟩
  | k' + 2 =>
    simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨⟨⟨hk1, hk2, hne12⟩, hp1⟩, hp2⟩, hp3⟩
    have hp1' := prime_of_checkPrime _ hp1
    have hp2' := prime_of_checkPrime _ hp2
    have hp3' := prime_of_checkPrime _ hp3
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1] at hp2'
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2] at hp3'
    simp only [Option.getD_some] at hp2' hp3'
    let a1 : Fin (L.length + 1) := ⟨k1, by omega⟩
    let a2 : Fin (L.length + 1) := ⟨k2, by omega⟩
    let am : Fin (L.length + 1) := ⟨L.length, by omega⟩
    have h12 : a1 ≠ a2 := fun h => hne12 (congrArg Fin.val h)
    have h1m : a1 ≠ am := fun h => by have := congrArg Fin.val h; simp [a1, am] at this; omega
    have h2m : a2 ≠ am := fun h => by have := congrArg Fin.val h; simp [a2, am] at this; omega
    let g := ((Equiv.swap a2 am).trans (Equiv.swap a1 am)).trans f0
    refine validList_of_equiv (applyStep_len L (k' + 2, k1, k2)) g ?_ ?_
    · intro i
      simp only [g, Equiv.trans_apply, applyStep]
      by_cases hi1 : i = a1
      · subst hi1
        rw [Equiv.swap_apply_of_ne_of_ne h12 h1m, Equiv.swap_apply_left, extendEquiv_val]
        simp [a1, am, hk1, List.getElem_append_left, List.getElem_set_ne (Ne.symm hne12),
          List.getElem_set_self]
      · by_cases hi2 : i = a2
        · subst hi2
          rw [Equiv.swap_apply_left, Equiv.swap_apply_right, extendEquiv_val]
          simp [a1, a2, hk1, hk2, hfL ⟨k1, hk1⟩, List.getElem_append_left,
            List.getElem_set_self, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1]
        · by_cases him : i = am
          · subst him
            rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h12.symm h2m, extendEquiv_val]
            simp [a2, am, hk2, hfL ⟨k2, hk2⟩, List.getElem_append_right,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2]
          · rw [Equiv.swap_apply_of_ne_of_ne hi2 him, Equiv.swap_apply_of_ne_of_ne hi1 him,
              extendEquiv_val]
            have hi1' : k1 ≠ i.1 := fun h => hi1 (Fin.ext h.symm)
            have hi2' : k2 ≠ i.1 := fun h => hi2 (Fin.ext h.symm)
            have him' : i.1 < L.length := by
              have : i.1 ≠ L.length := fun h => him (Fin.ext h)
              omega
            have hltm : i.1 < ((L.set k1 L.length).set k2 (L.getD k1 0)).length := by simp; omega
            simp [him', hfL ⟨i.1, him'⟩, List.getElem_append_left,
              List.getElem_set_ne hi2', List.getElem_set_ne hi1']
    · intro i
      simp only [g, Equiv.trans_apply]
      by_cases hi1 : i = a1
      · subst hi1
        rw [Equiv.swap_apply_of_ne_of_ne h12 h1m, Equiv.swap_apply_left, extendEquiv_val]
        simp [a1, am]; exact hp1'
      · by_cases hi2 : i = a2
        · subst hi2
          rw [Equiv.swap_apply_left, Equiv.swap_apply_right, extendEquiv_val]
          simp [a1, a2, hk1, hfL ⟨k1, hk1⟩]; exact hp2'
        · by_cases him : i = am
          · subst him
            rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h12.symm h2m, extendEquiv_val]
            simp [a2, am, hk2, hfL ⟨k2, hk2⟩]; exact hp3'
          · rw [Equiv.swap_apply_of_ne_of_ne hi2 him, Equiv.swap_apply_of_ne_of_ne hi1 him,
              extendEquiv_val]
            have him' : i.1 < L.length := by
              have : i.1 ≠ L.length := fun h => him (Fin.ext h)
              omega
            simp only [him', ↓reduceDIte]
            exact hgood ⟨i.1, him'⟩

private def verifySteps (r : ℕ) : List ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | L, st :: rest => checkStep r L st && verifySteps r (applyStep L st) rest

private lemma verifySteps_sound (r : ℕ) :
    ∀ (steps : List (ℕ × ℕ × ℕ)) (L : List ℕ),
      ValidList r L → verifySteps r L steps = true →
      ∀ d, d ≤ steps.length → ∃ f : Fin (L.length + d) ≃ Fin (L.length + d), GoodPerm r (L.length + d) f
  | [], L, hL, _, d, hd => by
    have hd0 : d = 0 := by simp at hd; omega
    subst hd0
    rcases hL with ⟨f, _, hg⟩
    exact ⟨f, hg⟩
  | st :: rest, L, hL, hv, d, hd => by
    simp only [verifySteps, Bool.and_eq_true] at hv
    cases d with
    | zero =>
      rcases hL with ⟨f, _, hg⟩
      exact ⟨f, hg⟩
    | succ d' =>
      have hL' : ValidList r (applyStep L st) := validList_step r L st hL hv.1
      have hlen : (applyStep L st).length = L.length + 1 := applyStep_len L st
      have hd' : d' ≤ rest.length := by simp at hd; omega
      obtain ⟨f, hg⟩ := verifySteps_sound r rest (applyStep L st) hL' hv.2 d' hd'
      have heq : (applyStep L st).length + d' = L.length + (d' + 1) := by omega
      let e := finCongr heq
      refine ⟨e.symm.trans (f.trans e), fun i => ?_⟩
      simpa [e, Equiv.trans_apply, finCongr_symm, finCongr_apply, Fin.val_cast] using hg (e.symm i)

set_option maxRecDepth 4096 in
private lemma valid_init0 : ValidList 0 [0] := by
  refine ⟨Equiv.refl (Fin 1), by decide, fun i => prime_of_checkPrime _ ?_⟩
  revert i; decide

set_option maxRecDepth 4096 in
private lemma valid_init1 : ValidList 1 [0, 2, 3, 1] := by
  let f : Fin 4 ≃ Fin 4 :=
    { toFun := fun i => match i.1 with | 0 => 0 | 1 => 2 | 2 => 3 | _ => 1
      invFun := fun j => match j.1 with | 0 => 0 | 1 => 3 | 2 => 1 | _ => 2
      left_inv := by decide
      right_inv := by decide }
  refine ⟨f, by decide, fun i => prime_of_checkPrime _ ?_⟩
  revert i; decide

private def steps0 : List (ℕ × ℕ × ℕ) :=
  [(1, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (2, 3, 2), (1, 4, 0), (1, 0, 0), (0, 0, 0), (0, 0, 0),
   (1, 6, 0), (1, 2, 0), (0, 0, 0), (1, 6, 0), (0, 0, 0), (1, 7, 0), (1, 7, 0), (0, 0, 0), (1, 1, 0),
   (0, 0, 0), (1, 12, 0), (1, 10, 0), (1, 7, 0), (0, 0, 0), (1, 5, 0), (2, 2, 0), (1, 5, 0), (1, 4, 0),
   (1, 2, 0), (1, 20, 0), (1, 21, 0), (2, 4, 19), (0, 0, 0), (1, 2, 0), (0, 0, 0), (1, 26, 0), (1, 14, 0),
   (1, 4, 0), (1, 3, 0), (0, 0, 0), (1, 7, 0), (2, 9, 3), (0, 0, 0), (0, 0, 0), (1, 5, 0), (1, 3, 0),
   (1, 35, 0), (1, 2, 0), (0, 0, 0), (0, 0, 0), (1, 2, 0), (1, 30, 0), (1, 29, 0), (1, 51, 0), (0, 0, 0),
   (1, 27, 0), (2, 17, 2), (0, 0, 0), (1, 13, 0), (1, 0, 0), (1, 42, 0), (1, 27, 0), (1, 2, 0), (1, 3, 0),
   (1, 49, 0), (1, 2, 0), (1, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 27, 0), (1, 5, 0), (1, 2, 0),
   (1, 11, 0), (0, 0, 0), (1, 17, 0), (1, 34, 0), (1, 0, 0), (0, 0, 0), (1, 25, 0), (1, 36, 0), (2, 2, 42),
   (1, 2, 0), (0, 0, 0), (1, 5, 0), (1, 52, 0), (1, 20, 0), (1, 24, 0), (1, 11, 0), (1, 0, 0), (1, 2, 0),
   (1, 54, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 77, 0), (1, 7, 0), (0, 0, 0), (1, 2, 0), (0, 0, 0),
   (1, 42, 0), (1, 0, 0), (1, 0, 0), (0, 0, 0), (1, 0, 0), (1, 53, 0), (1, 25, 0), (1, 2, 0), (0, 0, 0),
   (1, 70, 0), (1, 66, 0), (2, 0, 6), (0, 0, 0), (1, 6, 0), (0, 0, 0), (1, 7, 0), (1, 12, 0), (0, 0, 0),
   (1, 11, 0), (1, 14, 0), (1, 57, 0), (1, 17, 0), (1, 12, 0), (1, 7, 0), (1, 4, 0), (2, 8, 86), (1, 14, 0),
   (1, 0, 0), (1, 6, 0), (0, 0, 0), (1, 97, 0), (1, 99, 0), (1, 14, 0), (0, 0, 0), (1, 60, 0), (1, 46, 0),
   (1, 27, 0), (1, 14, 0), (1, 18, 0), (0, 0, 0), (1, 2, 0), (1, 4, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
   (1, 106, 0), (1, 47, 0), (1, 12, 0), (0, 0, 0), (1, 0, 0), (1, 22, 0), (1, 7, 0), (1, 32, 0), (1, 2, 0),
   (1, 31, 0), (1, 102, 0), (1, 2, 0), (0, 0, 0), (1, 11, 0), (0, 0, 0), (1, 12, 0), (1, 39, 0), (1, 24, 0),
   (1, 48, 0), (1, 14, 0), (1, 31, 0), (1, 114, 0), (1, 20, 0), (1, 13, 0), (1, 30, 0), (1, 32, 0),
   (1, 32, 0), (1, 17, 0), (0, 0, 0), (0, 0, 0), (1, 37, 0), (1, 30, 0), (0, 0, 0), (0, 0, 0), (1, 30, 0),
   (1, 47, 0), (1, 42, 0), (1, 2, 0), (1, 1, 0), (0, 0, 0), (1, 32, 0), (1, 52, 0), (0, 0, 0), (1, 53, 0),
   (1, 29, 0), (1, 141, 0), (1, 57, 0), (1, 4, 0), (1, 13, 0), (0, 0, 0), (1, 117, 0), (1, 37, 0), (0, 0, 0),
   (1, 18, 0), (0, 0, 0), (1, 126, 0), (1, 12, 0), (1, 25, 0), (0, 0, 0), (0, 0, 0), (1, 127, 0), (1, 60, 0),
   (1, 4, 0), (1, 46, 0), (1, 0, 0), (1, 37, 0), (1, 174, 0), (1, 2, 0), (0, 0, 0), (1, 40, 0), (1, 71, 0),
   (1, 29, 0), (1, 7, 0), (0, 0, 0), (1, 35, 0), (1, 142, 0), (1, 5, 0), (1, 2, 0), (1, 22, 0), (1, 14, 0),
   (1, 92, 0), (1, 40, 0), (1, 5, 0), (1, 8, 0), (1, 49, 0), (1, 221, 0), (1, 102, 0), (1, 12, 0), (0, 0, 0),
   (1, 45, 0), (1, 7, 0), (1, 234, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 17, 0), (1, 35, 0), (1, 15, 0),
   (1, 11, 0), (0, 0, 0), (1, 62, 0), (1, 7, 0), (0, 0, 0), (1, 21, 0), (1, 9, 0), (1, 132, 0), (1, 32, 0),
   (0, 0, 0), (1, 3, 0), (1, 14, 0), (1, 7, 0), (1, 22, 0), (0, 0, 0), (1, 33, 0), (0, 0, 0), (1, 147, 0),
   (1, 105, 0), (0, 0, 0), (0, 0, 0), (1, 25, 0), (1, 42, 0), (1, 30, 0), (1, 12, 0), (1, 7, 0), (1, 14, 0),
   (1, 52, 0), (1, 17, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 2, 0), (1, 72, 0), (0, 0, 0), (1, 42, 0),
   (1, 20, 0), (1, 157, 0), (1, 107, 0), (1, 5, 0), (1, 7, 0), (1, 5, 0), (1, 12, 0), (1, 70, 0), (0, 0, 0),
   (0, 0, 0), (1, 49, 0), (1, 27, 0), (1, 7, 0), (0, 0, 0), (1, 2, 0), (0, 0, 0), (1, 67, 0), (1, 80, 0),
   (1, 4, 0), (1, 1, 0), (0, 0, 0), (1, 7, 0), (1, 12, 0), (1, 15, 0), (1, 38, 0), (0, 0, 0), (1, 266, 0),
   (1, 132, 0), (1, 35, 0), (1, 38, 0)]

private def steps1 : List (ℕ × ℕ × ℕ) :=
  [(1, 3, 0), (0, 0, 0), (0, 0, 0), (1, 3, 0), (1, 1, 0), (1, 4, 0), (0, 0, 0), (0, 0, 0), (1, 4, 0),
   (2, 1, 7), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 1, 0), (2, 0, 16), (1, 4, 0), (0, 0, 0), (1, 3, 0),
   (1, 13, 0), (2, 7, 1), (0, 0, 0), (1, 0, 0), (1, 19, 0), (1, 24, 0), (1, 11, 0), (0, 0, 0), (1, 0, 0),
   (1, 8, 0), (1, 16, 0), (1, 22, 0), (0, 0, 0), (0, 0, 0), (1, 3, 0), (1, 4, 0), (1, 16, 0), (1, 3, 0),
   (0, 0, 0), (0, 0, 0), (1, 33, 0), (2, 0, 26), (0, 0, 0), (1, 2, 0), (1, 1, 0), (1, 44, 0), (1, 1, 0),
   (0, 0, 0), (0, 0, 0), (0, 0, 0), (2, 1, 10), (1, 1, 0), (0, 0, 0), (1, 17, 0), (1, 16, 0), (1, 3, 0),
   (1, 12, 0), (1, 14, 0), (0, 0, 0), (1, 4, 0), (1, 1, 0), (1, 51, 0), (0, 0, 0), (1, 7, 0), (1, 4, 0),
   (1, 11, 0), (2, 1, 29), (1, 8, 0), (1, 5, 0), (0, 0, 0), (1, 51, 0), (1, 6, 0), (1, 19, 0), (1, 10, 0),
   (0, 0, 0), (1, 8, 0), (1, 11, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 1, 0), (1, 41, 0), (1, 13, 0),
   (0, 0, 0), (0, 0, 0), (1, 34, 0), (1, 81, 0), (1, 34, 0), (1, 11, 0), (1, 3, 0), (1, 68, 0), (1, 21, 0),
   (1, 9, 0), (1, 11, 0), (1, 3, 0), (1, 34, 0), (1, 1, 0), (1, 54, 0), (0, 0, 0), (0, 0, 0), (1, 99, 0),
   (1, 37, 0), (1, 4, 0), (0, 0, 0), (1, 1, 0), (1, 13, 0), (1, 27, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
   (1, 4, 0), (1, 101, 0), (0, 0, 0), (1, 5, 0), (1, 8, 0), (1, 58, 0), (1, 61, 0), (1, 43, 0), (1, 6, 0),
   (1, 21, 0), (1, 26, 0), (1, 96, 0), (1, 8, 0), (1, 22, 0), (1, 21, 0), (1, 11, 0), (1, 16, 0), (0, 0, 0),
   (1, 35, 0), (0, 0, 0), (1, 6, 0), (1, 42, 0), (1, 44, 0), (0, 0, 0), (1, 18, 0), (1, 14, 0), (1, 21, 0),
   (1, 13, 0), (1, 20, 0), (0, 0, 0), (1, 19, 0), (1, 47, 0), (0, 0, 0), (1, 32, 0), (1, 61, 0), (1, 79, 0),
   (1, 77, 0), (1, 4, 0), (1, 5, 0), (0, 0, 0), (1, 8, 0), (1, 1, 0), (1, 8, 0), (1, 1, 0), (1, 21, 0),
   (1, 64, 0), (1, 26, 0), (0, 0, 0), (1, 35, 0), (0, 0, 0), (1, 146, 0), (1, 86, 0), (0, 0, 0), (1, 0, 0),
   (0, 0, 0), (1, 1, 0), (1, 51, 0), (1, 9, 0), (0, 0, 0), (0, 0, 0), (1, 8, 0), (1, 112, 0), (1, 18, 0),
   (1, 2, 0), (1, 11, 0), (1, 156, 0), (1, 6, 0), (1, 23, 0), (1, 25, 0), (1, 6, 0), (1, 44, 0), (1, 66, 0),
   (1, 19, 0), (0, 0, 0), (1, 34, 0), (1, 4, 0), (1, 71, 0), (1, 144, 0), (1, 7, 0), (1, 121, 0), (1, 18, 0),
   (1, 6, 0), (0, 0, 0), (1, 15, 0), (1, 24, 0), (1, 71, 0), (1, 57, 0), (1, 3, 0), (1, 5, 0), (1, 4, 0),
   (1, 144, 0), (1, 31, 0), (0, 0, 0), (1, 30, 0), (1, 14, 0), (1, 9, 0), (1, 11, 0), (0, 0, 0), (1, 12, 0),
   (1, 29, 0), (1, 16, 0), (1, 146, 0), (0, 0, 0), (1, 5, 0), (0, 0, 0), (1, 43, 0), (1, 116, 0), (0, 0, 0),
   (0, 0, 0), (1, 4, 0), (1, 81, 0), (1, 71, 0), (0, 0, 0), (1, 25, 0), (0, 0, 0), (1, 41, 0), (1, 21, 0),
   (0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 71, 0), (1, 131, 0), (1, 8, 0), (1, 5, 0), (0, 0, 0), (1, 3, 0),
   (1, 1, 0), (1, 34, 0), (1, 6, 0), (1, 31, 0), (1, 19, 0), (1, 87, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
   (1, 34, 0), (1, 76, 0), (0, 0, 0), (1, 5, 0), (1, 14, 0), (1, 13, 0), (1, 176, 0), (1, 8, 0), (0, 0, 0),
   (0, 0, 0), (1, 1, 0), (1, 126, 0), (1, 39, 0), (1, 2, 0), (1, 11, 0), (1, 54, 0), (1, 1, 0), (1, 88, 0),
   (1, 21, 0), (0, 0, 0), (1, 86, 0), (1, 16, 0), (0, 0, 0), (1, 0, 0), (1, 9, 0), (1, 59, 0), (1, 81, 0),
   (1, 3, 0), (1, 1, 0), (1, 18, 0), (1, 16, 0), (1, 16, 0), (1, 24, 0), (0, 0, 0), (0, 0, 0), (1, 49, 0),
   (1, 36, 0), (1, 4, 0), (1, 6, 0), (1, 29, 0), (1, 23, 0), (1, 31, 0), (0, 0, 0), (1, 2, 0), (1, 34, 0),
   (1, 24, 0), (1, 92, 0), (0, 0, 0), (0, 0, 0), (1, 89, 0), (1, 21, 0), (1, 11, 0), (1, 59, 0), (0, 0, 0),
   (1, 9, 0), (1, 109, 0), (1, 157, 0), (1, 18, 0), (0, 0, 0), (1, 24, 0), (1, 6, 0), (1, 71, 0)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private lemma verify_r0 : verifySteps 0 [0] steps0 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private lemma verify_r1 : verifySteps 1 [0, 2, 3, 1] steps1 = true := by decide

set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_oeis_a321610_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi
  by_cases hpar : n % 2 = 0
  · have hm : 155 ≤ n / 2 ∧ n / 2 ≤ 309 := by omega
    obtain ⟨f, hg⟩ := verifySteps_sound 0 steps0 [0] valid_init0 verify_r0 (n / 2 - 1) (by change n / 2 - 1 ≤ 308; omega)
    have heq : ([0] : List ℕ).length + (n / 2 - 1) = n / 2 := by simp; omega
    let e := finCongr heq
    refine ⟨e.symm.trans (f.trans e), fun i => ?_⟩
    have h := hg (e.symm i)
    simpa [e, edgeVal, hpar, Equiv.trans_apply, finCongr_symm, finCongr_apply, Fin.val_cast] using h
  · have hpar1 : n % 2 = 1 := by omega
    have hm : 155 ≤ n / 2 ∧ n / 2 ≤ 309 := by omega
    obtain ⟨f, hg⟩ := verifySteps_sound 1 steps1 [0, 2, 3, 1] valid_init1 verify_r1 (n / 2 - 4) (by change n / 2 - 4 ≤ 305; omega)
    have heq : ([0, 2, 3, 1] : List ℕ).length + (n / 2 - 4) = n / 2 := by simp; omega
    let e := finCongr heq
    refine ⟨e.symm.trans (f.trans e), fun i => ?_⟩
    have h := hg (e.symm i)
    simpa [e, edgeVal, hpar1, Equiv.trans_apply, finCongr_symm, finCongr_apply, Fin.val_cast] using h
