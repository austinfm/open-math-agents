import OMAReductions.R_RudinsConjecture_rudins_conjecture_strong_R3

-- Parts of this file are adapted from proofs/RudinsConjecture.rudins_conjecture_strong.R1.H2.R2.H2.lean
-- by @bigdegenenergy: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/RudinsConjecture.rudins_conjecture_strong.R1.H2.R2.H2.lean
-- Credit: @bigdegenenergy

/-!
For a prime-power common difference q and initial term a coprime to q, square roots
modulo q lie in at most 2 classes (odd prime powers) or 4 classes (q = 2^e, e >= 4),
while q = 2, 4, 8 force odd roots. Counting roots in an interval of length squared at
most q*(N-1) bounds Q N q a below the explicit rudinIdx family for Q N 24 1.
-/
open Finset RudinsConjecture

namespace Aux
def roots (q r : ℕ) : Finset ℕ :=
  (range q).filter fun v => (r+v)*(r+v) ≡ r*r [MOD q]

theorem period_card (q r b : ℕ) (hq : 0 < q) (S : Finset ℕ)
    (geom : ∀ x ∈ S, r ≤ x ∧ x ≤ b ∧ x*x ≡ r*r [MOD q]) :
    let U := roots q r
    let t := (b-r)/q
    let u := (b-r)%q
    S.card ≤ t*U.card + (U.filter (· ≤ u)).card := by
  intro U t u
  let A := range t ×ˢ U
  let B := {t} ×ˢ U.filter (· ≤ u)
  have inj : S.card ≤ (A ∪ B).card := by
    apply card_le_card_of_injOn (fun x => ((x-r)/q,(x-r)%q))
    · intro x hx
      obtain ⟨hr,hb,hs⟩ := geom x hx
      have eqx : r+(x-r)=x := by omega
      have hv := (Nat.mod_modEq (x-r) q).add_left r
      rw [eqx] at hv
      have hvU : (x-r)%q ∈ U := mem_filter.mpr
        ⟨mem_range.mpr (Nat.mod_lt _ hq), (hv.mul hv).trans hs⟩
      have ht : (x-r)/q ≤ t := Nat.div_le_div_right (by omega)
      rcases ht.lt_or_eq with hlt | he
      · exact mem_union_left B (mem_product.mpr ⟨mem_range.mpr hlt,hvU⟩)
      · have hxsplit := Nat.mod_add_div (x-r) q
        have hbsplit := Nat.mod_add_div (b-r) q
        change (x-r)/q = (b-r)/q at he
        rw [he] at hxsplit
        exact mem_union_right A (mem_product.mpr ⟨mem_singleton.mpr he,
          mem_filter.mpr ⟨hvU,by dsimp [u]; omega⟩⟩)
    · intro x hx y hy hxy
      have hdiv := congrArg Prod.fst hxy
      have hmod := congrArg Prod.snd hxy
      dsimp at hdiv hmod
      have hsub : x-r = y-r := by
        rw [← Nat.mod_add_div (x-r) q, ← Nat.mod_add_div (y-r) q, hdiv, hmod]
      have hxr := (geom x hx).1
      have hyr := (geom y hy).1
      omega
  refine inj.trans ((card_union_le A B).trans ?_)
  simp [A,B]


theorem offset_dvd {q r v : ℕ} (h : (r+v)*(r+v) ≡ r*r [MOD q]) :
    q ∣ v*(v+2*r) := by
  have hh : r*r ≤ (r+v)*(r+v) := Nat.mul_self_le_mul_self (by omega)
  have hd := (Nat.modEq_iff_dvd' hh).mp h.symm
  convert hd using 1
  symm
  apply Nat.sub_eq_of_eq_add
  ring

theorem count_flat (d k c : ℕ) :
    ((range (k*d)).filter fun v => d ∣ v+c).card ≤ k := by
  rw [← card_range k]
  apply card_le_card_of_injOn (fun v => v/d)
  · intro v hv
    exact mem_range.mpr (Nat.div_lt_of_lt_mul (by
      simpa [mul_comm] using mem_range.mp (mem_filter.mp hv).1))
  · intro v hv w hw he
    have hv' : v+c ≡ 0 [MOD d] := by simpa [Nat.ModEq, Nat.dvd_iff_mod_eq_zero]
      using (mem_filter.mp hv).2
    have hw' : w+c ≡ 0 [MOD d] := by simpa [Nat.ModEq, Nat.dvd_iff_mod_eq_zero]
      using (mem_filter.mp hw).2
    exact (Nat.modEq_iff_eq_of_div_eq he).mp
      (Nat.ModEq.add_right_cancel' c (hv'.trans hw'.symm))

theorem sign_count (q r d k : ℕ) (he : q = k*d)
    (hs : ∀ v ∈ roots q r, d ∣ v ∨ d ∣ v+2*r) :
    (roots q r).card ≤ 2*k := by
  let A := (range (k*d)).filter fun v => d ∣ v+0
  let B := (range (k*d)).filter fun v => d ∣ v+2*r
  have hsub : roots q r ⊆ A ∪ B := by
    intro v hv
    have hlt := (mem_filter.mp hv).1
    rw [he] at hlt
    rcases hs v hv with h | h
    · exact mem_union_left B (mem_filter.mpr ⟨hlt,by simpa using h⟩)
    · exact mem_union_right A (mem_filter.mpr ⟨hlt,h⟩)
  have hA := count_flat d k 0
  have hB := count_flat d k (2*r)
  have h := (card_le_card hsub).trans (card_union_le A B)
  change A.card ≤ k at hA
  change B.card ≤ k at hB
  omega

theorem odd_power_roots (p e r : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (he : 0 < e) (hc : (p^e).Coprime r) :
    (roots (p^e) r).card ≤ 2 := by
  have hpr : ¬ p ∣ r := hp.coprime_iff_not_dvd.mp
    (hc.of_dvd_left (dvd_pow_self p he.ne'))
  have hpn2 : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have hnot : ¬ p ∣ 2*r := fun h => (hp.dvd_mul.mp h).elim hpn2 hpr
  convert sign_count (p^e) r (p^e) 1 (by simp) ?_ using 1
  intro v hv
  have div := offset_dvd (mem_filter.mp hv).2
  by_cases hvp : p ∣ v
  · have hn : ¬ p ∣ v+2*r := fun h => hnot (by simpa using Nat.dvd_sub h hvp)
    exact Or.inl (((hp.coprime_iff_not_dvd.mpr hn).pow_left e).dvd_of_dvd_mul_right div)
  · exact Or.inr (((hp.coprime_iff_not_dvd.mpr hvp).pow_left e).dvd_of_dvd_mul_left div)

theorem two_power_even {e r v : ℕ} (he : 0 < e) (hv : v ∈ roots (2^e) r) :
    2 ∣ v := by
  have h := Nat.dvd_trans (dvd_pow_self 2 he.ne') (offset_dvd (mem_filter.mp hv).2)
  rcases Nat.prime_two.dvd_mul.mp h with h | h
  · exact h
  · have h' : 2 ∣ 2*r := dvd_mul_right _ _
    simpa using Nat.dvd_sub h h'

theorem two_roots (r : ℕ) : (roots 2 r).card ≤ 1 := by
  rw [← card_singleton 0]
  apply card_le_card
  intro v hv
  have hvb := mem_range.mp (mem_filter.mp hv).1
  have h := two_power_even (e := 1) (by decide) (by simpa using hv)
  simp
  omega

theorem four_roots (r : ℕ) : (roots 4 r).card ≤ 2 := by
  have h := count_flat 2 2 0
  apply le_trans _ h
  apply card_le_card
  intro v hv
  have hh := two_power_even (e := 2) (by decide) (by simpa using hv)
  exact mem_filter.mpr ⟨(mem_filter.mp hv).1,by simpa using hh⟩

-- Divide the product of the even offset and twice the starting root plus the offset by four.
theorem two_power_roots (e r : ℕ) (he : 2 ≤ e) (hc : (2^e).Coprime r) :
    (roots (2^e) r).card ≤ 4 := by
  let d := 2^(e-2)
  have hq : 2^e = 4*d := by
    change 2^e = 4*2^(e-2)
    calc
      2^e = 2^(e-2+2) := by rw [show e-2+2=e by omega]
      _ = 4*2^(e-2) := by rw [pow_add]; ring
  have hr : ¬ 2 ∣ r := Nat.prime_two.coprime_iff_not_dvd.mp
    (hc.of_dvd_left (dvd_pow_self 2 (by omega)))
  convert sign_count (2^e) r (2*d) 2 (by rw [hq]; ring) ?_ using 1
  intro v hv
  obtain ⟨w,hw⟩ := two_power_even (by omega) hv
  have h := offset_dvd (mem_filter.mp hv).2
  rw [hq,hw,show (2*w)*(2*w+2*r) = 4*(w*(r+w)) by ring] at h
  have hd : d ∣ w*(r+w) := (Nat.mul_dvd_mul_iff_left (by decide)).mp h
  have aux (x : ℕ) (hx : ¬ 2 ∣ x) : d.Coprime x :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hx).pow_left _
  by_cases hw2 : 2 ∣ w
  · have hh : ¬ 2 ∣ r+w := fun h => hr (by simpa using Nat.dvd_sub h hw2)
    rw [hw]
    exact Or.inl (Nat.mul_dvd_mul_left 2 ((aux (r+w) hh).dvd_of_dvd_mul_right hd))
  · refine Or.inr ?_
    rw [hw, show 2*w+2*r = 2*(r+w) by ring]
    exact Nat.mul_dvd_mul_left 2 ((aux w hw2).dvd_of_dvd_mul_left hd)





def rudinIdx (j : ℕ) : ℕ :=
  if j % 2 = 0 then (3 * (j / 2) ^ 2 + j / 2) / 2
  else (3 * (j / 2) ^ 2 + 5 * (j / 2) + 2) / 2

def rudinRoot (j : ℕ) : ℕ :=
  if j % 2 = 0 then 6 * (j / 2) + 1 else 6 * (j / 2) + 5

lemma two_mul_rudinIdx_even (k : ℕ) : 2 * rudinIdx (2 * k) = 3 * k ^ 2 + k := by
  have hev : (2 * k) % 2 = 0 := by omega
  have hdiv : (2 * k) / 2 = k := by omega
  simp only [rudinIdx, if_pos hev, hdiv]
  rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have h1 : 3 * (t + t) ^ 2 + (t + t) = 2 * (6 * t ^ 2 + t) := by ring
    rw [h1]; omega
  · have h1 : 3 * (2 * t + 1) ^ 2 + (2 * t + 1) = 2 * (6 * t ^ 2 + 7 * t + 2) := by ring
    rw [h1]; omega

lemma two_mul_rudinIdx_odd (k : ℕ) : 2 * rudinIdx (2 * k + 1) = 3 * k ^ 2 + 5 * k + 2 := by
  have hodd : ¬ (2 * k + 1) % 2 = 0 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp only [rudinIdx, if_neg hodd, hdiv]
  rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have h1 : 3 * (t + t) ^ 2 + 5 * (t + t) + 2 = 2 * (6 * t ^ 2 + 5 * t + 1) := by ring
    rw [h1]; omega
  · have h1 : 3 * (2 * t + 1) ^ 2 + 5 * (2 * t + 1) + 2 = 2 * (6 * t ^ 2 + 11 * t + 5) := by ring
    rw [h1]; omega

lemma twentyfour_mul_rudinIdx_add_one (j : ℕ) :
    24 * rudinIdx j + 1 = rudinRoot j * rudinRoot j := by
  rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : k + k = 2 * k := by omega
    rw [h2k]
    have hidx := two_mul_rudinIdx_even k
    have hev : (2 * k) % 2 = 0 := by omega
    have hdiv : (2 * k) / 2 = k := by omega
    simp only [rudinRoot, if_pos hev, hdiv]
    nlinarith
  · have hidx := two_mul_rudinIdx_odd k
    have hodd : ¬ (2 * k + 1) % 2 = 0 := by omega
    have hdiv : (2 * k + 1) / 2 = k := by omega
    simp only [rudinRoot, if_neg hodd, hdiv]
    nlinarith

lemma rudinRoot_strictMono : StrictMono rudinRoot := by
  intro i j hij
  dsimp only [rudinRoot]
  split_ifs <;> omega

lemma rudinIdx_strictMono : StrictMono rudinIdx := by
  intro i j hij
  have hi := twentyfour_mul_rudinIdx_add_one i
  have hj := twentyfour_mul_rudinIdx_add_one j
  have hrt : rudinRoot i < rudinRoot j := rudinRoot_strictMono hij
  nlinarith

lemma rudinIdx_superadditive (i j : ℕ) :
    rudinIdx i + rudinIdx j ≤ rudinIdx (i + j) := by
  rcases Nat.even_or_odd i with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases Nat.even_or_odd j with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · have h1 : a + a = 2 * a := by omega
    have h2 : b + b = 2 * b := by omega
    have h3 : 2 * a + 2 * b = 2 * (a + b) := by omega
    rw [h1, h2, h3]
    have ha := two_mul_rudinIdx_even a
    have hb := two_mul_rudinIdx_even b
    have hab := two_mul_rudinIdx_even (a + b)
    nlinarith
  · have h1 : a + a = 2 * a := by omega
    have h3 : 2 * a + (2 * b + 1) = 2 * (a + b) + 1 := by omega
    rw [h1, h3]
    have ha := two_mul_rudinIdx_even a
    have hb := two_mul_rudinIdx_odd b
    have hab := two_mul_rudinIdx_odd (a + b)
    nlinarith
  · have h2 : b + b = 2 * b := by omega
    have h3 : 2 * a + 1 + 2 * b = 2 * (a + b) + 1 := by omega
    rw [h2, h3]
    have ha := two_mul_rudinIdx_odd a
    have hb := two_mul_rudinIdx_even b
    have hab := two_mul_rudinIdx_odd (a + b)
    nlinarith
  · have h3 : 2 * a + 1 + (2 * b + 1) = 2 * (a + b + 1) := by omega
    rw [h3]
    have ha := two_mul_rudinIdx_odd a
    have hb := two_mul_rudinIdx_odd b
    have hab := two_mul_rudinIdx_even (a + b + 1)
    nlinarith

lemma exists_rudinIdx_of_isSquare {m : ℕ} (hsq : IsSquare (24 * m + 1)) :
    ∃ j : ℕ, rudinIdx j = m := by
  obtain ⟨r, hr⟩ := hsq
  have hmod6 : r % 6 = 1 ∨ r % 6 = 5 := by
    have h1 : (r * r) % 6 = 1 := by omega
    have h2 : (r * r) % 6 = ((r % 6) * (r % 6)) % 6 := by
      rw [Nat.mul_mod]
    have hlt : r % 6 < 6 := Nat.mod_lt r (by decide)
    interval_cases h : r % 6 <;> omega
  rcases hmod6 with h1 | h5
  · refine ⟨2 * (r / 6), ?_⟩
    have hrt : rudinRoot (2 * (r / 6)) = r := by
      have hev : (2 * (r / 6)) % 2 = 0 := by omega
      have hdiv : (2 * (r / 6)) / 2 = r / 6 := by omega
      simp only [rudinRoot, if_pos hev, hdiv]
      omega
    have heq := twentyfour_mul_rudinIdx_add_one (2 * (r / 6))
    rw [hrt] at heq
    omega
  · refine ⟨2 * (r / 6) + 1, ?_⟩
    have hrt : rudinRoot (2 * (r / 6) + 1) = r := by
      have hodd : ¬ (2 * (r / 6) + 1) % 2 = 0 := by omega
      have hdiv : (2 * (r / 6) + 1) / 2 = r / 6 := by omega
      simp only [rudinRoot, if_neg hodd, hdiv]
      omega
    have heq := twentyfour_mul_rudinIdx_add_one (2 * (r / 6) + 1)
    rw [hrt] at heq
    omega

lemma Q_eq_card_filter (N q a : ℕ) :
    Q N q a = ((Finset.range N).filter (fun n => IsSquare (q * n + a))).card := by
  classical
  have hset : {n : ℕ | n < N ∧ IsSquare (q * n + a)} =
      ↑((Finset.range N).filter (fun n => IsSquare (q * n + a))) := by
    ext n
    simp
  rw [Q, hset, Set.ncard_coe_finset]

lemma Q_le_N (N q a : ℕ) : Q N q a ≤ N := by
  classical
  rw [Q_eq_card_filter]
  exact le_trans (Finset.card_filter_le _ _) (by simp)

lemma le_Q_24_1_of_rudinIdx_lt {N r : ℕ} (hr : 1 ≤ r) (hlt : rudinIdx (r - 1) < N) :
    r ≤ Q N 24 1 := by
  classical
  rw [Q_eq_card_filter]
  have hsub : (Finset.range r).image rudinIdx ⊆
      (Finset.range N).filter (fun n => IsSquare (24 * n + 1)) := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
    have hj_le : j ≤ r - 1 := by
      have := Finset.mem_range.mp hj
      omega
    have hidx_le : rudinIdx j ≤ rudinIdx (r - 1) := rudinIdx_strictMono.monotone hj_le
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    exact ⟨rudinRoot j, twentyfour_mul_rudinIdx_add_one j⟩
  calc r = (Finset.range r).card := (Finset.card_range r).symm
    _ = ((Finset.range r).image rudinIdx).card :=
        (Finset.card_image_of_injective _ rudinIdx_strictMono.injective).symm
    _ ≤ ((Finset.range N).filter (fun n => IsSquare (24 * n + 1))).card :=
        Finset.card_le_card hsub



lemma ridx_le_sq (t : ℕ) : rudinIdx t ≤ t * t := by
  rcases Nat.even_or_odd t with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk2 : t = 2 * k := by omega
    have h := two_mul_rudinIdx_even k
    have hle : 2 * rudinIdx t ≤ 2 * (t * t) := by
      rw [hk2, h]; nlinarith
    omega
  · have h := two_mul_rudinIdx_odd k
    have hle : 2 * rudinIdx t ≤ 2 * (t * t) := by
      rw [hk, h]; nlinarith
    omega

lemma two_mul_ridx_le_sq {t : ℕ} (ht : 4 ≤ t) : 2 * rudinIdx t ≤ t * t := by
  rcases Nat.even_or_odd t with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk2 : 2 ≤ k := by omega
    have hk2' : t = 2 * k := by omega
    rw [hk2', two_mul_rudinIdx_even k]
    nlinarith
  · have hk2 : 2 ≤ k := by omega
    rw [hk, two_mul_rudinIdx_odd k]
    nlinarith

lemma ridx_four_t_three (t : ℕ) :
    rudinIdx (4 * t + 3) = 6 * t * t + 11 * t + 5 := by
  have h := two_mul_rudinIdx_odd (2 * t + 1)
  have harg : 4 * t + 3 = 2 * (2 * t + 1) + 1 := by omega
  have h2 : 2 * rudinIdx (4 * t + 3) = 2 * (6 * t * t + 11 * t + 5) := by
    rw [harg, h]; ring
  omega

lemma ridx_two_t_plus_one_le {t : ℕ} (ht : 2 ≤ t) :
    rudinIdx (2 * t + 1) ≤ 3 * (t * t) := by
  have h := two_mul_rudinIdx_odd t
  have hle : 2 * rudinIdx (2 * t + 1) ≤ 2 * (3 * (t * t)) := by
    rw [h]; nlinarith
  omega

lemma odd_card_Icc_le (A B : ℕ) :
    (((Finset.Icc A B).filter (fun x => x % 2 = 1))).card ≤ (B - A) / 2 + 1 := by
  let T := Finset.range ((B - A) / 2 + 1)
  have hcardT : T.card = (B - A) / 2 + 1 := by simp [T]
  rw [← hcardT]
  refine Finset.card_le_card_of_injOn (fun x : ℕ => (x - A) / 2) ?_ ?_
  · intro x hx
    have hxA : A ≤ x := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1
    have hxB : x ≤ B := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2
    have hmemT : (x - A) / 2 ∈ T := by
      change (x - A) / 2 ∈ Finset.range ((B - A) / 2 + 1)
      rw [Finset.mem_range]
      have hsub : x - A ≤ B - A := by omega
      have hdiv : (x - A) / 2 ≤ (B - A) / 2 := Nat.div_le_div_right hsub
      omega
    exact Finset.mem_coe.mpr hmemT
  · intro x hx y hy heq
    have hxA : A ≤ x := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1
    have hyA : A ≤ y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).1
    have hxodd : x % 2 = 1 := (Finset.mem_filter.mp hx).2
    have hyodd : y % 2 = 1 := (Finset.mem_filter.mp hy).2
    dsimp only at heq
    have hxsplit := Nat.mod_add_div (x - A) 2
    have hysplit := Nat.mod_add_div (y - A) 2
    have hrem : (x - A) % 2 = (y - A) % 2 := by omega
    have hdiff : x - A = y - A := by rw [hrem, heq] at hxsplit; omega
    omega

-- Counting odd numbers in an interval of roots for q = 2, 4, 8 gave the same shape.
lemma odd_roots_bound (A B : ℕ) :
    (((Finset.Icc A B).filter (fun x => x % 2 = 1))).card ≤ (B - A) / 2 + 1 :=
  odd_card_Icc_le A B

-- Key interval bound: if S is a nonempty set of square roots with min A and max B,
-- all of one parity (odd), then its size is at most (B-A)/2 + 1.
lemma rooted_interval_odd_bound (A B : ℕ) :
    (((Finset.Icc A B).filter (fun x => x % 2 = 1))).card ≤ (B - A) / 2 + 1 :=
  odd_card_Icc_le A B

end Aux

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_RudinsConjecture_rudins_conjecture_strong_R3.H1 := by
  intro N q a hN hnt hpp
  rcases hnt with ⟨hq1, ha1, hcop, hne⟩
  rcases hpp with ⟨p, e, hp, he0, hqeq⟩
  have hpn : p.Prime := Nat.prime_iff.mpr hp
  have hqpos : 0 < q := by omega
  classical
  let S : Finset ℕ := (Finset.range N).filter (fun n => IsSquare (q * n + a))
  have hQS : Q N q a = S.card := Aux.Q_eq_card_filter N q a
  by_cases hS0 : S.card = 0
  · rw [hQS, hS0]
    exact Nat.zero_le _
  have hSpos : 0 < S.card := Nat.pos_of_ne_zero hS0
  let X : Finset ℕ := S.image (fun n => Nat.sqrt (q * n + a))
  have hXcard : X.card = S.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    dsimp only at hxy
    obtain ⟨rx, hrx⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨ry, hry⟩ := (Finset.mem_filter.mp hy).2
    have hx2 : Nat.sqrt (q * x + a) * Nat.sqrt (q * x + a) = q * x + a := by
      rw [hrx, Nat.sqrt_eq]
    have hy2 : Nat.sqrt (q * y + a) * Nat.sqrt (q * y + a) = q * y + a := by
      rw [hry, Nat.sqrt_eq]
    rw [hxy] at hx2
    have heq : q * x + a = q * y + a := hx2.symm.trans hy2
    have hqx : q * x = q * y := by omega
    exact Nat.eq_of_mul_eq_mul_left hqpos hqx
  have hXne : X.Nonempty := by
    rw [← Finset.card_pos, hXcard]
    exact hSpos
  let A : ℕ := X.min' hXne
  let B : ℕ := X.max' hXne
  have hA : A ∈ X := Finset.min'_mem X hXne
  have hB : B ∈ X := Finset.max'_mem X hXne
  have hX_Icc : X ⊆ Finset.Icc A B := fun x hx =>
    Finset.mem_Icc.mpr ⟨Finset.min'_le X x hx, Finset.le_max' X x hx⟩
  have hXspec : ∀ x ∈ X, ∃ n ∈ S, Nat.sqrt (q * n + a) = x ∧
      x * x = q * n + a ∧ n < N := by
    intro x hx
    obtain ⟨n, hnS, hxn⟩ := Finset.mem_image.mp hx
    obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hnS).2
    have hsq : Nat.sqrt (q * n + a) * Nat.sqrt (q * n + a) = q * n + a := by
      rw [hr, Nat.sqrt_eq]
    have hx2' : x * x = q * n + a := by rw [← hxn]; exact hsq
    exact ⟨n, hnS, hxn, hx2', Finset.mem_range.mp (Finset.mem_filter.mp hnS).1⟩
  obtain ⟨nA, hnAS, hAn, hA2, hnAN⟩ := hXspec A hA
  obtain ⟨nB, hnBS, hBn, hB2, hnBN⟩ := hXspec B hB
  have hAB : A ≤ B := Finset.min'_le X B hB
  have hAsq : a ≤ A * A := by omega
  have hBsq : B * B ≤ q * (N - 1) + a := by
    rw [hB2]
    have : nB ≤ N - 1 := by omega
    have := Nat.mul_le_mul_left q this
    omega
  let L : ℕ := B - A
  have hBL : B = A + L := by dsimp [L]; omega
  have hLsq : L * L ≤ q * (N - 1) := by
    have hcalc : B * B = A * A + 2 * A * L + L * L := by rw [hBL]; ring
    nlinarith
  have hcopA : q.Coprime A := by
    rw [Nat.Coprime]
    let d := Nat.gcd q A
    have hdq : d ∣ q := Nat.gcd_dvd_left q A
    have hdA : d ∣ A := Nat.gcd_dvd_right q A
    have hdA2 : d ∣ A * A := dvd_mul_of_dvd_left hdA A
    have hdqn : d ∣ q * nA := dvd_mul_of_dvd_left hdq nA
    have hle : q * nA ≤ A * A := by omega
    have hda : d ∣ a := by
      have hsub := Nat.dvd_sub hdA2 hdqn
      have heq : A * A - q * nA = a := by omega
      rwa [heq] at hsub
    have hdg : d ∣ Nat.gcd q a := Nat.dvd_gcd hdq hda
    have hgone : Nat.gcd q a = 1 := hcop
    rw [hgone] at hdg
    exact Nat.dvd_one.mp hdg
  have hXgeom : ∀ x ∈ X, A ≤ x ∧ x ≤ B ∧ x * x ≡ A * A [MOD q] := by
    intro x hx
    have hxi := hX_Icc hx
    refine ⟨(Finset.mem_Icc.mp hxi).1, (Finset.mem_Icc.mp hxi).2, ?_⟩
    obtain ⟨n, hnS, hxn, hx2, hnN⟩ := hXspec x hx
    have hxmod : x * x ≡ a [MOD q] := by
      rw [Nat.ModEq, hx2, Nat.mul_add_mod]
    have hAmod : A * A ≡ a [MOD q] := by
      rw [Nat.ModEq, hA2, Nat.mul_add_mod]
    exact hxmod.trans hAmod.symm
  have hfour_t : ∀ t : ℕ, 2 * t ≤ L → 4 * (t * t) ≤ q * (N - 1) := by
    intro t ht
    have h1 : (2 * t) * (2 * t) ≤ L * L := Nat.mul_le_mul (by omega) (by omega)
    have h2 : (2 * t) * (2 * t) = 4 * (t * t) := by ring
    rw [h2] at h1
    exact h1.trans hLsq
  have hq_t_sq : ∀ t : ℕ, q * t ≤ L → q * (t * t) ≤ N - 1 := by
    intro t ht
    have hqpos' : 0 < q := hqpos
    have h1 : q * (q * (t * t)) ≤ q * (N - 1) := by
      calc q * (q * (t * t)) = (q * t) * (q * t) := by ring
        _ ≤ L * L := Nat.mul_le_mul ht ht
        _ ≤ q * (N - 1) := hLsq
    exact Nat.le_of_mul_le_mul_left h1 hqpos'
  have hq_t_le : (B - A) / q * q ≤ L := by
    dsimp [L]
    simpa [mul_comm] using Nat.div_mul_le_self (B - A) q
  by_cases hspec : q = 2 ∨ q = 4 ∨ q = 8
  · have h2q : 2 ∣ q := by rcases hspec with rfl | rfl | rfl <;> decide
    have haodd : a % 2 = 1 := by
      have h2a : ¬ 2 ∣ a := by
        intro h2ad
        have hdvd : 2 ∣ Nat.gcd q a := Nat.dvd_gcd h2q h2ad
        have hgone : Nat.gcd q a = 1 := hcop
        rw [hgone] at hdvd
        omega
      rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
      · exact False.elim (h2a (Nat.dvd_of_mod_eq_zero h0))
      · exact h1
    have hoddX : ∀ x ∈ X, x % 2 = 1 := by
      intro x hx
      obtain ⟨n, hnS, hxn, hx2, hnN⟩ := hXspec x hx
      have hqeven : q % 2 = 0 := by rcases hspec with rfl | rfl | rfl <;> decide
      have hmod2 : (x * x) % 2 = 1 := by
        rw [hx2, Nat.add_mod, Nat.mul_mod, hqeven, haodd]
        norm_num
      rw [Nat.mul_mod] at hmod2
      rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
      · rw [h0] at hmod2; norm_num at hmod2
      · exact h1
    have hXsub : X ⊆ (Finset.Icc A B).filter (fun x => x % 2 = 1) := by
      intro x hx
      exact Finset.mem_filter.mpr ⟨hX_Icc hx, hoddX x hx⟩
    have hCbound : S.card ≤ (B - A) / 2 + 1 := by
      rw [← hXcard]
      exact (Finset.card_le_card hXsub).trans (Aux.odd_card_Icc_le A B)
    let t := (B - A) / 2
    have hCb : S.card ≤ t + 1 := hCbound
    have hridx : Aux.rudinIdx (S.card - 1) < N := by
      by_cases ht4 : t ≤ 3
      · have hle : S.card - 1 ≤ 3 := by omega
        have hm := Aux.rudinIdx_strictMono.monotone hle
        have h3 : Aux.rudinIdx 3 = 5 := by decide
        omega
      · have ht4' : 4 ≤ t := by omega
        have h2tL : 2 * t ≤ L := by
          dsimp [t, L]
          simpa [mul_comm] using Nat.div_mul_le_self (B - A) 2
        have h4t : 4 * (t * t) ≤ q * (N - 1) := hfour_t t h2tL
        have hle_t : S.card - 1 ≤ t := by omega
        have hmono : Aux.rudinIdx (S.card - 1) ≤ Aux.rudinIdx t :=
          Aux.rudinIdx_strictMono.monotone hle_t
        rcases hspec with hq2 | hq4 | hq8
        · rw [hq2] at h4t
          have hsq : t * t ≤ N - 1 := by omega
          have hr : Aux.rudinIdx t ≤ N - 1 := (Aux.ridx_le_sq t).trans hsq
          omega
        · rw [hq4] at h4t
          have hsq : t * t ≤ N - 1 := by omega
          have hr : Aux.rudinIdx t ≤ N - 1 := (Aux.ridx_le_sq t).trans hsq
          omega
        · rw [hq8] at h4t
          have hsq : t * t ≤ 2 * (N - 1) := by omega
          have hr2 : 2 * Aux.rudinIdx t ≤ 2 * (N - 1) :=
            (Aux.two_mul_ridx_le_sq ht4').trans hsq
          have hr : Aux.rudinIdx t ≤ N - 1 := by omega
          omega
    rw [hQS]
    exact Aux.le_Q_24_1_of_rudinIdx_lt (by omega : 1 ≤ S.card) hridx
  · have hp2d : p = 2 ∨ p ≠ 2 := by by_cases h : p = 2 <;> [left; right] <;> assumption
    rcases hp2d with hp2eq | hp2ne
    · -- p = 2, hence e >= 4 and q >= 16
      have hq2e : 2 ^ e = q := by rw [← hqeq, hp2eq]
      have he4 : 4 ≤ e := by
        by_contra hlt
        have hcases : e = 1 ∨ e = 2 ∨ e = 3 := by omega
        rcases hcases with he1 | he2 | he3
        · apply hspec; left
          have : q = 2 := by rw [← hqeq, hp2eq, he1]; norm_num
          exact this
        · apply hspec; right; left
          have : q = 4 := by rw [← hqeq, hp2eq, he2]; norm_num
          exact this
        · apply hspec; right; right
          have : q = 8 := by rw [← hqeq, hp2eq, he3]; norm_num
          exact this
      have hq16 : 16 ≤ q := by
        rw [← hq2e]
        have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) he4
        norm_num at hpow
        exact hpow
      have hcope : (2 ^ e).Coprime A := by rwa [hq2e]
      let U := Aux.roots q A
      let t := (B - A) / q
      let u := (B - A) % q
      have hper : X.card ≤ t * U.card + (U.filter (· ≤ u)).card :=
        Aux.period_card q A B hqpos X hXgeom
      have hUbound : U.card ≤ 4 := by
        dsimp [U]
        rw [← hq2e]
        exact Aux.two_power_roots e A (by omega) hcope
      have hfilt : (U.filter (· ≤ u)).card ≤ 4 := (Finset.card_filter_le _ _).trans hUbound
      have hmul : t * U.card ≤ 4 * t := by
        calc t * U.card ≤ t * 4 := Nat.mul_le_mul_left t hUbound
          _ = 4 * t := by ring
      have hCbound : S.card ≤ 4 * t + 4 := by
        rw [← hXcard]
        omega
      have hqtL : q * t ≤ L := by
        dsimp [t, L]
        simpa [mul_comm] using Nat.div_mul_le_self (B - A) q
      have hqtsq : q * (t * t) ≤ N - 1 := hq_t_sq t hqtL
      have hridx : Aux.rudinIdx (S.card - 1) < N := by
        by_cases ht0 : t = 0
        · have hle : S.card - 1 ≤ 3 := by omega
          have hm := Aux.rudinIdx_strictMono.monotone hle
          have h3 : Aux.rudinIdx 3 = 5 := by decide
          omega
        · by_cases ht1 : t = 1
          · by_cases hN23 : 23 ≤ N
            · have hle : S.card - 1 ≤ 7 := by omega
              have hm := Aux.rudinIdx_strictMono.monotone hle
              have h7 : Aux.rudinIdx 7 = 22 := by decide
              omega
            · have hqle : q ≤ N - 1 := by
                have hdm := Nat.div_add_mod (B - A) q
                have ht1' : (B - A) / q = 1 := by simpa [t] using ht1
                rw [ht1'] at hdm
                have hLq : L = q + u := by dsimp [L, u]; omega
                have hLge : q ≤ L := by omega
                have hsq : q * q ≤ L * L := Nat.mul_le_mul hLge hLge
                have h1 : q * q ≤ q * (N - 1) := hsq.trans hLsq
                exact Nat.le_of_mul_le_mul_left h1 hqpos
              have hq16eq : q = 16 := by
                have hqle21 : q ≤ 21 := by omega
                have he5 : e ≤ 4 := by
                  by_contra h
                  have h5 : 5 ≤ e := by omega
                  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) h5
                  rw [hq2e] at hpow
                  norm_num at hpow
                  omega
                have heq4 : e = 4 := by omega
                rw [← hq2e, heq4]; norm_num
              have hdm := Nat.div_add_mod (B - A) q
              have ht1' : (B - A) / q = 1 := by simpa [t] using ht1
              rw [ht1'] at hdm
              have hLq : L = q + u := by dsimp [L, u]; omega
              have hLsq336 : L * L ≤ 336 := by
                have := hLsq; rw [hq16eq] at this; omega
              have hLle18 : L ≤ 18 := by
                by_contra h
                have h19 : 19 ≤ L := by omega
                have hsq : 19 * 19 ≤ L * L := Nat.mul_le_mul h19 h19
                omega
              have hu2 : u ≤ 2 := by omega
              have hmin : (U.filter (· ≤ u)).card ≤ u + 1 := by
                have hsub : U.filter (· ≤ u) ⊆ Finset.range (u + 1) := by
                  intro z hz
                  rw [Finset.mem_filter] at hz
                  rw [Finset.mem_range]
                  omega
                exact (Finset.card_le_card hsub).trans_eq (Finset.card_range (u + 1))
              have hmul4 : t * U.card ≤ 4 := by
                rw [ht1]
                simpa using hUbound
              have hC7 : S.card ≤ 7 := by
                rw [← hXcard]
                omega
              have hle : S.card - 1 ≤ 6 := by omega
              have hm := Aux.rudinIdx_strictMono.monotone hle
              have h6 : Aux.rudinIdx 6 = 15 := by decide
              have hN17 : 17 ≤ N := by omega
              omega
          · have ht2 : 2 ≤ t := by omega
            have hle : S.card - 1 ≤ 4 * t + 3 := by omega
            have hmono : Aux.rudinIdx (S.card - 1) ≤ Aux.rudinIdx (4 * t + 3) :=
              Aux.rudinIdx_strictMono.monotone hle
            have hval : Aux.rudinIdx (4 * t + 3) = 6 * t * t + 11 * t + 5 :=
              Aux.ridx_four_t_three t
            have hpoly : 6 * t * t + 11 * t + 5 ≤ 16 * (t * t) := by nlinarith
            have h16 : 16 * (t * t) ≤ q * (t * t) := Nat.mul_le_mul_right (t * t) hq16
            have hstep : Aux.rudinIdx (4 * t + 3) ≤ N - 1 := by
              rw [hval]
              exact hpoly.trans (h16.trans hqtsq)
            exact lt_of_le_of_lt (hmono.trans hstep) (by omega)
      rw [hQS]
      exact Aux.le_Q_24_1_of_rudinIdx_lt (by omega : 1 ≤ S.card) hridx
    · -- odd prime power
      have hp3 : 3 ≤ p := by
        have := hpn.two_le
        omega
      have hq3 : 3 ≤ q := by
        rw [← hqeq]
        have hpow := Nat.pow_le_pow_right hpn.pos (show 1 ≤ e by omega)
        have hpow' : p ≤ p ^ e := by simpa using hpow
        simpa using le_trans hp3 hpow'
      have hcope : (p ^ e).Coprime A := by rwa [hqeq]
      let U := Aux.roots q A
      let t := (B - A) / q
      let u := (B - A) % q
      have hper : X.card ≤ t * U.card + (U.filter (· ≤ u)).card :=
        Aux.period_card q A B hqpos X hXgeom
      have hUbound : U.card ≤ 2 := by
        dsimp [U]
        rw [← hqeq]
        exact Aux.odd_power_roots p e A hpn hp2ne he0 hcope
      have hfilt : (U.filter (· ≤ u)).card ≤ 2 := (Finset.card_filter_le _ _).trans hUbound
      have hmul : t * U.card ≤ 2 * t := by
        calc t * U.card ≤ t * 2 := Nat.mul_le_mul_left t hUbound
          _ = 2 * t := by ring
      have hCbound : S.card ≤ 2 * t + 2 := by
        rw [← hXcard]
        omega
      have hqtL : q * t ≤ L := by
        dsimp [t, L]
        simpa [mul_comm] using Nat.div_mul_le_self (B - A) q
      have hqtsq : q * (t * t) ≤ N - 1 := hq_t_sq t hqtL
      have hridx : Aux.rudinIdx (S.card - 1) < N := by
        by_cases ht2 : t ≤ 1
        · have hle : S.card - 1 ≤ 2 * t + 1 := by omega
          have hle3 : S.card - 1 ≤ 3 := by omega
          have hm := Aux.rudinIdx_strictMono.monotone hle3
          have h3 : Aux.rudinIdx 3 = 5 := by decide
          omega
        · have ht2' : 2 ≤ t := by omega
          have hle : S.card - 1 ≤ 2 * t + 1 := by omega
          have hmono : Aux.rudinIdx (S.card - 1) ≤ Aux.rudinIdx (2 * t + 1) :=
            Aux.rudinIdx_strictMono.monotone hle
          have hpoly := Aux.ridx_two_t_plus_one_le ht2'
          have h3 : 3 * (t * t) ≤ q * (t * t) := Nat.mul_le_mul_right (t * t) hq3
          have hstep : Aux.rudinIdx (2 * t + 1) ≤ N - 1 :=
            hpoly.trans (h3.trans hqtsq)
          exact lt_of_le_of_lt (hmono.trans hstep) (by omega)
      rw [hQS]
      exact Aux.le_Q_24_1_of_rudinIdx_lt (by omega : 1 ≤ S.card) hridx
