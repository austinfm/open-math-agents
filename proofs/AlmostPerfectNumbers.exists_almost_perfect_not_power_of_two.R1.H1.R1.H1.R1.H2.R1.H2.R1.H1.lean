import OMAReductions.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1_H1_R1_H2_R1_H2_R1
-- Parts of this file are adapted from proofs/AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two.R1.H1.R1.H1.R1.H2.R1.H1.lean
-- by @Qwert-ly: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two.R1.H1.R1.H1.R1.H2.R1.H1.lean

/-!
Sort the 2k events p and p^(e p) of an odd square m.  For the partial
normalized divisor product with factors 1, p/(p-1) and sigma(p^e)/p^e,
the numerator A is odd, its denominator B is bounded by the event product
D i, and telescoping the factorwise error gives |A/B - sigma(m)/m| <= k 2^k/x.
-/

open scoped ArithmeticFunction.sigma

namespace Aux

lemma exp_two_even {m p : ℕ} (hs : IsSquare m) (hp : p ∈ m.primeFactors) :
    2 ≤ m.factorization p ∧ Even (m.factorization p) := by
  have h := Nat.mem_primeFactors.mp hp
  have hpP : p.Prime := h.1
  have hdvd : p ∣ m := h.2.1
  have hm0 : m ≠ 0 := h.2.2
  have hpos : 0 < m.factorization p := hpP.factorization_pos_of_dvd hm0 hdvd
  obtain ⟨t, ht⟩ := hs
  have ht0 : t ≠ 0 := by
    intro hz
    exact hm0 (by rw [ht, hz, zero_mul])
  have he : m.factorization p = t.factorization p + t.factorization p := by
    rw [ht, Nat.factorization_mul ht0 ht0, Finsupp.add_apply]
  exact ⟨by omega, ⟨t.factorization p, he⟩⟩

lemma prime_odd_of_mem {m p : ℕ} (ho : Odd m) (hp : p ∈ m.primeFactors) :
    Odd p := by
  have h := Nat.mem_primeFactors.mp hp
  have hpP : p.Prime := h.1
  have hdvd : p ∣ m := h.2.1
  have hp2 : p ≠ 2 := by
    intro hpeq
    subst p
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hdvd)
  exact hpP.odd_of_ne_two hp2

lemma odd_sigma_prime_pow {p e : ℕ} (hp : p.Prime) (hpodd : Odd p) (he : Even e) :
    Odd (σ 1 (p ^ e)) := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  rw [Finset.odd_sum_iff_odd_card_odd]
  have hfilter :
      Finset.filter (fun i : ℕ => Odd (p ^ i)) (Finset.range (e + 1)) =
        Finset.range (e + 1) := by
    apply Finset.filter_true_of_mem
    intro i _
    exact hpodd.pow
  rw [hfilter, Finset.card_range]
  obtain ⟨t, ht⟩ := he
  exact ⟨t, by omega⟩

lemma odd_prod {α : Type*} (s : Finset α) (f : α → ℕ)
    (h : ∀ a ∈ s, Odd (f a)) : Odd (∏ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih (fun b hb => h b (Finset.mem_insert_of_mem hb)))

def af (p e x : ℕ) : ℕ :=
  if x ≤ p then 1 else if x ≤ p ^ e then p else σ 1 (p ^ e)

def bf (p e x : ℕ) : ℕ :=
  if x ≤ p then 1 else if x ≤ p ^ e then p - 1 else p ^ e

def rf (p e : ℕ) : ℚ := (σ 1 (p ^ e) : ℚ) / (p : ℚ) ^ e

def qf (p e x : ℕ) : ℚ := (af p e x : ℚ) / (bf p e x : ℚ)

lemma af_odd {p e x : ℕ} (hp : p.Prime) (hpodd : Odd p) (he : Even e) :
    Odd (af p e x) := by
  simp only [af]
  by_cases h1 : x ≤ p
  · simp [h1]
  · by_cases h2 : x ≤ p ^ e
    · simp only [if_neg h1, if_pos h2]; exact hpodd
    · simp only [if_neg h1, if_neg h2]; exact odd_sigma_prime_pow hp hpodd he

lemma ratio_mul {p e : ℕ} (hp : p.Prime) :
    ((p : ℚ) - 1) * (σ 1 (p ^ e) : ℚ) = (p : ℚ) * (p : ℚ) ^ e - 1 := by
  have hcast : (σ 1 (p ^ e) : ℚ) = ∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
    push_cast
    rfl
  rw [hcast]
  have h := geom_sum_mul (p : ℚ) (e + 1)
  have h2 : ((∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i) * ((p : ℚ) - 1)) =
      (p : ℚ) ^ (e + 1) - 1 := h
  calc
    ((p : ℚ) - 1) * (∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i)
        = (∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i) * ((p : ℚ) - 1) := by ring
    _ = (p : ℚ) ^ (e + 1) - 1 := h2
    _ = (p : ℚ) * (p : ℚ) ^ e - 1 := by rw [pow_succ']

lemma ratio_eq {p e : ℕ} (hp : p.Prime) :
    rf p e = (p : ℚ) / ((p : ℚ) - 1) - 1 / (((p : ℚ) - 1) * (p : ℚ) ^ e) := by
  have hmul := ratio_mul (p := p) (e := e) hp
  have hp0 : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.pos
  have hpe : (0 : ℚ) < (p : ℚ) ^ e := pow_pos hp0 e
  have hden : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
    linarith
  unfold rf
  field_simp [hden.ne', hpe.ne']
  linarith only [hmul]

lemma sigma_pow_ge {p e : ℕ} (hp : p.Prime) :
    p ^ e ≤ σ 1 (p ^ e) := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  exact Finset.single_le_sum (f := fun i => p ^ i)
    (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self e))

lemma factor_bounds {p e x : ℕ} (hp : p.Prime) (he2 : 2 ≤ e) (he : Even e)
    (hx : 0 < x) :
    0 < bf p e x ∧ (0 : ℚ) ≤ qf p e x ∧ qf p e x ≤ 2 ∧
    (0 : ℚ) ≤ rf p e ∧ rf p e ≤ 2 ∧ |qf p e x - rf p e| ≤ 2 / (x : ℚ) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp0 : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.pos
  have hpe : (0 : ℚ) < (p : ℚ) ^ e := pow_pos hp0 e
  have hp2q : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp2
  have hden : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have hxq : (0 : ℚ) < (x : ℚ) := by exact_mod_cast hx
  have hr_eq := ratio_eq (p := p) (e := e) hp
  have hr_nonneg : (0 : ℚ) ≤ rf p e := by
    unfold rf
    exact div_nonneg (Nat.cast_nonneg _) hpe.le
  have hr_le2 : rf p e ≤ 2 := by
    rw [hr_eq]
    have hcap : (p : ℚ) / ((p : ℚ) - 1) ≤ 2 := by
      rw [div_le_iff₀ hden]
      linarith
    have hterm : 0 ≤ 1 / (((p : ℚ) - 1) * (p : ℚ) ^ e) := by
      exact one_div_nonneg.mpr (mul_pos hden hpe).le
    linarith
  have hr_ge1 : (1 : ℚ) ≤ rf p e := by
    unfold rf
    rw [le_div_iff₀ hpe]
    have h := sigma_pow_ge (p := p) (e := e) hp
    have hq : ((p ^ e : ℕ) : ℚ) ≤ (σ 1 (p ^ e) : ℚ) := by exact_mod_cast h
    norm_num at hq
    simpa using hq
  have hpe_ge_p : p ≤ p ^ e := by
    have h := Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ e)
    simpa using h
  have hbase : 0 < bf p e x ∧ (0 : ℚ) ≤ qf p e x ∧ qf p e x ≤ 2 ∧
      |qf p e x - rf p e| ≤ 2 / (x : ℚ) := by
    by_cases h1 : x ≤ p
    · simp only [bf, qf, af, if_pos h1]
      refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
      have hq1 : ((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ) = 1 := by norm_num
      rw [hq1]
      have hle : rf p e - 1 ≤ 1 / ((p : ℚ) - 1) := by
        rw [hr_eq]
        have hterm : 0 ≤ 1 / (((p : ℚ) - 1) * (p : ℚ) ^ e) := by
          exact one_div_nonneg.mpr (mul_pos hden hpe).le
        have hcalc : (p : ℚ) / ((p : ℚ) - 1) - 1 = 1 / ((p : ℚ) - 1) := by
          field_simp [hden.ne']; ring
        linarith
      have hxle : (x : ℚ) ≤ (p : ℚ) := by exact_mod_cast h1
      have hbound : 1 / ((p : ℚ) - 1) ≤ 2 / (x : ℚ) := by
        rw [div_le_div_iff₀ hden hxq]
        linarith
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hpx : p < x := Nat.lt_of_not_ge h1
      by_cases h2 : x ≤ p ^ e
      · simp only [bf, qf, af, if_neg h1, if_pos h2]
        have hbd : 0 < p - 1 := by omega
        have hbval : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
          have : 1 ≤ p := by omega
          rw [Nat.cast_sub this]; norm_num
        refine ⟨by exact_mod_cast hbd, ?_, ?_, ?_⟩
        · rw [hbval]
          exact div_nonneg (by positivity) hden.le
        · rw [hbval]
          rw [div_le_iff₀ hden]
          linarith
        · rw [hbval]
          have hdiffeq : (p : ℚ) / ((p : ℚ) - 1) - rf p e =
              1 / (((p : ℚ) - 1) * (p : ℚ) ^ e) := by
            rw [hr_eq]; ring
          have hnonneg : 0 ≤ (p : ℚ) / ((p : ℚ) - 1) - rf p e := by
            rw [hdiffeq]
            exact one_div_nonneg.mpr (mul_pos hden hpe).le
          rw [abs_of_nonneg hnonneg, hdiffeq]
          have hxle : (x : ℚ) ≤ (p : ℚ) ^ e := by exact_mod_cast h2
          have hdenx : (x : ℚ) ≤ ((p : ℚ) - 1) * (p : ℚ) ^ e := by
            have : (1 : ℚ) ≤ (p : ℚ) - 1 := by linarith
            nlinarith [mul_pos hden hpe]
          rw [div_le_div_iff₀ (mul_pos hden hpe) hxq]
          linarith
      · have h3 : p ^ e < x := Nat.lt_of_not_ge h2
        simp only [bf, qf, af, if_neg h1, if_neg h2, Nat.cast_pow]
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact_mod_cast hpe
        · exact div_nonneg (Nat.cast_nonneg _) hpe.le
        · simpa [rf] using hr_le2
        · have hrfl : (σ 1 (p ^ e) : ℚ) / (p : ℚ) ^ e = rf p e := rfl
          rw [hrfl, sub_self, abs_zero]
          positivity
  exact ⟨hbase.1, hbase.2.1, hbase.2.2.1, hr_nonneg, hr_le2, hbase.2.2.2⟩

lemma mem_take_iff_lt_of_sorted {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    (hnodup : L.Nodup) {i : ℕ} (hi : i < L.length) (y : ℕ) :
    y ∈ L.take i ↔ y ∈ L ∧ y < L[i]'hi := by
  constructor
  · intro hy
    obtain ⟨j, hjlt, hjeq⟩ := List.mem_iff_getElem.mp hy
    have hj_i : j < i := by
      rw [List.length_take] at hjlt
      omega
    have hj_len : j < L.length := by omega
    have hyget : L[j]'hj_len = y := by
      rw [← List.getElem_take (xs := L) (i := j) (j := i) (h := hjlt)]
      exact hjeq
    refine ⟨?_, ?_⟩
    · rw [← hyget]; exact List.getElem_mem hj_len
    · have hle : L[j]'hj_len ≤ L[i]'hi := by
        have hfin : (⟨j, hj_len⟩ : Fin L.length) < ⟨i, hi⟩ := by
          simp [Fin.lt_def]; omega
        exact hsort.rel_get_of_lt hfin
      have hne : L[j]'hj_len ≠ L[i]'hi := by
        intro hEq
        have hji : j = i := (hnodup.getElem_inj_iff).mp (by simpa using hEq)
        omega
      have hlt : L[j]'hj_len < L[i]'hi := lt_of_le_of_ne hle hne
      simpa [hyget] using hlt
  · intro hy
    obtain ⟨hyL, hylt⟩ := hy
    obtain ⟨j, hjlen, hjeq⟩ := List.mem_iff_getElem.mp hyL
    have hji : j < i := by
      by_contra hnot
      have hle : i ≤ j := by omega
      rcases eq_or_lt_of_le hle with h | hlt
      · subst j; rw [hjeq] at hylt; exact lt_irrefl _ hylt
      · have hfin : (⟨i, hi⟩ : Fin L.length) < ⟨j, hjlen⟩ := by
          simp [Fin.lt_def]; omega
        have hle' : L[i]'hi ≤ L[j]'hjlen := hsort.rel_get_of_lt hfin
        rw [hjeq] at hle'
        omega
    apply List.mem_iff_getElem.mpr
    refine ⟨j, ?_, ?_⟩
    · rw [List.length_take]; omega
    · rw [List.getElem_take]; exact hjeq

lemma bf_le_event {p e x : ℕ} (hp : p.Prime) (he1 : 1 ≤ e) :
    bf p e x ≤ (if p < x then p else 1) * (if p ^ e < x then p ^ e else 1) := by
  have hpe_ge_p : p ≤ p ^ e := by
    have := Nat.pow_le_pow_right hp.pos he1
    simpa using this
  by_cases h1 : x ≤ p
  · have hpx : ¬ p < x := by omega
    have hpex : ¬ p ^ e < x := by omega
    simp [bf, h1, hpx, hpex]
  · have hpx : p < x := Nat.lt_of_not_ge h1
    by_cases h2 : x ≤ p ^ e
    · have hpex : ¬ p ^ e < x := by omega
      simp [bf, h1, h2, hpx, hpex]
    · have hpex : p ^ e < x := Nat.lt_of_not_ge h2
      simp [bf, h1, h2, hpx, hpex]
      calc
        p ^ e = 1 * p ^ e := (one_mul _).symm
        _ ≤ p * p ^ e := Nat.mul_le_mul_right _ hp.one_le

lemma abs_prod_bound_aux {ι : Type*} (S : Finset ι) :
    ∀ (a b : ι → ℚ) (eps : ℚ), 0 ≤ eps →
      (∀ p ∈ S, |a p - b p| ≤ eps) →
      (∀ p ∈ S, 0 ≤ a p) → (∀ p ∈ S, a p ≤ 2) →
      (∀ p ∈ S, 0 ≤ b p) → (∀ p ∈ S, b p ≤ 2) →
      |(∏ p ∈ S, a p) - (∏ p ∈ S, b p)| ≤
        (S.card : ℚ) * eps * 2 ^ (S.card - 1) := by
  classical
  have hprod_abs_le : ∀ (T : Finset ι) (f : ι → ℚ), (∀ p ∈ T, 0 ≤ f p) →
      (∀ p ∈ T, f p ≤ 2) → |∏ p ∈ T, f p| ≤ 2 ^ T.card := by
    intro T f h0 h2
    rw [abs_of_nonneg (Finset.prod_nonneg h0)]
    calc
      ∏ p ∈ T, f p ≤ ∏ _p ∈ T, (2 : ℚ) :=
        Finset.prod_le_prod h0 (fun p hp => h2 p hp)
      _ = 2 ^ T.card := by simp
  induction S using Finset.induction_on with
  | empty =>
    intro a b eps heps _ _ _ _ _
    simp
  | insert p T hpnot ih =>
    intro a b eps heps hdiff ha0 ha2 hb0 hb2
    have hdiffT : ∀ q ∈ T, |a q - b q| ≤ eps :=
      fun q hq => hdiff q (Finset.mem_insert_of_mem hq)
    have ha0T : ∀ q ∈ T, 0 ≤ a q := fun q hq => ha0 q (Finset.mem_insert_of_mem hq)
    have ha2T : ∀ q ∈ T, a q ≤ 2 := fun q hq => ha2 q (Finset.mem_insert_of_mem hq)
    have hb0T : ∀ q ∈ T, 0 ≤ b q := fun q hq => hb0 q (Finset.mem_insert_of_mem hq)
    have hb2T : ∀ q ∈ T, b q ≤ 2 := fun q hq => hb2 q (Finset.mem_insert_of_mem hq)
    have hT := ih a b eps heps hdiffT ha0T ha2T hb0T hb2T
    have hpTmem := Finset.mem_insert_self p T
    have hap0 : 0 ≤ a p := ha0 p hpTmem
    have hap2 : a p ≤ 2 := ha2 p hpTmem
    have hbp0 : 0 ≤ b p := hb0 p hpTmem
    have hbp2 : b p ≤ 2 := hb2 p hpTmem
    have hdiffp : |a p - b p| ≤ eps := hdiff p hpTmem
    have hBabs : |∏ q ∈ T, b q| ≤ 2 ^ T.card :=
      hprod_abs_le T b hb0T hb2T
    have hapabs : |a p| ≤ 2 := by
      rw [abs_of_nonneg hap0]; exact hap2
    rw [Finset.prod_insert hpnot, Finset.prod_insert hpnot]
    have hsplit : a p * (∏ q ∈ T, a q) - b p * (∏ q ∈ T, b q) =
        a p * ((∏ q ∈ T, a q) - (∏ q ∈ T, b q)) +
          (a p - b p) * (∏ q ∈ T, b q) := by ring
    rw [hsplit]
    have hterm1 : |a p * ((∏ q ∈ T, a q) - (∏ q ∈ T, b q))| ≤
        2 * ((T.card : ℚ) * eps * 2 ^ (T.card - 1)) := by
      rw [abs_mul]
      calc
        |a p| * |(∏ q ∈ T, a q) - (∏ q ∈ T, b q)|
            ≤ 2 * |(∏ q ∈ T, a q) - (∏ q ∈ T, b q)| :=
              mul_le_mul_of_nonneg_right hapabs (abs_nonneg _)
        _ ≤ 2 * ((T.card : ℚ) * eps * 2 ^ (T.card - 1)) :=
              mul_le_mul_of_nonneg_left hT (by norm_num)
    have hterm2 : |(a p - b p) * (∏ q ∈ T, b q)| ≤ eps * 2 ^ T.card := by
      rw [abs_mul]
      exact mul_le_mul hdiffp hBabs (abs_nonneg _) heps
    have hsum_le : |a p * ((∏ q ∈ T, a q) - (∏ q ∈ T, b q)) +
          (a p - b p) * (∏ q ∈ T, b q)| ≤
        2 * ((T.card : ℚ) * eps * 2 ^ (T.card - 1)) + eps * 2 ^ T.card := by
      exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
    have hcard : (insert p T).card = T.card + 1 :=
      Finset.card_insert_of_notMem hpnot
    rw [hcard]
    have hgoal : (((T.card + 1 : ℕ) : ℚ)) * eps * 2 ^ (T.card + 1 - 1) =
        (T.card : ℚ) * eps * 2 ^ T.card + eps * 2 ^ T.card := by
      rw [Nat.add_sub_cancel]
      push_cast
      ring
    rw [hgoal]
    calc
      _ ≤ 2 * ((T.card : ℚ) * eps * 2 ^ (T.card - 1)) + eps * 2 ^ T.card := hsum_le
      _ ≤ (T.card : ℚ) * eps * 2 ^ T.card + eps * 2 ^ T.card := by
        rcases Nat.eq_zero_or_pos T.card with hz | hpos
        · rw [hz]; simp
        · have hpow : (2 : ℚ) * 2 ^ (T.card - 1) = 2 ^ T.card := by
            have hh := pow_succ (2 : ℚ) (T.card - 1)
            rw [Nat.sub_add_cancel hpos] at hh
            rw [hh]; ring
          have hmain : 2 * ((T.card : ℚ) * eps * 2 ^ (T.card - 1)) =
              (T.card : ℚ) * eps * 2 ^ T.card := by
            rw [← hpow]; ring
          linarith [hmain.le, hmain.ge]

end Aux

theorem OMA.solution :
    OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro m ho hm hs
  dsimp only
  classical
  let S : Finset ℕ := m.primeFactors
  let e : ℕ → ℕ := fun p => m.factorization p
  let k : ℕ := S.card
  let K : ℕ := k * 2 ^ k
  let g : ℕ → ℕ := fun p => p ^ e p
  let E : Finset ℕ := S ∪ S.image g
  let L : List ℕ := E.sort (· ≤ ·)
  let D : ℕ → ℕ := fun i => (L.take i).prod
  have hm0 : m ≠ 0 := by omega
  have hmpos : 0 < m := by omega
  have hexp : ∀ p ∈ S, 2 ≤ e p ∧ Even (e p) := by
    intro p hp
    exact Aux.exp_two_even hs (by simpa [S] using hp)
  have hoddp : ∀ p ∈ S, Odd p := by
    intro p hp
    exact Aux.prime_odd_of_mem ho (by simpa [S] using hp)
  have hprime : ∀ p ∈ S, p.Prime := by
    intro p hp
    exact Nat.prime_of_mem_primeFactors (by simpa [S] using hp)
  have hmprod : m = ∏ p ∈ S, p ^ e p := by
    have h := Nat.prod_primeFactors_pow_factorization hm0
    simpa [S, e] using h
  have hpe_dvd : ∀ p ∈ S, p ^ e p ∣ m := by
    intro p hp
    rw [hmprod]
    exact Finset.dvd_prod_of_mem (f := fun q => q ^ e q) hp
  have hdisj : Disjoint S (S.image g) := by
    rw [Finset.disjoint_left]
    intro q hq hqim
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hqim
    have hqprime : (p ^ e p).Prime := Nat.prime_of_mem_primeFactors (by simpa [S] using hq)
    exact (Nat.Prime.not_prime_pow (x := p) (n := e p) (hexp p hp).1) hqprime
  have hinj : Set.InjOn g (S : Set ℕ) := by
    intro p hp q hq heq
    have hpS : p ∈ S := by simpa using hp
    have hqS : q ∈ S := by simpa using hq
    have hpP : p.Prime := hprime p hpS
    have hqP : q.Prime := hprime q hqS
    have hne_p : e p ≠ 0 := by have := (hexp p hpS).1; omega
    have hne_q : e q ≠ 0 := by have := (hexp q hqS).1; omega
    have hpow : p ^ e p = q ^ e q := by simpa [g] using heq
    exact (Nat.Prime.pow_inj' hpP hqP hne_p hne_q hpow).1
  have hcardE : E.card = 2 * k := by
    dsimp [E, k]
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj]
    omega
  have hLlen : L.length = 2 * k := by
    dsimp [L]
    rw [Finset.length_sort]
    exact hcardE
  have hsort : L.Pairwise (· ≤ ·) := by
    simpa [L] using Finset.pairwise_sort E (· ≤ ·)
  have hnodup : L.Nodup := by
    simpa [L] using Finset.sort_nodup E (· ≤ ·)
  have hLmem : ∀ y : ℕ, y ∈ L ↔ y ∈ E := by
    intro y
    simpa [L] using (Finset.mem_sort (s := E) (r := (· ≤ ·)) (a := y))
  have hD0 : D 0 = 1 := by simp [D]
  have hEprod : E.prod id = (∏ p ∈ S, p) * m := by
    dsimp [E]
    rw [Finset.prod_union hdisj, Finset.prod_image hinj]
    simp only [id_eq, g]
    rw [← hmprod]
  have hrad : 1 ≤ ∏ p ∈ S, p := by
    have hpos : 0 < ∏ p ∈ S, p := Finset.prod_pos (fun p hp => (hprime p hp).pos)
    omega
  have hLprod : L.prod = E.prod id := by
    have hto : L.toFinset = E := by
      simpa [L] using (Finset.sort_toFinset (s := E) (r := (· ≤ ·)))
    have h := List.prod_toFinset (f := id) hnodup
    simp only [List.map_id] at h
    rw [hto] at h
    exact h.symm
  have hDend : m ≤ D (2 * k) := by
    have htake : L.take (2 * k) = L := by
      rw [List.take_eq_self_iff]
      omega
    have hDval : D (2 * k) = L.prod := by
      dsimp [D]
      rw [htake]
    rw [hDval, hLprod, hEprod]
    calc
      m = 1 * m := (one_mul m).symm
      _ ≤ (∏ p ∈ S, p) * m := Nat.mul_le_mul_right m hrad
  have hkpos : 0 < S.card := by
    have hne1 : m ≠ 1 := by omega
    obtain ⟨p, hpP, hpd⟩ := Nat.exists_prime_and_dvd hne1
    have hpS : p ∈ S := by
      dsimp [S]
      exact Nat.mem_primeFactors.mpr ⟨hpP, hpd, hm0⟩
    exact Finset.card_pos.mpr ⟨p, hpS⟩
  refine ⟨D, hD0, hDend, ?_⟩
  intro i hi
  change i < 2 * k at hi
  have hiL : i < L.length := by omega
  let x : ℕ := L[i]'hiL
  have hxmemE : x ∈ E := (hLmem x).mp (List.getElem_mem hiL)
  have hxpos : 0 < x := by
    dsimp [E] at hxmemE
    rcases Finset.mem_union.mp hxmemE with hxS | hxG
    · exact (hprime x hxS).pos
    · obtain ⟨p, hp, hpx⟩ := Finset.mem_image.mp hxG
      have hxg : x = p ^ e p := by rw [← hpx]
      rw [hxg]
      exact pow_pos (hprime p hp).pos _
  have hxle : x ≤ m := by
    dsimp [E] at hxmemE
    rcases Finset.mem_union.mp hxmemE with hxS | hxG
    · have hd := (Nat.mem_primeFactors.mp (by simpa [S] using hxS)).2.1
      exact Nat.le_of_dvd hmpos hd
    · obtain ⟨p, hp, hpx⟩ := Finset.mem_image.mp hxG
      have hxg : x = p ^ e p := by rw [← hpx]
      rw [hxg]
      exact Nat.le_of_dvd hmpos (hpe_dvd p hp)
  have hDstep : D (i + 1) = x * D i := by
    dsimp [D, x]
    rw [List.prod_take_succ L i hiL]
    exact Nat.mul_comm _ _
  let A : ℕ := ∏ p ∈ S, Aux.af p (e p) x
  let B : ℕ := ∏ p ∈ S, Aux.bf p (e p) x
  have htake_set : (L.take i).toFinset = E.filter (fun y => y < x) := by
    ext y
    rw [List.mem_toFinset, Finset.mem_filter]
    have h := Aux.mem_take_iff_lt_of_sorted hsort hnodup hiL y
    constructor
    · intro hy
      obtain ⟨hyL, hylt⟩ := h.mp hy
      exact ⟨(hLmem y).mp hyL, hylt⟩
    · intro hy
      exact h.mpr ⟨(hLmem y).mpr hy.1, hy.2⟩
  have hDdec : (L.take i).prod =
      ∏ p ∈ S, ((if p < x then p else 1) * (if p ^ e p < x then p ^ e p else 1)) := by
    have hprod_finset : (L.take i).prod = (E.filter (fun y => y < x)).prod id := by
      have htake_nd : (L.take i).Nodup := List.Nodup.sublist (List.take_sublist i L) hnodup
      have h := List.prod_toFinset (f := id) htake_nd
      simp only [List.map_id] at h
      rw [← htake_set]
      exact h.symm
    have hdisj_filt : Disjoint (S.filter (fun y => y < x))
        ((S.image g).filter (fun y => y < x)) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      exact (Finset.disjoint_left.mp hdisj) (Finset.mem_filter.mp ha).1
        (Finset.mem_filter.mp hb).1
    have hEfilt : E.filter (fun y => y < x) =
        (S.filter (fun y => y < x)) ∪ ((S.image g).filter (fun y => y < x)) := by
      dsimp [E]
      rw [Finset.filter_union]
    have hSprod : (S.filter (fun y => y < x)).prod id =
        ∏ p ∈ S, if p < x then p else 1 := by
      rw [Finset.prod_filter]
      rfl
    have hGprod : ((S.image g).filter (fun y => y < x)).prod id =
        ∏ p ∈ S, if g p < x then g p else 1 := by
      rw [Finset.filter_image]
      rw [Finset.prod_image]
      · rw [Finset.prod_filter]
        rfl
      · intro a ha b hb hEq
        exact hinj (by simpa using (Finset.mem_filter.mp ha).1)
          (by simpa using (Finset.mem_filter.mp hb).1) hEq
    rw [hprod_finset, hEfilt, Finset.prod_union hdisj_filt, hSprod, hGprod]
    rw [← Finset.prod_mul_distrib]
  have hBleD : B ≤ D i := by
    dsimp [B, D]
    rw [hDdec]
    apply Finset.prod_le_prod (fun p hp => Nat.zero_le _)
    intro p hp
    have he1 : 1 ≤ e p := by have := (hexp p hp).1; omega
    exact Aux.bf_le_event (hprime p hp) he1
  have hAodd : A % 2 = 1 := by
    have hodd : Odd A := by
      dsimp [A]
      apply Aux.odd_prod
      intro p hp
      exact Aux.af_odd (hprime p hp) (hoddp p hp) (hexp p hp).2
    exact Nat.odd_iff.mp hodd
  have hBpos : 0 < B := by
    dsimp [B]
    apply Finset.prod_pos
    intro p hp
    exact (Aux.factor_bounds (hprime p hp) (hexp p hp).1 (hexp p hp).2 hxpos).1
  have hxq : (0 : ℚ) < (x : ℚ) := by exact_mod_cast hxpos
  have hAcast : (A : ℚ) = ∏ p ∈ S, (Aux.af p (e p) x : ℚ) := by
    dsimp [A]
    exact Nat.cast_prod (fun p => Aux.af p (e p) x) S
  have hBcast : (B : ℚ) = ∏ p ∈ S, (Aux.bf p (e p) x : ℚ) := by
    dsimp [B]
    exact Nat.cast_prod (fun p => Aux.bf p (e p) x) S
  have hratio_AB : (A : ℚ) / (B : ℚ) = ∏ p ∈ S, Aux.qf p (e p) x := by
    rw [hAcast, hBcast]
    exact (Finset.prod_div_distrib (fun p => (Aux.af p (e p) x : ℚ))
      (fun p => (Aux.bf p (e p) x : ℚ))).symm
  have hsig_eq : σ 1 m = ∏ p ∈ S, σ 1 (p ^ e p) := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors hm0]
    apply Finset.prod_congr rfl
    intro p hp
    exact (ArithmeticFunction.sigma_one_apply_prime_pow (hprime p hp)).symm
  have hsigma_ratio : (σ 1 m : ℚ) / (m : ℚ) = ∏ p ∈ S, Aux.rf p (e p) := by
    have hsigcast : (σ 1 m : ℚ) = ∏ p ∈ S, (σ 1 (p ^ e p) : ℚ) := by
      rw [hsig_eq]
      exact Nat.cast_prod (fun p => σ 1 (p ^ e p)) S
    have hmcast : (m : ℚ) = ∏ p ∈ S, (p : ℚ) ^ e p := by
      rw [hmprod]
      rw [Nat.cast_prod]
      simp only [Nat.cast_pow]
    rw [hsigcast, hmcast]
    exact (Finset.prod_div_distrib (fun p => (σ 1 (p ^ e p) : ℚ))
      (fun p => (p : ℚ) ^ e p)).symm
  have hdiff_p : ∀ p ∈ S, |Aux.qf p (e p) x - Aux.rf p (e p)| ≤ 2 / (x : ℚ) := by
    intro p hp
    exact (Aux.factor_bounds (hprime p hp) (hexp p hp).1 (hexp p hp).2 hxpos).2.2.2.2.2
  have hq0 : ∀ p ∈ S, (0 : ℚ) ≤ Aux.qf p (e p) x := by
    intro p hp
    exact (Aux.factor_bounds (hprime p hp) (hexp p hp).1 (hexp p hp).2 hxpos).2.1
  have hq2 : ∀ p ∈ S, Aux.qf p (e p) x ≤ 2 := by
    intro p hp
    exact (Aux.factor_bounds (hprime p hp) (hexp p hp).1 (hexp p hp).2 hxpos).2.2.1
  have hr0 : ∀ p ∈ S, (0 : ℚ) ≤ Aux.rf p (e p) := by
    intro p hp
    exact (Aux.factor_bounds (hprime p hp) (hexp p hp).1 (hexp p hp).2 hxpos).2.2.2.1
  have hr2 : ∀ p ∈ S, Aux.rf p (e p) ≤ 2 := by
    intro p hp
    exact (Aux.factor_bounds (hprime p hp) (hexp p hp).1 (hexp p hp).2 hxpos).2.2.2.2.1
  have hprod_err := Aux.abs_prod_bound_aux S (fun p => Aux.qf p (e p) x)
    (fun p => Aux.rf p (e p)) (2 / (x : ℚ))
    (div_nonneg (by norm_num) (le_of_lt hxq)) hdiff_p hq0 hq2 hr0 hr2
  have habs : |(A : ℚ) / (B : ℚ) - (σ 1 m : ℚ) / (m : ℚ)| ≤
      (S.card : ℚ) * (2 / (x : ℚ)) * 2 ^ (S.card - 1) := by
    rw [hratio_AB, hsigma_ratio]
    exact hprod_err
  have hKexpr : (S.card : ℚ) * (2 / (x : ℚ)) * 2 ^ (S.card - 1) =
      (K : ℚ) / (x : ℚ) := by
    have hcard1 : 1 ≤ S.card := hkpos
    have hpow : (2 : ℚ) * 2 ^ (S.card - 1) = 2 ^ S.card := by
      have hh := pow_succ (2 : ℚ) (S.card - 1)
      rw [Nat.sub_add_cancel hcard1] at hh
      rw [hh]; ring
    have hKcast : (K : ℚ) = (S.card : ℚ) * 2 ^ S.card := by
      dsimp [K, k]
      push_cast
      rfl
    rw [hKcast]
    calc
      (S.card : ℚ) * (2 / (x : ℚ)) * 2 ^ (S.card - 1)
          = (S.card : ℚ) * ((2 : ℚ) * 2 ^ (S.card - 1)) * (x : ℚ)⁻¹ := by
              rw [div_eq_mul_inv]; ring
      _ = (S.card : ℚ) * 2 ^ S.card * (x : ℚ)⁻¹ := by rw [hpow]
      _ = (S.card : ℚ) * 2 ^ S.card / (x : ℚ) := by rw [div_eq_mul_inv]
  have habsK : |(A : ℚ) / (B : ℚ) - (σ 1 m : ℚ) / (m : ℚ)| ≤ (K : ℚ) / (x : ℚ) := by
    simpa [hKexpr] using habs
  let Dq : ℚ := (A : ℚ) * (m : ℚ) - (B : ℚ) * (σ 1 m : ℚ)
  have hBposq : (0 : ℚ) < (B : ℚ) := by exact_mod_cast hBpos
  have hmp : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hmpos
  have hfrac : (A : ℚ) / (B : ℚ) - (σ 1 m : ℚ) / (m : ℚ) =
      Dq / ((B : ℚ) * (m : ℚ)) := by
    dsimp [Dq]
    field_simp [ne_of_gt hBposq, ne_of_gt hmp]
  have hdenpos : 0 < (B : ℚ) * (m : ℚ) := mul_pos hBposq hmp
  have hDq_abs : |Dq| / ((B : ℚ) * (m : ℚ)) ≤ (K : ℚ) / (x : ℚ) := by
    have h := habsK
    rw [hfrac, abs_div, abs_of_pos hdenpos] at h
    exact h
  have hcross : |Dq| * (x : ℚ) ≤ (K : ℚ) * (B : ℚ) * (m : ℚ) := by
    have h := hDq_abs
    rw [div_le_div_iff₀ hdenpos hxq] at h
    simpa [mul_assoc] using h
  have hDq_le : Dq * (x : ℚ) ≤ (K : ℚ) * (B : ℚ) * (m : ℚ) := by
    have h := mul_le_mul_of_nonneg_right (le_abs_self Dq) (le_of_lt hxq)
    linarith
  have hDq_ge : -Dq * (x : ℚ) ≤ (K : ℚ) * (B : ℚ) * (m : ℚ) := by
    have h := mul_le_mul_of_nonneg_right (neg_le_abs Dq) (le_of_lt hxq)
    linarith
  have hleftQ : (x : ℚ) * (A : ℚ) * (m : ℚ) ≤
      (x : ℚ) * (B : ℚ) * (σ 1 m : ℚ) + (K : ℚ) * (B : ℚ) * (m : ℚ) := by
    dsimp [Dq] at hDq_le
    nlinarith only [hDq_le]
  have hrightQ : (x : ℚ) * (B : ℚ) * (σ 1 m : ℚ) ≤
      (x : ℚ) * (A : ℚ) * (m : ℚ) + (K : ℚ) * (B : ℚ) * (m : ℚ) := by
    dsimp [Dq] at hDq_ge
    nlinarith only [hDq_ge]
  have hleft : x * A * m ≤ x * B * (σ 1 m) + K * B * m := by
    exact_mod_cast hleftQ
  have hright : x * B * (σ 1 m) ≤ x * A * m + K * B * m := by
    exact_mod_cast hrightQ
  exact ⟨x, A, B, hDstep, hxle, hBleD, hAodd, hleft, hright⟩
