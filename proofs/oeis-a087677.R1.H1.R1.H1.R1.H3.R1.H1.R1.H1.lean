import OMAReductions.R_oeis_a087677_R1_H1_R1_H1_R1_H3_R1_H1_R1
import Mathlib
open Filter
open scoped Topology

/-!
Put q = n/3 and r_i = n E_i - 3 E_{i+1} in {1,2}.  Then E_i/q^i is
antitone and bounded below, so it has a limit L.  Telescoping shows
(n-3) E_i - (n-3) L q^i = ((n-3)/n) sum_{k>=0} r_{i+k}/q^k, and
geometric comparison gives the bounds 1 and 2.  Late occurrences of
both remainder values make both inequalities strict.
-/

namespace Aux

lemma geom_tendsto {q : ℝ} (hq : 1 < q) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, ((1 / q : ℝ) ^ k))
      atTop (𝓝 ((1 - (1 / q : ℝ))⁻¹)) := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hr0 : 0 ≤ (1 / q : ℝ) := div_nonneg zero_le_one hq0.le
  have hr1 : (1 / q : ℝ) < 1 := by
    have := one_div_lt_one_div_of_lt zero_lt_one hq
    simpa using this
  exact (hasSum_geometric_of_lt_one hr0 hr1).tendsto_sum_nat

lemma sum_ite_add (N m : ℕ) (g : ℕ → ℝ) :
    (∑ k ∈ Finset.range N, (if k = m then 2 * g k else g k)) =
      (∑ k ∈ Finset.range N, g k) + (if m < N then g m else 0) := by
  have hpoint : ∀ k, (if k = m then 2 * g k else g k) =
      g k + (if k = m then g k else 0) := by
    intro k; split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun k _ => hpoint k), Finset.sum_add_distrib]
  congr 1
  by_cases h : m < N
  · rw [if_pos h]
    rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hne; simp [hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr h))
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro k hk
    have hne : k ≠ m := by
      intro e; subst k; exact h (Finset.mem_range.mp hk)
    simp [hne]

lemma sum_ite_sub (N m : ℕ) (g : ℕ → ℝ) :
    (∑ k ∈ Finset.range N, (if k = m then g k else 2 * g k)) =
      (∑ k ∈ Finset.range N, 2 * g k) - (if m < N then g m else 0) := by
  have hpoint : ∀ k, (if k = m then g k else 2 * g k) =
      2 * g k - (if k = m then g k else 0) := by
    intro k; split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun k _ => hpoint k), Finset.sum_sub_distrib]
  congr 1
  by_cases h : m < N
  · rw [if_pos h]
    rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hne; simp [hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr h))
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro k hk
    have hne : k ≠ m := by
      intro e; subst k; exact h (Finset.mem_range.mp hk)
    simp [hne]

end Aux

theorem OMA.solution :
    OMA.R_oeis_a087677_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro n hn E hE0 hstep hvary
  let q : ℝ := (n : ℝ) / 3
  let r : ℕ → ℕ := fun i => n * E i - 3 * E (i + 1)
  have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn3 : (0 : ℝ) < (n : ℝ) := by linarith
  have hq : 1 < q := by dsimp [q]; linarith
  have hqpos : 0 < q := lt_trans zero_lt_one hq
  have hqne : q ≠ 0 := ne_of_gt hqpos
  have hq1 : q - 1 ≠ 0 := by linarith
  let a : ℕ → ℝ := fun i => (E i : ℝ) / q ^ i
  have hEpos : ∀ i, 0 ≤ (E i : ℝ) := fun i => Nat.cast_nonneg _
  have hr12 : ∀ i, r i = 1 ∨ r i = 2 := by
    intro i
    have hs := hstep i
    have h1 : 1 ≤ r i := by dsimp [r]; omega
    have h2 : r i ≤ 2 := by dsimp [r]; omega
    omega
  have h3E : ∀ i, 3 * E (i + 1) ≤ n * E i := by
    intro i; have := (hstep i).1; omega
  have hqcast : (n : ℝ) = 3 * q := by dsimp [q]; ring
  have ha_diff : ∀ i, a i - a (i + 1) = (r i : ℝ) / (3 * q ^ (i + 1)) := by
    intro i
    have hsub : (r i : ℝ) = (n : ℝ) * (E i : ℝ) - 3 * (E (i + 1) : ℝ) := by
      dsimp [r]
      rw [Nat.cast_sub (h3E i)]
      push_cast
      ring
    have hpow_ne : q ^ (i + 1) ≠ 0 := pow_ne_zero _ hqne
    calc
      a i - a (i + 1) = ((E i : ℝ) * q - (E (i + 1) : ℝ)) / q ^ (i + 1) := by
        dsimp [a]
        rw [pow_succ]
        field_simp [hqne, hpow_ne]
      _ = ((r i : ℝ) / 3) / q ^ (i + 1) := by
        have hnum : (E i : ℝ) * q - (E (i + 1) : ℝ) = (r i : ℝ) / 3 := by
          rw [hsub, hqcast]; ring
        rw [hnum]
      _ = (r i : ℝ) / (3 * q ^ (i + 1)) := by ring
  have ha_step : ∀ i, a (i + 1) ≤ a i := by
    intro i
    have h := ha_diff i
    have : 0 ≤ (r i : ℝ) / (3 * q ^ (i + 1)) := by
      have hr0 : 0 ≤ (r i : ℝ) := Nat.cast_nonneg _
      positivity
    linarith
  have ha_anti : Antitone a := antitone_nat_of_succ_le ha_step
  have hbdd : BddBelow (Set.range a) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact div_nonneg (hEpos i) (pow_nonneg hqpos.le i)
  let L : ℝ := ⨅ i, a i
  have hL : Tendsto a atTop (𝓝 L) := tendsto_atTop_ciInf ha_anti hbdd
  have hsubseq : ∀ i, Tendsto (fun N : ℕ => a (i + N)) atTop (𝓝 L) := by
    intro i
    have h := hL.comp (tendsto_add_atTop_nat i)
    have hfun : (fun N : ℕ => a (i + N)) = (fun x : ℕ => a (x + i)) := by
      funext N
      rw [Nat.add_comm]
    rw [hfun]
    exact h
  have hsum_eq : ∀ i N : ℕ, a i - a (i + N) =
      ∑ k ∈ Finset.range N, (r (i + k) : ℝ) / (3 * q ^ (i + k + 1)) := by
    intro i N
    induction N with
    | zero => simp
    | succ N ih =>
      have hidx : i + (N + 1) = (i + N) + 1 := by omega
      rw [hidx]
      have hsplit : a i - a ((i + N) + 1) =
          (a i - a (i + N)) + (a (i + N) - a ((i + N) + 1)) := by ring
      rw [hsplit, ih, Finset.sum_range_succ, ha_diff (i + N)]
  have hS_tendsto : ∀ i : ℕ,
      Tendsto (fun N => ∑ k ∈ Finset.range N, (r (i + k) : ℝ) / (3 * q ^ (i + k + 1)))
        atTop (𝓝 (a i - L)) := by
    intro i
    have hfun : (fun N => a i - a (i + N)) =
        (fun N => ∑ k ∈ Finset.range N, (r (i + k) : ℝ) / (3 * q ^ (i + k + 1))) := by
      funext N
      exact hsum_eq i N
    rw [← hfun]
    exact tendsto_const_nhds.sub (hsubseq i)
  have hgeomG : ∀ i : ℕ,
      Tendsto (fun N => ∑ k ∈ Finset.range N, (1 : ℝ) / (3 * q ^ (i + k + 1)))
        atTop (𝓝 (1 / (3 * q ^ i * (q - 1)))) := by
    intro i
    let c : ℝ := 1 / (3 * q ^ (i + 1))
    have hg := (tendsto_const_nhds (x := c)).mul (Aux.geom_tendsto hq)
    have hg' : Tendsto (fun N => c * ∑ k ∈ Finset.range N, ((1 / q : ℝ) ^ k))
        atTop (𝓝 (1 / (3 * q ^ i * (q - 1)))) := by
      have hval : c * (1 - (1 / q : ℝ))⁻¹ = 1 / (3 * q ^ i * (q - 1)) := by
        dsimp [c]
        field_simp [hqne, hq1, pow_ne_zero i hqne]
        ring
      rwa [hval] at hg
    have hfun : (fun N => ∑ k ∈ Finset.range N, (1 : ℝ) / (3 * q ^ (i + k + 1))) =
        (fun N => c * ∑ k ∈ Finset.range N, ((1 / q : ℝ) ^ k)) := by
      funext N
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      dsimp [c]
      have hpow : q ^ (i + k + 1) = q ^ (i + 1) * q ^ k := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow]
      have hqpow : q ^ k ≠ 0 := pow_ne_zero k hqne
      field_simp [hqne, hqpow]
      have h1 : (1 / q : ℝ) = q⁻¹ := by rw [div_eq_mul_inv, one_mul]
      rw [h1, inv_pow, mul_inv_cancel₀ hqpow]
    rwa [← hfun] at hg'
  have hgeom2G : ∀ i : ℕ,
      Tendsto (fun N => ∑ k ∈ Finset.range N, (2 : ℝ) / (3 * q ^ (i + k + 1)))
        atTop (𝓝 (2 * (1 / (3 * q ^ i * (q - 1))))) := by
    intro i
    have hfun : (fun N => ∑ k ∈ Finset.range N, (2 : ℝ) / (3 * q ^ (i + k + 1))) =
        (fun N => (2 : ℝ) * ∑ k ∈ Finset.range N, (1 : ℝ) / (3 * q ^ (i + k + 1))) := by
      funext N
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    rw [hfun]
    exact (tendsto_const_nhds (x := (2 : ℝ))).mul (hgeomG i)
  have hx_bounds : ∀ i : ℕ,
      1 < ((n : ℝ) - 3) * (E i : ℝ) - (((n : ℝ) - 3) * L) * q ^ i ∧
      ((n : ℝ) - 3) * (E i : ℝ) - (((n : ℝ) - 3) * L) * q ^ i < 2 := by
    intro i
    let g : ℕ → ℝ := fun k => 1 / (3 * q ^ (i + k + 1))
    let L1 : ℝ := 1 / (3 * q ^ i * (q - 1))
    have hGlim : Tendsto (fun N => ∑ k ∈ Finset.range N, g k) atTop (𝓝 L1) := by
      simpa [g, L1] using hgeomG i
    have hG2lim : Tendsto (fun N => ∑ k ∈ Finset.range N, (2 : ℝ) / (3 * q ^ (i + k + 1)))
        atTop (𝓝 (2 * L1)) := by
      simpa [L1] using hgeom2G i
    obtain ⟨j1, hj1i, hj1ne⟩ := hvary i 1 (by norm_num) (by norm_num)
    have hrj1 : r j1 = 2 := by
      rcases hr12 j1 with h | h
      · exfalso
        apply hj1ne
        dsimp [r] at h
        omega
      · exact h
    let m1 := j1 - i
    have hm1 : i + m1 = j1 := by dsimp [m1]; omega
    let c1 : ℝ := 1 / (3 * q ^ (j1 + 1))
    have hc1pos : 0 < c1 := by dsimp [c1]; positivity
    have hlow_le : ∀ N, m1 < N →
        (∑ k ∈ Finset.range N, g k) + c1 ≤
          ∑ k ∈ Finset.range N, (r (i + k) : ℝ) / (3 * q ^ (i + k + 1)) := by
      intro N hN
      have hident := Aux.sum_ite_add N m1 g
      rw [if_pos hN] at hident
      have hgm : g m1 = c1 := by
        dsimp [g, c1]
        rw [hm1]
      rw [hgm] at hident
      rw [← hident]
      apply Finset.sum_le_sum
      intro k hk
      have hden : 0 < 3 * q ^ (i + k + 1) := by positivity
      by_cases hkm : k = m1
      · subst k
        rw [if_pos rfl]
        have hgk : g m1 = 1 / (3 * q ^ (i + m1 + 1)) := rfl
        rw [hgk, hm1, hrj1]
        push_cast
        rw [mul_one_div]
      · rw [if_neg hkm]
        have hle1 : 1 ≤ r (i + k) := by
          rcases hr12 (i + k) with h | h <;> omega
        have hle1r : (1 : ℝ) ≤ (r (i + k) : ℝ) := by exact_mod_cast hle1
        dsimp [g]
        rw [div_le_div_iff_of_pos_right hden]
        exact hle1r
    have hev_low : ∀ᶠ N in Filter.atTop,
        (∑ k ∈ Finset.range N, g k) + c1 ≤
          ∑ k ∈ Finset.range N, (r (i + k) : ℝ) / (3 * q ^ (i + k + 1)) := by
      rw [Filter.eventually_atTop]
      exact ⟨m1 + 1, fun N hN => hlow_le N (by omega)⟩
    have hlow_raw : L1 + c1 ≤ a i - L :=
      le_of_tendsto_of_tendsto
        (hGlim.add (tendsto_const_nhds (x := c1)))
        (hS_tendsto i) hev_low
    obtain ⟨j2, hj2i, hj2ne⟩ := hvary i 2 (by norm_num) (by norm_num)
    have hrj2 : r j2 = 1 := by
      rcases hr12 j2 with h | h
      · exact h
      · exfalso
        apply hj2ne
        dsimp [r] at h
        omega
    let m2 := j2 - i
    have hm2 : i + m2 = j2 := by dsimp [m2]; omega
    let c2 : ℝ := 1 / (3 * q ^ (j2 + 1))
    have hc2pos : 0 < c2 := by dsimp [c2]; positivity
    have hup_le : ∀ N, m2 < N →
        (∑ k ∈ Finset.range N, (r (i + k) : ℝ) / (3 * q ^ (i + k + 1))) + c2 ≤
          ∑ k ∈ Finset.range N, (2 : ℝ) / (3 * q ^ (i + k + 1)) := by
      intro N hN
      have hS_le_if : (∑ k ∈ Finset.range N, (r (i + k) : ℝ) / (3 * q ^ (i + k + 1))) ≤
          ∑ k ∈ Finset.range N, (if k = m2 then g k else 2 * g k) := by
        apply Finset.sum_le_sum
        intro k hk
        have hden : 0 < 3 * q ^ (i + k + 1) := by positivity
        by_cases hkm : k = m2
        · subst k
          rw [if_pos rfl]
          have hgk : g m2 = 1 / (3 * q ^ (i + m2 + 1)) := rfl
          rw [hgk, hm2, hrj2]
          push_cast
          rfl
        · rw [if_neg hkm]
          have hle2 : r (i + k) ≤ 2 := by
            rcases hr12 (i + k) with h | h <;> omega
          have hle2r : (r (i + k) : ℝ) ≤ (2 : ℝ) := by exact_mod_cast hle2
          dsimp [g]
          rw [mul_one_div]
          rw [div_le_div_iff_of_pos_right hden]
          exact hle2r
      have hident := Aux.sum_ite_sub N m2 g
      rw [if_pos hN] at hident
      have hgm : g m2 = c2 := by
        dsimp [g, c2]
        rw [hm2]
      rw [hgm] at hident
      have hsum2 : (∑ k ∈ Finset.range N, 2 * g k) =
          ∑ k ∈ Finset.range N, (2 : ℝ) / (3 * q ^ (i + k + 1)) := by
        apply Finset.sum_congr rfl
        intro k hk
        dsimp [g]
        ring
      rw [hsum2] at hident
      linarith
    have hev_up : ∀ᶠ N in Filter.atTop,
        (∑ k ∈ Finset.range N, (r (i + k) : ℝ) / (3 * q ^ (i + k + 1))) + c2 ≤
          ∑ k ∈ Finset.range N, (2 : ℝ) / (3 * q ^ (i + k + 1)) := by
      rw [Filter.eventually_atTop]
      exact ⟨m2 + 1, fun N hN => hup_le N (by omega)⟩
    have hup_raw : a i - L ≤ 2 * L1 - c2 := by
      have h := le_of_tendsto_of_tendsto
        ((hS_tendsto i).add (tendsto_const_nhds (x := c2)))
        hG2lim hev_up
      linarith
    have hrem : ((n : ℝ) - 3) * (E i : ℝ) - (((n : ℝ) - 3) * L) * q ^ i =
        ((n : ℝ) - 3) * q ^ i * (a i - L) := by
      dsimp [a]
      have hqpow : q ^ i ≠ 0 := pow_ne_zero _ hqne
      field_simp [hqpow]
    have hApos : 0 < ((n : ℝ) - 3) * q ^ i := by
      have hn3p : 0 < (n : ℝ) - 3 := by linarith
      exact mul_pos hn3p (pow_pos hqpos i)
    have hL1mul : ((n : ℝ) - 3) * q ^ i * L1 = 1 := by
      have hq1m : q - 1 = ((n : ℝ) - 3) / 3 := by dsimp [q]; ring
      have hqpow : q ^ i ≠ 0 := pow_ne_zero _ hqne
      calc
        ((n : ℝ) - 3) * q ^ i * L1 = ((n : ℝ) - 3) / (3 * (q - 1)) := by
          dsimp [L1]
          field_simp [hqne, hq1, hqpow]
        _ = ((n : ℝ) - 3) / (3 * (((n : ℝ) - 3) / 3)) := by rw [hq1m]
        _ = 1 := by
          have hn3n : (n : ℝ) - 3 ≠ 0 := by linarith
          field_simp [hn3n]
    have h2L1mul : ((n : ℝ) - 3) * q ^ i * (2 * L1) = 2 := by
      linear_combination 2 * hL1mul
    constructor
    · rw [hrem]
      have hmul := mul_le_mul_of_nonneg_left hlow_raw hApos.le
      have hleft : ((n : ℝ) - 3) * q ^ i * (L1 + c1) = 1 + ((n : ℝ) - 3) * q ^ i * c1 := by
        rw [mul_add, hL1mul]
      have hcposA : 0 < ((n : ℝ) - 3) * q ^ i * c1 := mul_pos hApos hc1pos
      linarith
    · rw [hrem]
      have hmul := mul_le_mul_of_nonneg_left hup_raw hApos.le
      have hright : ((n : ℝ) - 3) * q ^ i * (2 * L1 - c2) = 2 - ((n : ℝ) - 3) * q ^ i * c2 := by
        rw [mul_sub, h2L1mul]
      have hcposA : 0 < ((n : ℝ) - 3) * q ^ i * c2 := mul_pos hApos hc2pos
      linarith
  refine ⟨((n : ℝ) - 3) * L, ?_⟩
  intro i
  exact hx_bounds i
