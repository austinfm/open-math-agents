import OMAReductions.R_oeis_a088072_R1_H3_R1_H2_R1_H1_R1
import Mathlib

/-! Every unit of Z[sqrt 2] is +-(1+sqrt 2)^k, and Z[sqrt 2] is Euclidean for
the norm a^2 - 2b^2 by rounding both coordinates of a/b to nearest integers;
so it is a PID and each of two coprime factors of a p-th power is a p-th power
up to a unit. Reducing that unit's exponent modulo the odd prime p, and
absorbing its sign into the p-th power, gives the statement. -/

open Zsqrtd

namespace Aux


instance : Zsqrtd.Nonsquare 2 := ⟨fun n h => by
  match n with
  | 0 => simp at h
  | 1 => simp at h
  | k + 2 => have h1 : 2 ≤ k + 2 := by omega
             have := Nat.mul_le_mul h1 h1
             omega⟩

lemma two_ne_sq_int (n : ℤ) : (2 : ℤ) ≠ n * n := by
  intro h
  have h2 : n * n = (2 : ℕ) * 1 * 1 := by omega
  obtain ⟨h1, h2'⟩ := Zsqrtd.divides_sq_eq_zero_z (d := 2) (x := n) (y := 1) h2
  simp [h1] at h2'

def rhalf (x N : ℤ) : ℤ := if 2 * (x % N) ≤ N then x / N else x / N + 1

lemma rhalf_bnd {x N : ℤ} (hN : 0 < N) : 2 * |x - rhalf x N * N| ≤ N := by
  have hmod : 0 ≤ x % N := Int.emod_nonneg x hN.ne'
  have hlt : x % N < N := Int.emod_lt_of_pos x hN
  have hdiv : N * (x / N) + x % N = x := Int.mul_ediv_add_emod x N
  unfold rhalf
  split_ifs with h2
  · have hx : x - x / N * N = x % N := by
      have h := hdiv
      rw [mul_comm N (x / N)] at h
      linarith
    rw [hx, abs_of_nonneg hmod]
    exact h2
  · have hx : x - (x / N + 1) * N = x % N - N := by
      have h := hdiv
      rw [mul_comm N (x / N)] at h
      have h1 : (x / N + 1) * N = (x / N) * N + N := by ring
      linarith
    rw [hx, abs_of_neg (by omega)]
    omega

def rnd (x N : ℤ) : ℤ := if 0 < N then rhalf x N else - rhalf x (-N)

lemma rnd_bnd {x N : ℤ} (hN : N ≠ 0) : 2 * |x - rnd x N * N| ≤ |N| := by
  unfold rnd
  rcases lt_or_gt_of_ne hN with h | h
  · rw [if_neg (by omega)]
    have hp : 0 < -N := by omega
    have h0 := rhalf_bnd (x := x) hp
    have hx : x - -rhalf x (-N) * N = x - rhalf x (-N) * (-N) := by ring
    rw [hx, abs_of_neg h]
    exact h0
  · rw [if_pos h, abs_of_pos h]
    exact rhalf_bnd h

lemma rnd_bnd_sq {x N : ℤ} (hN : N ≠ 0) : 4 * (x - rnd x N * N) ^ 2 ≤ N ^ 2 := by
  have h := rnd_bnd (x := x) hN
  have h1 : 0 ≤ 2 * |x - rnd x N * N| := by positivity
  have hsq : (2 * |x - rnd x N * N|) ^ 2 ≤ |N| ^ 2 := by nlinarith [h, h1, abs_nonneg N]
  rw [mul_pow, sq_abs, sq_abs] at hsq
  simpa using hsq

lemma euclid_step (a b : Zsqrtd 2) (hb : b ≠ 0) :
    ∃ q : Zsqrtd 2, (norm (a - b * q)).natAbs < (norm b).natAbs := by
  have hN0 : norm b ≠ 0 := fun h => hb ((Zsqrtd.norm_eq_zero two_ne_sq_int b).mp h)
  set N := norm b with hNdef
  set c := (a * star b).re with hc
  set d := (a * star b).im with hd
  refine ⟨⟨rnd c N, rnd d N⟩, ?_⟩
  have hbb : b * star b = (N : Zsqrtd 2) := by
    rw [hNdef]; exact (Zsqrtd.norm_eq_mul_conj b).symm
  have hqN : ∀ (m n : ℤ), (⟨m, n⟩ : Zsqrtd 2) * (N : Zsqrtd 2) = ⟨m * N, n * N⟩ := by
    intro m n
    rw [Zsqrtd.intCast_val]
    ext <;> simp
  have hkey : (a - b * ⟨rnd c N, rnd d N⟩) * star b
      = ⟨c - rnd c N * N, d - rnd d N * N⟩ := by
    have h1 : (a - b * ⟨rnd c N, rnd d N⟩) * star b
        = a * star b - (⟨rnd c N, rnd d N⟩ : Zsqrtd 2) * (b * star b) := by ring
    rw [h1, hbb, hqN]
    ext
    · simp [hc]
    · simp [hd]
  have hnorm : norm (a - b * ⟨rnd c N, rnd d N⟩) * N
      = (c - rnd c N * N) * (c - rnd c N * N)
        - 2 * (d - rnd d N * N) * (d - rnd d N * N) := by
    have h2 := congrArg Zsqrtd.norm hkey
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj] at h2
    rw [← hNdef] at h2
    rw [show norm (⟨c - rnd c N * N, d - rnd d N * N⟩ : Zsqrtd 2)
        = (c - rnd c N * N) * (c - rnd c N * N)
          - 2 * (d - rnd d N * N) * (d - rnd d N * N) from rfl] at h2
    exact h2
  have hNne : N ≠ 0 := by rw [hNdef]; exact hN0
  have hNpos : 0 < |N| := abs_pos.mpr hNne
  have hxc := rnd_bnd_sq (x := c) hNne
  have hyd := rnd_bnd_sq (x := d) hNne
  have hstep : |norm (a - b * ⟨rnd c N, rnd d N⟩)| * |N|
      = |(c - rnd c N * N) ^ 2 - 2 * (d - rnd d N * N) ^ 2| := by
    rw [← abs_mul, hnorm]
    congr 1
    ring
  have hlt : |(c - rnd c N * N) ^ 2 - 2 * (d - rnd d N * N) ^ 2| < |N| ^ 2 := by
    have hx2 : 0 ≤ (c - rnd c N * N) ^ 2 := sq_nonneg _
    have hy2 : 0 ≤ (d - rnd d N * N) ^ 2 := sq_nonneg _
    have hNsq : 0 < N ^ 2 := by positivity
    rw [sq_abs, abs_lt]
    constructor <;> nlinarith
  have hfin : |norm (a - b * ⟨rnd c N, rnd d N⟩)| * |N| < |N| * |N| := by
    rw [hstep]
    calc |(c - rnd c N * N) ^ 2 - 2 * (d - rnd d N * N) ^ 2| < |N| ^ 2 := hlt
      _ = |N| * |N| := by ring
  have hlast := (mul_lt_mul_iff_of_pos_right hNpos).mp hfin
  have e1 := Int.abs_eq_natAbs (norm (a - b * ⟨rnd c N, rnd d N⟩))
  have e2 := Int.abs_eq_natAbs N
  rw [e1, e2] at hlast
  have hcast : ((norm (a - b * ⟨rnd c N, rnd d N⟩)).natAbs : ℤ) < ((norm b).natAbs : ℤ) := by
    rw [hNdef]; exact hlast
  exact_mod_cast hcast

noncomputable def eQuot (a b : Zsqrtd 2) : Zsqrtd 2 :=
  if hb : b = 0 then 0 else Classical.choose (euclid_step a b hb)

noncomputable def eRem (a b : Zsqrtd 2) : Zsqrtd 2 := a - b * eQuot a b

noncomputable instance : EuclideanDomain (Zsqrtd 2) where
  quotient := eQuot
  quotient_zero := fun a => by simp [eQuot]
  remainder := eRem
  quotient_mul_add_remainder_eq := fun a b => by simp [eRem]
  r := fun a b => (norm a).natAbs < (norm b).natAbs
  r_wellFounded := by
    exact InvImage.wf (fun z : Zsqrtd 2 => (norm z).natAbs) Nat.lt_wfRel.wf
  remainder_lt := by
    intro a b hb
    have hspec := Classical.choose_spec (euclid_step a b hb)
    have hq : eQuot a b = Classical.choose (euclid_step a b hb) := by simp [eQuot, hb]
    show (norm (eRem a b)).natAbs < (norm b).natAbs
    rw [eRem, hq]
    exact hspec
  mul_left_not_lt := by
    intro a b hb hlt
    have hN0 : norm b ≠ 0 := fun h => hb ((Zsqrtd.norm_eq_zero two_ne_sq_int b).mp h)
    rw [Zsqrtd.norm_mul, Int.natAbs_mul] at hlt
    have hpos : 0 < (norm b).natAbs := Int.natAbs_pos.mpr hN0
    have hb1 : 1 ≤ (norm b).natAbs := hpos
    have h1 : (norm a).natAbs ≤ (norm a).natAbs * (norm b).natAbs := by
      calc (norm a).natAbs = (norm a).natAbs * 1 := (mul_one _).symm
        _ ≤ (norm a).natAbs * (norm b).natAbs := Nat.mul_le_mul_left _ hb1
    omega

noncomputable def sqrt2 : { r : ℝ // r * r = ((2 : ℤ) : ℝ) } :=
  ⟨Real.sqrt 2, by rw [← pow_two, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]; norm_num⟩

noncomputable def emb : Zsqrtd 2 →+* ℝ := Zsqrtd.lift sqrt2

lemma emb_inj : Function.Injective emb := Zsqrtd.lift_injective sqrt2 two_ne_sq_int

lemma emb_apply (a b : ℤ) : emb ⟨a, b⟩ = (a : ℝ) + (b : ℝ) * Real.sqrt 2 := by
  simp [emb, sqrt2]

lemma sq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

lemma sq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)

lemma sq2_gt_one : (1:ℝ) < Real.sqrt 2 := by nlinarith [sq2_sq, sq2_pos]

lemma sq2_lt_two : Real.sqrt 2 < 2 := by nlinarith [sq2_sq, sq2_pos]

def eta : Zsqrtd 2 := 1 + Zsqrtd.sqrtd

lemma eta_eq : eta = ⟨1, 1⟩ := by ext <;> simp [eta]

lemma emb_eta : emb eta = 1 + Real.sqrt 2 := by
  rw [eta_eq]; simp [emb, sqrt2]

lemma norm_unit_pm {u : Zsqrtd 2} (hu : IsUnit u) : norm u = 1 ∨ norm u = -1 := by
  have h := Zsqrtd.norm_eq_one_iff.mpr hu
  have h' : |norm u| = 1 := by rw [Int.abs_eq_natAbs, h]; norm_num
  rcases lt_trichotomy (norm u) 0 with hl | hz | hg
  · right; rw [abs_of_neg hl] at h'; omega
  · left; omega
  · left; rw [abs_of_pos hg] at h'; omega

lemma emb_conj_eq {u : Zsqrtd 2} :
    emb u * emb (star u) = (norm u : ℝ) := by
  have h := congrArg emb (Zsqrtd.norm_eq_mul_conj u)
  rw [map_intCast, map_mul] at h
  exact h.symm

lemma emb_gen {u : Zsqrtd 2} :
    emb u = (u.re : ℝ) + (u.im : ℝ) * Real.sqrt 2 := by
  conv_lhs => rw [show u = ⟨u.re, u.im⟩ from Zsqrtd.ext rfl rfl]
  exact emb_apply u.re u.im

lemma emb_gen_star {u : Zsqrtd 2} :
    emb (star u) = (u.re : ℝ) - (u.im : ℝ) * Real.sqrt 2 := by
  conv_lhs => rw [show star u = ⟨u.re, -u.im⟩ from Zsqrtd.ext rfl rfl]
  rw [emb_apply]; push_cast; ring

lemma unit_interval {u : Zsqrtd 2} (hu : IsUnit u) (h1 : 1 < emb u)
    (h2 : emb u < 1 + Real.sqrt 2) : False := by
  have hprod := emb_conj_eq (u := u)
  have hnu := norm_unit_pm hu
  have hxpos : 0 < emb u := by linarith
  have hval : |emb (star u)| * |emb u| = 1 := by
    rw [mul_comm, ← abs_mul, hprod]
    rcases hnu with h | h <;> rw [h] <;> norm_num
  have hx1 : 1 < |emb u| := by rwa [abs_of_pos hxpos]
  have habs : |emb (star u)| < 1 := by
    by_contra hcon
    push_neg at hcon
    have hm := mul_le_mul_of_nonneg_right hcon (le_of_lt (by linarith : (0:ℝ) < |emb u|))
    rw [one_mul, hval] at hm
    linarith
  have habs' := abs_lt.mp habs
  have h2re : 2 * (u.re : ℝ) = emb u + emb (star u) := by
    rw [emb_gen, emb_gen_star]; ring
  have ha0 : 0 < u.re := by
    have : (0:ℝ) < (u.re : ℝ) := by linarith [h2re, h1, habs'.1]
    exact_mod_cast this
  have ha2 : u.re < 2 := by
    have : (u.re : ℝ) < 2 := by linarith [h2re, h2, habs'.2, sq2_lt_two]
    exact_mod_cast this
  have hre1 : u.re = 1 := by omega
  have hre1R : (u.re : ℝ) = 1 := by exact_mod_cast hre1
  have hb_lo : 0 < (u.im : ℝ) * Real.sqrt 2 := by
    rw [emb_gen, hre1R] at h1
    linarith
  have hb_hi : (u.im : ℝ) * Real.sqrt 2 < Real.sqrt 2 := by
    rw [emb_gen, hre1R] at h2
    linarith
  have hbp : 0 < u.im := by
    have : (0:ℝ) < (u.im : ℝ) := by nlinarith [sq2_pos]
    exact_mod_cast this
  have hbl : u.im < 1 := by
    have : (u.im : ℝ) < 1 := by nlinarith [sq2_pos]
    exact_mod_cast this
  omega

lemma geom_ge : ∀ n : ℕ, (n : ℝ) ≤ (1 + Real.sqrt 2) ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      have h : (1:ℝ) ≤ 1 + Real.sqrt 2 := by linarith [sq2_pos]
      simpa using h
    · have h2 : (2:ℝ) ≤ 1 + Real.sqrt 2 := by linarith [sq2_gt_one]
      have hstep : ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) * 2 := by
        push_cast
        have hn1 : (1:ℝ) ≤ (n : ℝ) := by exact_mod_cast hpos
        linarith
      calc ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) * 2 := hstep
        _ ≤ (1 + Real.sqrt 2) ^ n * (1 + Real.sqrt 2) :=
            mul_le_mul ih h2 (by norm_num) (by positivity)
        _ = (1 + Real.sqrt 2) ^ (n + 1) := by rw [pow_succ]

lemma unit_gt_one_pow {u : Zsqrtd 2} (hu : IsUnit u) (hx : 1 < emb u) :
    ∃ k : ℕ, emb u = (1 + Real.sqrt 2) ^ k := by
  classical
  have hex : ∃ n : ℕ, emb u < (1 + Real.sqrt 2) ^ n := by
    obtain ⟨N, hN⟩ := exists_nat_gt (emb u)
    refine ⟨N + 1, lt_of_lt_of_le hN ?_⟩
    have h := geom_ge (N + 1)
    push_cast at h
    linarith
  set n0 := Nat.find hex with hn0
  have hspec : emb u < (1 + Real.sqrt 2) ^ n0 := Nat.find_spec hex
  have hn0pos : 0 < n0 := by
    rcases Nat.eq_zero_or_pos n0 with h | h
    · rw [h] at hspec; simp at hspec; linarith
    · exact h
  set k := n0 - 1 with hkdef
  have hmin : ¬ (emb u < (1 + Real.sqrt 2) ^ k) := Nat.find_min hex (by omega)
  have hle : (1 + Real.sqrt 2) ^ k ≤ emb u := not_lt.mp hmin
  have hn0eq : n0 = k + 1 := by omega
  rw [hn0eq, pow_succ] at hspec
  refine ⟨k, ?_⟩
  set r : Zsqrtd 2 := Zsqrtd.sqrtd - 1 with hrdef
  have hrval : r = ⟨-1, 1⟩ := by rw [hrdef]; ext <;> simp
  have hrunit : IsUnit r := by
    rw [← Zsqrtd.norm_eq_one_iff, hrval]
    norm_num [Zsqrtd.norm_def]
  have hembr : emb r = Real.sqrt 2 - 1 := by
    rw [hrval, emb_apply]; push_cast; ring
  have hwunit : IsUnit (u * r ^ k) := hu.mul (hrunit.pow k)
  have hembw : emb (u * r ^ k) = emb u * (Real.sqrt 2 - 1) ^ k := by
    rw [map_mul, map_pow, hembr]
  have hrmul : (Real.sqrt 2 - 1) * (1 + Real.sqrt 2) = 1 := by nlinarith [sq2_sq]
  have hrpos : 0 < Real.sqrt 2 - 1 := by linarith [sq2_gt_one]
  have hrkpos : 0 < (Real.sqrt 2 - 1) ^ k := pow_pos hrpos k
  have hprod1 : (1 + Real.sqrt 2) ^ k * (Real.sqrt 2 - 1) ^ k = 1 := by
    rw [← mul_pow, mul_comm (1 + Real.sqrt 2), hrmul, one_pow]
  have hlo : 1 ≤ emb (u * r ^ k) := by
    rw [hembw]
    have h := mul_le_mul_of_nonneg_right hle (le_of_lt hrkpos)
    rw [hprod1] at h
    exact h
  have hhi : emb (u * r ^ k) < 1 + Real.sqrt 2 := by
    rw [hembw]
    have h := mul_lt_mul_of_pos_right hspec hrkpos
    calc emb u * (Real.sqrt 2 - 1) ^ k
        < ((1 + Real.sqrt 2) ^ k * (1 + Real.sqrt 2)) * (Real.sqrt 2 - 1) ^ k := h
      _ = ((1 + Real.sqrt 2) ^ k * (Real.sqrt 2 - 1) ^ k) * (1 + Real.sqrt 2) := by ring
      _ = 1 + Real.sqrt 2 := by rw [hprod1, one_mul]
  have hw1 : emb (u * r ^ k) = 1 := by
    rcases lt_or_eq_of_le hlo with hlt | heq
    · exact (unit_interval hwunit hlt hhi).elim
    · exact heq.symm
  rw [hembw] at hw1
  calc emb u = emb u * ((Real.sqrt 2 - 1) ^ k * (1 + Real.sqrt 2) ^ k) := by
        rw [mul_comm ((Real.sqrt 2 - 1) ^ k), hprod1, mul_one]
    _ = (emb u * (Real.sqrt 2 - 1) ^ k) * (1 + Real.sqrt 2) ^ k := by ring
    _ = (1 + Real.sqrt 2) ^ k := by rw [hw1, one_mul]

lemma unit_pos_class {u : Zsqrtd 2} (hu : IsUnit u) (hx : 0 < emb u) :
    ∃ m : ℤ, emb u = (1 + Real.sqrt 2) ^ m := by
  rcases lt_trichotomy (emb u) 1 with hlt | heq | hgt
  · have hxne : emb u ≠ 0 := hx.ne'
    let w : (Zsqrtd 2)ˣ := hu.unit
    have hwcoe : (w : Zsqrtd 2) = u := hu.unit_spec
    have hmul : emb (((w⁻¹ : (Zsqrtd 2)ˣ)) : Zsqrtd 2) * emb u = 1 := by
      rw [← hwcoe, ← map_mul, Units.inv_mul, map_one]
    have hinv : 1 < emb (((w⁻¹ : (Zsqrtd 2)ˣ)) : Zsqrtd 2) := by
      have hy : emb (((w⁻¹ : (Zsqrtd 2)ˣ)) : Zsqrtd 2) = (emb u)⁻¹ :=
        eq_inv_of_mul_eq_one_left hmul
      rw [hy]
      nlinarith [mul_inv_cancel₀ hxne, hx, hlt]
    obtain ⟨k, hk⟩ := unit_gt_one_pow (u := ((w⁻¹ : (Zsqrtd 2)ˣ) : Zsqrtd 2))
      (w⁻¹).isUnit hinv
    refine ⟨-(k : ℤ), ?_⟩
    have h2 : emb u * emb (((w⁻¹ : (Zsqrtd 2)ˣ)) : Zsqrtd 2) = 1 := by
      rw [← hwcoe, ← map_mul, Units.mul_inv, map_one]
    have h3 : emb u = (emb (((w⁻¹ : (Zsqrtd 2)ˣ)) : Zsqrtd 2))⁻¹ :=
      eq_inv_of_mul_eq_one_left h2
    rw [h3, hk, zpow_neg, zpow_natCast]
  · exact ⟨0, by rw [zpow_zero]; exact heq⟩
  · obtain ⟨k, hk⟩ := unit_gt_one_pow hu hgt
    exact ⟨(k : ℤ), by rw [zpow_natCast]; exact hk⟩

lemma unit_class {u : Zsqrtd 2} (hu : IsUnit u) :
    ∃ m : ℤ, emb u = (1 + Real.sqrt 2) ^ m ∨ emb u = - (1 + Real.sqrt 2) ^ m := by
  have hnu := norm_unit_pm hu
  have hne : emb u ≠ 0 := by
    intro h
    have hprod := emb_conj_eq (u := u)
    rw [h, zero_mul] at hprod
    rcases hnu with h1 | h1 <;> rw [h1] at hprod <;> norm_num at hprod
  rcases lt_trichotomy (emb u) 0 with hneg | hzero | hpos
  · have hnu2 : IsUnit (-u) := by
      have := isUnit_neg_one.mul hu
      rwa [neg_one_mul] at this
    have hpos2 : 0 < emb (-u) := by rw [map_neg]; linarith
    obtain ⟨m, hm⟩ := unit_pos_class hnu2 hpos2
    refine ⟨m, Or.inr ?_⟩
    rw [map_neg] at hm
    linarith
  · exact absurd hzero hne
  · obtain ⟨m, hm⟩ := unit_pos_class hu hpos
    exact ⟨m, Or.inl hm⟩

def etaU : (Zsqrtd 2)ˣ :=
  ⟨eta, Zsqrtd.sqrtd - 1,
    (by ext <;> norm_num [eta]),
    (by ext <;> norm_num [eta])⟩

lemma emb_etaU_coe : emb ((etaU : (Zsqrtd 2)ˣ) : Zsqrtd 2) = 1 + Real.sqrt 2 := by
  have : ((etaU : (Zsqrtd 2)ˣ) : Zsqrtd 2) = eta := rfl
  rw [this, emb_eta]

lemma emb_etaU_pow (n : ℕ) :
    emb (((etaU ^ n : (Zsqrtd 2)ˣ)) : Zsqrtd 2) = (1 + Real.sqrt 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Units.val_mul, map_mul, ih, emb_etaU_coe, pow_succ]

lemma emb_unit_inv (w : (Zsqrtd 2)ˣ) :
    emb (((w⁻¹ : (Zsqrtd 2)ˣ)) : Zsqrtd 2) = (emb ((w : (Zsqrtd 2)ˣ) : Zsqrtd 2))⁻¹ := by
  have h : emb (((w⁻¹ : (Zsqrtd 2)ˣ)) : Zsqrtd 2) * emb ((w : (Zsqrtd 2)ˣ) : Zsqrtd 2) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  exact eq_inv_of_mul_eq_one_left h

lemma emb_etaU_zpow (n : ℤ) :
    emb (((etaU ^ n : (Zsqrtd 2)ˣ)) : Zsqrtd 2) = (1 + Real.sqrt 2) ^ n := by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_coe, zpow_natCast]
    exact emb_etaU_pow m
  | negSucc m =>
    have hcast : ((Int.negSucc m : ℤ)) = -((m + 1 : ℕ) : ℤ) := by
      rw [Int.negSucc_eq]; push_cast; ring
    have hk : etaU ^ (Int.negSucc m) = ((etaU ^ (m + 1))⁻¹ : (Zsqrtd 2)ˣ) := by
      rw [hcast, zpow_neg, zpow_natCast]
    rw [hk, emb_unit_inv, emb_etaU_pow, hcast, zpow_neg, zpow_natCast]

lemma unit_class_units (w : (Zsqrtd 2)ˣ) :
    ∃ m : ℤ, (w : Zsqrtd 2) = ((etaU ^ m : (Zsqrtd 2)ˣ) : Zsqrtd 2) ∨
      (w : Zsqrtd 2) = - ((etaU ^ m : (Zsqrtd 2)ˣ) : Zsqrtd 2) := by
  obtain ⟨m, hm⟩ := unit_class (u := (w : Zsqrtd 2)) w.isUnit
  refine ⟨m, ?_⟩
  rcases hm with h | h
  · left; exact emb_inj (by rw [h, emb_etaU_zpow])
  · right; apply emb_inj; rw [map_neg, h, emb_etaU_zpow]

lemma etaU_pow_coe (n : ℕ) :
    ((etaU ^ n : (Zsqrtd 2)ˣ) : Zsqrtd 2) = (1 + Zsqrtd.sqrtd) ^ n := by
  rw [Units.val_pow_eq_pow_val]
  rfl


end Aux

open Aux

theorem OMA.solution : OMA.R_oeis_a088072_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro p hp hp2 u v x hcop huv
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  obtain ⟨d, hd⟩ := exists_associated_pow_of_mul_eq_pow' (R := Zsqrtd 2) hcop huv
  obtain ⟨e, he⟩ := hd
  obtain ⟨m, hm⟩ := unit_class_units e
  have hpne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hppos : (0:ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  set q := m / (p : ℤ) with hqdef
  set jz := m % (p : ℤ) with hjzdef
  have hmeq : m = (p : ℤ) * q + jz := by
    have h := Int.mul_ediv_add_emod m (p : ℤ)
    rw [← hqdef, ← hjzdef] at h
    exact h.symm
  have hjnonneg : 0 ≤ jz := Int.emod_nonneg m hpne
  have hjlt : jz < (p : ℤ) := Int.emod_lt_of_pos m hppos
  have hjt : ((jz.toNat : ℤ)) = jz := Int.toNat_of_nonneg hjnonneg
  have hmlt : jz.toNat < p := by omega
  have hm' : m = (p : ℤ) * q + (jz.toNat : ℤ) := by
    rw [hmeq]
    exact congrArg (fun t : ℤ => (p : ℤ) * q + t) hjt.symm
  have hunit_pow : etaU ^ m = etaU ^ jz.toNat * (etaU ^ q) ^ p := by
    conv_lhs => rw [hm']
    rw [zpow_add, mul_comm (p : ℤ) q, zpow_mul, zpow_natCast, zpow_natCast, mul_comm]
  have hcoe : ((etaU ^ m : (Zsqrtd 2)ˣ) : Zsqrtd 2)
      = (1 + Zsqrtd.sqrtd) ^ jz.toNat * (((etaU ^ q : (Zsqrtd 2)ˣ) : Zsqrtd 2)) ^ p := by
    conv_lhs => rw [hunit_pow]
    rw [Units.val_mul, etaU_pow_coe, Units.val_pow_eq_pow_val]
  refine ⟨jz.toNat, hmlt, ?_⟩
  rcases hm with hleft | hright
  · refine ⟨(((etaU ^ q : (Zsqrtd 2)ˣ) : Zsqrtd 2)) * d, ?_⟩
    rw [← he, hleft, hcoe, mul_pow]
    ring
  · refine ⟨(-((((etaU ^ q : (Zsqrtd 2)ˣ) : Zsqrtd 2)) * d)), ?_⟩
    rw [Odd.neg_pow hpodd, mul_pow, ← he, hright, hcoe]
    ring
