import OMAReductions.R_oeis_a051699_R1_H1_R1_H1_R1

open Filter
open scoped Topology

/-!
The secant bounds squeeze D n t between secants of the limiting function.
The exponential secants converge to exp(-2t) as the endpoints approach t,
so the order characterization of limits gives the result.
-/

namespace Aux

private lemma exp_secant_right (t : ℝ) :
    Tendsto (fun y : ℝ => (Real.exp (-(2 * t)) - Real.exp (-(2 * y))) / (2 * (y - t)))
      (𝓝[>] t) (𝓝 (Real.exp (-(2 * t)))) := by
  have hg : HasDerivAt (fun s : ℝ => Real.exp (-(2 * s))) (-2 * Real.exp (-(2 * t))) t := by
    have hlin : HasDerivAt (fun s : ℝ => -(2 * s)) (-2) t := by
      have h0 : HasDerivAt (fun s : ℝ => (-2) * s) (-2) t := hasDerivAt_const_mul (-2 : ℝ)
      have heq : (fun s : ℝ => (-2) * s) = fun s : ℝ => -(2 * s) := by
        funext s; ring
      rw [heq] at h0
      exact h0
    have hcomp : HasDerivAt (fun s : ℝ => Real.exp (-(2 * s)))
        (Real.exp (-(2 * t)) * (-2)) t := hlin.exp
    have hval : Real.exp (-(2 * t)) * (-2) = -2 * Real.exp (-(2 * t)) := by ring
    rw [hval] at hcomp
    exact hcomp
  have hslope : Tendsto (slope (fun s : ℝ => Real.exp (-(2 * s))) t) (𝓝[>] t)
      (𝓝 (-2 * Real.exp (-(2 * t)))) := hg.tendsto_slope.mono_left (nhdsGT_le_nhdsNE t)
  have hmul : Tendsto (fun y : ℝ => (-(1 / 2 : ℝ)) * slope (fun s : ℝ => Real.exp (-(2 * s))) t y)
      (𝓝[>] t) (𝓝 ((-(1 / 2 : ℝ)) * (-2 * Real.exp (-(2 * t))))) :=
    hslope.const_mul _
  have hlim : (-(1 / 2 : ℝ)) * (-2 * Real.exp (-(2 * t))) = Real.exp (-(2 * t)) := by ring
  rw [hlim] at hmul
  refine Tendsto.congr' ?_ hmul
  filter_upwards [show ∀ᶠ y in 𝓝[>] t, t < y from self_mem_nhdsWithin] with y hy
  have hne : y - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt hy)
  rw [slope_def_field]
  field_simp [hne]
  ring

private lemma exp_secant_left (t : ℝ) :
    Tendsto (fun x : ℝ => (Real.exp (-(2 * x)) - Real.exp (-(2 * t))) / (2 * (t - x)))
      (𝓝[<] t) (𝓝 (Real.exp (-(2 * t)))) := by
  have hg : HasDerivAt (fun s : ℝ => Real.exp (-(2 * s))) (-2 * Real.exp (-(2 * t))) t := by
    have hlin : HasDerivAt (fun s : ℝ => -(2 * s)) (-2) t := by
      have h0 : HasDerivAt (fun s : ℝ => (-2) * s) (-2) t := hasDerivAt_const_mul (-2 : ℝ)
      have heq : (fun s : ℝ => (-2) * s) = fun s : ℝ => -(2 * s) := by
        funext s; ring
      rw [heq] at h0
      exact h0
    have hcomp : HasDerivAt (fun s : ℝ => Real.exp (-(2 * s)))
        (Real.exp (-(2 * t)) * (-2)) t := hlin.exp
    have hval : Real.exp (-(2 * t)) * (-2) = -2 * Real.exp (-(2 * t)) := by ring
    rw [hval] at hcomp
    exact hcomp
  have hslope : Tendsto (slope (fun s : ℝ => Real.exp (-(2 * s))) t) (𝓝[<] t)
      (𝓝 (-2 * Real.exp (-(2 * t)))) := hg.tendsto_slope.mono_left (nhdsLT_le_nhdsNE t)
  have hmul : Tendsto (fun x : ℝ => (-(1 / 2 : ℝ)) * slope (fun s : ℝ => Real.exp (-(2 * s))) t x)
      (𝓝[<] t) (𝓝 ((-(1 / 2 : ℝ)) * (-2 * Real.exp (-(2 * t))))) :=
    hslope.const_mul _
  have hlim : (-(1 / 2 : ℝ)) * (-2 * Real.exp (-(2 * t))) = Real.exp (-(2 * t)) := by ring
  rw [hlim] at hmul
  refine Tendsto.congr' ?_ hmul
  filter_upwards [show ∀ᶠ x in 𝓝[<] t, x < t from self_mem_nhdsWithin] with x hx
  have hne : x - t ≠ 0 := sub_ne_zero.mpr (ne_of_lt hx)
  rw [slope_def_field]
  have htx : t - x = -(x - t) := by ring
  rw [htx]
  field_simp [hne]

end Aux

theorem OMA.solution : OMA.R_oeis_a051699_R1_H1_R1_H1_R1.H4 := by
  intro F D hF hD t ht
  rw [tendsto_order]
  constructor
  · intro a ha
    have hR := Aux.exp_secant_right t
    have hmem : ∀ᶠ y in 𝓝[>] t, t < y := self_mem_nhdsWithin
    have hev : ∀ᶠ y in 𝓝[>] t,
        a < (Real.exp (-(2 * t)) - Real.exp (-(2 * y))) / (2 * (y - t)) :=
      hR.eventually (Ioi_mem_nhds ha)
    obtain ⟨y, hty, hsec⟩ := (hmem.and hev).exists
    have hpos : 0 < 2 * (y - t) := by nlinarith
    have hL : Tendsto (fun n : ℕ => (F n t - F n y) / (2 * (y - t))) atTop
        (𝓝 ((Real.exp (-(2 * t)) - Real.exp (-(2 * y))) / (2 * (y - t)))) := by
      have hnum : Tendsto (fun n : ℕ => F n t - F n y) atTop
          (𝓝 (Real.exp (-(2 * t)) - Real.exp (-(2 * y)))) :=
        (hF t ht).sub (hF y (by linarith))
      simpa only [div_eq_mul_inv] using hnum.mul_const (2 * (y - t))⁻¹
    have hsec' : ∀ᶠ n : ℕ in atTop, a < (F n t - F n y) / (2 * (y - t)) :=
      hL.eventually (Ioi_mem_nhds hsec)
    filter_upwards [hsec'] with n hn
    have hineq := (hD n t y ht hty).2
    have hle : (F n t - F n y) / (2 * (y - t)) ≤ D n t := by
      rw [div_le_iff₀ hpos]
      calc F n t - F n y ≤ 2 * (y - t) * D n t := hineq
        _ = D n t * (2 * (y - t)) := by ring
    exact lt_of_lt_of_le hn hle
  · intro b hb
    have hLft := Aux.exp_secant_left t
    have hmem : ∀ᶠ x in 𝓝[<] t, x < t := self_mem_nhdsWithin
    have hev : ∀ᶠ x in 𝓝[<] t,
        (Real.exp (-(2 * x)) - Real.exp (-(2 * t))) / (2 * (t - x)) < b :=
      hLft.eventually (Iio_mem_nhds hb)
    have hxpos_ev : ∀ᶠ x in 𝓝[<] t, 0 < x :=
      eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds ht)
    obtain ⟨x, hxt, hposx, hsec⟩ := (hmem.and (hxpos_ev.and hev)).exists
    have hpos : 0 < 2 * (t - x) := by nlinarith
    have hU : Tendsto (fun n : ℕ => (F n x - F n t) / (2 * (t - x))) atTop
        (𝓝 ((Real.exp (-(2 * x)) - Real.exp (-(2 * t))) / (2 * (t - x)))) := by
      have hnum : Tendsto (fun n : ℕ => F n x - F n t) atTop
          (𝓝 (Real.exp (-(2 * x)) - Real.exp (-(2 * t)))) :=
        (hF x hposx).sub (hF t ht)
      simpa only [div_eq_mul_inv] using hnum.mul_const (2 * (t - x))⁻¹
    have hsec' : ∀ᶠ n : ℕ in atTop, (F n x - F n t) / (2 * (t - x)) < b :=
      hU.eventually (Iio_mem_nhds hsec)
    filter_upwards [hsec'] with n hn
    have hineq := (hD n x t (by linarith) hxt).1
    have hle : D n t ≤ (F n x - F n t) / (2 * (t - x)) := by
      rw [le_div_iff₀ hpos]
      calc D n t * (2 * (t - x)) = 2 * (t - x) * D n t := by ring
        _ ≤ F n x - F n t := hineq
    exact lt_of_le_of_lt hle hn
