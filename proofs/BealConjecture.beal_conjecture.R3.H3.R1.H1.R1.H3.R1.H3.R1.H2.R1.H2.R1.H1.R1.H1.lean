import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
For 10 < a <= 15, the equation implies t^r = (s^r)^4 - 5ab(s^r)^2 + 5(ab)^2
and hence t^r = (s^4)^r modulo a. The r-th power map on units of ZMod a
is injective because r >= 7 is prime and coprime to the totients 10, 4, 12, 6, 8.
Thus t = s^4 modulo a, so delta = s^4 - t is a positive multiple of a.
Comparing the power identity with the binomial lower bound and the height
inequality s^(4r) <= 16 t^r gives r * s^(r-4) <= 80; hence r = 7 and s = 2.
Then delta + t = 16 contradicts delta >= a >= 11 and t >= 11.
-/

namespace Aux

lemma geom_lower (x y n : ℕ) (hxy : y ≤ x) (hn : 1 ≤ n) :
    n * y ^ (n - 1) * (x - y) ≤ x ^ n - y ^ n := by
  have hsum : (∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)) * (x - y) =
      x ^ n - y ^ n :=
    geom_sum₂_mul_of_ge hxy n
  rw [← hsum]
  have hle : n * y ^ (n - 1) ≤
      ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i) := by
    calc n * y ^ (n - 1) = ∑ _i ∈ Finset.range n, y ^ (n - 1) := by
          simp [Finset.card_range, mul_comm]
      _ ≤ ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i) := by
          apply Finset.sum_le_sum
          intro i hi
          have hin : i < n := Finset.mem_range.mp hi
          have heq : y ^ (n - 1) = y ^ i * y ^ (n - 1 - i) := by
            rw [← pow_add]
            congr 1
            omega
          rw [heq]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hxy i)
  exact Nat.mul_le_mul_right (x - y) hle

lemma unit_pow_eq_one {a r : ℕ} (ha11 : 11 ≤ a) (ha15 : a ≤ 15)
    (hrp : r.Prime) (hr7 : 7 ≤ r) (x : (ZMod a)ˣ) (hxr : x ^ r = 1) : x = 1 := by
  haveI : NeZero a := ⟨by omega⟩
  have hcard : Fintype.card (ZMod a)ˣ = Nat.totient a := ZMod.card_units_eq_totient a
  have hcop : Nat.Coprime r (Fintype.card (ZMod a)ˣ) := by
    rw [hcard]
    rw [hrp.coprime_iff_not_dvd]
    intro hd
    have htotpos : 0 < Nat.totient a := Nat.totient_pos.mpr (by omega)
    have htot_le : Nat.totient a ≤ 12 := by
      interval_cases a <;> decide +kernel
    have htot_even : Even (Nat.totient a) := Nat.totient_even (by omega)
    obtain ⟨k, hk⟩ := hd
    have hkpos : 0 < k := by
      by_contra hk0
      have : k = 0 := by omega
      rw [this, mul_zero] at hk
      omega
    have hk1 : k = 1 := by
      by_contra hk_ne
      have hk2 : 2 ≤ k := by omega
      have h14 : 14 ≤ r * k := by
        have := Nat.mul_le_mul hr7 hk2
        norm_num at this
        exact this
      omega
    rw [hk1, mul_one] at hk
    rw [hk] at htot_even
    have hodd : Odd r := hrp.odd_of_ne_two (by omega)
    rcases htot_even with ⟨u, hu⟩
    rcases hodd with ⟨v, hv⟩
    omega
  have hord_r : orderOf x ∣ r := orderOf_dvd_iff_pow_eq_one.mpr hxr
  have hord_card : orderOf x ∣ Fintype.card (ZMod a)ˣ := orderOf_dvd_card
  have hgcd : Nat.gcd r (Fintype.card (ZMod a)ˣ) = 1 := hcop
  have hdvd : orderOf x ∣ 1 := by
    rw [← hgcd]
    exact Nat.dvd_gcd hord_r hord_card
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd)

end Aux

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro a b r s t ha10 ha15 hb hcop hrp hr7 h5 hN hs2 ht11raw ht10 ht2
    hcopus hcubs hcst hq htltraw hs16raw hparity hmod1 hsqr h2s heq hmod2
  exfalso
  have ha0 : 0 < a := by omega
  have hs0 : 0 < s := by omega
  have ht0 : 0 < t := by omega
  have ht11 : 11 ≤ t := by norm_num at ht11raw; exact ht11raw
  have ht4 : t < s ^ 4 := by norm_num at htltraw; exact htltraw
  have hs16 : (s ^ 4) ^ r ≤ 16 * t ^ r := by
    norm_num at hs16raw
    exact hs16raw
  have hpow4 : (s ^ 4) ^ r = (s ^ r) ^ 4 := by
    calc (s ^ 4) ^ r = s ^ (4 * r) := by rw [← pow_mul]
      _ = s ^ (r * 4) := by rw [Nat.mul_comm]
      _ = (s ^ r) ^ 4 := by rw [← pow_mul]
  -- Congruence modulo a: t^r = (s^4)^r in ZMod a
  have hcast2 : (t : ZMod a) ^ r = ((s : ZMod a) ^ 4) ^ r := by
    have hcast := congrArg (fun n : ℕ => (n : ZMod a)) heq
    have haz : (a : ZMod a) = 0 := by simp
    push_cast at hcast
    rw [haz] at hcast
    have htmp : (t : ZMod a) ^ r = ((s : ZMod a) ^ r) ^ 4 := by
      simpa using hcast
    calc (t : ZMod a) ^ r = ((s : ZMod a) ^ r) ^ 4 := htmp
      _ = (s : ZMod a) ^ (r * 4) := by rw [← pow_mul]
      _ = (s : ZMod a) ^ (4 * r) := by rw [Nat.mul_comm]
      _ = ((s : ZMod a) ^ 4) ^ r := by rw [← pow_mul]
  have hsu : IsUnit (s : ZMod a) := by
    rw [ZMod.isUnit_iff_coprime]
    exact hcopus.symm
  have hsu4 : IsUnit ((s : ZMod a) ^ 4) := hsu.pow 4
  have htrunit : IsUnit ((t : ZMod a) ^ r) := by
    rw [hcast2]
    exact hsu4.pow r
  have htu : IsUnit (t : ZMod a) := (isUnit_pow_iff (by omega : r ≠ 0)).mp htrunit
  let su : (ZMod a)ˣ := hsu.unit
  let tu : (ZMod a)ˣ := htu.unit
  let vu : (ZMod a)ˣ := su ^ 4
  have hsu_coe : (su : ZMod a) = (s : ZMod a) := hsu.unit_spec
  have htu_coe : (tu : ZMod a) = (t : ZMod a) := htu.unit_spec
  have hvu_coe : (vu : ZMod a) = ((s : ZMod a) ^ 4) := by
    simp [vu, su, hsu_coe]
  have htpow_units : tu ^ r = vu ^ r := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val]
    rw [htu_coe, hvu_coe]
    exact hcast2
  let x : (ZMod a)ˣ := tu * vu⁻¹
  have hxr : x ^ r = 1 := by
    change (tu * vu⁻¹) ^ r = 1
    have hcomm : Commute tu vu⁻¹ := Commute.all tu vu⁻¹
    rw [hcomm.mul_pow r, htpow_units, inv_pow, mul_inv_cancel]
  have hx1 : x = 1 := Aux.unit_pow_eq_one (by omega : 11 ≤ a) ha15 hrp hr7 x hxr
  have htu_eq_vu : tu = vu := by
    have hx' : tu * vu⁻¹ = 1 := hx1
    calc tu = (tu * vu⁻¹) * vu := by group
      _ = 1 * vu := by rw [hx']
      _ = vu := one_mul _
  have hcast_eq : (t : ZMod a) = (s : ZMod a) ^ 4 := by
    calc (t : ZMod a) = (tu : ZMod a) := htu_coe.symm
      _ = (vu : ZMod a) := by rw [htu_eq_vu]
      _ = (s : ZMod a) ^ 4 := hvu_coe
  -- delta = s^4 - t is a positive multiple of a
  have hδpos : 0 < s ^ 4 - t := by omega
  have hδcast : ((s ^ 4 - t : ℕ) : ZMod a) = 0 := by
    rw [Nat.cast_sub (Nat.le_of_lt ht4)]
    push_cast
    rw [hcast_eq]
    ring
  have hδdvd : a ∣ s ^ 4 - t := (ZMod.natCast_eq_zero_iff (s ^ 4 - t) a).mp hδcast
  have hδge : a ≤ s ^ 4 - t := Nat.le_of_dvd hδpos hδdvd
  -- upper bound on (s^r)^4 - t^r
  have hble : b ≤ s ^ r := by omega
  have hp_le : a * b ≤ a * s ^ r := Nat.mul_le_mul_left a hble
  have htr_lt : t ^ r < (s ^ 4) ^ r := Nat.pow_lt_pow_left ht4 (by omega : r ≠ 0)
  have hdiff : (s ^ r) ^ 4 - t ^ r ≤ 5 * (a * b) * (s ^ r) ^ 2 := by
    have hle4 : t ^ r ≤ (s ^ r) ^ 4 := by
      rw [← hpow4]
      exact Nat.le_of_lt htr_lt
    omega
  -- binomial lower bound on (s^4)^r - t^r
  have hgeom := Aux.geom_lower (s ^ 4) t r (Nat.le_of_lt ht4) (by omega : 1 ≤ r)
  have hgeom2 : r * (s ^ 4 - t) * t ^ (r - 1) ≤ (s ^ r) ^ 4 - t ^ r := by
    calc r * (s ^ 4 - t) * t ^ (r - 1) = r * t ^ (r - 1) * (s ^ 4 - t) := by ring
      _ ≤ (s ^ 4) ^ r - t ^ r := hgeom
      _ = (s ^ r) ^ 4 - t ^ r := by rw [hpow4]
  have hbound1 : r * (s ^ 4 - t) * t ^ (r - 1) ≤ 5 * a * (s ^ r) ^ 3 := by
    calc r * (s ^ 4 - t) * t ^ (r - 1) ≤ (s ^ r) ^ 4 - t ^ r := hgeom2
      _ ≤ 5 * (a * b) * (s ^ r) ^ 2 := hdiff
      _ = 5 * ((a * b) * (s ^ r) ^ 2) := by ring
      _ ≤ 5 * ((a * s ^ r) * (s ^ r) ^ 2) :=
            Nat.mul_le_mul_left 5 (Nat.mul_le_mul_right ((s ^ r) ^ 2) hp_le)
      _ = 5 * (a * s ^ r) * (s ^ r) ^ 2 := by ring
      _ = 5 * a * (s ^ r) ^ 3 := by ring
  -- lower bound on t^(r-1) from s^(4r) <= 16 t^r and t < s^4
  have htpow_split : t ^ r = t * t ^ (r - 1) := by
    calc t ^ r = t ^ (r - 1) * t := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r)]
      _ = t * t ^ (r - 1) := by rw [mul_comm]
  have htr_lt_s4 : t ^ r < s ^ 4 * t ^ (r - 1) := by
    calc t ^ r = t * t ^ (r - 1) := htpow_split
      _ < s ^ 4 * t ^ (r - 1) :=
          Nat.mul_lt_mul_of_pos_right ht4 (pow_pos ht0 (r - 1))
  have hsr_rearr : (s ^ 4) ^ r = s ^ 4 * s ^ (4 * (r - 1)) := by
    have hexp : 4 * r = 4 + 4 * (r - 1) := by omega
    calc (s ^ 4) ^ r = s ^ (4 * r) := by rw [← pow_mul]
      _ = s ^ (4 + 4 * (r - 1)) := by rw [hexp]
      _ = s ^ 4 * s ^ (4 * (r - 1)) := by rw [pow_add]
  have hlow : s ^ (4 * (r - 1)) ≤ 16 * t ^ (r - 1) := by
    have hlt : s ^ 4 * s ^ (4 * (r - 1)) < s ^ 4 * (16 * t ^ (r - 1)) := by
      calc s ^ 4 * s ^ (4 * (r - 1)) = (s ^ 4) ^ r := hsr_rearr.symm
        _ ≤ 16 * t ^ r := hs16
        _ < 16 * (s ^ 4 * t ^ (r - 1)) :=
            Nat.mul_lt_mul_of_pos_left htr_lt_s4 (by norm_num)
        _ = s ^ 4 * (16 * t ^ (r - 1)) := by ring
    exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left hlt)
  have hbound2 : r * (s ^ 4 - t) * s ^ (4 * (r - 1)) ≤ 80 * a * (s ^ r) ^ 3 := by
    have h1 : r * (s ^ 4 - t) * s ^ (4 * (r - 1)) ≤
        r * (s ^ 4 - t) * (16 * t ^ (r - 1)) :=
      Nat.mul_le_mul_left (r * (s ^ 4 - t)) hlow
    have h3 : 16 * (r * (s ^ 4 - t) * t ^ (r - 1)) ≤
        16 * (5 * a * (s ^ r) ^ 3) := Nat.mul_le_mul_left 16 hbound1
    calc r * (s ^ 4 - t) * s ^ (4 * (r - 1))
        ≤ r * (s ^ 4 - t) * (16 * t ^ (r - 1)) := h1
      _ = 16 * (r * (s ^ 4 - t) * t ^ (r - 1)) := by ring
      _ ≤ 16 * (5 * a * (s ^ r) ^ 3) := h3
      _ = 80 * a * (s ^ r) ^ 3 := by ring
  have hbound3 : r * a * s ^ (4 * (r - 1)) ≤ 80 * a * (s ^ r) ^ 3 := by
    calc r * a * s ^ (4 * (r - 1)) ≤ r * (s ^ 4 - t) * s ^ (4 * (r - 1)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left r hδge)
      _ ≤ 80 * a * (s ^ r) ^ 3 := hbound2
  have hcancel_a : r * s ^ (4 * (r - 1)) ≤ 80 * (s ^ r) ^ 3 := by
    have h1 : a * (r * s ^ (4 * (r - 1))) ≤ a * (80 * (s ^ r) ^ 3) := by
      calc a * (r * s ^ (4 * (r - 1))) = r * a * s ^ (4 * (r - 1)) := by ring
        _ ≤ 80 * a * (s ^ r) ^ 3 := hbound3
        _ = a * (80 * (s ^ r) ^ 3) := by ring
    exact Nat.le_of_mul_le_mul_left h1 ha0
  have hrewrite : s ^ (4 * (r - 1)) = (s ^ r) ^ 3 * s ^ (r - 4) := by
    have hexp : 4 * (r - 1) = 3 * r + (r - 4) := by omega
    have hpow3 : (s ^ r) ^ 3 = s ^ (3 * r) := by
      rw [← pow_mul, Nat.mul_comm r 3]
    calc s ^ (4 * (r - 1)) = s ^ (3 * r + (r - 4)) := by rw [hexp]
      _ = s ^ (3 * r) * s ^ (r - 4) := by rw [pow_add]
      _ = (s ^ r) ^ 3 * s ^ (r - 4) := by rw [hpow3]
  have hcancel_s : r * s ^ (r - 4) ≤ 80 := by
    have h1 : (r * s ^ (r - 4)) * (s ^ r) ^ 3 ≤ 80 * (s ^ r) ^ 3 := by
      calc (r * s ^ (r - 4)) * (s ^ r) ^ 3 = r * s ^ (4 * (r - 1)) := by
            rw [hrewrite]
            ring
        _ ≤ 80 * (s ^ r) ^ 3 := hcancel_a
    exact Nat.le_of_mul_le_mul_right h1 (pow_pos (pow_pos hs0 r) 3)
  -- r * s^(r-4) <= 80 forces r = 7 and s = 2
  have hr_le : r ≤ 10 := by
    by_contra h
    have hr11 : 11 ≤ r := by omega
    have hpow : 2 ^ (r - 4) ≤ s ^ (r - 4) := Nat.pow_le_pow_left hs2 _
    have h2pow : 128 ≤ 2 ^ (r - 4) := by
      calc 128 = 2 ^ 7 := by norm_num
        _ ≤ 2 ^ (r - 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hmul : 11 * 2 ^ (r - 4) ≤ r * s ^ (r - 4) := Nat.mul_le_mul hr11 hpow
    omega
  interval_cases r
  · have hs_eq : s = 2 := by
      by_contra hne
      have hs3 : 3 ≤ s := by omega
      have h27 : 27 ≤ s ^ 3 := by
        calc 27 = 3 ^ 3 := by norm_num
          _ ≤ s ^ 3 := Nat.pow_le_pow_left hs3 3
      norm_num at hcancel_s
      omega
    subst hs_eq
    norm_num at ht4 hδge
    omega
  all_goals norm_num at hrp
