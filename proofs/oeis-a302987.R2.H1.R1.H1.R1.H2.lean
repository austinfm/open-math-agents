import OMAReductions.R_oeis_a302987_R2_H1_R1_H1_R1

/-!
For e = gcd (t*q*r-2) (r-1), positivity gives e>0 and writing
r-1 = 4*e*v yields v>0. Since t*q*r-2 = t*q*(r-1) + (t*q-2),
e divides t*q-2, so b = (t*q-2)/e is positive and t*q = b*e+2.
Also q<r gives b < 4*v*t, and gcd(t*q-2, r-1) = e gives b coprime to 4*v.
-/

namespace Aux

theorem a302987_H2 : ∀ t q r : ℕ, 5 ≤ t → 5 < q → q < r →
  let e := Nat.gcd (t*q*r-2) (r-1)
  4*e ∣ r-1 →
  ∃ v b : ℕ, 0 < v ∧ 0 < b ∧ b < 4*v*t ∧ b.Coprime (4*v) ∧
    r = 4*v*e+1 ∧ t*q = b*e+2 := by
  intro t q r ht hq hqr
  dsimp only
  set e := Nat.gcd (t*q*r-2) (r-1) with he
  intro hdiv
  have hrpos : 0 < r - 1 := by omega
  have hepos : 0 < e := by
    rw [he]
    exact Nat.gcd_pos_of_pos_right (t*q*r-2) hrpos
  have hq6 : 6 ≤ q := by omega
  have htq2 : 2 ≤ t*q := by
    have : 2 ≤ 5*6 := by norm_num
    exact le_trans this (Nat.mul_le_mul ht hq6)
  have htq30 : 30 ≤ t*q := Nat.mul_le_mul ht hq6
  have hr1 : 1 ≤ r := by omega
  have heA : e ∣ t*q*r - 2 := by
    rw [he]
    exact Nat.gcd_dvd_left _ _
  have heB : e ∣ r - 1 := by
    rw [he]
    exact Nat.gcd_dvd_right _ _
  have hA : t*q*r - 2 = t*q*(r-1) + (t*q-2) := by
    have h1 : t*q*(r-1) = t*q*r - t*q := by
      rw [Nat.mul_sub_left_distrib]
      simp
    have hle : t*q ≤ t*q*r := by
      calc t*q = t*q*1 := by ring
        _ ≤ t*q*r := Nat.mul_le_mul_left (t*q) hr1
    omega
  have he_tq : e ∣ t*q - 2 := by
    have hmul : e ∣ t*q*(r-1) := dvd_mul_of_dvd_right heB (t*q)
    have h2 := Nat.dvd_sub heA hmul
    rwa [hA, Nat.add_sub_cancel_left] at h2
  rcases hdiv with ⟨v, hv⟩
  have hvpos : 0 < v := by
    rcases Nat.eq_zero_or_pos v with h | h
    · subst v
      simp at hv
      omega
    · exact h
  let b := (t*q - 2) / e
  have hbdef : b = (t*q - 2) / e := rfl
  have hbm : b * e = t*q - 2 := by
    rw [hbdef]
    exact Nat.div_mul_cancel he_tq
  have hbpos : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · rw [h] at hbm
      simp at hbm
      omega
    · exact h
  have hle : t*q ≤ 4*v*t*e := by
    have hqle : q ≤ r - 1 := by omega
    calc t*q ≤ t*(r-1) := Nat.mul_le_mul_left t hqle
      _ = t*(4*e*v) := by rw [hv]
      _ = 4*v*t*e := by ring
  have hlt : b < 4*v*t := by
    apply Nat.lt_of_mul_lt_mul_right (a := e)
    rw [hbm]
    exact lt_of_lt_of_le (by omega : t*q - 2 < t*q) hle
  have hgcd_eq : Nat.gcd (t*q-2) (r-1) = e := by
    apply Nat.dvd_antisymm
    · rw [he]
      apply Nat.dvd_gcd
      · have hd1 : Nat.gcd (t*q-2) (r-1) ∣ t*q - 2 := Nat.gcd_dvd_left _ _
        have hd2 : Nat.gcd (t*q-2) (r-1) ∣ r - 1 := Nat.gcd_dvd_right _ _
        have hm : Nat.gcd (t*q-2) (r-1) ∣ t*q*(r-1) :=
          dvd_mul_of_dvd_right hd2 (t*q)
        rw [hA]
        exact Nat.dvd_add hm hd1
      · exact Nat.gcd_dvd_right _ _
    · exact Nat.dvd_gcd he_tq heB
  have h4v : (r-1)/e = 4*v := by
    rw [hv]
    have heq : 4*e*v = e*(4*v) := by ring
    rw [heq]
    exact Nat.mul_div_right (4*v) hepos
  have hcop : Nat.Coprime b (4*v) := by
    rw [hbdef, ← h4v]
    rw [← hgcd_eq]
    exact Nat.coprime_div_gcd_div_gcd (by rw [hgcd_eq]; exact hepos)
  have hvr : r = 4*v*e + 1 := by
    calc r = (r - 1) + 1 := by omega
      _ = 4*e*v + 1 := by rw [hv]
      _ = 4*v*e + 1 := by ring
  have hbt : t*q = b*e + 2 := by
    omega
  exact ⟨v, b, hvpos, hbpos, hlt, hcop, hvr, hbt⟩

end Aux

theorem OMA.solution :
    OMA.R_oeis_a302987_R2_H1_R1_H1_R1.H2 := by
  exact Aux.a302987_H2
