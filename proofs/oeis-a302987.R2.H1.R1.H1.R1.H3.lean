import OMAReductions.R_oeis_a302987_R2_H1_R1_H1_R1

/-!
Let A = t(q-1). From d | q-1 and d | t*q*r-2 we get d | t*r-2, which by
r = 4*v*e+1 is d | 4*v*t*e + (t-2). From t*q = b*e+2 we have
b*e - (t-2) = A, so d | b*e-(t-2). Adding gives d | e*(4*v*t+b); multiplying
by b and subtracting A*(4*v*t+b) gives d | (t-2)*(4*v*t+b).
-/

theorem OMA.solution :
    OMA.R_oeis_a302987_R2_H1_R1_H1_R1.H3 := by
  intro t q r d e v b ht hq hqr hr hb hd1 hd2
  have ht2 : 2 ≤ t := by omega
  have hq1n : 1 ≤ q := by omega
  have hqpos : 0 < q := by omega
  have hrpos : 0 < r := by omega
  have htq2 : 2 ≤ t * q := le_trans ht2 (Nat.le_mul_of_pos_right t hqpos)
  have htqr2 : 2 ≤ t * q * r := le_trans htq2 (Nat.le_mul_of_pos_right (t * q) hrpos)
  have hd1' : (d : ℤ) ∣ ((q - 1 : ℕ) : ℤ) := by exact_mod_cast hd1
  rw [Nat.cast_sub hq1n, Nat.cast_one] at hd1'
  have hd2' : (d : ℤ) ∣ ((t * q * r - 2 : ℕ) : ℤ) := by exact_mod_cast hd2
  rw [Nat.cast_sub htqr2, Nat.cast_ofNat] at hd2'
  push_cast at hd2'
  have hrZ : (r : ℤ) = 4 * (v : ℤ) * (e : ℤ) + 1 := by exact_mod_cast hr
  have hbZ : (t : ℤ) * (q : ℤ) = (b : ℤ) * (e : ℤ) + 2 := by exact_mod_cast hb
  let T : ℤ := t
  let Q : ℤ := q
  let R : ℤ := r
  let D : ℤ := d
  let E : ℤ := e
  let V : ℤ := v
  let B : ℤ := b
  have hd1z : D ∣ Q - 1 := hd1'
  have hd2z : D ∣ T * Q * R - 2 := hd2'
  have hr' : R = 4 * V * E + 1 := hrZ
  have hb' : T * Q = B * E + 2 := hbZ
  have hA : D ∣ T * (Q - 1) := dvd_mul_of_dvd_right hd1z T
  have hAr : D ∣ T * (Q - 1) * R := by
    obtain ⟨k, hk⟩ := hA
    exact ⟨k * R, by rw [hk]; ring⟩
  have hTR : D ∣ T * R - 2 := by
    have hsub := dvd_sub hd2z hAr
    have heq : T * Q * R - 2 - T * (Q - 1) * R = T * R - 2 := by ring
    rwa [heq] at hsub
  have hE : D ∣ 4 * V * T * E + (T - 2) := by
    rw [hr'] at hTR
    have heq : T * (4 * V * E + 1) - 2 = 4 * V * T * E + (T - 2) := by ring
    rwa [heq] at hTR
  have hBE : D ∣ B * E - (T - 2) := by
    have heq : B * E - (T - 2) = T * (Q - 1) := by
      rw [show B * E = T * Q - 2 by rw [hb']; ring]
      ring
    rw [heq]
    exact hA
  have hEX : D ∣ E * (4 * V * T + B) := by
    have hadd := dvd_add hE hBE
    have heq : 4 * V * T * E + (T - 2) + (B * E - (T - 2)) =
        E * (4 * V * T + B) := by ring
    rwa [heq] at hadd
  have hX : D ∣ B * (E * (4 * V * T + B)) := by
    obtain ⟨k, hk⟩ := hEX
    exact ⟨B * k, by rw [hk]; ring⟩
  have hterm : D ∣ T * (Q - 1) * (4 * V * T + B) := dvd_mul_of_dvd_left hA _
  have hfinalZ : D ∣ (T - 2) * (4 * V * T + B) := by
    have hsub := dvd_sub hX hterm
    have hbE : B * E = T * Q - 2 := by rw [hb']; ring
    have heq : B * (E * (4 * V * T + B)) -
        T * (Q - 1) * (4 * V * T + B) = (T - 2) * (4 * V * T + B) := by
      have h1 : B * (E * (4 * V * T + B)) = (B * E) * (4 * V * T + B) := by ring
      rw [h1, hbE]
      ring
    rwa [heq] at hsub
  have hcast : (((t - 2) * (4 * v * t + b) : ℕ) : ℤ) =
      (T - 2) * (4 * V * T + B) := by
    simp only [T, Q, R, D, E, V, B]
    push_cast [Nat.cast_sub ht2]
    ring
  rw [← hcast] at hfinalZ
  exact Int.natCast_dvd_natCast.mp hfinalZ
