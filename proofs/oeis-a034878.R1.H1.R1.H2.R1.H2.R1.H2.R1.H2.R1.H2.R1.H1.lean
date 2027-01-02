import OMAReductions.R_oeis_a034878_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Parts of this file are adapted from proofs/oeis-a034878.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean
-- by @qwe75983 with OpenAI Codex: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a034878.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean

/-!
For each even k in (1200,2400], a prime q <= k is found near k; the prime-free
gap forces d <= k - q <= 33. The product of the last k-q integers is then
checked not to be divisible by 36!, nor by 23!, 29! or 31! when the respective
prime divides k-1. The exceptional even input k = 1358 is excluded by the prime
97 dividing k and 97! exceeding the 31-length descending product from 1358.
-/

namespace OMA.A034878Band2400

private def seek : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n => if n.minFac == n then n else seek fuel (n - 2)

private def check (k : ℕ) : Bool :=
  if k = 1358 then true else
    let q := seek 30 (k - 1)
    let v := k.descFactorial (k - q)
    decide (2 ≤ q ∧ q.minFac = q ∧ q ≤ k ∧ ¬ (36 : ℕ).factorial ∣ v) &&
    decide (23 ∣ k - 1 → ¬ (23 : ℕ).factorial ∣ v) &&
    decide (29 ∣ k - 1 → ¬ (29 : ℕ).factorial ∣ v) &&
    decide (31 ∣ k - 1 → ¬ (31 : ℕ).factorial ∣ v)

set_option maxHeartbeats 3000000 in
private theorem checked : (List.range 600).all (fun i => check (1202 + 2 * i)) = true := by
  decide +kernel

private lemma obstruction (k : ℕ) (hl : 1200 < k) (hu : k ≤ 2400) (he : 2 ∣ k) :
    k = 1358 ∨ ∃ q : ℕ, q.Prime ∧ q ≤ k ∧ ¬ (36 : ℕ).factorial ∣ k.descFactorial (k - q) ∧
      (23 ∣ k - 1 → ¬ (23 : ℕ).factorial ∣ k.descFactorial (k - q)) ∧
      (29 ∣ k - 1 → ¬ (29 : ℕ).factorial ∣ k.descFactorial (k - q)) ∧
      (31 ∣ k - 1 → ¬ (31 : ℕ).factorial ∣ k.descFactorial (k - q)) := by
  by_cases hk : k = 1358
  · exact Or.inl hk
  right
  let i := k / 2 - 601
  have hi : i < 600 := by dsimp [i]; omega
  have h := List.all_eq_true.mp checked i (List.mem_range.mpr hi)
  rw [show 1202 + 2 * i = k by dsimp [i]; omega] at h
  simp only [check, if_neg hk, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨hq, hmin, hle, h36, h23, h29, h31⟩ := h
  exact ⟨_, Nat.prime_def_minFac.mpr ⟨hq, hmin⟩, hle, h36, h23, h29, h31⟩

private theorem prime_le_of_dvd_factorials {r : ℕ} (hr : r.Prime) (l : List ℕ)
    (h : r ∣ (l.map Nat.factorial).prod) : ∃ a ∈ l, r ≤ a := by
  induction l with
  | nil => exact (hr.not_dvd_one (by simpa using h)).elim
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons] at h
    rcases hr.dvd_mul.mp h with ha | ht
    · exact ⟨a, List.mem_cons_self .., hr.dvd_factorial.mp ha⟩
    · obtain ⟨b, hb, hle⟩ := ih ht
      exact ⟨b, List.mem_cons_of_mem _ hb, hle⟩

end OMA.A034878Band2400

open OMA.A034878Band2400 in
theorem OMA.solution : OMA.R_oeis_a034878_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k d p m hl hu _ he hd2 _ hgap hp hp19 hpdiv hpne hpm hpow hprod
  rcases obstruction k hl hu he with hk1358 | ⟨q, hq, hqk, h36, h23, h29, h31⟩
  · subst k
    have hd31 : d ≤ 31 := by
      by_contra! hd
      exact hgap 1327 (by omega) (by omega) (by decide +kernel)
    have hkdvd : 1358 ∣ Nat.descFactorial 1358 d := by
      have hmul := Nat.descFactorial_mul_descFactorial (n := 1358) (k := 1) (m := d) (by omega)
      rw [Nat.descFactorial_one] at hmul
      exact ⟨(1358 - 1).descFactorial (d - 1), by rw [Nat.mul_comm]; exact hmul.symm⟩
    have h97dvd : 97 ∣ Nat.descFactorial 1358 d :=
      dvd_trans (by decide : 97 ∣ 1358) hkdvd
    obtain ⟨l, hlst⟩ := hprod
    have hp97 : (97 : ℕ).Prime := by decide +kernel
    have h97fact : (97 : ℕ).factorial ∣ Nat.descFactorial 1358 d := by
      rw [hlst] at h97dvd
      rcases hp97.dvd_mul.mp h97dvd with hm | hl
      · have hle : 97 ≤ m := hp97.dvd_factorial.mp hm
        exact (Nat.factorial_dvd_factorial hle).trans (by
          rw [hlst]
          exact dvd_mul_right _ _)
      · obtain ⟨a, ha, hle⟩ := prime_le_of_dvd_factorials hp97 l hl
        have ha_dvd : a.factorial ∣ Nat.descFactorial 1358 d := by
          rw [hlst]
          exact dvd_mul_of_dvd_right (List.dvd_prod (List.mem_map.mpr ⟨a, ha, rfl⟩)) _
        exact (Nat.factorial_dvd_factorial hle).trans ha_dvd
    have hle31 : Nat.descFactorial 1358 d ≤ Nat.descFactorial 1358 31 := by
      have hmul := Nat.descFactorial_mul_descFactorial (n := 1358) (k := d) (m := 31) hd31
      have hpos : 0 < (1358 - d).descFactorial (31 - d) :=
        Nat.descFactorial_pos.mpr (by omega)
      rw [← hmul]
      exact Nat.le_mul_of_pos_left _ hpos
    have h97lt : Nat.descFactorial 1358 31 < (97 : ℕ).factorial := by decide +kernel
    have hle97 : (97 : ℕ).factorial ≤ Nat.descFactorial 1358 d :=
      Nat.le_of_dvd (Nat.descFactorial_pos.mpr (by omega)) h97fact
    omega
  · have hlen : d ≤ k - q := by
      by_contra! hd
      exact hgap q (by omega) hqk hq
    obtain ⟨l, hlst⟩ := hprod
    have htail : p.factorial ∣ k.descFactorial (k - q) := by
      calc
        p.factorial ∣ m.factorial := Nat.factorial_dvd_factorial hpm
        _ ∣ k.descFactorial d := ⟨(l.map Nat.factorial).prod, hlst⟩
        _ ∣ k.descFactorial (k - q) := by
          rw [← Nat.descFactorial_mul_descFactorial (n := k) hlen]
          exact dvd_mul_left _ _
    by_cases h36p : 36 ≤ p
    · exact (h36 ((Nat.factorial_dvd_factorial h36p).trans htail)).elim
    · have hpcase : p = 23 ∨ p = 29 ∨ p = 31 := by
        interval_cases p <;> first | decide | exact absurd hp (by decide)
      rcases hpcase with rfl | rfl | rfl
      · exact (h23 hpdiv htail).elim
      · exact (h29 hpdiv htail).elim
      · exact (h31 hpdiv htail).elim
