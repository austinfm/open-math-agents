import OMAReductions.R_oeis_a087677_R1_H1_R1_H1_R1_H3_R1_H2_R1

/-!
Let r_i be the remainder of n * E i modulo 3. The assumption that 3 never
divides n * E i makes r_i equal to 1 or 2, and the recurrence gives
n * E i = 3 * E (i+1) + r_i. Induction on t yields
n^t = 3^t * E t + sum_i 3^i n^(t-1-i) r_i. Taking the set S of indices
with r_i = 2, the weighted sum becomes sum_i w_i + sum_{i in S} w_i,
which is congruent to n^t modulo 3^t; hence the stated number is divisible
by 3^t.
-/

namespace Aux

open Finset

lemma digit_step (n : ℕ) (E : ℕ → ℕ) (hrec : ∀ i, E (i + 1) = n * E i / 3) (i : ℕ) :
    n * E i = 3 * E (i + 1) + (n * E i) % 3 := by
  have h := Nat.div_add_mod (n * E i) 3
  rw [← hrec i] at h
  omega

lemma digits_ident (n : ℕ) (E : ℕ → ℕ) (hE0 : E 0 = 1)
    (hrec : ∀ i, E (i + 1) = n * E i / 3) :
    ∀ t : ℕ, n^t = 3^t * E t +
      ∑ i ∈ range t, 3^i * n^(t - 1 - i) * ((n * E i) % 3) := by
  intro t
  induction t with
  | zero =>
      simp [hE0]
  | succ k ih =>
      have hstep (i : ℕ) : n * E i = 3 * E (i + 1) + (n * E i) % 3 :=
        digit_step n E hrec i
      have hterm : ∀ i ∈ range k,
          3^i * n^(k - i) * ((n * E i) % 3) =
            n * (3^i * n^(k - 1 - i) * ((n * E i) % 3)) := by
        intro i hi
        have hik : i < k := mem_range.mp hi
        have hexp : k - i = (k - 1 - i) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      calc
        n ^ (k + 1) = n * n ^ k := by rw [pow_succ']
        _ = n * (3^k * E k + ∑ i ∈ range k, 3^i * n^(k - 1 - i) * ((n * E i) % 3)) := by
              rw [ih]
        _ = n * (3^k * E k) +
              ∑ i ∈ range k, n * (3^i * n^(k - 1 - i) * ((n * E i) % 3)) := by
              rw [Nat.mul_add, Finset.mul_sum]
        _ = 3^k * (n * E k) +
              ∑ i ∈ range k, n * (3^i * n^(k - 1 - i) * ((n * E i) % 3)) := by
              ring
        _ = 3^k * (3 * E (k + 1) + (n * E k) % 3) +
              ∑ i ∈ range k, n * (3^i * n^(k - 1 - i) * ((n * E i) % 3)) := by
              conv_lhs => rw [hstep k]
        _ = (3 ^ (k + 1) * E (k + 1) + 3^k * ((n * E k) % 3)) +
              ∑ i ∈ range k, 3^i * n^(k - i) * ((n * E i) % 3) := by
              rw [Finset.sum_congr rfl (fun i hi => (hterm i hi).symm)]
              rw [pow_succ']
              ring
        _ = 3 ^ (k + 1) * E (k + 1) +
              ((∑ i ∈ range k, 3^i * n^(k - i) * ((n * E i) % 3)) +
                3^k * ((n * E k) % 3)) := by
              ring
        _ = 3 ^ (k + 1) * E (k + 1) +
              ∑ i ∈ range (k + 1), 3^i * n^(k + 1 - 1 - i) * ((n * E i) % 3) := by
              rw [Finset.sum_range_succ]
              simp

end Aux

open Finset

theorem OMA.solution : OMA.R_oeis_a087677_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
  classical
  intro n E hE0 hrec hnz t
  dsimp only
  let w : ℕ → ℕ := fun i => 3^i * n^(t - 1 - i)
  let r : ℕ → ℕ := fun i => (n * E i) % 3
  have hr12 : ∀ i, r i = 1 ∨ r i = 2 := by
    intro i
    have hlt : r i < 3 := Nat.mod_lt _ (by decide : 0 < 3)
    have hne : r i ≠ 0 := by
      intro h0
      exact hnz i (Nat.dvd_of_mod_eq_zero h0)
    omega
  set S : Finset ℕ := (range t).filter (fun i => r i = 2) with hS
  have hId := Aux.digits_ident n E hE0 hrec t
  have hwsum : (∑ i ∈ range t, w i * r i) =
      (∑ i ∈ range t, w i) + ∑ i ∈ S, w i := by
    calc
      (∑ i ∈ range t, w i * r i)
          = ∑ i ∈ range t, (w i + if r i = 2 then w i else 0) := by
            apply Finset.sum_congr rfl
            intro i hi
            rcases hr12 i with h | h
            · simp [h]
            · simp [h]
              ring
      _ = (∑ i ∈ range t, w i) + ∑ i ∈ range t, (if r i = 2 then w i else 0) := by
            rw [Finset.sum_add_distrib]
      _ = (∑ i ∈ range t, w i) + ∑ i ∈ S, w i := by
            rw [hS]
            rw [Finset.sum_filter]
  let rest : ℕ := (∑ i ∈ range t, w i) + ∑ i ∈ S, w i
  have hmodn : n^t ≡ rest [MOD 3^t] := by
    rw [hId]
    change 3^t * E t + ∑ i ∈ range t, w i * r i ≡ rest [MOD 3^t]
    rw [hwsum]
    have hzero : 3^t * E t ≡ 0 [MOD 3^t] := by
      rw [Nat.modEq_zero_iff_dvd]
      exact dvd_mul_right _ _
    have h := hzero.add_left rest
    rw [Nat.add_zero, Nat.add_comm rest (3^t * E t)] at h
    exact h
  have hq : n^t % 3^t ≡ n^t [MOD 3^t] := Nat.mod_modEq _ _
  have hrestq : rest ≡ n^t % 3^t [MOD 3^t] := hmodn.symm.trans hq.symm
  have h3pos : 0 < 3^t := by positivity
  have hqlt : n^t % 3^t < 3^t := Nat.mod_lt _ h3pos
  have hqadd : (3^t - n^t % 3^t) + n^t % 3^t = 3^t := by omega
  have h1 : (3^t - n^t % 3^t) + rest ≡ (3^t - n^t % 3^t) + n^t % 3^t [MOD 3^t] :=
    hrestq.add_left _
  have h1' : (3^t - n^t % 3^t) + rest ≡ 3^t [MOD 3^t] := by
    simpa [hqadd] using h1
  have h3 : (3^t : ℕ) ≡ 0 [MOD 3^t] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_refl (3^t))
  have h0 : (3^t - n^t % 3^t) + rest ≡ 0 [MOD 3^t] := h1'.trans h3
  refine ⟨S, ?_, ?_⟩
  · rw [hS]
    exact Finset.filter_subset _ _
  · rw [Nat.add_assoc]
    change 3^t ∣ (3^t - n^t % 3^t) + rest
    exact Nat.modEq_zero_iff_dvd.mp h0
