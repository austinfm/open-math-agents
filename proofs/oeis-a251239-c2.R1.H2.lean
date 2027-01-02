import OMAReductions.R_oeis_a251239_c2_R1
import Mathlib
-- Parts of this file are adapted from proofs/oeis-a251239.R2.lean
-- by @vick33: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a251239.R2.lean

/-!
For primes p > 7 there is a first multiple of p in the Yellowstone sequence.
A first hit of a fresh prime q has the form minFac(Y(n+2))*q, so a smaller fresh
prime p gives a smaller admissible candidate and must have occurred earlier.
Unbounded prime factors then give existence of a first hit, and this replacement
argument also orders the first hits of primes increasingly.
-/

namespace Aux

open OMA.S_oeis_a251239_c2

lemma row_succ (n : ℕ) : rowList (n + 1) = rowList n ++ [next (rowList n)] := rfl

lemma row_length (n : ℕ) : (rowList n).length = n + 3 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [row_succ, List.length_append, ih]; simp

lemma row_get_mono {n k i : ℕ} (hnk : n ≤ k) (hi : i < n + 3) :
    (rowList k).getD i 0 = (rowList n).getD i 0 := by
  induction k, hnk using Nat.le_induction with
  | base => rfl
  | succ k hnk ih =>
    rw [row_succ, List.getD_append, ih]
    simpa [row_length] using (show i < k + 3 by omega)

lemma row_get {n i : ℕ} (hi : i < n + 3) : (rowList n).getD i 0 = Y (i + 1) := by
  unfold Y
  rw [Nat.add_sub_cancel]
  rcases le_total (i + 1) n with h | h
  · exact row_get_mono h (by omega)
  · exact (row_get_mono h hi).symm

lemma y_zero : Y 1 = 1 := rfl

lemma y_one : Y 2 = 2 := by
  rw [← row_get (n := 0) (by decide : 1 < 0 + 3)]
  rfl

lemma y_two : Y 3 = 3 := by
  rw [← row_get (n := 0) (by decide : 2 < 0 + 3)]
  rfl

lemma y_next (n : ℕ) : Y (n + 4) = next (rowList n) := by
  rw [← row_get (n := n + 1) (by omega : n + 3 < n + 1 + 3), row_succ]
  unfold List.getD
  rw [List.getElem?_append_right (by rw [row_length]), row_length, Nat.sub_self]
  rfl

lemma row_last (n : ℕ) : (rowList n).getLastD 0 = Y (n + 3) := by
  cases n with
  | zero => exact y_two.symm
  | succ n =>
    rw [row_succ, List.getLastD_concat]
    exact (y_next n).symm

lemma row_prev (n : ℕ) : (rowList n).dropLast.getLastD 0 = Y (n + 2) := by
  cases n with
  | zero => exact y_one.symm
  | succ n => rw [row_succ, List.dropLast_concat, row_last]

lemma row_mem {n x : ℕ} : x ∈ rowList n ↔ ∃ i < n + 3, Y (i + 1) = x := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, he⟩
    have hi' : i < n + 3 := by simpa [row_length] using hi
    have hg := List.getD_eq_getElem (rowList n) 0 hi
    exact ⟨i, hi', (row_get hi').symm.trans (hg.trans he)⟩
  · rintro ⟨i, hi, he⟩
    have hi' : i < (rowList n).length := by simpa [row_length] using hi
    have hg := List.getD_eq_getElem (rowList n) 0 hi'
    exact ⟨i, hi', hg.symm.trans ((row_get hi).trans he)⟩

lemma next_eq_sInf (n : ℕ) :
    next (rowList n) =
      sInf {x | x ∉ rowList n ∧ (Y (n + 3)).Coprime x ∧ 1 < (Y (n + 2)).gcd x} := by
  unfold next Nat.Coprime
  rw [row_last, row_prev]

lemma cand_nonempty {n : ℕ} (ha : 1 < Y (n + 2)) (hb : 1 < Y (n + 3))
    (hc : (Y (n + 2)).Coprime (Y (n + 3))) :
    {x | x ∉ rowList n ∧ (Y (n + 3)).Coprime x ∧ 1 < (Y (n + 2)).gcd x}.Nonempty := by
  let L := rowList n
  let r := (Y (n + 2)).minFac
  have hr : r.Prime := Nat.minFac_prime ha.ne'
  have hrd : r ∣ Y (n + 2) := Nat.minFac_dvd _
  have hbL : Y (n + 3) ∈ L := row_mem.mpr ⟨n + 2, by omega, rfl⟩
  have hsum : ∀ x ∈ L, x ≤ L.sum := fun x hx => List.le_sum_of_mem hx
  obtain ⟨q, hqge, hq⟩ := Nat.exists_infinite_primes (L.sum + 1)
  have hqb : ¬ q ∣ Y (n + 3) := by
    intro hd
    have := Nat.le_of_dvd (by omega : 0 < Y (n + 3)) hd
    have := hsum _ hbL
    omega
  have hqr : q ≤ r * q := Nat.le_mul_of_pos_left _ hr.pos
  have hun : r * q ∉ L := by
    intro hm
    have := hsum _ hm
    omega
  have rc : (Y (n + 3)).Coprime r := hc.symm.coprime_dvd_right hrd
  have qc : (Y (n + 3)).Coprime q := (hq.coprime_iff_not_dvd.mpr hqb).symm
  have hrg : r ∣ (Y (n + 2)).gcd (r * q) := Nat.dvd_gcd hrd (dvd_mul_right r q)
  have hg : 0 < (Y (n + 2)).gcd (r * q) := Nat.gcd_pos_of_pos_left _ (by omega)
  exact ⟨r * q, hun, rc.mul_right qc, hr.one_lt.trans_le (Nat.le_of_dvd hg hrg)⟩

lemma cand_gt_one {n x : ℕ} (hb : 1 < Y (n + 3))
    (h : x ∉ rowList n ∧ (Y (n + 3)).Coprime x ∧ 1 < (Y (n + 2)).gcd x) : 1 < x := by
  have h1 : x ≠ 1 := by
    rintro rfl
    simpa using h.2.2
  have h0 : x ≠ 0 := by
    rintro rfl
    have hc := h.2.1
    change (Y (n + 3)).gcd 0 = 1 at hc
    have e : Y (n + 3) = 1 := by simpa using hc
    omega
  omega

lemma adjacent_state (n : ℕ) :
    1 < Y (n + 2) ∧ 1 < Y (n + 3) ∧ (Y (n + 2)).Coprime (Y (n + 3)) := by
  induction n with
  | zero => rw [y_one, y_two]; decide
  | succ n ih =>
    obtain ⟨ha, hb, hc⟩ := ih
    have hd := Nat.sInf_mem (cand_nonempty ha hb hc)
    rw [← next_eq_sInf, ← y_next] at hd
    change 1 < Y (n + 3) ∧ 1 < Y (n + 4) ∧ (Y (n + 3)).Coprime (Y (n + 4))
    exact ⟨hb, cand_gt_one hb hd, hd.2.1⟩

lemma next_valid (n : ℕ) :
    Y (n + 4) ∉ rowList n ∧ (Y (n + 3)).Coprime (Y (n + 4)) ∧
      1 < (Y (n + 2)).gcd (Y (n + 4)) := by
  obtain ⟨ha, hb, hc⟩ := adjacent_state n
  rw [y_next, next_eq_sInf]
  exact Nat.sInf_mem (cand_nonempty ha hb hc)

lemma next_minimal {n x : ℕ}
    (hx : x ∉ rowList n ∧ (Y (n + 3)).Coprime x ∧ 1 < (Y (n + 2)).gcd x) :
    Y (n + 4) ≤ x := by
  rw [y_next, next_eq_sInf]
  exact Nat.sInf_le hx

lemma y_gt_one {n : ℕ} (hn : 0 < n) : 1 < Y (n + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact (adjacent_state k).1

lemma y_pos (n : ℕ) : 0 < Y (n + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [y_zero]
  · have := y_gt_one hn
    omega

lemma y_coprime_succ (n : ℕ) : (Y (n + 1)).Coprime (Y (n + 2)) := by
  by_cases h : 2 ≤ n
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    exact (next_valid k).2.1
  · interval_cases n <;> simp [y_zero, y_one, y_two, Nat.Coprime]

lemma y_injective : Function.Injective (fun n => Y (n + 1)) := by
  have hlt : ∀ i j : ℕ, i < j → Y (i + 1) ≠ Y (j + 1) := by
    intro i j hij he
    by_cases hj : 3 ≤ j
    · obtain ⟨n, rfl⟩ : ∃ n, j = n + 3 := ⟨j - 3, by omega⟩
      exact (next_valid n).1 (row_mem.mpr ⟨i, hij, he⟩)
    · interval_cases j <;> interval_cases i <;> simp_all [y_zero, y_one, y_two]
  intro i j he
  rcases lt_trichotomy i j with hi | h | hj
  · exact (hlt i j hi he).elim
  · exact h
  · exact (hlt j i hj he.symm).elim

lemma y_eventually_gt (B : ℕ) : ∃ N, ∀ n ≥ N, B < Y (n + 1) := by
  have hf : {n | Y (n + 1) ≤ B}.Finite := (Set.finite_le_nat B).preimage y_injective.injOn
  obtain ⟨N, hN⟩ := hf.exists_le
  refine ⟨N + 1, fun n hn => ?_⟩
  by_contra hb
  have := hN n (show n ∈ {n | Y (n + 1) ≤ B} from Nat.le_of_not_gt hb)
  omega

lemma factor_candidate {n q b : ℕ} (hq : q.Prime) (hd : q ∣ Y (n + 2))
    (fresh : ∀ i < n + 3, ¬ b ∣ Y (i + 1)) (hc : (Y (n + 3)).Coprime b) :
    ((q * b) ∉ rowList n ∧ (Y (n + 3)).Coprime (q * b) ∧ 1 < (Y (n + 2)).gcd (q * b)) := by
  have hqr : (Y (n + 3)).Coprime q := (y_coprime_succ (n + 1)).symm.coprime_dvd_right hd
  refine ⟨?_, hqr.mul_right hc, ?_⟩
  · intro hm
    obtain ⟨i, hi, he⟩ := row_mem.mp hm
    exact fresh i hi (he ▸ (dvd_mul_left b q))
  · have hg := Nat.dvd_gcd hd (dvd_mul_right q b)
    have hpos := Nat.gcd_pos_of_pos_left (q * b) (y_pos (n + 1))
    exact hq.one_lt.trans_le (Nat.le_of_dvd hpos hg)

lemma fresh_prime_candidate {n q p : ℕ} (hq : q.Prime) (hd : q ∣ Y (n + 2))
    (hp : p.Prime) (fresh : ∀ i < n + 3, ¬ p ∣ Y (i + 1)) :
    ((q * p) ∉ rowList n ∧ (Y (n + 3)).Coprime (q * p) ∧ 1 < (Y (n + 2)).gcd (q * p)) :=
  factor_candidate hq hd fresh (hp.coprime_iff_not_dvd.mpr (fresh (n + 2) (by omega))).symm

lemma fresh_prime_normal_form {n p : ℕ} (hp : p.Prime) (pd : p ∣ Y (n + 4))
    (fresh : ∀ i < n + 3, ¬ p ∣ Y (i + 1)) :
    Y (n + 4) = (Y (n + 2)).minFac * p := by
  let g := (Y (n + 2)).gcd (Y (n + 4))
  let r := g.minFac
  let q := (Y (n + 2)).minFac
  have hg : 1 < g := (next_valid n).2.2
  have hr : r.Prime := Nat.minFac_prime hg.ne'
  have hrd : r ∣ Y (n + 2) := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_left _ _)
  have hry : r ∣ Y (n + 4) := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_right _ _)
  have hpr : p.Coprime r := hp.coprime_iff_not_dvd.mpr
    (fun h => fresh (n + 1) (by omega) (h.trans hrd))
  have hq : q.Prime := Nat.minFac_prime (y_gt_one (n := n + 1) (by omega)).ne'
  have hqd : q ∣ Y (n + 2) := Nat.minFac_dvd _
  have hpq : q ≤ r := Nat.minFac_le_of_dvd hr.two_le hrd
  have hprod : r * p ∣ Y (n + 4) := hpr.symm.mul_dvd_of_dvd_of_dvd hry pd
  exact le_antisymm (next_minimal (fresh_prime_candidate hq hqd hp fresh))
    ((Nat.mul_le_mul_right p hpq).trans (Nat.le_of_dvd (y_pos _) hprod))

lemma unbounded_prime_factors (P : ℕ) :
    ∃ p n : ℕ, P ≤ p ∧ p.Prime ∧ p ∣ Y (n + 1) := by
  classical
  by_contra R
  push_neg at R
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes P
  obtain ⟨N, hN⟩ := y_eventually_gt (p * p)
  let q := (Y (N + 2)).minFac
  have hq : q.Prime := Nat.minFac_prime (y_gt_one (n := N + 1) (by omega)).ne'
  have hqd : q ∣ Y (N + 2) := Nat.minFac_dvd _
  have hql : q ≤ p := by
    by_contra h
    exact R q (N + 1) (by omega) hq hqd
  have hprod := next_minimal (n := N) (fresh_prime_candidate hq hqd hp
    (fun i _ => by
      by_contra hd
      exact R p i (by omega) hp hd))
  have hle : q * p ≤ p * p := Nat.mul_le_mul_right p hql
  exact (not_lt_of_ge (hprod.trans hle)) (hN (N + 3) (by omega))

lemma prime_introduced_before {p q j : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hqd : q ∣ Y (j + 1)) (fresh : ∀ i < j, ¬ q ∣ Y (i + 1)) : ∃ i < j, p ∣ Y (i + 1) := by
  classical
  by_cases hj : 3 ≤ j
  · obtain ⟨n, rfl⟩ : ∃ n, j = n + 3 := ⟨j - 3, by omega⟩
    by_contra hm
    push_neg at hm
    let r := (Y (n + 2)).minFac
    have hr : r.Prime := Nat.minFac_prime (y_gt_one (n := n + 1) (by omega)).ne'
    have hrd : r ∣ Y (n + 2) := Nat.minFac_dvd _
    have hl := next_minimal (fresh_prime_candidate (n := n) hr hrd hp hm)
    rw [fresh_prime_normal_form hq hqd fresh] at hl
    exact (not_lt_of_ge hl) (Nat.mul_lt_mul_of_pos_left hpq hr.pos)
  · interval_cases j
    · exact (hq.not_dvd_one (y_zero ▸ hqd)).elim
    · have hq2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (y_one ▸ hqd)
      have := hp.two_le
      omega
    · have hq3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (y_two ▸ hqd)
      have hp2 : p = 2 := by have := hp.two_le; omega
      exact ⟨1, by decide, by simp [hp2, y_one]⟩

lemma prime_has_multiple {p : ℕ} (hp : p.Prime) : ∃ n, p ∣ Y (n + 1) := by
  classical
  obtain ⟨q, m, hpq, hq, hd⟩ := unbounded_prime_factors (p + 1)
  have ex : ∃ i, q ∣ Y (i + 1) := ⟨m, hd⟩
  obtain ⟨i, _, hi⟩ := prime_introduced_before hp hq hpq (Nat.find_spec ex)
    (fun n hn => Nat.find_min ex hn)
  exact ⟨i, hi⟩

lemma first_at {p j : ℕ} (hit : p ∣ Y (j + 1)) (early : ∀ i < j, ¬ p ∣ Y (i + 1)) :
    first p = j + 1 := by
  let S := {i : ℕ | 1 ≤ i ∧ p ∣ Y i}
  have hjS : j + 1 ∈ S := ⟨by omega, hit⟩
  have hle : first p ≤ j + 1 := Nat.sInf_le hjS
  have hmem : first p ∈ S := Nat.sInf_mem ⟨_, hjS⟩
  have hp0 : 1 ≤ first p := hmem.1
  obtain ⟨u, hu⟩ : ∃ u, first p = u + 1 := ⟨first p - 1, by omega⟩
  have hd : p ∣ Y (u + 1) := hu ▸ hmem.2
  by_contra hn
  have : u < j := by omega
  exact early u this hd

lemma exists_first {p : ℕ} (hp : p.Prime) :
    ∃ j, first p = j + 1 ∧ p ∣ Y (j + 1) ∧ ∀ i < j, ¬ p ∣ Y (i + 1) := by
  classical
  have ex := prime_has_multiple hp
  let j := Nat.find ex
  have ht : p ∣ Y (j + 1) := Nat.find_spec ex
  have hn : ∀ i < j, ¬ p ∣ Y (i + 1) := fun i hi => Nat.find_min ex hi
  exact ⟨j, first_at ht hn, ht, hn⟩

lemma first_after_seed {p j : ℕ} (h : 3 < p) (hd : p ∣ Y (j + 1)) : 3 ≤ j := by
  by_contra hj
  have hle := Nat.le_of_dvd (y_pos j) hd
  interval_cases j <;> simp [y_zero, y_one, y_two] at hle <;> omega

theorem solution_H2 : OMA.R_oeis_a251239_c2_R1.H2 := by
  intro p hp hp7
  obtain ⟨j, hfirst, hd, early⟩ := exists_first hp
  have hge : 4 ≤ first p := by
    have h3 := first_after_seed (p := p) (j := j) (by omega) hd
    omega
  refine ⟨hge, hfirst ▸ hd, ?_⟩
  intro q hq hpq
  obtain ⟨k, hqfirst, hqd, hqearly⟩ := exists_first hq
  obtain ⟨i, hik, hid⟩ := prime_introduced_before hp hq hpq hqd hqearly
  have hmem : i + 1 ∈ {m : ℕ | 1 ≤ m ∧ p ∣ Y m} := ⟨by omega, hid⟩
  have hle : first p ≤ i + 1 := Nat.sInf_le hmem
  omega

end Aux

theorem OMA.solution : OMA.R_oeis_a251239_c2_R1.H2 := Aux.solution_H2
