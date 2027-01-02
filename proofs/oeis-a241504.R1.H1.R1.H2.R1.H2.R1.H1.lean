import OMAReductions.R_oeis_a241504_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
For every prime `p` with `600 < p ≤ 1200` and `p ≡ 1 (mod 4)` we choose a witness `g`
from a fixed table; a single kernel-computed Bool check verifies the table covers every
such prime and that each `g` is a primitive root modulo `p` and a partition number.
The partition numbers are certified by a verified enumerator for `g ∈ {2,3,5,7,11,22}`.
-/

namespace Aux

open OMA.S_oeis_a241504

def enumParts : ℕ → ℕ → List (Multiset ℕ)
  | 0, _ => [0]
  | _ + 1, 0 => []
  | n + 1, k + 1 =>
      (if k + 1 ≤ n + 1 then
        (enumParts (n + 1 - (k + 1)) (k + 1)).map (fun s => (k + 1) ::ₘ s)
      else []) ++ enumParts (n + 1) k
termination_by n k => n + k

def IsValidPart (n k : ℕ) (s : Multiset ℕ) : Prop :=
  s.sum = n ∧ ∀ x ∈ s, 0 < x ∧ x ≤ k

theorem mem_enumParts : ∀ n k (s : Multiset ℕ),
    s ∈ enumParts n k ↔ IsValidPart n k s := by
  intro n k
  fun_induction enumParts n k with
  | case1 k =>
    intro s
    simp only [List.mem_singleton, IsValidPart]
    constructor
    · rintro rfl; simp
    · rintro ⟨hsum, hpos⟩
      apply Multiset.eq_zero_of_forall_notMem
      intro x hx
      have h1 := (hpos x hx).1
      have h2 : x ≤ s.sum := Multiset.le_sum_of_mem hx
      omega
  | case2 n =>
    intro s
    simp only [List.not_mem_nil, false_iff, IsValidPart]
    rintro ⟨hsum, hbound⟩
    have h0 : s = 0 := by
      apply Multiset.eq_zero_of_forall_notMem
      intro x hx
      have := hbound x hx
      omega
    simp [h0] at hsum
  | case3 n k ih1 ih2 =>
    intro s
    by_cases hle : k + 1 ≤ n + 1
    · simp only [List.mem_append, if_pos hle, List.mem_map, ih1, ih2, IsValidPart]
      constructor
      · rintro (⟨t, ⟨htsum, htbound⟩, rfl⟩ | ⟨hsum, hbound⟩)
        · constructor
          · simp [htsum]; omega
          · intro x hx
            rcases Multiset.mem_cons.mp hx with rfl | hx'
            · omega
            · exact htbound x hx'
        · exact ⟨hsum, fun x hx => ⟨(hbound x hx).1, by have := (hbound x hx).2; omega⟩⟩
      · rintro ⟨hsum, hbound⟩
        by_cases hmem : k + 1 ∈ s
        · left
          refine ⟨s.erase (k + 1), ⟨?_, ?_⟩, Multiset.cons_erase hmem⟩
          · have h := Multiset.sum_erase hmem
            omega
          · intro x hx
            exact hbound x (Multiset.mem_of_mem_erase hx)
        · right
          refine ⟨hsum, fun x hx => ?_⟩
          have hb := hbound x hx
          have hne : x ≠ k + 1 := fun he => hmem (he ▸ hx)
          exact ⟨hb.1, by omega⟩
    · simp only [if_neg hle, List.nil_append, ih2, IsValidPart]
      constructor
      · rintro ⟨hsum, hbound⟩
        exact ⟨hsum, fun x hx => ⟨(hbound x hx).1, by have := (hbound x hx).2; omega⟩⟩
      · rintro ⟨hsum, hbound⟩
        refine ⟨hsum, fun x hx => ?_⟩
        have hb := hbound x hx
        have hle_sum : x ≤ s.sum := Multiset.le_sum_of_mem hx
        exact ⟨hb.1, by omega⟩

theorem nodup_enumParts : ∀ n k, (enumParts n k).Nodup := by
  intro n k
  fun_induction enumParts n k with
  | case1 k => simp
  | case2 n => simp
  | case3 n k ih1 ih2 =>
    by_cases hle : k + 1 ≤ n + 1
    · rw [if_pos hle, List.nodup_append]
      refine ⟨?_, ih2, ?_⟩
      · exact ih1.map (fun a b h => by simpa using h)
      · intro a ha b hb hab
        rw [List.mem_map] at ha
        obtain ⟨t, _, rfl⟩ := ha
        have hmem : k + 1 ∈ b := by rw [← hab]; simp
        have hval := ((mem_enumParts (n + 1) k b).mp hb).2 (k + 1) hmem
        omega
    · rw [if_neg hle, List.nil_append]
      exact ih2

theorem card_partition_eq_enumParts (m : ℕ) :
    Fintype.card (Nat.Partition m) = (enumParts m m).length := by
  rw [← List.toFinset_card_of_nodup (nodup_enumParts m m)]
  rw [← Fintype.card_coe]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun p => ⟨p.parts, by
        rw [List.mem_toFinset, mem_enumParts]
        refine ⟨p.parts_sum, fun x hx => ?_⟩
        exact ⟨p.parts_pos hx, (Multiset.le_sum_of_mem hx).trans_eq p.parts_sum⟩⟩
      invFun := fun s =>
        { parts := s.1
          parts_pos := fun hx => ((mem_enumParts m m s.1).mp (List.mem_toFinset.mp s.2)).2 _ hx |>.1
          parts_sum := ((mem_enumParts m m s.1).mp (List.mem_toFinset.mp s.2)).1 }
      left_inv := fun p => Nat.Partition.ext rfl
      right_inv := fun s => Subtype.ext rfl }

theorem enumParts_length_0 (k : ℕ) : (enumParts 0 k).length = 1 := by
  rw [enumParts]; rfl

theorem enumParts_length_succ_0 (n : ℕ) : (enumParts (n + 1) 0).length = 0 := by
  rw [enumParts]; rfl

theorem enumParts_length_succ_succ (n k : ℕ) :
    (enumParts (n + 1) (k + 1)).length =
      (if k + 1 ≤ n + 1 then (enumParts (n + 1 - (k + 1)) (k + 1)).length else 0) +
      (enumParts (n + 1) k).length := by
  rw [enumParts]
  split_ifs <;> simp

theorem part_1 : IsPartitionNumber 1 := by
  refine ⟨0, ?_⟩
  rw [card_partition_eq_enumParts, enumParts_length_0]

theorem part_2 : IsPartitionNumber 2 := by
  refine ⟨2, ?_⟩
  rw [card_partition_eq_enumParts]
  simp [enumParts_length_succ_succ, enumParts_length_succ_0, enumParts_length_0]

theorem part_3 : IsPartitionNumber 3 := by
  refine ⟨3, ?_⟩
  rw [card_partition_eq_enumParts]
  simp [enumParts_length_succ_succ, enumParts_length_succ_0, enumParts_length_0]

theorem part_5 : IsPartitionNumber 5 := by
  refine ⟨4, ?_⟩
  rw [card_partition_eq_enumParts]
  simp [enumParts_length_succ_succ, enumParts_length_succ_0, enumParts_length_0]

theorem part_7 : IsPartitionNumber 7 := by
  refine ⟨5, ?_⟩
  rw [card_partition_eq_enumParts]
  simp [enumParts_length_succ_succ, enumParts_length_succ_0, enumParts_length_0]

theorem part_22 : IsPartitionNumber 22 := by
  refine ⟨8, ?_⟩
  rw [card_partition_eq_enumParts]
  simp [enumParts_length_succ_succ, enumParts_length_succ_0, enumParts_length_0]

theorem part_11 : IsPartitionNumber 11 := by
  refine ⟨6, ?_⟩
  rw [card_partition_eq_enumParts]
  simp [enumParts_length_succ_succ, enumParts_length_succ_0, enumParts_length_0]


-- modular exponentiation by repeated squaring
def pmf : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, e, m => a ^ e % m
  | f + 1, a, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then pmf f (a * a % m) (e / 2) m
    else a * pmf f (a * a % m) (e / 2) m % m

theorem pmf_eq (f a e m : ℕ) : pmf f a e m = a ^ e % m := by
  induction f generalizing a e with
  | zero => rfl
  | succ f ih =>
    simp only [pmf]
    split_ifs with h0 h2
    · subst h0; simp
    · rw [ih, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      congr 2; omega
    · rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_two, ← pow_mul,
        ← pow_succ']
      congr 2; omega

-- trial division primality test for small numbers
def noDiv (n : ℕ) : ℕ → Bool
  | 0 => true
  | f + 1 =>
    if f + 1 < 2 then noDiv n f
    else if (f + 1) * (f + 1) > n then noDiv n f
    else if n % (f + 1) = 0 then false
    else noDiv n f

theorem noDiv_sound (n : ℕ) :
    ∀ f d : ℕ, 2 ≤ d → d ≤ f → d * d ≤ n → noDiv n f = true → n % d ≠ 0
  | 0, d, hd, hle, _, _ => by omega
  | f + 1, d, hd, hle, hdsq, h => by
    unfold noDiv at h
    by_cases hlt : f + 1 < 2
    · rw [if_pos hlt] at h
      omega
    · rw [if_neg hlt] at h
      by_cases hsq : (f + 1) * (f + 1) > n
      · rw [if_pos hsq] at h
        have hne : d ≠ f + 1 := by
          intro hdeq; subst d; omega
        exact noDiv_sound n f d hd (by omega) hdsq h
      · rw [if_neg hsq] at h
        by_cases hmod : n % (f + 1) = 0
        · rw [if_pos hmod] at h
          exact Bool.noConfusion h
        · rw [if_neg hmod] at h
          by_cases hdeq : d = f + 1
          · subst d; exact hmod
          · exact noDiv_sound n f d hd (by omega) hdsq h

def primeCheck (n : ℕ) : Bool := decide (2 ≤ n) && noDiv n n

theorem primeCheck_sound {n : ℕ} (h : primeCheck n = true) : n.Prime := by
  unfold primeCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, hnd⟩ := h
  by_contra hnp
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hle : n.minFac ≤ n := Nat.le_of_dvd (by omega) hdvd
  have h2' : 2 ≤ n.minFac := hp.two_le
  have hmod : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hsq : n.minFac * n.minFac ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  exact noDiv_sound n n n.minFac h2' hle hsq hnd hmod

def prodFac (l : List (ℕ × ℕ)) : ℕ := (l.map fun qe => qe.1 ^ qe.2).prod

theorem prodFac_cons (a : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    prodFac (a :: l) = a.1 ^ a.2 * prodFac l := by simp [prodFac]

theorem dvd_prodFac {q : ℕ} (hq : q.Prime) :
    ∀ {l : List (ℕ × ℕ)}, (∀ qe ∈ l, qe.1.Prime) → q ∣ prodFac l →
      ∃ qe ∈ l, q = qe.1
  | [], _, hd => by
    simp only [prodFac, List.map_nil, List.prod_nil] at hd
    exact absurd hd hq.not_dvd_one
  | a :: t, hprime, hd => by
    rw [prodFac_cons] at hd
    rcases hq.dvd_mul.mp hd with hpow | htail
    · refine ⟨a, by simp, ?_⟩
      have hqa : q ∣ a.1 := hq.dvd_of_dvd_pow hpow
      exact (Nat.prime_dvd_prime_iff_eq hq (hprime a (by simp))).mp hqa
    · rcases dvd_prodFac hq (fun qe hqe => hprime qe (by simp [hqe])) htail with ⟨qe, hqe, heq⟩
      exact ⟨qe, by simp [hqe], heq⟩

structure Row where
  p : ℕ
  g : ℕ
  fac : List (ℕ × ℕ)

def rows : List Row := [
    { p := 601, g := 7, fac := [(2, 3), (3, 1), (5, 2)] },
    { p := 613, g := 2, fac := [(2, 2), (3, 2), (17, 1)] },
    { p := 617, g := 3, fac := [(2, 3), (7, 1), (11, 1)] },
    { p := 641, g := 3, fac := [(2, 7), (5, 1)] },
    { p := 653, g := 2, fac := [(2, 2), (163, 1)] },
    { p := 661, g := 2, fac := [(2, 2), (3, 1), (5, 1), (11, 1)] },
    { p := 673, g := 5, fac := [(2, 5), (3, 1), (7, 1)] },
    { p := 677, g := 2, fac := [(2, 2), (13, 2)] },
    { p := 701, g := 2, fac := [(2, 2), (5, 2), (7, 1)] },
    { p := 709, g := 2, fac := [(2, 2), (3, 1), (59, 1)] },
    { p := 733, g := 7, fac := [(2, 2), (3, 1), (61, 1)] },
    { p := 757, g := 2, fac := [(2, 2), (3, 3), (7, 1)] },
    { p := 761, g := 7, fac := [(2, 3), (5, 1), (19, 1)] },
    { p := 769, g := 11, fac := [(2, 8), (3, 1)] },
    { p := 773, g := 2, fac := [(2, 2), (193, 1)] },
    { p := 797, g := 2, fac := [(2, 2), (199, 1)] },
    { p := 809, g := 3, fac := [(2, 3), (101, 1)] },
    { p := 821, g := 2, fac := [(2, 2), (5, 1), (41, 1)] },
    { p := 829, g := 2, fac := [(2, 2), (3, 2), (23, 1)] },
    { p := 853, g := 2, fac := [(2, 2), (3, 1), (71, 1)] },
    { p := 857, g := 3, fac := [(2, 3), (107, 1)] },
    { p := 877, g := 2, fac := [(2, 2), (3, 1), (73, 1)] },
    { p := 881, g := 3, fac := [(2, 4), (5, 1), (11, 1)] },
    { p := 929, g := 3, fac := [(2, 5), (29, 1)] },
    { p := 937, g := 5, fac := [(2, 3), (3, 2), (13, 1)] },
    { p := 941, g := 2, fac := [(2, 2), (5, 1), (47, 1)] },
    { p := 953, g := 3, fac := [(2, 3), (7, 1), (17, 1)] },
    { p := 977, g := 3, fac := [(2, 4), (61, 1)] },
    { p := 997, g := 7, fac := [(2, 2), (3, 1), (83, 1)] },
    { p := 1009, g := 11, fac := [(2, 4), (3, 2), (7, 1)] },
    { p := 1013, g := 3, fac := [(2, 2), (11, 1), (23, 1)] },
    { p := 1021, g := 22, fac := [(2, 2), (3, 1), (5, 1), (17, 1)] },
    { p := 1033, g := 5, fac := [(2, 3), (3, 1), (43, 1)] },
    { p := 1049, g := 3, fac := [(2, 3), (131, 1)] },
    { p := 1061, g := 2, fac := [(2, 2), (5, 1), (53, 1)] },
    { p := 1069, g := 7, fac := [(2, 2), (3, 1), (89, 1)] },
    { p := 1093, g := 5, fac := [(2, 2), (3, 1), (7, 1), (13, 1)] },
    { p := 1097, g := 3, fac := [(2, 3), (137, 1)] },
    { p := 1109, g := 2, fac := [(2, 2), (277, 1)] },
    { p := 1117, g := 2, fac := [(2, 2), (3, 2), (31, 1)] },
    { p := 1129, g := 11, fac := [(2, 3), (3, 1), (47, 1)] },
    { p := 1153, g := 5, fac := [(2, 7), (3, 2)] },
    { p := 1181, g := 7, fac := [(2, 2), (5, 1), (59, 1)] },
    { p := 1193, g := 3, fac := [(2, 3), (149, 1)] }
  ]

def partOK (g : ℕ) : Bool :=
  decide (g ∈ [2, 3, 5, 7, 11, 22])

theorem partOK_sound {g : ℕ} (h : partOK g = true) : IsPartitionNumber g := by
  unfold partOK at h
  simp only [decide_eq_true_eq] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact part_2
  · exact part_3
  · exact part_5
  · exact part_7
  · exact part_11
  · exact part_22

def checkRow (r : Row) : Bool :=
  (prodFac r.fac == r.p - 1) &&
  (r.fac.all (fun qe => primeCheck qe.1)) &&
  (1 ≤ r.g && r.g < r.p) &&
  (pmf 30 r.g (r.p - 1) r.p == 1 % r.p) &&
  (r.fac.all (fun qe => pmf 30 r.g ((r.p - 1) / qe.1) r.p != 1 % r.p)) &&
  (partOK r.g)

set_option maxRecDepth 10000 in
theorem rows_check : rows.all checkRow = true := by
  decide +kernel

theorem checkRow_sound {r : Row} (hpr : r.p.Prime) (h : checkRow r = true) :
    0 < r.g ∧ r.g < r.p ∧ IsPrimitiveRoot (r.g : ZMod r.p) (r.p - 1) ∧
      IsPartitionNumber r.g := by
  unfold checkRow at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hprod, hfacprime⟩, hg⟩, hpow⟩, hpowdiv⟩, hpart⟩
  obtain ⟨hgpos, hglt⟩ := hg
  have hfacprime' : ∀ qe ∈ r.fac, qe.1.Prime :=
    fun qe hqe => primeCheck_sound (hfacprime qe hqe)
  have hprod_eq : prodFac r.fac = r.p - 1 := hprod
  have hpow_eq : pmf 30 r.g (r.p - 1) r.p = 1 % r.p := hpow
  have hpow1 : (r.g : ZMod r.p) ^ (r.p - 1) = 1 := by
    have hmod : r.g ^ (r.p - 1) % r.p = 1 % r.p := by
      rw [← pmf_eq]; exact hpow_eq
    have hcast : ((r.g ^ (r.p - 1) : ℕ) : ZMod r.p) = ((1 : ℕ) : ZMod r.p) := by
      rw [ZMod.natCast_eq_natCast_iff']
      exact hmod
    simpa only [Nat.cast_pow, Nat.cast_one] using hcast
  have hprim : IsPrimitiveRoot (r.g : ZMod r.p) (r.p - 1) := by
    rw [IsPrimitiveRoot.iff_orderOf]
    have hp2 := hpr.two_le
    apply orderOf_eq_of_pow_and_pow_div_prime (by omega) hpow1
    intro q hq hd
    obtain ⟨qe, hqe_mem, hqeq⟩ :=
      dvd_prodFac hq hfacprime' (by rw [hprod_eq]; exact hd)
    have hneq := hpowdiv qe hqe_mem
    rw [hqeq]
    intro heq
    have hcast : ((r.g ^ ((r.p - 1) / qe.1) : ℕ) : ZMod r.p) = ((1 : ℕ) : ZMod r.p) := by
      simpa only [Nat.cast_pow, Nat.cast_one] using heq
    have hmod : r.g ^ ((r.p - 1) / qe.1) % r.p = 1 % r.p :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    have hneq' : pmf 30 r.g ((r.p - 1) / qe.1) r.p ≠ 1 % r.p := by
      simpa only [ne_eq, bne_iff_ne] using hneq
    rw [pmf_eq] at hneq'
    exact hneq' hmod
  exact ⟨hgpos, hglt, hprim, partOK_sound hpart⟩

def hasSmallFactor (n : ℕ) : Bool :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41].any (fun q => n % q == 0)

def covered (n : ℕ) : Bool :=
  hasSmallFactor n || n % 4 != 1 || rows.any (fun r => r.p == n)

set_option maxRecDepth 10000 in
theorem cover_check :
    (List.range 600).all (fun i => covered (i + 601)) = true := by
  decide +kernel

end Aux

open Aux

theorem OMA.solution : OMA.R_oeis_a241504_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro p h600 h1200 hpp hp100 hmod4 hfermat
  have hcov : covered p = true := by
    have hmem : p - 601 ∈ List.range 600 := List.mem_range.mpr (by omega)
    have h1 := List.all_eq_true.mp cover_check (p - 601) hmem
    rwa [show p - 601 + 601 = p by omega] at h1
  have hsf : hasSmallFactor p = false := by
    unfold hasSmallFactor
    rw [List.any_eq_false]
    intro q hq
    simp only [beq_iff_eq]
    intro hmod
    rcases (Nat.dvd_prime hpp).mp (Nat.dvd_of_mod_eq_zero hmod) with hq1 | hqp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      omega
  have hmod4b : (p % 4 != 1) = false := by
    rw [hmod4]; simp
  have hany : rows.any (fun r => r.p == p) = true := by
    have := hcov
    unfold covered at this
    rw [hsf, hmod4b] at this
    simpa using this
  rcases List.any_eq_true.mp hany with ⟨r, hrmem, hrbeq⟩
  have hrp : r.p = p := beq_iff_eq.mp hrbeq
  have hrowcheck := List.all_eq_true.mp rows_check r hrmem
  subst p
  have hsnd := checkRow_sound hpp hrowcheck
  exact ⟨r.g, hsnd.1, hsnd.2.1, hsnd.2.2.1, hsnd.2.2.2⟩
