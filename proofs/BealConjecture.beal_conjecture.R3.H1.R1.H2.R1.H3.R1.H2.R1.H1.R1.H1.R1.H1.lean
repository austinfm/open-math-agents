import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

/-!
Finite check for `0 < a ≤ 75`.  Writing `d = c - b`, the structural alternatives give
`d = u ^ i` and `∑ k < j, c ^ k * b ^ (j - 1 - k) = v ^ i`, or `d = j ^ (i - 1) * u ^ i` and
`∑ k < j, c ^ k * b ^ (j - 1 - k) = j * v ^ i`.  That sum is at least `c ^ (j - 1)`, and it
also bounds `c ≤ 74`, `u ≤ 6`, `2 ≤ v ≤ 75`, `j ≤ 149`, so only a short finite list of
tuples `(i, j, u, v)` remains; `checkAll` verifies all of them by kernel reduction.
-/

namespace Aux

def bigPs : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149]

def facOK (j v : ℕ) : Bool :=
  (List.range (v - 1)).all fun t =>
    if v % (t + 2) = 0 then ((t + 1) % (2 * j) == 0) else true

def vOK (j v : ℕ) : Bool := (v % (2 * j) == 1) && facOK j v

def bLoop (j d T : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, b =>
    if 75 < b + d then true
    else
      let e := (b + d) ^ j - b ^ j
      if d * T < e then true
      else if e = d * T then false
      else bLoop j d T f (b + 1)

def caseA (i j u v : ℕ) : Bool :=
  if 0 < u * v ∧ u * v ≤ 75 ∧ Nat.Coprime u v ∧ ¬ j ∣ v then
    if 74 < u ^ i then true else bLoop j (u ^ i) (v ^ i) 75 1
  else true

def caseB (i j u v : ℕ) : Bool :=
  if 0 < j * u * v ∧ j * u * v ≤ 75 ∧ Nat.Coprime u v ∧ ¬ j ∣ v then
    if 74 < j ^ (i - 1) * u ^ i then true else bLoop j (j ^ (i - 1) * u ^ i) (j * v ^ i) 75 1
  else true

def checkAll : Bool :=
  bigPs.all fun j =>
    if j < 5 then true
    else (List.range 74).all fun v0 =>
      if vOK j (v0 + 2) then
        bigPs.all fun i =>
          if i < j then
            (List.range 6).all fun u0 =>
              caseA i j (u0 + 1) (v0 + 2) && caseB i j (u0 + 1) (v0 + 2)
          else true
      else true

theorem checkAll_true : checkAll = true := by decide +kernel

/-! ### unfolding the checker -/

lemma all_spec {α : Type _} {p : α → Bool} {l : List α} {x : α} (h : l.all p = true)
    (hx : x ∈ l) : p x = true := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact ih h.2 hx

lemma vOK_spec {j v : ℕ} (h : vOK j v = true) : v % (2 * j) = 1 ∧ facOK j v = true := by
  rw [vOK, Bool.and_eq_true] at h
  exact ⟨beq_iff_eq.mp h.1, h.2⟩

lemma dvd_chain {j v : ℕ} (hvf : ∀ q : ℕ, q.Prime → q ∣ v → 2 * j ∣ q - 1) :
    ∀ q : ℕ, 2 ≤ q → q ∣ v → 2 * j ∣ q - 1 := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro hq2 hqv
    by_cases hp : q.Prime
    · exact hvf q hp hqv
    · obtain ⟨d, hdv, hd2, hdlt⟩ := (Nat.not_prime_iff_exists_dvd_lt hq2).mp hp
      have hqpos : 0 < q := by omega
      have hdvdv : d ∣ v := dvd_trans hdv hqv
      have hdres : 2 * j ∣ d - 1 := ih d hdlt hd2 hdvdv
      have hqeq : d * (q / d) = q := Nat.mul_div_cancel' hdv
      have hk_dvd : q / d ∣ q := Nat.div_dvd_of_dvd hdv
      have hk_dvdv : q / d ∣ v := dvd_trans hk_dvd hqv
      have hkpos : 0 < q / d := Nat.div_pos (by omega) (by omega)
      have hk2 : 2 ≤ q / d := by
        by_contra hcon
        push_neg at hcon
        have hk1 : q / d = 1 := by omega
        rw [hk1, Nat.mul_one] at hqeq
        omega
      have hklt : q / d < q := Nat.div_lt_self hqpos (by omega)
      have hkres : 2 * j ∣ q / d - 1 := ih (q / d) hklt hk2 hk_dvdv
      have hsum : 2 * j ∣ (d - 1) * (q / d) + (q / d - 1) :=
        dvd_add (dvd_mul_of_dvd_left hdres _) hkres
      have hval : (d - 1) * (q / d) + (q / d - 1) = q - 1 := by
        rw [Nat.sub_mul, Nat.one_mul, hqeq]
        omega
      rw [hval] at hsum
      exact hsum

/-! ### arithmetic helpers -/

lemma mul_geom_sum (b c j : ℕ) (hbc : b ≤ c) :
    (∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k)) * (c - b) = c ^ j - b ^ j :=
  geom_sum₂_mul_of_ge (R := ℕ) (x := c) (y := b) hbc j

lemma pow_le_geom_sum (b c j : ℕ) (hj : 1 ≤ j) :
    c ^ (j - 1) ≤ ∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k) := by
  have hmem : j - 1 ∈ Finset.range j := Finset.mem_range.mpr (by omega)
  have h := Finset.single_le_sum (f := fun k => c ^ k * b ^ (j - 1 - k))
    (fun k _ => Nat.zero_le _) hmem
  have h0 : j - 1 - (j - 1) = 0 := by omega
  rw [h0, pow_zero, mul_one] at h
  exact h

lemma geom_sum_mono {b1 b2 d j : ℕ} (h : b1 ≤ b2) :
    (∑ k ∈ Finset.range j, (b1 + d) ^ k * b1 ^ (j - 1 - k)) ≤
      ∑ k ∈ Finset.range j, (b2 + d) ^ k * b2 ^ (j - 1 - k) := by
  apply Finset.sum_le_sum
  intro k _
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) k) (Nat.pow_le_pow_left h _)

lemma pow_sub_mono {b1 b2 d j : ℕ} (h : b1 ≤ b2) :
    (b1 + d) ^ j - b1 ^ j ≤ (b2 + d) ^ j - b2 ^ j := by
  have h1 := mul_geom_sum b1 (b1 + d) j (by omega)
  have h2 := mul_geom_sum b2 (b2 + d) j (by omega)
  have e1 : b1 + d - b1 = d := by omega
  have e2 : b2 + d - b2 = d := by omega
  rw [e1] at h1
  rw [e2] at h2
  rw [← h1, ← h2]
  exact Nat.mul_le_mul_right d (geom_sum_mono h)

lemma le_two_pow (n : ℕ) (hn : 2 ≤ n) : n ≤ 2 ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : k ≤ 2 ^ (k - 1) := ih
    have hk1 : k - 1 + 1 = k := by omega
    have h2 : 2 ^ k = 2 ^ (k - 1) * 2 := by
      calc 2 ^ k = 2 ^ (k - 1 + 1) := by rw [hk1]
        _ = 2 ^ (k - 1) * 2 := Nat.pow_succ 2 (k - 1)
    have h5 : k + 1 - 1 = k := by omega
    rw [h5, h2]
    omega

lemma lt_two_pow {j : ℕ} (hj : 5 ≤ j) (hjodd : Odd j) : j < 2 ^ (j - 1) := by
  have h1 := le_two_pow j (by omega)
  have heven : Even (2 ^ (j - 1)) := by
    refine ⟨2 ^ (j - 2), ?_⟩
    have hj2 : j - 1 = j - 2 + 1 := by omega
    rw [hj2, Nat.pow_succ]
    omega
  have hne : j ≠ 2 ^ (j - 1) := by
    intro h
    rw [h] at hjodd
    exact Nat.not_even_iff_odd.mpr hjodd heven
  omega

lemma prime_mem_bigPs_aux :
    (List.range 147).all (fun t => if (t + 3).Prime then decide (t + 3 ∈ bigPs) else true) = true := by
  decide +kernel

lemma mem_bigPs {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (h149 : p ≤ 149) : p ∈ bigPs := by
  have hmem : p - 3 ∈ List.range 147 := List.mem_range.mpr (by omega)
  have h := all_spec prime_mem_bigPs_aux hmem
  have hp3 : p - 3 + 3 = p := by omega
  rw [hp3, if_pos hp] at h
  exact of_decide_eq_true h

/-! ### the bounded search -/

lemma bLoop_spec {j d T : ℕ} (hd : 1 ≤ d) (hj : 1 ≤ j) :
    ∀ (f b0 b : ℕ), bLoop j d T f b0 = true → b0 ≤ b → b < b0 + f → b + d ≤ 75 →
      (b + d) ^ j - b ^ j = d * T → False := by
  intro f
  induction f with
  | zero => intro b0 b h hb0 hbf hbc he; omega
  | succ f ih =>
    intro b0 b h hb0 hbf hbc he
    have hstep : bLoop j d T (f + 1) b0 =
        (if 75 < b0 + d then true
         else
           let e := (b0 + d) ^ j - b0 ^ j
           if d * T < e then true
           else if e = d * T then false
           else bLoop j d T f (b0 + 1)) := rfl
    rw [hstep] at h
    have h75 : ¬ (75 < b0 + d) := by omega
    rw [if_neg h75] at h
    dsimp only at h
    by_cases hB : d * T < (b0 + d) ^ j - b0 ^ j
    · rw [if_pos hB] at h
      have hmono := pow_sub_mono (d := d) (j := j) hb0
      omega
    rw [if_neg hB] at h
    by_cases hC : (b0 + d) ^ j - b0 ^ j = d * T
    · rw [if_pos hC] at h
      exact Bool.noConfusion h
    rw [if_neg hC] at h
    by_cases hbe : b = b0
    · subst hbe
      exact hC he
    · exact ih (b0 + 1) b h (by omega) (by omega) hbc he

lemma caseA_spec {i j u v : ℕ} (h : caseA i j u v = true) (h1 : 0 < u * v) (h2 : u * v ≤ 75)
    (hcop : Nat.Coprime u v) (hvj : ¬ j ∣ v) (hle : u ^ i ≤ 74) :
    bLoop j (u ^ i) (v ^ i) 75 1 = true := by
  unfold caseA at h
  rw [if_pos ⟨h1, h2, hcop, hvj⟩] at h
  by_cases h3 : 74 < u ^ i
  · omega
  · rw [if_neg h3] at h
    exact h

lemma caseB_spec {i j u v : ℕ} (h : caseB i j u v = true) (h1 : 0 < j * u * v)
    (h2 : j * u * v ≤ 75) (hcop : Nat.Coprime u v) (hvj : ¬ j ∣ v)
    (hle : j ^ (i - 1) * u ^ i ≤ 74) :
    bLoop j (j ^ (i - 1) * u ^ i) (j * v ^ i) 75 1 = true := by
  unfold caseB at h
  rw [if_pos ⟨h1, h2, hcop, hvj⟩] at h
  by_cases h3 : 74 < j ^ (i - 1) * u ^ i
  · omega
  · rw [if_neg h3] at h
    exact h

end Aux

open Aux in
theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro a b c i j u v hhi ha0 hb0 hc0 hbc hab hip hjp hij hac hc2 hpar hpa hpb hpc
    hmod3 hu0 hv0 huv hjv hvf hvmod hstruct heq
  obtain ⟨hiP, hiodd, hi3⟩ := hip
  obtain ⟨hjP, hjodd, hj5⟩ := hjp
  have hu1 : 1 ≤ u := hu0
  have hile : i + 2 ≤ j := by
    obtain ⟨ki, hki⟩ := hiodd
    obtain ⟨kj, hkj⟩ := hjodd
    omega
  have hbc_le : b ≤ c := le_of_lt hbc
  have hid := mul_geom_sum b c j hbc_le
  have hSge : c ^ (j - 1) ≤ ∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k) :=
    pow_le_geom_sum b c j (by omega)
  rcases hstruct with ⟨_, hav, _, hd, hS⟩ | ⟨_, hav, hd, hS⟩
  · -- case A: a = u * v, c - b = u ^ i, sum = v ^ i
    rw [hS] at hSge
    have hv2 : 2 ≤ v := by
      by_contra hcon
      push_neg at hcon
      have hv_eq1 : v = 1 := by omega
      rw [hv_eq1, one_pow] at hSge
      have h2 : 2 ^ (j - 1) ≤ c ^ (j - 1) := Nat.pow_le_pow_left hc2.1 _
      have h3 : (16 : ℕ) ≤ 2 ^ (j - 1) := by
        calc (16 : ℕ) = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ (j - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hv_le : v ≤ 75 := by
      have h1 : v ≤ u * v := Nat.le_mul_of_pos_left v hu0
      omega
    have hj_le : j ≤ 149 := by
      have hdiv := Nat.div_add_mod v (2 * j)
      rw [hvmod] at hdiv
      have hk1 : 1 ≤ v / (2 * j) := by
        rcases Nat.eq_zero_or_pos (v / (2 * j)) with hk0 | hkpos
        · rw [hk0] at hdiv
          simp at hdiv
          omega
        · omega
      have h2 : 2 * j ≤ 2 * j * (v / (2 * j)) := by
        calc 2 * j = 2 * j * 1 := (Nat.mul_one _).symm
          _ ≤ 2 * j * (v / (2 * j)) := Nat.mul_le_mul_left _ hk1
      omega
    have hc1 := checkAll_true
    unfold checkAll at hc1
    have hj_mem : j ∈ bigPs := mem_bigPs hjP (by omega) hj_le
    have hc2 := all_spec hc1 hj_mem
    rw [if_neg (by omega : ¬ j < 5)] at hc2
    have hc_le : c ≤ 74 := by
      have hT : v ^ i ≤ 75 ^ i := Nat.pow_le_pow_left hv_le i
      have h1 : c ^ (j - 1) ≤ 75 ^ i := le_trans hSge hT
      have h2 : 75 ^ i < 75 ^ (j - 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      by_contra hcon
      push_neg at hcon
      have h3 : 75 ^ (j - 1) ≤ c ^ (j - 1) := Nat.pow_le_pow_left (by omega) _
      omega
    have hd_le : c - b ≤ 74 := by omega
    have hu_le : u ≤ 6 := by
      have h1 : u ^ 3 ≤ u ^ i := Nat.pow_le_pow_right hu0 hi3
      have h2 : u ^ 3 ≤ c - b := by rw [hd]; exact h1
      by_contra hcon
      push_neg at hcon
      have h3 : (7 : ℕ) ^ 3 ≤ u ^ 3 := Nat.pow_le_pow_left (by omega) 3
      norm_num at h3
      omega
    have hEq : (b + u ^ i) ^ j - b ^ j = u ^ i * v ^ i := by
      have hb_eq : b + u ^ i = c := by omega
      rw [hb_eq, ← hid, hS, hd]
      exact Nat.mul_comm _ _
    have hv_mem : v - 2 ∈ List.range 74 := List.mem_range.mpr (by omega)
    have hc3 := all_spec hc2 hv_mem
    have hv_add : v - 2 + 2 = v := by omega
    rw [hv_add] at hc3
    have hfac : facOK j v = true := by
      unfold facOK
      rw [List.all_eq_true]
      intro t ht
      have ht' : t < v - 1 := List.mem_range.mp ht
      by_cases hcond : v % (t + 2) = 0
      · rw [if_pos hcond]
        have hdvd : t + 2 ∣ v := Nat.dvd_of_mod_eq_zero hcond
        have hthis := dvd_chain hvf (t + 2) (by omega) hdvd
        have hmod : (t + 2 - 1) % (2 * j) = 0 := Nat.mod_eq_zero_of_dvd hthis
        have hq1 : t + 2 - 1 = t + 1 := by omega
        rw [hq1] at hmod
        exact beq_iff_eq.mpr hmod
      · rw [if_neg hcond]
    have hvOK : vOK j v = true := by
      rw [vOK, Bool.and_eq_true]
      exact ⟨beq_iff_eq.mpr hvmod, hfac⟩
    rw [if_pos hvOK] at hc3
    have hi_mem : i ∈ bigPs := mem_bigPs hiP hi3 (by omega)
    have hc4 := all_spec hc3 hi_mem
    rw [if_pos hij] at hc4
    have hu_mem : u - 1 ∈ List.range 6 := List.mem_range.mpr (by omega)
    have hc5 := all_spec hc4 hu_mem
    have hu_add : u - 1 + 1 = u := by omega
    rw [hu_add] at hc5
    have hA : caseA i j u v = true := (Bool.and_eq_true _ _).mp hc5 |>.1
    have hl : bLoop j (u ^ i) (v ^ i) 75 1 = true :=
      caseA_spec hA (Nat.mul_pos hu0 hv0) (by omega) huv hjv (by omega)
    exact bLoop_spec (j := j) (d := u ^ i) (T := v ^ i) (by omega) (by omega)
      75 1 b hl (by omega) (by omega) (by omega) hEq
  · -- case B: a = j * u * v, c - b = j ^ (i - 1) * u ^ i, sum = j * v ^ i
    rw [hS] at hSge
    have hv2 : 2 ≤ v := by
      by_contra hcon
      push_neg at hcon
      have hv_eq1 : v = 1 := by omega
      rw [hv_eq1, one_pow, mul_one] at hSge
      have h2 : 2 ^ (j - 1) ≤ c ^ (j - 1) := Nat.pow_le_pow_left hc2.1 _
      have h3 : j < 2 ^ (j - 1) := lt_two_pow hj5 hjodd
      omega
    have hv_le : v ≤ 75 := by
      have h1 : v ≤ j * u * v := by
        have h2 : v ≤ j * v := Nat.le_mul_of_pos_left v (by omega)
        have h3 : j * v ≤ j * u * v := by
          rw [mul_assoc]
          exact Nat.mul_le_mul_left j (Nat.le_mul_of_pos_left v hu0)
        omega
      omega
    have hj_le : j ≤ 149 := by
      have hdiv := Nat.div_add_mod v (2 * j)
      rw [hvmod] at hdiv
      have hk1 : 1 ≤ v / (2 * j) := by
        rcases Nat.eq_zero_or_pos (v / (2 * j)) with hk0 | hkpos
        · rw [hk0] at hdiv
          simp at hdiv
          omega
        · omega
      have h2 : 2 * j ≤ 2 * j * (v / (2 * j)) := by
        calc 2 * j = 2 * j * 1 := (Nat.mul_one _).symm
          _ ≤ 2 * j * (v / (2 * j)) := Nat.mul_le_mul_left _ hk1
      omega
    have hc1 := checkAll_true
    unfold checkAll at hc1
    have hj_mem : j ∈ bigPs := mem_bigPs hjP (by omega) hj_le
    have hc2 := all_spec hc1 hj_mem
    rw [if_neg (by omega : ¬ j < 5)] at hc2
    have hc_le : c ≤ 74 := by
      have hjv : j * v ≤ 75 := by
        have h1 : j * v ≤ j * u * v := by
          rw [mul_assoc]
          exact Nat.mul_le_mul_left j (Nat.le_mul_of_pos_left v hu0)
        omega
      have hpow : (j * v) ^ i ≤ 75 ^ i := Nat.pow_le_pow_left hjv i
      have hpow2 : (j * v) ^ i = j ^ i * v ^ i := mul_pow j v i
      have hjpos : 1 ≤ j ^ (i - 1) := Nat.one_le_pow (i - 1) j (by omega)
      have hT : j * v ^ i ≤ 75 ^ i := by
        have h1 : j * v ^ i ≤ j * v ^ i * j ^ (i - 1) := by
          calc j * v ^ i = j * v ^ i * 1 := (Nat.mul_one _).symm
            _ ≤ j * v ^ i * j ^ (i - 1) := Nat.mul_le_mul_left _ hjpos
        have hi1 : i - 1 + 1 = i := by omega
        have h2 : j * v ^ i * j ^ (i - 1) = j ^ i * v ^ i := by
          calc j * v ^ i * j ^ (i - 1) = j * j ^ (i - 1) * v ^ i := by
                rw [mul_right_comm]
            _ = j ^ (i - 1 + 1) * v ^ i := by rw [pow_succ']
            _ = j ^ i * v ^ i := by rw [hi1]
        omega
      have h1 : c ^ (j - 1) ≤ 75 ^ i := le_trans hSge hT
      have h2 : 75 ^ i < 75 ^ (j - 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      by_contra hcon
      push_neg at hcon
      have h3 : 75 ^ (j - 1) ≤ c ^ (j - 1) := Nat.pow_le_pow_left (by omega) _
      omega
    have hd_le : j ^ (i - 1) * u ^ i ≤ 74 := by omega
    have hu_le : u ≤ 6 := by
      have h1 : u ^ 3 ≤ u ^ i := Nat.pow_le_pow_right hu0 hi3
      have hjpos : 1 ≤ j ^ (i - 1) := Nat.one_le_pow (i - 1) j (by omega)
      have h2 : u ^ 3 ≤ j ^ (i - 1) * u ^ i := by
        calc u ^ 3 ≤ u ^ i := h1
          _ = 1 * u ^ i := (Nat.one_mul _).symm
          _ ≤ j ^ (i - 1) * u ^ i := Nat.mul_le_mul_right _ hjpos
      by_contra hcon
      push_neg at hcon
      have h3 : (7 : ℕ) ^ 3 ≤ u ^ 3 := Nat.pow_le_pow_left (by omega) 3
      norm_num at h3
      omega
    have hv_mem : v - 2 ∈ List.range 74 := List.mem_range.mpr (by omega)
    have hc3 := all_spec hc2 hv_mem
    have hv_add : v - 2 + 2 = v := by omega
    rw [hv_add] at hc3
    have hfac : facOK j v = true := by
      unfold facOK
      rw [List.all_eq_true]
      intro t ht
      have ht' : t < v - 1 := List.mem_range.mp ht
      by_cases hcond : v % (t + 2) = 0
      · rw [if_pos hcond]
        have hdvd : t + 2 ∣ v := Nat.dvd_of_mod_eq_zero hcond
        have hthis := dvd_chain hvf (t + 2) (by omega) hdvd
        have hmod : (t + 2 - 1) % (2 * j) = 0 := Nat.mod_eq_zero_of_dvd hthis
        have hq1 : t + 2 - 1 = t + 1 := by omega
        rw [hq1] at hmod
        exact beq_iff_eq.mpr hmod
      · rw [if_neg hcond]
    have hvOK : vOK j v = true := by
      rw [vOK, Bool.and_eq_true]
      exact ⟨beq_iff_eq.mpr hvmod, hfac⟩
    rw [if_pos hvOK] at hc3
    have hi_mem : i ∈ bigPs := mem_bigPs hiP hi3 (by omega)
    have hc4 := all_spec hc3 hi_mem
    rw [if_pos hij] at hc4
    have hu_mem : u - 1 ∈ List.range 6 := List.mem_range.mpr (by omega)
    have hc5 := all_spec hc4 hu_mem
    have hu_add : u - 1 + 1 = u := by omega
    rw [hu_add] at hc5
    have hB : caseB i j u v = true := (Bool.and_eq_true _ _).mp hc5 |>.2
    have hl : bLoop j (j ^ (i - 1) * u ^ i) (j * v ^ i) 75 1 = true :=
      caseB_spec hB (Nat.mul_pos (Nat.mul_pos (by omega) hu0) hv0) (by omega) huv hjv hd_le
    have hEq : (b + j ^ (i - 1) * u ^ i) ^ j - b ^ j =
        (j ^ (i - 1) * u ^ i) * (j * v ^ i) := by
      have hb_eq : b + j ^ (i - 1) * u ^ i = c := by omega
      rw [hb_eq, ← hid, hS, hd]
      exact Nat.mul_comm _ _
    exact bLoop_spec (j := j) (d := j ^ (i - 1) * u ^ i) (T := j * v ^ i)
      (by
        have hjpos : 1 ≤ j ^ (i - 1) := Nat.one_le_pow (i - 1) j (by omega)
        have hupos : 1 ≤ u ^ i := Nat.one_le_pow i u (by omega)
        exact Nat.mul_pos (by omega) (by omega))
      (by omega) 75 1 b hl (by omega) (by omega) (by omega) hEq
