import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H3_R1_H1_R1_H2_R1
import Mathlib

/-!
With `c = u * t^(4*j)` and either factor branch, `c^(j-1)` is bounded by
`y^4` or `j*y^4`, hence by `600^4`; this forces `j <= 37`, `c <= 600`,
`t = 1`, and `x <= 4`.  The finite checker over the ten primes `j <= 37`
and the small bounds `c <= 600`, `x <= 4` finds no tuple satisfying either
branch, so the factor disjunction is impossible.
-/

namespace Aux

def L4 : ℕ := 600 ^ 4

def candA (j c x : ℕ) : Bool :=
  if L4 < c ^ (j - 1) then false
  else
    let d := x ^ 4
    if d = 0 then false
    else if c ≤ d then false
    else
      let b := c - d
      let Q := (c ^ j - b ^ j) / d
      let r := Nat.sqrt Q
      let y := Nat.sqrt r
      decide (r * r = Q) && decide (y * y = r) &&
        decide (301 ≤ x * y) && decide (x * y ≤ 600) &&
        decide (2 * j + 1 ≤ y)

def candB (j c x : ℕ) : Bool :=
  if L4 < c ^ (j - 1) then false
  else
    let d := j ^ 3 * x ^ 4
    if d = 0 then false
    else if c ≤ d then false
    else
      let b := c - d
      let Q := (c ^ j - b ^ j) / d
      if Q % j ≠ 0 then false
      else
        let y4 := Q / j
        let r := Nat.sqrt y4
        let y := Nat.sqrt r
        decide (r * r = y4) && decide (y * y = r) &&
          decide (301 ≤ j * x * y) && decide (j * x * y ≤ 600) &&
          decide (2 * j + 1 ≤ y) && decide (j * (2 * j + 1) ≤ j * x * y)

def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => f n && allBelow f n

def checkCs (j : ℕ) : Bool :=
  allBelow (fun c => allBelow (fun x => Bool.not (candA j c x || candB j c x)) 5) 601

def jList : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

def checkJs : List ℕ → Bool
  | [] => true
  | j :: js => checkCs j && checkJs js




abbrev H1 : Prop :=
  ∀ a b u t j x y : ℕ, 300 < a → a ≤ 600 → 0 < a → 0 < b → 0 < u → 0 < t → 0 < x → 0 < y →
    j.Prime → Odd j → 5 ≤ j →
    b < u * t ^ (4 * j) → 2 * j + 1 ≤ a →
    a.Coprime b → a.Coprime (u * t ^ (4 * j)) → b.Coprime (u * t ^ (4 * j)) →
    2 ≤ u * t ^ (4 * j) → (∀ v : ℕ, 1 < v → ¬ v ^ (4 * j) ∣ u) →
    ((Even a ∧ Odd b ∧ Odd (u * t ^ (4 * j))) ∨ (Odd a ∧ Even b ∧ Odd (u * t ^ (4 * j))) ∨
      (Odd a ∧ Odd b ∧ Even (u * t ^ (4 * j)))) →
    (Even a → 16 ∣ u * t ^ (4 * j) - b ∧ b % 16 = (u * t ^ (4 * j)) % 16) →
    (Even b → (u * t ^ (4 * j)) % 16 = 1 ∧ 17 ≤ u * t ^ (4 * j) ∧ 32 ∣ b ^ j) →
    (Even (u * t ^ (4 * j)) → b % 16 = 15 ∧ 15 ≤ b ∧ 32 ∣ a ^ 4 + b ^ j) →
    x.Coprime y → Odd y → ¬ j ∣ y → 2 * j + 1 ≤ y →
    (∀ q : ℕ, q.Prime → q ∣ y → q % (2 * j) = 1) → y % (2 * j) = 1 →
    ((¬ j ∣ a ∧ a = x * y ∧ u * t ^ (4 * j) - b = x ^ 4 ∧
        (∑ k ∈ Finset.range j, (u * t ^ (4 * j)) ^ k * b ^ (j - 1 - k)) = y ^ 4 ∧
        (Even a → j % 16 = 1)) ∨
      (j ∣ a ∧ j * (2 * j + 1) ≤ a ∧ a = j * x * y ∧
        u * t ^ (4 * j) - b = j ^ 3 * x ^ 4 ∧
        (∑ k ∈ Finset.range j, (u * t ^ (4 * j)) ^ k * b ^ (j - 1 - k)) = j * y ^ 4)) →
    a ^ 4 + b ^ j ≠ (u * t ^ (4 * j)) ^ j

lemma allBelow_true {f : ℕ → Bool} {n k : ℕ} (hk : k < n)
    (h : allBelow f n = true) : f k = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih hlt h.2
    · exact h.1

lemma checkJs_true : ∀ (js : List ℕ) (j : ℕ), j ∈ js → checkJs js = true →
    checkCs j = true := by
  intro js
  induction js with
  | nil => intro j hj; cases hj
  | cons a t ih =>
    intro j hj h
    simp only [checkJs, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hj with rfl | hmem
    · exact h.1
    · exact ih j hmem h.2

lemma mul_div_self_nat {a d : ℕ} (hd : 0 < d) : (a * d) / d = a := by
  exact Nat.mul_div_cancel a hd

lemma main_aux (hcheck : checkJs jList = true) : H1 := by
  unfold H1
  intro a b u t j x y h300 h600 ha0 hb0 hu0 ht0 hx0 hy0
    hjprime hodd hj5 hb_lt h2j1a ha_b ha_c hb_c hc2 hpowfree hexcl
    hevena hevenb hevenc hxycop hody hnjy h2jy hqprime hy_mod hdisj hEq
  exfalso
  let c : ℕ := u * t ^ (4 * j)
  have hb1 : 1 ≤ b := by omega
  have hx1 : 1 ≤ x := by omega
  have hy1 : 1 ≤ y := by omega
  have ha_low : 301 ≤ a := by omega
  have hc2' : 2 ≤ c := hc2
  have hQbound : c ^ (j - 1) ≤ 600 ^ 4 := by
    rcases hdisj with ⟨hnj, haxy, hcb, hQ, hEa⟩ | ⟨hjdiv, hj2j, haxy, hcb, hQ⟩
    · have hge : c ^ (j - 1) ≤ y ^ 4 := by
        rw [← hQ]
        have hmem : j - 1 ∈ Finset.range j := Finset.mem_range.mpr (by omega)
        have hsingle := Finset.single_le_sum
          (f := fun k => c ^ k * b ^ (j - 1 - k)) (s := Finset.range j)
          (fun k hk => Nat.zero_le _) hmem
        simpa using hsingle
      have hy_le : y ≤ 600 := by
        have h1 : y ≤ x * y := by
          have := Nat.mul_le_mul_right y hx1
          simpa using this
        rw [← haxy] at h1
        omega
      have hy4 : y ^ 4 ≤ 600 ^ 4 := Nat.pow_le_pow_left hy_le 4
      exact le_trans hge hy4
    · have hge : c ^ (j - 1) ≤ j * y ^ 4 := by
        rw [← hQ]
        have hmem : j - 1 ∈ Finset.range j := Finset.mem_range.mpr (by omega)
        have hsingle := Finset.single_le_sum
          (f := fun k => c ^ k * b ^ (j - 1 - k)) (s := Finset.range j)
          (fun k hk => Nat.zero_le _) hmem
        simpa using hsingle
      have hy_le : y ≤ 600 := by
        have h1 : y ≤ j * x * y := by
          have hpos : 1 ≤ j * x := by
            have : 1 ≤ j := by omega
            exact Nat.mul_le_mul this hx1
          have := Nat.mul_le_mul_right y hpos
          simpa using this
        rw [← haxy] at h1
        omega
      have hjy_le : j * y ≤ 600 := by
        have h1 : j * y ≤ j * (x * y) := by
          exact Nat.mul_le_mul_left j (by
            have := Nat.mul_le_mul_right y hx1
            simpa using this)
        have h2 : j * (x * y) = a := by rw [haxy]; ring
        omega
      have hpowle : (j * y) ^ 4 ≤ 600 ^ 4 := Nat.pow_le_pow_left hjy_le 4
      have hjy4 : j * y ^ 4 ≤ (j * y) ^ 4 := by
        have hj1 : 1 ≤ j := by omega
        have hle : j ≤ j ^ 4 := le_self_pow₀ hj1 (by norm_num)
        have := Nat.mul_le_mul_right (y ^ 4) hle
        simpa [mul_pow, mul_comm, mul_left_comm, mul_assoc] using this
      exact le_trans hge (le_trans hjy4 hpowle)
  have hc4_le : c ^ 4 ≤ 600 ^ 4 := by
    have h4 : 4 ≤ j - 1 := by omega
    have hpowle : c ^ 4 ≤ c ^ (j - 1) :=
      Nat.pow_le_pow_right (by omega : 0 < c) h4
    exact le_trans hpowle hQbound
  have hc_le : c ≤ 600 := by
    by_contra h
    have h601 : 601 ≤ c := by omega
    have hbig : 601 ^ 4 ≤ c ^ 4 := Nat.pow_le_pow_left h601 4
    norm_num at hbig
    omega
  have hj_le : j ≤ 37 := by
    by_contra h
    have h38 : 38 ≤ j := by omega
    have h2pow : 2 ^ 37 ≤ 2 ^ (j - 1) :=
      Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 37 ≤ j - 1)
    have h2c : 2 ^ (j - 1) ≤ c ^ (j - 1) := Nat.pow_le_pow_left hc2' (j - 1)
    have hbad : 2 ^ 37 ≤ 600 ^ 4 := le_trans h2pow (le_trans h2c hQbound)
    norm_num at hbad
  have ht1 : t = 1 := by
    by_contra h
    have ht2 : 2 ≤ t := by omega
    have h4j : 20 ≤ 4 * j := by omega
    have h20 : 2 ^ 20 ≤ t ^ (4 * j) := by
      have h1 : 2 ^ 20 ≤ t ^ 20 := Nat.pow_le_pow_left ht2 20
      have h2 : t ^ 20 ≤ t ^ (4 * j) :=
        Nat.pow_le_pow_right (by omega : 0 < t) h4j
      exact le_trans h1 h2
    have hle_c : t ^ (4 * j) ≤ c := by
      have hu1 : 1 ≤ u := by omega
      have := Nat.mul_le_mul_right (t ^ (4 * j)) hu1
      simpa [c, mul_comm] using this
    have hbad : 2 ^ 20 ≤ 600 := le_trans h20 (le_trans hle_c hc_le)
    norm_num at hbad
  have hcu : c = u := by
    dsimp [c]
    rw [ht1]
    norm_num
  have hj_mem : j ∈ jList := by
    interval_cases j
    all_goals first
      | decide
      | norm_num at hjprime
  have hCassume : checkCs j = true := checkJs_true jList j hj_mem hcheck
  dsimp [checkCs] at hCassume
  rcases hdisj with ⟨hnj, haxy, hcb, hQ, hEa⟩ | ⟨hjdiv, hj2j, haxy, hcb, hQ⟩
  · have hcb' : c - b = x ^ 4 := hcb
    have hc_eq : c = b + x ^ 4 := by omega
    have hx4_lt : x ^ 4 < c := by omega
    have hx_le4 : x ≤ 4 := by
      by_contra h
      have hx5 : 5 ≤ x := by omega
      have h625 : 625 ≤ x ^ 4 := by
        calc 625 = 5 ^ 4 := by norm_num
          _ ≤ x ^ 4 := Nat.pow_le_pow_left hx5 4
      omega
    have hCval : allBelow (fun x => Bool.not (candA j c x || candB j c x)) 5 = true :=
      allBelow_true (f := fun c => allBelow (fun x => Bool.not (candA j c x || candB j c x)) 5)
        (n := 601) (k := c) (by omega : c < 601) hCassume
    have hXval : Bool.not (candA j c x || candB j c x) = true :=
      allBelow_true (f := fun x => Bool.not (candA j c x || candB j c x))
        (n := 5) (k := x) (by omega : x < 5) hCval
    have hgeom := geom_sum₂_mul_of_ge (le_of_lt hb_lt) j
    have hgeom' : y ^ 4 * x ^ 4 = c ^ j - b ^ j := by
      have hS : (∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k)) = y ^ 4 := by
        simpa [c] using hQ
      rw [← hS, ← hcb']
      exact hgeom
    have hQval : (c ^ j - b ^ j) / x ^ 4 = y ^ 4 := by
      rw [← hgeom']
      exact Nat.mul_div_cancel (y ^ 4) (pow_pos (by omega : 0 < x) 4)
    have hcand : candA j c x = true := by
      unfold candA
      have hL4 : ¬ (L4 < c ^ (j - 1)) := by
        dsimp [L4]; omega
      rw [if_neg hL4]
      have hdne : x ^ 4 ≠ 0 := by
        have := pow_pos (by omega : 0 < x) 4
        omega
      rw [if_neg hdne]
      have hcgt : ¬ (c ≤ x ^ 4) := by omega
      rw [if_neg hcgt]
      have hbeq : c - x ^ 4 = b := by omega
      dsimp only
      rw [hbeq, hQval]
      have hr1 : Nat.sqrt ((y ^ 2) ^ 2) = y ^ 2 := Nat.sqrt_eq' (y ^ 2)
      have hy4eq : y ^ 4 = (y ^ 2) ^ 2 := by ring
      rw [hy4eq, hr1]
      have hr2 : Nat.sqrt (y ^ 2) = y := Nat.sqrt_eq' y
      rw [hr2]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · ring
      · ring
      · omega
      · rw [← haxy]; omega
      · exact h2jy
    rw [hcand] at hXval
    simp at hXval
  · have hcb' : c - b = j ^ 3 * x ^ 4 := hcb
    have hc_eq : c = b + j ^ 3 * x ^ 4 := by omega
    have hx_le4 : x ≤ 4 := by
      have hd_lt : j ^ 3 * x ^ 4 < c := by omega
      have hx4_le : x ^ 4 ≤ j ^ 3 * x ^ 4 := by
        have hjp : 1 ≤ j ^ 3 := by
          have h0 : 0 < j ^ 3 := pow_pos (by omega : 0 < j) 3
          omega
        exact Nat.le_mul_of_pos_left (x ^ 4) (by omega : 0 < j ^ 3)
      have hx4_lt_c : x ^ 4 < c := lt_of_le_of_lt hx4_le hd_lt
      by_contra h
      have hx5 : 5 ≤ x := by omega
      have h625 : 625 ≤ x ^ 4 := by
        calc 625 = 5 ^ 4 := by norm_num
          _ ≤ x ^ 4 := Nat.pow_le_pow_left hx5 4
      omega
    have hCval : allBelow (fun x => Bool.not (candA j c x || candB j c x)) 5 = true :=
      allBelow_true (f := fun c => allBelow (fun x => Bool.not (candA j c x || candB j c x)) 5)
        (n := 601) (k := c) (by omega : c < 601) hCassume
    have hXval : Bool.not (candA j c x || candB j c x) = true :=
      allBelow_true (f := fun x => Bool.not (candA j c x || candB j c x))
        (n := 5) (k := x) (by omega : x < 5) hCval
    have hgeom := geom_sum₂_mul_of_ge (le_of_lt hb_lt) j
    have hgeom' : j * y ^ 4 * (j ^ 3 * x ^ 4) = c ^ j - b ^ j := by
      have hS : (∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k)) = j * y ^ 4 := by
        simpa [c] using hQ
      rw [← hS, ← hcb']
      exact hgeom
    have hQval : (c ^ j - b ^ j) / (j ^ 3 * x ^ 4) = j * y ^ 4 := by
      rw [← hgeom']
      have hdpos : 0 < j ^ 3 * x ^ 4 := by
        have : 0 < x ^ 4 := pow_pos (by omega : 0 < x) 4
        have : 0 < j ^ 3 := by positivity
        positivity
      exact Nat.mul_div_cancel (j * y ^ 4) hdpos
    have hcand : candB j c x = true := by
      unfold candB
      have hL4 : ¬ (L4 < c ^ (j - 1)) := by dsimp [L4]; omega
      rw [if_neg hL4]
      have hdne : j ^ 3 * x ^ 4 ≠ 0 := by
        have : 0 < x ^ 4 := pow_pos (by omega : 0 < x) 4
        have : 0 < j ^ 3 := by positivity
        positivity
      rw [if_neg hdne]
      have hcgt : ¬ (c ≤ j ^ 3 * x ^ 4) := by omega
      rw [if_neg hcgt]
      have hbeq : c - j ^ 3 * x ^ 4 = b := by omega
      dsimp only
      rw [hbeq, hQval]
      have hmod : (j * y ^ 4) % j = 0 := by
        exact Nat.mul_mod_right j (y ^ 4)
      have hdiv : (j * y ^ 4) / j = y ^ 4 := by
        rw [mul_comm]
        exact Nat.mul_div_cancel (y ^ 4) (by omega : 0 < j)
      rw [if_neg (by omega : ¬ (j * y ^ 4) % j ≠ 0)]
      simp only [hdiv]
      have hr1 : Nat.sqrt ((y ^ 2) ^ 2) = y ^ 2 := Nat.sqrt_eq' (y ^ 2)
      have hy4eq : y ^ 4 = (y ^ 2) ^ 2 := by ring
      rw [hy4eq, hr1]
      have hr2 : Nat.sqrt (y ^ 2) = y := Nat.sqrt_eq' y
      rw [hr2]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · ring
      · ring
      · omega
      · rw [← haxy]; ring_nf; omega
      · exact h2jy
      · rw [← haxy]; exact hj2j
    rw [hcand] at hXval
    simp at hXval

theorem final_check : checkJs jList = true := by decide +kernel

end Aux

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H3_R1_H1_R1_H2_R1.H1
  exact Aux.main_aux Aux.final_check
