import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-! The hypotheses imply c^j - b^j = a^4 via the geometric sum identity.
If j ∣ a, then c > j^3 u^4 and j v^4 ≥ c^4 give j^15 u^20 < 375^4, which is
impossible since j ≥ 5. Otherwise uv = a, c - b = u^4 and c^4 ≤ v^4 give c ≤ v
and u ≤ 3; parity gives c ≥ 16 and j ≤ 9, so j ∈ {5,7}; a finite kernel check
over the remaining bounded rows rules out the sum identity. -/

namespace Aux

def geom (b c j : ℕ) : ℕ := ∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k)

lemma le_sum_term (c b j : ℕ) (hj : 1 ≤ j) :
    c ^ (j - 1) ≤ geom b c j := by
  unfold geom
  have h := Finset.single_le_sum (f := fun k => c ^ k * b ^ (j - 1 - k))
    (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : j - 1 < j))
  simpa using h

lemma geom_mul (b c j : ℕ) (h : b ≤ c) :
    geom b c j * (c - b) = c ^ j - b ^ j := by
  unfold geom
  exact geom_sum₂_mul_of_ge h j

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem check_u1_5 : ∀ k : Fin 38, ∀ c : Fin 376,
    let v := 301 + 2 * k.val
    16 ≤ c.val → c.val ≤ v → (c.val % 16 = 0 ∨ c.val % 16 = 1) →
    geom (c.val - 1) c.val 5 ≠ v ^ 4 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem check_u1_7 : ∀ k : Fin 38, ∀ c : Fin 376,
    let v := 301 + 2 * k.val
    16 ≤ c.val → c.val ≤ v → (c.val % 16 = 0 ∨ c.val % 16 = 1) →
    geom (c.val - 1) c.val 7 ≠ v ^ 4 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem check_u2_5 : ∀ k : Fin 19, ∀ c : Fin 188,
    let v := 151 + 2 * k.val
    17 ≤ c.val → c.val ≤ v → c.val % 2 = 1 →
    geom (c.val - 16) c.val 5 ≠ v ^ 4 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem check_u2_7 : ∀ k : Fin 19, ∀ c : Fin 188,
    let v := 151 + 2 * k.val
    17 ≤ c.val → c.val ≤ v → c.val % 2 = 1 →
    geom (c.val - 16) c.val 7 ≠ v ^ 4 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem check_u3_5 : ∀ k : Fin 13, ∀ c : Fin 126,
    let v := 101 + 2 * k.val
    82 ≤ c.val → c.val ≤ v → (c.val % 16 = 0 ∨ c.val % 16 = 1) →
    geom (c.val - 81) c.val 5 ≠ v ^ 4 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem check_u3_7 : ∀ k : Fin 13, ∀ c : Fin 126,
    let v := 101 + 2 * k.val
    82 ≤ c.val → c.val ≤ v → (c.val % 16 = 0 ∨ c.val % 16 = 1) →
    geom (c.val - 81) c.val 7 ≠ v ^ 4 := by
  decide +kernel

end Aux

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro a b c j u v ha300 ha375 ha0 hb0 hbc hab hac hbcop
    hjprime hjodd hj5 hu hv hvodd hnjv huvcop hpar hevena hevenb hevenc hbranch
  exfalso
  rcases hbranch with ⟨hnja, huv, hcb, hsum⟩ | ⟨hja, hjuv, hcb, hsum⟩
  · -- ===== branch ¬ j ∣ a =====
    have hblec : b ≤ c := by omega
    have hSge : c ^ (j - 1) ≤ v ^ 4 := by
      have h1 := Aux.le_sum_term c b j (by omega : 1 ≤ j)
      unfold Aux.geom at h1
      rw [hsum] at h1
      exact h1
    have hc4le : c ^ 4 ≤ c ^ (j - 1) := by
      apply Nat.pow_le_pow_right (by omega : 0 < c)
      omega
    have hc4v : c ^ 4 ≤ v ^ 4 := le_trans hc4le hSge
    have hclv : c ≤ v := (Nat.pow_le_pow_iff_left (by norm_num : 4 ≠ 0)).mp hc4v
    have hcgt : u ^ 4 < c := by omega
    have hu4v : u ^ 4 < v := lt_of_lt_of_le hcgt hclv
    have hu5lt : u ^ 5 < 375 := by
      have hmul : u ^ 4 * u < v * u := Nat.mul_lt_mul_of_pos_right hu4v hu
      have hleft : u ^ 4 * u = u ^ 5 := by ring
      have hright : v * u = a := by
        rw [mul_comm]
        exact huv
      rw [hleft, hright] at hmul
      omega
    have hu3 : u ≤ 3 := by
      by_contra h
      push_neg at h
      have hu4 : 4 ≤ u := by omega
      have hpow : 4 ^ 5 ≤ u ^ 5 := Nat.pow_le_pow_left hu4 5
      norm_num at hpow
      omega
    have hucases : u = 1 ∨ u = 2 ∨ u = 3 := by omega
    have hv_le_a : v ≤ a := by
      rw [← huv]
      exact Nat.le_mul_of_pos_left v hu
    have hv375 : v ≤ 375 := by omega
    have hv4le : v ^ 4 ≤ 375 ^ 4 := Nat.pow_le_pow_left hv375 4
    rcases hucases with hu1 | hu2 | hu3
    · -- ===== u = 1 =====
      subst u
      simp only [one_mul, one_pow] at huv hcb
      have ha_eq : a = v := by omega
      have haodd : Odd a := by rw [ha_eq]; exact hvodd
      have hcmod : c % 16 = 0 ∨ c % 16 = 1 := by
        rcases hpar with ⟨hea, _, _⟩ | ⟨_, heb, _⟩ | ⟨_, _, hec⟩
        · obtain ⟨s, hs⟩ := hea
          obtain ⟨t, ht⟩ := haodd
          omega
        · exact Or.inr (hevenb heb)
        · have hb15 := hevenc hec
          left
          omega
      have hb_eq : b = c - 1 := by omega
      have hc16 : 16 ≤ c := by rcases hcmod with h | h <;> omega
      have hjle9 : j ≤ 9 := by
        by_contra h
        push_neg at h
        have h9 : 9 ≤ j - 1 := by omega
        have h1 : 16 ^ 9 ≤ 16 ^ (j - 1) := Nat.pow_le_pow_right (by norm_num) h9
        have h2 : 16 ^ (j - 1) ≤ c ^ (j - 1) := Nat.pow_le_pow_left hc16 _
        have e1 : (16 : ℕ) ^ 9 = 68719476736 := by norm_num
        have e2 : (375 : ℕ) ^ 4 = 19775390625 := by norm_num
        omega
      have hj57 : j = 5 ∨ j = 7 := by
        have hcases : j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl
        · left; rfl
        · norm_num at hjprime
        · right; rfl
        · norm_num at hjprime
        · norm_num at hjprime
      obtain ⟨t, ht⟩ := hvodd
      let k : Fin 38 := ⟨t - 150, by omega⟩
      have hv_eq : 301 + 2 * k.val = v := by dsimp [k]; omega
      let cf : Fin 376 := ⟨c, by omega⟩
      have hcmod' : c % 16 = 0 ∨ c % 16 = 1 := by simpa [cf] using hcmod
      rcases hj57 with rfl | rfl
      · have hne := Aux.check_u1_5 k cf (by simpa [cf] using hc16) (by simpa [cf, hv_eq] using hclv) hcmod'
        have hne' : Aux.geom (c - 1) c 5 ≠ v ^ 4 := by simpa [cf, hv_eq] using hne
        have hsum' : Aux.geom (c - 1) c 5 = v ^ 4 := by
          rw [← hb_eq]
          simpa [Aux.geom] using hsum
        exact hne' hsum'
      · have hne := Aux.check_u1_7 k cf (by simpa [cf] using hc16) (by simpa [cf, hv_eq] using hclv) hcmod'
        have hne' : Aux.geom (c - 1) c 7 ≠ v ^ 4 := by simpa [cf, hv_eq] using hne
        have hsum' : Aux.geom (c - 1) c 7 = v ^ 4 := by
          rw [← hb_eq]
          simpa [Aux.geom] using hsum
        exact hne' hsum'
    · -- ===== u = 2 =====
      subst u
      norm_num at hcb
      have haE : Even a := ⟨v, by omega⟩
      have hbodd : Odd b := by
        rcases hpar with ⟨_, hob, _⟩ | ⟨hao, _, _⟩ | ⟨hao, _, _⟩
        · exact hob
        · exfalso; obtain ⟨s, hs⟩ := haE; obtain ⟨t, ht⟩ := hao; omega
        · exfalso; obtain ⟨s, hs⟩ := haE; obtain ⟨t, ht⟩ := hao; omega
      have hcodd : Odd c := by
        rcases hpar with ⟨_, _, hoc⟩ | ⟨hao, _, _⟩ | ⟨hao, _, _⟩
        · exact hoc
        · exfalso; obtain ⟨s, hs⟩ := haE; obtain ⟨t, ht⟩ := hao; omega
        · exfalso; obtain ⟨s, hs⟩ := haE; obtain ⟨t, ht⟩ := hao; omega
      have hc2 : c % 2 = 1 := by
        obtain ⟨s, hs⟩ := hcodd
        omega
      have hc17 : 17 ≤ c := by omega
      have hc16 : 16 ≤ c := by omega
      have hb_eq : b = c - 16 := by omega
      have hjle9 : j ≤ 9 := by
        by_contra h
        push_neg at h
        have h9 : 9 ≤ j - 1 := by omega
        have h1 : 16 ^ 9 ≤ 16 ^ (j - 1) := Nat.pow_le_pow_right (by norm_num) h9
        have h2 : 16 ^ (j - 1) ≤ c ^ (j - 1) := Nat.pow_le_pow_left hc16 _
        have e1 : (16 : ℕ) ^ 9 = 68719476736 := by norm_num
        have e2 : (375 : ℕ) ^ 4 = 19775390625 := by norm_num
        omega
      have hj57 : j = 5 ∨ j = 7 := by
        have hcases : j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl
        · left; rfl
        · norm_num at hjprime
        · right; rfl
        · norm_num at hjprime
        · norm_num at hjprime
      obtain ⟨t, ht⟩ := hvodd
      let k : Fin 19 := ⟨t - 75, by omega⟩
      have hv_eq : 151 + 2 * k.val = v := by dsimp [k]; omega
      let cf : Fin 188 := ⟨c, by omega⟩
      have hc2' : c % 2 = 1 := by simpa [cf] using hc2
      rcases hj57 with rfl | rfl
      · have hne := Aux.check_u2_5 k cf (by simpa [cf] using hc17) (by simpa [cf, hv_eq] using hclv) hc2'
        have hne' : Aux.geom (c - 16) c 5 ≠ v ^ 4 := by simpa [cf, hv_eq] using hne
        have hsum' : Aux.geom (c - 16) c 5 = v ^ 4 := by
          rw [← hb_eq]
          simpa [Aux.geom] using hsum
        exact hne' hsum'
      · have hne := Aux.check_u2_7 k cf (by simpa [cf] using hc17) (by simpa [cf, hv_eq] using hclv) hc2'
        have hne' : Aux.geom (c - 16) c 7 ≠ v ^ 4 := by simpa [cf, hv_eq] using hne
        have hsum' : Aux.geom (c - 16) c 7 = v ^ 4 := by
          rw [← hb_eq]
          simpa [Aux.geom] using hsum
        exact hne' hsum'
    · -- ===== u = 3 =====
      subst u
      norm_num at hcb
      have ha_eq : a = 3 * v := by omega
      have haodd : Odd a := by
        rw [ha_eq]
        exact Nat.odd_mul.mpr ⟨by norm_num, hvodd⟩
      have hcmod : c % 16 = 0 ∨ c % 16 = 1 := by
        rcases hpar with ⟨hea, _, _⟩ | ⟨_, heb, _⟩ | ⟨_, _, hec⟩
        · exfalso; obtain ⟨s, hs⟩ := hea; obtain ⟨t, ht⟩ := haodd; omega
        · exact Or.inr (hevenb heb)
        · have hb15 := hevenc hec
          left
          omega
      have hb_eq : b = c - 81 := by omega
      have hc82 : 82 ≤ c := by omega
      have hc16 : 16 ≤ c := by omega
      have hjle9 : j ≤ 9 := by
        by_contra h
        push_neg at h
        have h9 : 9 ≤ j - 1 := by omega
        have h1 : 16 ^ 9 ≤ 16 ^ (j - 1) := Nat.pow_le_pow_right (by norm_num) h9
        have h2 : 16 ^ (j - 1) ≤ c ^ (j - 1) := Nat.pow_le_pow_left hc16 _
        have e1 : (16 : ℕ) ^ 9 = 68719476736 := by norm_num
        have e2 : (375 : ℕ) ^ 4 = 19775390625 := by norm_num
        omega
      have hj57 : j = 5 ∨ j = 7 := by
        have hcases : j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl
        · left; rfl
        · norm_num at hjprime
        · right; rfl
        · norm_num at hjprime
        · norm_num at hjprime
      obtain ⟨t, ht⟩ := hvodd
      let k : Fin 13 := ⟨t - 50, by omega⟩
      have hv_eq : 101 + 2 * k.val = v := by dsimp [k]; omega
      let cf : Fin 126 := ⟨c, by omega⟩
      have hcmod' : c % 16 = 0 ∨ c % 16 = 1 := by simpa [cf] using hcmod
      rcases hj57 with rfl | rfl
      · have hne := Aux.check_u3_5 k cf (by simpa [cf] using hc82) (by simpa [cf, hv_eq] using hclv) hcmod'
        have hne' : Aux.geom (c - 81) c 5 ≠ v ^ 4 := by simpa [cf, hv_eq] using hne
        have hsum' : Aux.geom (c - 81) c 5 = v ^ 4 := by
          rw [← hb_eq]
          simpa [Aux.geom] using hsum
        exact hne' hsum'
      · have hne := Aux.check_u3_7 k cf (by simpa [cf] using hc82) (by simpa [cf, hv_eq] using hclv) hcmod'
        have hne' : Aux.geom (c - 81) c 7 ≠ v ^ 4 := by simpa [cf, hv_eq] using hne
        have hsum' : Aux.geom (c - 81) c 7 = v ^ 4 := by
          rw [← hb_eq]
          simpa [Aux.geom] using hsum
        exact hne' hsum'
  · -- ===== branch j ∣ a =====
    have hblec : b ≤ c := by omega
    have hS : c ^ (j - 1) ≤ j * v ^ 4 := by
      have h1 := Aux.le_sum_term c b j (by omega : 1 ≤ j)
      unfold Aux.geom at h1
      rw [hsum] at h1
      exact h1
    have hc4 : c ^ 4 ≤ c ^ (j - 1) := by
      apply Nat.pow_le_pow_right (by omega : 0 < c)
      omega
    have hc4j : c ^ 4 ≤ j * v ^ 4 := le_trans hc4 hS
    have hcgt : j ^ 3 * u ^ 4 < c := by omega
    have hpowgt : (j ^ 3 * u ^ 4) ^ 4 < c ^ 4 :=
      Nat.pow_lt_pow_left hcgt (by norm_num)
    have hleft : (j ^ 3 * u ^ 4) ^ 4 = j ^ 12 * u ^ 16 := by ring
    have hjt : j ^ 12 * u ^ 16 < j * v ^ 4 := by
      rw [hleft] at hpowgt
      exact lt_of_lt_of_le hpowgt hc4j
    have hJ : j * (j ^ 11 * u ^ 16) < j * v ^ 4 := by
      calc j * (j ^ 11 * u ^ 16) = j ^ 12 * u ^ 16 := by ring
        _ < j * v ^ 4 := hjt
    have hJcancel : j ^ 11 * u ^ 16 < v ^ 4 :=
      (Nat.mul_lt_mul_left hjprime.pos).mp hJ
    have hbig : j ^ 15 * u ^ 20 < 375 ^ 4 := by
      have hmult : j ^ 4 * u ^ 4 * (j ^ 11 * u ^ 16) < j ^ 4 * u ^ 4 * v ^ 4 :=
        Nat.mul_lt_mul_of_pos_left hJcancel (by positivity)
      have hleft2 : j ^ 4 * u ^ 4 * (j ^ 11 * u ^ 16) = j ^ 15 * u ^ 20 := by ring
      have hright2 : j ^ 4 * u ^ 4 * v ^ 4 = (j * u * v) ^ 4 := by ring
      have ha4le : (j * u * v) ^ 4 ≤ 375 ^ 4 := by
        rw [hjuv]
        exact Nat.pow_le_pow_left ha375 4
      rw [hleft2, hright2] at hmult
      exact lt_of_lt_of_le hmult ha4le
    have hloweq : (5 : ℕ) ^ 15 ≤ j ^ 15 * u ^ 20 := by
      have h1 : 5 ^ 15 ≤ j ^ 15 := Nat.pow_le_pow_left hj5 15
      have h2 : j ^ 15 ≤ j ^ 15 * u ^ 20 :=
        Nat.le_mul_of_pos_right (j ^ 15) (pow_pos hu 20)
      exact le_trans h1 h2
    have e1 : (5 : ℕ) ^ 15 = 30517578125 := by norm_num
    have e2 : (375 : ℕ) ^ 4 = 19775390625 := by norm_num
    omega
