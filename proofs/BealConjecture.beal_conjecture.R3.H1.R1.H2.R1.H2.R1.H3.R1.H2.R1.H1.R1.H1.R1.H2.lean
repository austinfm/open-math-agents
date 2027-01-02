import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1

/-!
In the band 375 < a <= 450 assume a^4 + b^j = c^j with j an odd prime >= 5 and a, b, c
coprime in pairs. The hypotheses offer two cases.

Case j * u * v = a: then c - b = j^3 * u^4 >= 125, so c >= 126, while c^(j-1) <= sum = j * v^4
with j <= 450 and v <= a / j <= 90 gives j = 5 (for j >= 7, 126^6 > 450 * 90^4). Then
u * v <= 90 and 126^4 <= c^4 <= 5 * v^4 force 85 <= v <= 90 and u = 1, so v is one of
85, ..., 90 and c <= 134; a kernel check over these values shows 625 * v^4 is never
c^5 - (c - 125)^5.

Case u * v = a: then sum_{k<j} c^k * b^(j-1-k) = v^4 gives c^(j-1) <= v^4, hence c <= v.
So u^4 < c <= v, whence u^5 < u * v = a <= 450 and u <= 3. Also 2^36 > 450^4 >= c^(j-1) >= 2^(j-1)
gives j <= 35, and an odd prime j >= 5 below 36 is one of 5, 7, 11, 13, 17, 19, 23, 29, 31;
c^(j-1) <= 450^4 bounds c by 450, 58, 11, 7, 4, 3, 3, 2, 2 respectively.
A kernel check over u in {1,2,3}, the odd v in [376/u, 450/u] (as vstart(u) + 2k), and
c in the stated range, with j dividing neither a nor v, shows c^j - (c - u^4)^j != (u*v)^4,
contradicting c^j - b^j = a^4 = (u*v)^4. For j = 5 the check covers c >= 2v/3, and indeed
v^4 = sum <= 5 * c^4 forces 2v <= 3c + 2.
-/

namespace Aux

def nth : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: xs, n => if n == 0 then x else nth xs (n - 1)

def ulist : List ℕ := [1, 2, 3]

def vstart : List ℕ := [377, 189, 127]

def vcnt : List ℕ := [37, 19, 12]

theorem chk5 : ∀ iu : Fin 3, ∀ ik : Fin (nth vcnt iu.val),
    let vv := nth vstart iu.val + 2 * ik.val
    ∀ cc : Fin (vv - 2 * vv / 3 + 1),
    let uu := nth ulist iu.val
    let aa := uu * vv
    let xc := 2 * vv / 3 + cc.val
    376 ≤ aa → aa ≤ 450 → uu ^ 4 < xc → aa % 5 ≠ 0 → vv % 5 ≠ 0 →
    xc ^ 5 - (xc - uu ^ 4) ^ 5 ≠ aa ^ 4 := by
  decide +kernel

theorem chk7 : ∀ iu : Fin 3, ∀ ik : Fin (nth vcnt iu.val), ∀ cc : Fin (59),
    let uu := nth ulist iu.val
    let vv := nth vstart iu.val + 2 * ik.val
    let aa := uu * vv
    376 ≤ aa → aa ≤ 450 → uu ^ 4 < cc.val → cc.val ≤ vv → aa % 7 ≠ 0 → vv % 7 ≠ 0 →
    cc.val ^ 7 - (cc.val - uu ^ 4) ^ 7 ≠ aa ^ 4 := by
  decide +kernel

theorem chk11 : ∀ iu : Fin 3, ∀ ik : Fin (nth vcnt iu.val), ∀ cc : Fin (12),
    let uu := nth ulist iu.val
    let vv := nth vstart iu.val + 2 * ik.val
    let aa := uu * vv
    376 ≤ aa → aa ≤ 450 → uu ^ 4 < cc.val → cc.val ≤ vv → aa % 11 ≠ 0 → vv % 11 ≠ 0 →
    cc.val ^ 11 - (cc.val - uu ^ 4) ^ 11 ≠ aa ^ 4 := by
  decide +kernel

theorem chk13 : ∀ iu : Fin 3, ∀ ik : Fin (nth vcnt iu.val), ∀ cc : Fin (8),
    let uu := nth ulist iu.val
    let vv := nth vstart iu.val + 2 * ik.val
    let aa := uu * vv
    376 ≤ aa → aa ≤ 450 → uu ^ 4 < cc.val → cc.val ≤ vv → aa % 13 ≠ 0 → vv % 13 ≠ 0 →
    cc.val ^ 13 - (cc.val - uu ^ 4) ^ 13 ≠ aa ^ 4 := by
  decide +kernel

theorem chk17 : ∀ iu : Fin 3, ∀ ik : Fin (nth vcnt iu.val), ∀ cc : Fin (5),
    let uu := nth ulist iu.val
    let vv := nth vstart iu.val + 2 * ik.val
    let aa := uu * vv
    376 ≤ aa → aa ≤ 450 → uu ^ 4 < cc.val → cc.val ≤ vv → aa % 17 ≠ 0 → vv % 17 ≠ 0 →
    cc.val ^ 17 - (cc.val - uu ^ 4) ^ 17 ≠ aa ^ 4 := by
  decide +kernel

theorem chk19 : ∀ iu : Fin 3, ∀ ik : Fin (nth vcnt iu.val), ∀ cc : Fin (4),
    let uu := nth ulist iu.val
    let vv := nth vstart iu.val + 2 * ik.val
    let aa := uu * vv
    376 ≤ aa → aa ≤ 450 → uu ^ 4 < cc.val → cc.val ≤ vv → aa % 19 ≠ 0 → vv % 19 ≠ 0 →
    cc.val ^ 19 - (cc.val - uu ^ 4) ^ 19 ≠ aa ^ 4 := by
  decide +kernel

theorem chk23 : ∀ iu : Fin 3, ∀ ik : Fin (nth vcnt iu.val), ∀ cc : Fin (4),
    let uu := nth ulist iu.val
    let vv := nth vstart iu.val + 2 * ik.val
    let aa := uu * vv
    376 ≤ aa → aa ≤ 450 → uu ^ 4 < cc.val → cc.val ≤ vv → aa % 23 ≠ 0 → vv % 23 ≠ 0 →
    cc.val ^ 23 - (cc.val - uu ^ 4) ^ 23 ≠ aa ^ 4 := by
  decide +kernel

theorem chk29 : ∀ iu : Fin 3, ∀ ik : Fin (nth vcnt iu.val), ∀ cc : Fin (3),
    let uu := nth ulist iu.val
    let vv := nth vstart iu.val + 2 * ik.val
    let aa := uu * vv
    376 ≤ aa → aa ≤ 450 → uu ^ 4 < cc.val → cc.val ≤ vv → aa % 29 ≠ 0 → vv % 29 ≠ 0 →
    cc.val ^ 29 - (cc.val - uu ^ 4) ^ 29 ≠ aa ^ 4 := by
  decide +kernel

theorem chk31 : ∀ iu : Fin 3, ∀ ik : Fin (nth vcnt iu.val), ∀ cc : Fin (3),
    let uu := nth ulist iu.val
    let vv := nth vstart iu.val + 2 * ik.val
    let aa := uu * vv
    376 ≤ aa → aa ≤ 450 → uu ^ 4 < cc.val → cc.val ≤ vv → aa % 31 ≠ 0 → vv % 31 ≠ 0 →
    cc.val ^ 31 - (cc.val - uu ^ 4) ^ 31 ≠ aa ^ 4 := by
  decide +kernel

theorem chkB : ∀ iv : Fin 6, ∀ cc : Fin 135,
    let vv := 85 + iv.val
    let bb := cc.val - 125
    1 ≤ bb →
    cc.val ^ 5 - bb ^ 5 ≠ 625 * vv ^ 4 := by
  decide +kernel

lemma sum_ge_pow (c b j : ℕ) (hj : 1 ≤ j) :
    c ^ (j - 1) ≤ ∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k) := by
  have hm : j - 1 ∈ Finset.range j := Finset.mem_range.mpr (by omega)
  have h := Finset.single_le_sum (f := fun k => c ^ k * b ^ (j - 1 - k))
    (fun i _ => Nat.zero_le _) hm
  simpa using h

lemma v_par (u v : ℕ) (hu1 : 1 ≤ u) (hu3 : u ≤ 3) (hv1 : 376 ≤ u * v) (hv2 : u * v ≤ 450)
    (hvodd : v % 2 = 1) :
    nth vstart (u - 1) ≤ v ∧ v = nth vstart (u - 1) + 2 * ((v - nth vstart (u - 1)) / 2) ∧
      (v - nth vstart (u - 1)) / 2 < nth vcnt (u - 1) := by
  interval_cases u <;> simp [nth, vstart, vcnt] <;> omega

lemma three_c (v c : ℕ) (h : v ^ 4 ≤ 5 * c ^ 4) : 2 * v ≤ 3 * c + 2 := by
  by_contra hh
  push_neg at hh
  have hlt : 3 * c < 2 * v := by omega
  have h1 : (3 * c) ^ 4 < (2 * v) ^ 4 := pow_lt_pow_left₀ hlt (Nat.zero_le _) (by norm_num)
  have h2 : (3 * c) ^ 4 = 81 * c ^ 4 := by ring
  have h3 : (2 * v) ^ 4 = 16 * v ^ 4 := by ring
  rw [h2, h3] at h1
  have h4 : 16 * v ^ 4 ≤ 16 * (5 * c ^ 4) := Nat.mul_le_mul_left 16 h
  omega

private lemma c_le_58 (c j : ℕ) (hj : 7 ≤ j) (h : c ^ (j - 1) ≤ 450 ^ 4) :
    c ≤ 58 := by
  by_contra hh
  push_neg at hh
  have h1 : 59 ^ 6 ≤ c ^ 6 := pow_le_pow_left₀ (Nat.zero_le _) hh 6
  have h2 : c ^ 6 ≤ c ^ (j - 1) := pow_le_pow_right' (by omega : 1 ≤ c) (by omega)
  have h3 : (59 : ℕ) ^ 6 ≤ 450 ^ 4 := le_trans (le_trans h1 h2) h
  norm_num at h3

private lemma c_le_11 (c j : ℕ) (hj : 11 ≤ j) (h : c ^ (j - 1) ≤ 450 ^ 4) :
    c ≤ 11 := by
  by_contra hh
  push_neg at hh
  have h1 : 12 ^ 10 ≤ c ^ 10 := pow_le_pow_left₀ (Nat.zero_le _) hh 10
  have h2 : c ^ 10 ≤ c ^ (j - 1) := pow_le_pow_right' (by omega : 1 ≤ c) (by omega)
  have h3 : (12 : ℕ) ^ 10 ≤ 450 ^ 4 := le_trans (le_trans h1 h2) h
  norm_num at h3

private lemma c_le_7 (c j : ℕ) (hj : 13 ≤ j) (h : c ^ (j - 1) ≤ 450 ^ 4) :
    c ≤ 7 := by
  by_contra hh
  push_neg at hh
  have h1 : 8 ^ 12 ≤ c ^ 12 := pow_le_pow_left₀ (Nat.zero_le _) hh 12
  have h2 : c ^ 12 ≤ c ^ (j - 1) := pow_le_pow_right' (by omega : 1 ≤ c) (by omega)
  have h3 : (8 : ℕ) ^ 12 ≤ 450 ^ 4 := le_trans (le_trans h1 h2) h
  norm_num at h3

private lemma c_le_4 (c j : ℕ) (hj : 17 ≤ j) (h : c ^ (j - 1) ≤ 450 ^ 4) :
    c ≤ 4 := by
  by_contra hh
  push_neg at hh
  have h1 : 5 ^ 16 ≤ c ^ 16 := pow_le_pow_left₀ (Nat.zero_le _) hh 16
  have h2 : c ^ 16 ≤ c ^ (j - 1) := pow_le_pow_right' (by omega : 1 ≤ c) (by omega)
  have h3 : (5 : ℕ) ^ 16 ≤ 450 ^ 4 := le_trans (le_trans h1 h2) h
  norm_num at h3

private lemma c_le_3 (c j : ℕ) (hj : 19 ≤ j) (h : c ^ (j - 1) ≤ 450 ^ 4) :
    c ≤ 3 := by
  by_contra hh
  push_neg at hh
  have h1 : 4 ^ 18 ≤ c ^ 18 := pow_le_pow_left₀ (Nat.zero_le _) hh 18
  have h2 : c ^ 18 ≤ c ^ (j - 1) := pow_le_pow_right' (by omega : 1 ≤ c) (by omega)
  have h3 : (4 : ℕ) ^ 18 ≤ 450 ^ 4 := le_trans (le_trans h1 h2) h
  norm_num at h3

private lemma c_le_3b (c j : ℕ) (hj : 23 ≤ j) (h : c ^ (j - 1) ≤ 450 ^ 4) :
    c ≤ 3 := by
  by_contra hh
  push_neg at hh
  have h1 : 4 ^ 22 ≤ c ^ 22 := pow_le_pow_left₀ (Nat.zero_le _) hh 22
  have h2 : c ^ 22 ≤ c ^ (j - 1) := pow_le_pow_right' (by omega : 1 ≤ c) (by omega)
  have h3 : (4 : ℕ) ^ 22 ≤ 450 ^ 4 := le_trans (le_trans h1 h2) h
  norm_num at h3

private lemma c_le_2 (c j : ℕ) (hj : 29 ≤ j) (h : c ^ (j - 1) ≤ 450 ^ 4) :
    c ≤ 2 := by
  by_contra hh
  push_neg at hh
  have h1 : 3 ^ 28 ≤ c ^ 28 := pow_le_pow_left₀ (Nat.zero_le _) hh 28
  have h2 : c ^ 28 ≤ c ^ (j - 1) := pow_le_pow_right' (by omega : 1 ≤ c) (by omega)
  have h3 : (3 : ℕ) ^ 28 ≤ 450 ^ 4 := le_trans (le_trans h1 h2) h
  norm_num at h3

lemma prime_odd_list (j : ℕ) (hp : j.Prime) (h5 : 5 ≤ j) (h35 : j ≤ 35) :
    j = 5 ∨ j = 7 ∨ j = 11 ∨ j = 13 ∨ j = 17 ∨ j = 19 ∨ j = 23 ∨ j = 29 ∨ j = 31 := by
  interval_cases j
  all_goals norm_num at hp
  all_goals norm_num

lemma nth_ulist : ∀ i : Fin 3, nth ulist i.val = i.val + 1 := by decide

end Aux

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro a b c j u v h375 ha450 ha0 hb0 hbc hab hac hbcc hjp hjodd hj5 hu0 hv0 hvodd hjv
    huvcop hpar hpa hpb hpc hdisj
  intro heq
  rcases hdisj with ⟨hnja, huv, hcb, hsum⟩ | ⟨hja, hjuv, hcb, hsum⟩
  · have hsum_ge := Aux.sum_ge_pow c b j (by omega)
    have hv4 : c ^ (j - 1) ≤ v ^ 4 := by rw [← hsum]; exact hsum_ge
    have hclv : c ≤ v := by
      have h4 : c ^ 4 ≤ v ^ 4 :=
        le_trans (pow_le_pow_right' (by omega : 1 ≤ c) (by omega : 4 ≤ j - 1)) hv4
      exact le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (Nat.zero_le _) h4
    have hdiff : c ^ j - b ^ j = a ^ 4 := by omega
    have hbu : b = c - u ^ 4 := by omega
    have heq0 : c ^ j - (c - u ^ 4) ^ j = (u * v) ^ 4 := by
      have h1 : c ^ j - (c - u ^ 4) ^ j = c ^ j - b ^ j := by rw [hbu]
      rw [h1, hdiff, huv]
    have hv2 : v % 2 = 1 := by obtain ⟨t, ht⟩ := hvodd; omega
    have huv1 : 376 ≤ u * v := by omega
    have huv2 : u * v ≤ 450 := by omega
    have hvu : v ≤ 450 := by
      have h1 : v ≤ u * v := Nat.le_mul_of_pos_left v hu0
      omega
    have hu4c : u ^ 4 < c := by omega
    have hu4v : u ^ 4 < v := by omega
    have hu5 : u ^ 5 ≤ 449 := by
      have h2 : u ^ 4 * u < v * u := Nat.mul_lt_mul_of_pos_right hu4v hu0
      rw [Nat.mul_comm v u, huv] at h2
      have h3 : u ^ 5 = u ^ 4 * u := by rw [pow_succ]
      omega
    have hu_le3 : u ≤ 3 := by
      by_contra hh
      push_neg at hh
      have h1 : 4 ^ 5 ≤ u ^ 5 := pow_le_pow_left₀ (Nat.zero_le _) hh 5
      norm_num at h1
      omega
    have hjv4 : v ^ 4 ≤ 450 ^ 4 := pow_le_pow_left₀ (Nat.zero_le _) hvu 4
    have hjpow : c ^ (j - 1) ≤ 450 ^ 4 := le_trans hv4 hjv4
    have hj_le35 : j ≤ 35 := by
      by_contra hh
      push_neg at hh
      have hodd2 : j % 2 = 1 := by obtain ⟨t, ht⟩ := hjodd; omega
      have hj37 : 37 ≤ j := by omega
      have hc2 : 2 ≤ c := by omega
      have h1 : 2 ^ 36 ≤ c ^ 36 := pow_le_pow_left₀ (Nat.zero_le _) hc2 36
      have h2 : c ^ 36 ≤ c ^ (j - 1) := pow_le_pow_right' (by omega : 1 ≤ c) (by omega)
      have h3 : (2 : ℕ) ^ 36 ≤ 450 ^ 4 := le_trans (le_trans h1 h2) hjpow
      norm_num at h3
    have hjlist := Aux.prime_odd_list j hjp hj5 hj_le35
    let iu : Fin 3 := ⟨u - 1, by omega⟩
    have huu : Aux.nth Aux.ulist iu.val = u := by
      rw [Aux.nth_ulist iu]
      dsimp [iu]
      omega
    have hvpar := Aux.v_par u v (by omega) hu_le3 huv1 huv2 hv2
    let ik : Fin (Aux.nth Aux.vcnt iu.val) :=
      ⟨(v - Aux.nth Aux.vstart iu.val) / 2, by
        have h3 := hvpar.2.2
        dsimp [iu]
        omega⟩
    have hvv : Aux.nth Aux.vstart iu.val + 2 * ik.val = v := by
      have h2 := hvpar.2.1
      dsimp [ik]
      dsimp [iu]
      omega
    rcases hjlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hv4_5 : v ^ 4 ≤ 5 * c ^ 4 := by
        have hterm : ∀ k ∈ Finset.range 5, c ^ k * b ^ (5 - 1 - k) ≤ c ^ 4 := by
          intro k hk
          have hk4 : k ≤ 4 := by
            have := Finset.mem_range.mp hk
            omega
          calc c ^ k * b ^ (5 - 1 - k) ≤ c ^ k * c ^ (5 - 1 - k) :=
                Nat.mul_le_mul_left _ (pow_le_pow_left₀ (Nat.zero_le _) (by omega) _)
            _ = c ^ 4 := by
                  rw [← pow_add]
                  congr 1
                  omega
        have hle := Finset.sum_le_sum hterm
        have h2 : (∑ k ∈ Finset.range 5, c ^ 4) = 5 * c ^ 4 := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        calc v ^ 4 = ∑ k ∈ Finset.range 5, c ^ k * b ^ (5 - 1 - k) := hsum.symm
          _ ≤ ∑ k ∈ Finset.range 5, c ^ 4 := hle
          _ = 5 * c ^ 4 := h2
      have hbase : 2 * v / 3 ≤ c := by
        have h := Aux.three_c v c hv4_5
        omega
      have hres0 := Aux.chk5 iu ik
      dsimp only at hres0
      rw [huu, hvv] at hres0
      have hres := hres0 ⟨c - 2 * v / 3, by omega⟩
      dsimp only at hres
      have hxc : 2 * v / 3 + (c - 2 * v / 3) = c := by omega
      rw [hxc] at hres
      have ha5 : (u * v) % 5 ≠ 0 := by
        intro h0
        exact hnja (by rw [← huv]; exact Nat.dvd_of_mod_eq_zero h0)
      have hv5 : v % 5 ≠ 0 := by
        intro h0
        exact hjv (Nat.dvd_of_mod_eq_zero h0)
      exact hres (by omega) (by omega) (by omega) ha5 hv5 heq0
    · have hcC : c ≤ 58 := Aux.c_le_58 c 7 (by norm_num) hjpow
      have hres0 := Aux.chk7 iu ik
      dsimp only at hres0
      rw [huu, hvv] at hres0
      have hres := hres0 ⟨c, by omega⟩
      dsimp only at hres
      have ha7 : (u * v) % 7 ≠ 0 := by
        intro h0
        exact hnja (by rw [← huv]; exact Nat.dvd_of_mod_eq_zero h0)
      have hv7 : v % 7 ≠ 0 := by
        intro h0
        exact hjv (Nat.dvd_of_mod_eq_zero h0)
      exact hres (by omega) (by omega) hu4c hclv ha7 hv7 heq0
    · have hcC : c ≤ 11 := Aux.c_le_11 c 11 (by norm_num) hjpow
      have hres0 := Aux.chk11 iu ik
      dsimp only at hres0
      rw [huu, hvv] at hres0
      have hres := hres0 ⟨c, by omega⟩
      dsimp only at hres
      have ha11 : (u * v) % 11 ≠ 0 := by
        intro h0
        exact hnja (by rw [← huv]; exact Nat.dvd_of_mod_eq_zero h0)
      have hv11 : v % 11 ≠ 0 := by
        intro h0
        exact hjv (Nat.dvd_of_mod_eq_zero h0)
      exact hres (by omega) (by omega) hu4c hclv ha11 hv11 heq0
    · have hcC : c ≤ 7 := Aux.c_le_7 c 13 (by norm_num) hjpow
      have hres0 := Aux.chk13 iu ik
      dsimp only at hres0
      rw [huu, hvv] at hres0
      have hres := hres0 ⟨c, by omega⟩
      dsimp only at hres
      have ha13 : (u * v) % 13 ≠ 0 := by
        intro h0
        exact hnja (by rw [← huv]; exact Nat.dvd_of_mod_eq_zero h0)
      have hv13 : v % 13 ≠ 0 := by
        intro h0
        exact hjv (Nat.dvd_of_mod_eq_zero h0)
      exact hres (by omega) (by omega) hu4c hclv ha13 hv13 heq0
    · have hcC : c ≤ 4 := Aux.c_le_4 c 17 (by norm_num) hjpow
      have hres0 := Aux.chk17 iu ik
      dsimp only at hres0
      rw [huu, hvv] at hres0
      have hres := hres0 ⟨c, by omega⟩
      dsimp only at hres
      have ha17 : (u * v) % 17 ≠ 0 := by
        intro h0
        exact hnja (by rw [← huv]; exact Nat.dvd_of_mod_eq_zero h0)
      have hv17 : v % 17 ≠ 0 := by
        intro h0
        exact hjv (Nat.dvd_of_mod_eq_zero h0)
      exact hres (by omega) (by omega) hu4c hclv ha17 hv17 heq0
    · have hcC : c ≤ 3 := Aux.c_le_3 c 19 (by norm_num) hjpow
      have hres0 := Aux.chk19 iu ik
      dsimp only at hres0
      rw [huu, hvv] at hres0
      have hres := hres0 ⟨c, by omega⟩
      dsimp only at hres
      have ha19 : (u * v) % 19 ≠ 0 := by
        intro h0
        exact hnja (by rw [← huv]; exact Nat.dvd_of_mod_eq_zero h0)
      have hv19 : v % 19 ≠ 0 := by
        intro h0
        exact hjv (Nat.dvd_of_mod_eq_zero h0)
      exact hres (by omega) (by omega) hu4c hclv ha19 hv19 heq0
    · have hcC : c ≤ 3 := Aux.c_le_3b c 23 (by norm_num) hjpow
      have hres0 := Aux.chk23 iu ik
      dsimp only at hres0
      rw [huu, hvv] at hres0
      have hres := hres0 ⟨c, by omega⟩
      dsimp only at hres
      have ha23 : (u * v) % 23 ≠ 0 := by
        intro h0
        exact hnja (by rw [← huv]; exact Nat.dvd_of_mod_eq_zero h0)
      have hv23 : v % 23 ≠ 0 := by
        intro h0
        exact hjv (Nat.dvd_of_mod_eq_zero h0)
      exact hres (by omega) (by omega) hu4c hclv ha23 hv23 heq0
    · have hcC : c ≤ 2 := Aux.c_le_2 c 29 (by norm_num) hjpow
      have hres0 := Aux.chk29 iu ik
      dsimp only at hres0
      rw [huu, hvv] at hres0
      have hres := hres0 ⟨c, by omega⟩
      dsimp only at hres
      have ha29 : (u * v) % 29 ≠ 0 := by
        intro h0
        exact hnja (by rw [← huv]; exact Nat.dvd_of_mod_eq_zero h0)
      have hv29 : v % 29 ≠ 0 := by
        intro h0
        exact hjv (Nat.dvd_of_mod_eq_zero h0)
      exact hres (by omega) (by omega) hu4c hclv ha29 hv29 heq0
    · have hcC : c ≤ 2 := Aux.c_le_2 c 31 (by norm_num) hjpow
      have hres0 := Aux.chk31 iu ik
      dsimp only at hres0
      rw [huu, hvv] at hres0
      have hres := hres0 ⟨c, by omega⟩
      dsimp only at hres
      have ha31 : (u * v) % 31 ≠ 0 := by
        intro h0
        exact hnja (by rw [← huv]; exact Nat.dvd_of_mod_eq_zero h0)
      have hv31 : v % 31 ≠ 0 := by
        intro h0
        exact hjv (Nat.dvd_of_mod_eq_zero h0)
      exact hres (by omega) (by omega) hu4c hclv ha31 hv31 heq0
  · have hsum_ge := Aux.sum_ge_pow c b j (by omega)
    have hjv4 : c ^ (j - 1) ≤ j * v ^ 4 := by rw [← hsum]; exact hsum_ge
    have hv90 : v ≤ 90 := by
      have hju : 5 ≤ j * u := le_trans hj5 (Nat.le_mul_of_pos_right j hu0)
      have h1 : 5 * v ≤ j * u * v := Nat.mul_le_mul_right v hju
      rw [hjuv] at h1
      omega
    have hc126 : 126 ≤ c := by
      have hj3 : 125 ≤ j ^ 3 := by
        calc 125 = 5 ^ 3 := by norm_num
          _ ≤ j ^ 3 := pow_le_pow_left₀ (Nat.zero_le _) hj5 3
      have hu4 : 1 ≤ u ^ 4 := by
        calc 1 = 1 ^ 4 := by norm_num
          _ ≤ u ^ 4 := pow_le_pow_left₀ (Nat.zero_le _) hu0 4
      have hmul : j ^ 3 ≤ j ^ 3 * u ^ 4 := by
        have h := Nat.mul_le_mul_left (j ^ 3) hu4
        simpa using h
      have hc : c = b + j ^ 3 * u ^ 4 := by omega
      omega
    have hj5eq : j = 5 := by
      by_contra hne
      have hodd2 : j % 2 = 1 := by obtain ⟨t, ht⟩ := hjodd; omega
      have hj7 : 7 ≤ j := by omega
      have hc1 : 1 ≤ c := by omega
      have h1 : 126 ^ 6 ≤ c ^ 6 := pow_le_pow_left₀ (Nat.zero_le _) hc126 6
      have h2 : c ^ 6 ≤ c ^ (j - 1) := pow_le_pow_right' hc1 (by omega)
      have h4 : v ^ 4 ≤ 90 ^ 4 := pow_le_pow_left₀ (Nat.zero_le _) hv90 4
      have hj450 : j ≤ 450 := by
        have h1 : j ≤ j * u := Nat.le_mul_of_pos_right j hu0
        have h2 : j * u ≤ j * u * v := Nat.le_mul_of_pos_right (j * u) hv0
        have h3 : j * u * v = a := hjuv
        omega
      have h6 : j * v ^ 4 ≤ 450 * 90 ^ 4 := Nat.mul_le_mul hj450 h4
      have h7 : (126 : ℕ) ^ 6 ≤ 450 * 90 ^ 4 := le_trans (le_trans (le_trans h1 h2) hjv4) h6
      norm_num at h7
    subst hj5eq
    have hmul5 : 5 * (u * v) = a := by rw [← mul_assoc]; exact hjuv
    have huv90 : u * v ≤ 90 := by omega
    have h1 : 126 ^ 4 ≤ c ^ 4 := pow_le_pow_left₀ (Nat.zero_le _) hc126 4
    have h2 : c ^ 4 ≤ 5 * v ^ 4 := by
      have h := hjv4
      norm_num at h
      exact h
    have hv85 : 85 ≤ v := by
      by_contra hh
      push_neg at hh
      have h3 : 126 ^ 4 ≤ 5 * v ^ 4 := le_trans h1 h2
      have h4 : v ^ 4 ≤ 84 ^ 4 := pow_le_pow_left₀ (Nat.zero_le _) (by omega) 4
      have h5 : 5 * v ^ 4 ≤ 5 * 84 ^ 4 := Nat.mul_le_mul_left 5 h4
      have h6 : (126 : ℕ) ^ 4 ≤ 5 * 84 ^ 4 := le_trans h3 h5
      norm_num at h6
    have hu1 : u = 1 := by
      by_contra hne
      have hu2 : 2 ≤ u := by omega
      have h9 : 2 * v ≤ u * v := Nat.mul_le_mul_right v hu2
      omega
    subst hu1
    norm_num at hcb
    have hc_le : c ≤ 134 := by
      by_contra hh
      push_neg at hh
      have h3 : v ^ 4 ≤ 90 ^ 4 := pow_le_pow_left₀ (Nat.zero_le _) hv90 4
      have h4 : 5 * v ^ 4 ≤ 5 * 90 ^ 4 := Nat.mul_le_mul_left 5 h3
      have h5 : c ^ 4 ≤ 5 * 90 ^ 4 := le_trans h2 h4
      have h6 : 135 ^ 4 ≤ c ^ 4 := pow_le_pow_left₀ (Nat.zero_le _) hh 4
      have h7 : (135 : ℕ) ^ 4 ≤ 5 * 90 ^ 4 := le_trans h6 h5
      norm_num at h7
    have hdiff : c ^ 5 - b ^ 5 = a ^ 4 := by omega
    have ha5v : a = 5 * v := by omega
    have hb_eq : b = c - 125 := by omega
    have heq5 : c ^ 5 - (c - 125) ^ 5 = 625 * v ^ 4 := by
      have h1 : c ^ 5 - (c - 125) ^ 5 = c ^ 5 - b ^ 5 := by rw [hb_eq]
      rw [h1, hdiff, ha5v]
      ring
    have hres := Aux.chkB ⟨v - 85, by omega⟩ ⟨c, by omega⟩
    dsimp only at hres
    have hvv85 : 85 + (v - 85) = v := by omega
    rw [hvv85] at hres
    exact hres (by omega) heq5
