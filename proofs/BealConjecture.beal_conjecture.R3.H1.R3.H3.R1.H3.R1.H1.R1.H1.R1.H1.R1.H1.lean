import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1

/-!
Bounds from the two branch equations force a finite box: j is one of the ten
primes from 5 to 37, in branch one x is at most 3 and y at most 75, and b is
at most x*y; in branch two c - b <= c <= 2a forces x = 1 and j = 5. Direct kernel
checks that the two power equations fail on these boxes contradict
c^j = a^4 + b^j obtained from the geometric sum.
-/

namespace Aux

def js : List Nat := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

def bcap (j : Nat) : Nat :=
  if j = 5 then 50
  else if j = 7 then 12
  else if j = 11 then 4
  else if j = 13 then 3
  else if j = 17 then 2
  else if j = 19 then 2
  else 1

def allRange (n : Nat) (f : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => if f k then allRange k f else false

lemma allRange_spec {n : Nat} {f : Nat → Bool} :
    allRange n f = true → ∀ k < n, f k = true := by
  induction n with
  | zero =>
      intro h k hk
      omega
  | succ m ih =>
      intro h k hk
      simp only [allRange] at h
      split at h
      · rename_i hfm
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
        · exact ih h k hlt
        · exact hfm
      · exact absurd h Bool.false_ne_true

def capMul (x y cap : Nat) : Nat :=
  if x * y ≤ cap then x * y else cap + 1

def capAdd (x y cap : Nat) : Nat :=
  if x + y ≤ cap then x + y else cap + 1

def capPow (b e cap : Nat) : Nat :=
  match e with
  | 0 => 1
  | k + 1 => capMul (capPow b k cap) b cap

def capSumAux (c b j cap : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
      let prev := capSumAux c b j cap k
      if cap < prev then cap + 1
      else capAdd prev (capMul (capPow c k cap) (capPow b (j - 1 - k) cap) cap) cap

def capSum (c b j cap : Nat) : Nat := capSumAux c b j cap j

lemma capMul_eq {x y cap : Nat} (h : x * y ≤ cap) : capMul x y cap = x * y := by
  unfold capMul
  rw [if_pos h]

lemma capAdd_eq {x y cap : Nat} (h : x + y ≤ cap) : capAdd x y cap = x + y := by
  unfold capAdd
  rw [if_pos h]

lemma capPow_eq {b e cap : Nat} (hb : 0 < b) (h : b ^ e ≤ cap) :
    capPow b e cap = b ^ e := by
  induction e with
  | zero => simp [capPow]
  | succ k ih =>
      have hle : b ^ k ≤ b ^ (k + 1) := Nat.pow_le_pow_right hb (by omega)
      have hbk : b ^ k ≤ cap := le_trans hle h
      have hprod : b ^ k * b ≤ cap := by
        have h1 : b ^ k * b = b ^ (k + 1) := (pow_succ b k).symm
        rw [h1]
        exact h
      calc
        capPow b (k + 1) cap = capMul (capPow b k cap) b cap := rfl
        _ = capMul (b ^ k) b cap := by rw [ih hbk]
        _ = b ^ k * b := capMul_eq hprod
        _ = b ^ (k + 1) := (pow_succ b k).symm

lemma capSumAux_eq {c b j cap : Nat} (hb : 0 < b) (hc : 0 < c) :
    ∀ n ≤ j, (∑ k ∈ Finset.range n, c ^ k * b ^ (j - 1 - k)) ≤ cap →
      capSumAux c b j cap n = ∑ k ∈ Finset.range n, c ^ k * b ^ (j - 1 - k) := by
  intro n
  induction n with
  | zero =>
      intro _ _
      simp [capSumAux]
  | succ n ih =>
      intro hn hsum
      have hn' : n ≤ j := by omega
      have hsum_succ : (∑ k ∈ Finset.range (n + 1), c ^ k * b ^ (j - 1 - k)) =
          (∑ k ∈ Finset.range n, c ^ k * b ^ (j - 1 - k)) + c ^ n * b ^ (j - 1 - n) :=
        Finset.sum_range_succ _ n
      have hterm_le : c ^ n * b ^ (j - 1 - n) ≤ cap := by omega
      have hsum_n : (∑ k ∈ Finset.range n, c ^ k * b ^ (j - 1 - k)) ≤ cap := by omega
      have ih_eq := ih hn' hsum_n
      have hprev_le : capSumAux c b j cap n ≤ cap := by rw [ih_eq]; exact hsum_n
      have hc1 : 1 ≤ c ^ n := Nat.one_le_pow n c hc
      have hb1 : 1 ≤ b ^ (j - 1 - n) := Nat.one_le_pow (j - 1 - n) b hb
      have hcn_le : c ^ n ≤ cap := by
        have hmul : c ^ n * 1 ≤ c ^ n * b ^ (j - 1 - n) := Nat.mul_le_mul_left (c ^ n) hb1
        simp only [mul_one] at hmul
        omega
      have hbn_le : b ^ (j - 1 - n) ≤ cap := by
        have hmul : 1 * b ^ (j - 1 - n) ≤ c ^ n * b ^ (j - 1 - n) :=
          Nat.mul_le_mul_right (b ^ (j - 1 - n)) hc1
        simp only [one_mul] at hmul
        omega
      have hcapC := capPow_eq (b := c) hc hcn_le
      have hcapB := capPow_eq (b := b) hb hbn_le
      have hterm_cap : capMul (c ^ n) (b ^ (j - 1 - n)) cap = c ^ n * b ^ (j - 1 - n) :=
        capMul_eq hterm_le
      have hstep : capSumAux c b j cap (n + 1) =
          capAdd (capSumAux c b j cap n)
            (capMul (capPow c n cap) (capPow b (j - 1 - n) cap) cap) cap := by
        simp only [capSumAux]
        rw [if_neg]
        omega
      have hsum_le' : (∑ k ∈ Finset.range n, c ^ k * b ^ (j - 1 - k)) +
          c ^ n * b ^ (j - 1 - n) ≤ cap := by omega
      rw [hstep, ih_eq, hcapC, hcapB, hterm_cap, capAdd_eq hsum_le']
      exact hsum_succ.symm

lemma capSum_eq {c b j cap : Nat} (hb : 0 < b) (hc : 0 < c)
    (h : (∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k)) ≤ cap) :
    capSum c b j cap = ∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k) :=
  capSumAux_eq hb hc j le_rfl h

lemma sum_ge_j_mul_pow {b c j : Nat} (hb : 0 < b) (hbc : b ≤ c) :
    j * b ^ (j - 1) ≤ ∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k) := by
  have hterm : ∀ k < j, b ^ (j - 1) ≤ c ^ k * b ^ (j - 1 - k) := by
    intro k hk
    have hkj : k ≤ j - 1 := by omega
    calc b ^ (j - 1) = b ^ k * b ^ (j - 1 - k) := by
          rw [← pow_add]
          congr 1
          omega
      _ ≤ c ^ k * b ^ (j - 1 - k) :=
          Nat.mul_le_mul_right (b ^ (j - 1 - k)) (Nat.pow_le_pow_left hbc k)
  have hsum := Finset.sum_le_sum (s := Finset.range j)
    (fun k hk => hterm k (Finset.mem_range.mp hk))
  calc j * b ^ (j - 1) = ∑ k ∈ Finset.range j, b ^ (j - 1) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k) := hsum

lemma bcap_check :
    js.all (fun j => decide (75 ^ 4 < j * (bcap j + 1) ^ (j - 1))) = true := by
  decide

lemma b_le_bcap {j b a : Nat} (hjmem : j ∈ js) (ha75 : a ≤ 75)
    (hb : j * b ^ (j - 1) ≤ a ^ 4) : b ≤ bcap j := by
  by_contra hgt
  have hge : bcap j + 1 ≤ b := by omega
  have hpow : (bcap j + 1) ^ (j - 1) ≤ b ^ (j - 1) := Nat.pow_le_pow_left hge _
  have h1 : j * (bcap j + 1) ^ (j - 1) ≤ j * b ^ (j - 1) := Nat.mul_le_mul_left j hpow
  have hd : decide (75 ^ 4 < j * (bcap j + 1) ^ (j - 1)) = true :=
    List.all_eq_true.mp bcap_check j hjmem
  have hlit : 75 ^ 4 < j * (bcap j + 1) ^ (j - 1) := of_decide_eq_true hd
  have ha4 : a ^ 4 ≤ 75 ^ 4 := Nat.pow_le_pow_left ha75 4
  omega

lemma mod2_of_even {n : Nat} (h : Even n) : n % 2 = 0 := by
  rcases h with ⟨k, hk⟩
  omega

lemma mod2_of_odd {n : Nat} (h : Odd n) : n % 2 = 1 := by
  rcases h with ⟨k, hk⟩
  omega

lemma js_mem_check :
    ((List.range 38).all (fun n => !(decide (5 ≤ n) && decide n.Prime) ||
      decide (n ∈ js))) = true := by
  decide

lemma mem_js {j : Nat} (hj5 : 5 ≤ j) (hjp : j.Prime) (hj37 : j ≤ 37) : j ∈ js := by
  have hmem : j ∈ List.range 38 := by simp; omega
  have h := List.all_eq_true.mp js_mem_check j hmem
  have hpT : decide j.Prime = true := decide_eq_true hjp
  have d5 : decide (5 ≤ j) = true := decide_eq_true hj5
  have hconj : (decide (5 ≤ j) && decide j.Prime) = true := by
    simp [d5, hpT]
  have h2 : decide (j ∈ js) = true := by simpa [hconj] using h
  exact of_decide_eq_true h2

def y5List : List Nat := [11, 21, 31, 41, 51, 61, 71]

def b5List : List Nat := [15, 16, 31, 32, 47, 48]

lemma bcap_le50 {j : Nat} (hjmem : j ∈ js) : bcap j ≤ 50 := by
  simp only [js, List.mem_cons, List.not_mem_nil, or_false] at hjmem
  rcases hjmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [bcap]

lemma bcap_le12_of_ne5 {j : Nat} (hjmem : j ∈ js) (hjne : j ≠ 5) : bcap j ≤ 12 := by
  simp only [js, List.mem_cons, List.not_mem_nil, or_false] at hjmem
  rcases hjmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hjne | norm_num [bcap]

lemma eq17_of_mem_js_mod16 {j : Nat} (hjmem : j ∈ js) (hjmod : j % 16 = 1) :
    j = 17 := by
  simp only [js, List.mem_cons, List.not_mem_nil, or_false] at hjmem
  rcases hjmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (norm_num at hjmod)

lemma y5_mem_check :
    ((List.range 76).all (fun y => !(decide (11 ≤ y) && decide (y % 10 = 1)) ||
      decide (y ∈ y5List))) = true := by
  decide

lemma mem_y5 {y : Nat} (hge : 11 ≤ y) (hle : y ≤ 75) (hmod : y % 10 = 1) :
    y ∈ y5List := by
  have hmem : y ∈ List.range 76 := by simp; omega
  have h := List.all_eq_true.mp y5_mem_check y hmem
  have d1 : decide (11 ≤ y) = true := decide_eq_true hge
  have d2 : decide (y % 10 = 1) = true := decide_eq_true hmod
  have h2 : decide (y ∈ y5List) = true := by simpa [d1, d2] using h
  exact of_decide_eq_true h2

lemma b5_mem_check :
    ((List.range 51).all (fun b => !(decide (0 < b) &&
      (decide (b % 16 = 0) || decide (b % 16 = 15))) || decide (b ∈ b5List))) = true := by
  decide

lemma mem_b5 {b : Nat} (hpos : 0 < b) (hle : b ≤ 50)
    (hmod : b % 16 = 0 ∨ b % 16 = 15) : b ∈ b5List := by
  have hmem : b ∈ List.range 51 := by simp; omega
  have h := List.all_eq_true.mp b5_mem_check b hmem
  have d0 : decide (0 < b) = true := decide_eq_true hpos
  have hd : (decide (b % 16 = 0) || decide (b % 16 = 15)) = true := by
    rcases hmod with h | h <;> simp [decide_eq_true h]
  have h2 : decide (b ∈ b5List) = true := by simpa [d0, hd] using h
  exact of_decide_eq_true h2

def checkJ5 : Bool :=
  [1, 3].all fun x => y5List.all fun y => b5List.all fun b =>
    if decide (x * y ≤ 75) && decide (b ≤ x * y) then
      decide ((x ^ 4) * capSum (b + x ^ 4) b 5 ((x * y) ^ 4) ≠ (x * y) ^ 4)
    else true

lemma checkJ5_ok : checkJ5 = true := by decide

lemma checkJ5_false {x y b : Nat} (hxmem : x ∈ [1, 3]) (hymem : y ∈ y5List)
    (hb_mem : b ∈ b5List) (hxy75 : x * y ≤ 75) (hbxy : b ≤ x * y)
    (hcap : capSum (b + x ^ 4) b 5 ((x * y) ^ 4) =
      ∑ k ∈ Finset.range 5, (b + x ^ 4) ^ k * b ^ (5 - 1 - k))
    (hprod : (x ^ 4) * (∑ k ∈ Finset.range 5, (b + x ^ 4) ^ k * b ^ (5 - 1 - k)) =
      (x * y) ^ 4) : False := by
  have h1 := List.all_eq_true.mp checkJ5_ok x hxmem
  have h2 := List.all_eq_true.mp h1 y hymem
  have h3 := List.all_eq_true.mp h2 b hb_mem
  have d1 : decide (x * y ≤ 75) = true := decide_eq_true hxy75
  have d2 : decide (b ≤ x * y) = true := decide_eq_true hbxy
  have hne : (x ^ 4) * capSum (b + x ^ 4) b 5 ((x * y) ^ 4) ≠ (x * y) ^ 4 := by
    simp [d1, d2] at h3
    exact h3
  exact hne (by rw [hcap]; exact hprod)

lemma checkJ17_ok :
    (2 ^ 4) * capSum (1 + 2 ^ 4) 1 17 ((2 * 35) ^ 4) ≠ (2 * 35) ^ 4 := by decide

lemma finish_odd {j x y b : Nat} (hjmem : j ∈ js) (hxpos : 0 < x) (hxle : x ≤ 3)
    (hxmod : x % 2 = 1) (hb_mem : b ∈ b5List) (hb15 : 15 ≤ b) (hcapb : b ≤ bcap j)
    (hxy75 : x * y ≤ 75) (hbxy : b ≤ x * y)
    (hcap : capSum (b + x ^ 4) b j ((x * y) ^ 4) =
      ∑ k ∈ Finset.range j, (b + x ^ 4) ^ k * b ^ (j - 1 - k))
    (hprod : (x ^ 4) * (∑ k ∈ Finset.range j, (b + x ^ 4) ^ k * b ^ (j - 1 - k)) =
      (x * y) ^ 4)
    (hy75 : y ≤ 75) (h2jy : 2 * j + 1 ≤ y) (hyymod : y % (2 * j) = 1) : False := by
  have hx_cases : x = 1 ∨ x = 3 := by
    by_cases hx1 : x = 1
    · left; exact hx1
    · right; omega
  have hj_eq5 : j = 5 := by
    by_contra hjne
    have hle12 := bcap_le12_of_ne5 hjmem hjne
    omega
  have hx_mem : x ∈ [1, 3] := by
    rcases hx_cases with rfl | rfl <;> simp
  have hyge : 11 ≤ y := by simpa [hj_eq5] using h2jy
  have hymod10 : y % 10 = 1 := by simpa [hj_eq5] using hyymod
  have hy_mem : y ∈ y5List := mem_y5 hyge hy75 hymod10
  rw [hj_eq5] at hcap hprod
  exact checkJ5_false hx_mem hy_mem hb_mem hxy75 hbxy hcap hprod

def check2B (y : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
      if 125 * capSum ((k + 1) + 125) (k + 1) 5 ((5 * y) ^ 4) = (5 * y) ^ 4
      then false
      else check2B y k

def check2Y (y : Nat) : Bool :=
  if decide (11 ≤ y) && decide (y % 10 = 1) && decide (5 * y ≤ 75) then
    check2B y (5 * y)
  else true

def check2All : Bool := allRange 76 check2Y

set_option maxRecDepth 10000 in
lemma check2All_ok : check2All = true := by
  decide

lemma check2B_spec {y : Nat} :
    ∀ n, check2B y n = true →
      ∀ b, 0 < b → b ≤ n →
        125 * capSum (b + 125) b 5 ((5 * y) ^ 4) ≠ (5 * y) ^ 4 := by
  intro n
  induction n with
  | zero =>
      intro h b hbpos hble
      omega
  | succ m ih =>
      intro h b hbpos hble
      simp only [check2B] at h
      by_cases heq : 125 * capSum ((m + 1) + 125) (m + 1) 5 ((5 * y) ^ 4) = (5 * y) ^ 4
      · rw [if_pos heq] at h
        exact absurd h Bool.false_ne_true
      · rw [if_neg heq] at h
        rcases Nat.lt_or_eq_of_le hble with hlt | hEq
        · exact ih h b hbpos (by omega)
        · rw [hEq]
          exact heq

lemma no_branch2 {y b : Nat} (hyle : y ≤ 75)
    (hy2j : 11 ≤ y) (hyMod : y % 10 = 1) (ha75 : 5 * y ≤ 75)
    (hbpos : 0 < b) (hb_le_a : b ≤ 5 * y)
    (hprod : 125 * (∑ k ∈ Finset.range 5, (b + 125) ^ k * b ^ (5 - 1 - k)) =
      (5 * y) ^ 4) : False := by
  have hylt : y < 76 := by omega
  have h1 := allRange_spec check2All_ok y hylt
  have d1 : decide (11 ≤ y) = true := decide_eq_true hy2j
  have d2 : decide (y % 10 = 1) = true := decide_eq_true hyMod
  have d3 : decide (5 * y ≤ 75) = true := decide_eq_true ha75
  have hguard : (decide (11 ≤ y) && decide (y % 10 = 1) && decide (5 * y ≤ 75)) = true := by
    simp [d1, d2, d3]
  have hB : check2B y (5 * y) = true := by
    simp only [check2Y] at h1
    rw [hguard] at h1
    simpa using h1
  have hsum_le : (∑ k ∈ Finset.range 5, (b + 125) ^ k * b ^ (5 - 1 - k)) ≤ (5 * y) ^ 4 := by
    rw [← hprod]
    exact Nat.le_mul_of_pos_left _ (by norm_num : 0 < 125)
  have hcap := capSum_eq (c := b + 125) (b := b) (j := 5) (cap := (5 * y) ^ 4)
    hbpos (by omega) hsum_le
  have hne := check2B_spec (5 * y) hB b hbpos hb_le_a
  rw [hcap] at hne
  exact hne hprod

lemma sum_ge_pow {b c j : Nat} (hbpos : 0 < b) (hj5 : 5 ≤ j) :
    b ^ (j - 1) ≤ ∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k) := by
  have hmem : 0 ∈ Finset.range j := by simp; omega
  have h := Finset.single_le_sum
    (f := fun k => c ^ k * b ^ (j - 1 - k)) (fun i _ => Nat.zero_le _) hmem
  simpa using h

end Aux

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro a b c j x y ha hposa hbpos hcpos hxpos hypos hpj hodd hj5 hbc h2ja
    hcop1 hcop2 hcop3 hc2 hpar hlocka hlockb hlockc hxy hyodd hjn h2jy hyq hyymod hbranch
  have hj37 : j ≤ 37 := by omega
  have hjmem : j ∈ Aux.js := Aux.mem_js hj5 hpj hj37
  have hb_le_c : b ≤ c := le_of_lt hbc
  rcases hbranch with ⟨hnotj, haxy, hcbx, hsum, hjeven⟩ |
      ⟨hjdiva, hjbound, haxy, hcbj, hsum⟩
  · have hgeo := geom_sum₂_mul_of_ge hb_le_c j
    have hdiff : c ^ j - b ^ j = a ^ 4 := by
      rw [← hgeo, hsum, hcbx, haxy]
      ring
    have heq : c ^ j = a ^ 4 + b ^ j := by
      have hpow_le : b ^ j ≤ c ^ j := Nat.pow_le_pow_left hb_le_c j
      omega
    have hsum_ge := Aux.sum_ge_pow (c := c) (j := j) hbpos hj5
    have hcb1 : 1 ≤ c - b := by omega
    have hbpow_le : b ^ (j - 1) ≤ a ^ 4 := by
      have h1 : b ^ (j - 1) * 1 ≤
          (∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k)) * (c - b) :=
        Nat.mul_le_mul hsum_ge hcb1
      rw [mul_one] at h1
      rw [hgeo, hdiff] at h1
      exact h1
    have hb4_le : b ^ 4 ≤ b ^ (j - 1) := Nat.pow_le_pow_right hbpos (by omega)
    have hb4a4 : b ^ 4 ≤ a ^ 4 := le_trans hb4_le hbpow_le
    have hb_le_a : b ≤ a := (Nat.pow_le_pow_iff_left (by norm_num : (4 : Nat) ≠ 0)).mp hb4a4
    have hc_le : c ≤ 2 * a := by
      have hbj : b ^ j ≤ a ^ j := Nat.pow_le_pow_left hb_le_a j
      have ha4j : a ^ 4 ≤ a ^ j := Nat.pow_le_pow_right hposa (by omega)
      have h1 : c ^ j ≤ 2 * a ^ j := by omega
      have h2 : 2 * a ^ j ≤ (2 * a) ^ j := by
        rw [mul_pow]
        have hp2 : 2 ≤ 2 ^ j := by
          have h := Nat.pow_le_pow_right (by norm_num : (0 : Nat) < 2) (by omega : 1 ≤ j)
          simpa using h
        have h3 := Nat.mul_le_mul_right (a ^ j) hp2
        simpa using h3
      have h4 : c ^ j ≤ (2 * a) ^ j := le_trans h1 h2
      exact (Nat.pow_le_pow_iff_left (by omega : j ≠ 0)).mp h4
    have hc150 : c ≤ 150 := by
      have h2a : 2 * a ≤ 150 := by omega
      omega
    have hx4_le_c : x ^ 4 ≤ c := by omega
    have hxle3 : x ≤ 3 := by
      by_contra hxgt
      have hx4 : 4 ≤ x := by omega
      have hpow : (4 : Nat) ^ 4 ≤ x ^ 4 := Nat.pow_le_pow_left hx4 4
      norm_num at hpow
      omega
    have hy75 : y ≤ 75 := by
      have h1 : y ≤ x * y := Nat.le_mul_of_pos_left y hxpos
      have h2 : x * y ≤ 75 := by omega
      omega
    have haxy75 : x * y ≤ 75 := by omega
    have hc_eq : c = b + x ^ 4 := by omega
    have hsum_b : (∑ k ∈ Finset.range j, (b + x ^ 4) ^ k * b ^ (j - 1 - k)) = y ^ 4 := by
      rw [hc_eq] at hsum
      exact hsum
    have hprod : (x ^ 4) * (∑ k ∈ Finset.range j, (b + x ^ 4) ^ k * b ^ (j - 1 - k)) =
        (x * y) ^ 4 := by
      rw [hsum_b]
      ring
    have hb_le_xy : b ≤ x * y := by omega
    have hx4pos : 0 < x ^ 4 := pow_pos hxpos 4
    have hsum_le : (∑ k ∈ Finset.range j, (b + x ^ 4) ^ k * b ^ (j - 1 - k)) ≤
        (x * y) ^ 4 := by
      rw [← hprod]
      exact Nat.le_mul_of_pos_left _ hx4pos
    have hsum_ge2 := Aux.sum_ge_j_mul_pow (b := b) (c := b + x ^ 4) (j := j) hbpos (by omega)
    have hbound_num : j * b ^ (j - 1) ≤ (x * y) ^ 4 := le_trans hsum_ge2 hsum_le
    have hcapb : b ≤ Aux.bcap j := Aux.b_le_bcap hjmem haxy75 hbound_num
    have hcap := Aux.capSum_eq (c := b + x ^ 4) (b := b) (j := j) (cap := (x * y) ^ 4)
      hbpos (by omega) hsum_le
    have hb50 : b ≤ 50 := by
      have := Aux.bcap_le50 hjmem
      omega
    rw [haxy] at hpar hlocka hlockc hjeven
    rw [hc_eq] at hpar hlocka hlockb hlockc
    rcases hpar with ⟨haE, hbO, hcO⟩ | ⟨haO, hbE, hcO⟩ | ⟨haO, hbO, hcE⟩
    · have hprod2 : (x * y) % 2 = 0 := Aux.mod2_of_even haE
      have hy2 : y % 2 = 1 := Aux.mod2_of_odd hyodd
      have hxmod : x % 2 = 0 := by
        rw [Nat.mul_mod, hy2] at hprod2
        simpa using hprod2
      have hx_eq : x = 2 := by omega
      have hj_eq : j = 17 := Aux.eq17_of_mem_js_mod16 hjmem (hjeven haE)
      have hyge : 35 ≤ y := by
        rw [hj_eq] at h2jy
        omega
      have hy_le : y ≤ 37 := by
        rw [hx_eq] at haxy
        omega
      have hy_mod : y % 34 = 1 := by
        rw [hj_eq] at hyymod
        norm_num at hyymod
        exact hyymod
      have hy_eq : y = 35 := by omega
      have hb_le2 : b ≤ 2 := by
        have : Aux.bcap j = 2 := by rw [hj_eq]; rfl
        omega
      have hbmod2 : b % 2 = 1 := Aux.mod2_of_odd hbO
      have hb_eq : b = 1 := by omega
      subst x
      subst j
      subst y
      subst b
      exfalso
      exact Aux.checkJ17_ok (by rw [hcap]; exact hprod)
    · have hprod2 : (x * y) % 2 = 1 := Aux.mod2_of_odd haO
      have hy2 : y % 2 = 1 := Aux.mod2_of_odd hyodd
      have hxmod : x % 2 = 1 := by
        rw [Nat.mul_mod, hy2] at hprod2
        simpa using hprod2
      have hx_cases : x = 1 ∨ x = 3 := by
        by_cases hx1 : x = 1
        · left; exact hx1
        · right; omega
      have hx4mod : x ^ 4 % 16 = 1 := by
        rcases hx_cases with hx1 | hx3
        · rw [hx1]; norm_num
        · rw [hx3]; norm_num
      have hcmod : (b + x ^ 4) % 16 = 1 := (hlockb hbE).1
      have hmodadd : (b + x ^ 4) % 16 = (b + 1) % 16 := by
        rw [Nat.add_mod b (x ^ 4) 16, Nat.add_mod b 1 16, hx4mod]
      have hbmod16 : b % 16 = 0 := by
        rw [hmodadd] at hcmod
        omega
      have hb_mem : b ∈ Aux.b5List := Aux.mem_b5 hbpos hb50 (Or.inl hbmod16)
      have hb16 : 16 ≤ b := Nat.le_of_dvd hbpos (Nat.dvd_iff_mod_eq_zero.mpr hbmod16)
      have hb15 : 15 ≤ b := by omega
      exfalso
      exact Aux.finish_odd hjmem hxpos hxle3 hxmod hb_mem hb15 hcapb haxy75 hb_le_xy
        hcap hprod hy75 h2jy hyymod
    · have hprod2 : (x * y) % 2 = 1 := Aux.mod2_of_odd haO
      have hy2 : y % 2 = 1 := Aux.mod2_of_odd hyodd
      have hxmod : x % 2 = 1 := by
        rw [Nat.mul_mod, hy2] at hprod2
        simpa using hprod2
      have hlc := hlockc hcE
      have hbmod16 : b % 16 = 15 := hlc.1
      have hb15 : 15 ≤ b := hlc.2.1
      have hb_mem : b ∈ Aux.b5List := Aux.mem_b5 hbpos hb50 (Or.inr hbmod16)
      exfalso
      exact Aux.finish_odd hjmem hxpos hxle3 hxmod hb_mem hb15 hcapb haxy75 hb_le_xy
        hcap hprod hy75 h2jy hyymod
  · have hgeo := geom_sum₂_mul_of_ge hb_le_c j
    have hdiff : c ^ j - b ^ j = a ^ 4 := by
      rw [← hgeo, hsum, hcbj, haxy]
      ring
    have heq : c ^ j = a ^ 4 + b ^ j := by
      have hpow_le : b ^ j ≤ c ^ j := Nat.pow_le_pow_left hb_le_c j
      omega
    have hsum_ge := Aux.sum_ge_pow (c := c) (j := j) hbpos hj5
    have hcb1 : 1 ≤ c - b := by omega
    have hbpow_le : b ^ (j - 1) ≤ a ^ 4 := by
      have h1 : b ^ (j - 1) * 1 ≤
          (∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k)) * (c - b) :=
        Nat.mul_le_mul hsum_ge hcb1
      rw [mul_one] at h1
      rw [hgeo, hdiff] at h1
      exact h1
    have hb4_le : b ^ 4 ≤ b ^ (j - 1) := Nat.pow_le_pow_right hbpos (by omega)
    have hb4a4 : b ^ 4 ≤ a ^ 4 := le_trans hb4_le hbpow_le
    have hb_le_a : b ≤ a := (Nat.pow_le_pow_iff_left (by norm_num : (4 : Nat) ≠ 0)).mp hb4a4
    have hc_le : c ≤ 2 * a := by
      have hbj : b ^ j ≤ a ^ j := Nat.pow_le_pow_left hb_le_a j
      have ha4j : a ^ 4 ≤ a ^ j := Nat.pow_le_pow_right hposa (by omega)
      have h1 : c ^ j ≤ 2 * a ^ j := by omega
      have h2 : 2 * a ^ j ≤ (2 * a) ^ j := by
        rw [mul_pow]
        have hp2 : 2 ≤ 2 ^ j := by
          have h := Nat.pow_le_pow_right (by norm_num : (0 : Nat) < 2) (by omega : 1 ≤ j)
          simpa using h
        have h3 := Nat.mul_le_mul_right (a ^ j) hp2
        simpa using h3
      have h4 : c ^ j ≤ (2 * a) ^ j := le_trans h1 h2
      exact (Nat.pow_le_pow_iff_left (by omega : j ≠ 0)).mp h4
    have hc150 : c ≤ 150 := by
      have h2a : 2 * a ≤ 150 := by omega
      omega
    have hprod_le_c : j ^ 3 * x ^ 4 ≤ c := by omega
    have hxeq1 : x = 1 := by
      by_cases hx1 : x = 1
      · exact hx1
      · have hx2 : 2 ≤ x := by omega
        have hx4ge : (2 : Nat) ^ 4 ≤ x ^ 4 := Nat.pow_le_pow_left hx2 4
        have hj3ge : (5 : Nat) ^ 3 ≤ j ^ 3 := Nat.pow_le_pow_left hj5 3
        have hmul : (5 : Nat) ^ 3 * (2 : Nat) ^ 4 ≤ j ^ 3 * x ^ 4 :=
          Nat.mul_le_mul hj3ge hx4ge
        norm_num at hmul
        omega
    have hj3_le : j ^ 3 ≤ 150 := by
      have h : j ^ 3 * x ^ 4 ≤ c := hprod_le_c
      rw [hxeq1] at h
      simpa using le_trans h hc150
    have hj_eq5 : j = 5 := by
      by_contra hjne
      have hj6 : 6 ≤ j := by omega
      have hpow : (6 : Nat) ^ 3 ≤ j ^ 3 := Nat.pow_le_pow_left hj6 3
      norm_num at hpow
      omega
    have hy75 : y ≤ 75 := by
      have h1 : y ≤ x * y := Nat.le_mul_of_pos_left y hxpos
      have h2 : x * y ≤ j * (x * y) := Nat.le_mul_of_pos_left (x * y) (by omega : 0 < j)
      have h3 : j * (x * y) = a := by rw [haxy]; ring
      omega
    have ha5y : a = 5 * y := by
      rw [haxy, hj_eq5, hxeq1]
    have hc_eq : c = b + 125 := by
      rw [hj_eq5, hxeq1] at hcbj
      norm_num at hcbj
      omega
    have hsum5 : (∑ k ∈ Finset.range 5, (b + 125) ^ k * b ^ (5 - 1 - k)) = 5 * y ^ 4 := by
      rw [hj_eq5] at hsum
      rw [hc_eq] at hsum
      exact hsum
    have hprod2 : 125 * (∑ k ∈ Finset.range 5, (b + 125) ^ k * b ^ (5 - 1 - k)) =
        (5 * y) ^ 4 := by
      rw [hsum5]
      ring
    have hy11 : 11 ≤ y := by
      rw [hj_eq5] at h2jy
      omega
    have hyMod10 : y % 10 = 1 := by
      rw [hj_eq5] at hyymod
      norm_num at hyymod
      exact hyymod
    have ha5y75 : 5 * y ≤ 75 := by omega
    have hb_le_5y : b ≤ 5 * y := by omega
    exfalso
    exact Aux.no_branch2 hy75 hy11 hyMod10 ha5y75 hbpos hb_le_5y hprod2
