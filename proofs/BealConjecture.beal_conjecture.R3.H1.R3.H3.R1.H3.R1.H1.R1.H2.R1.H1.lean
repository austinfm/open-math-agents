import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H3_R1_H1_R1_H2_R1

/-!
If a^4 + b^j = c^j with 300 < a <= 600, b < c and odd prime j >= 5, then
j * (c - 1)^(j - 1) <= c^j - b^j = a^4 <= 600^4.  Since c >= 2, we get
2^(j - 1) <= 600^4, hence j <= 37, and c is bounded by topOf j, whose values
satisfy 600^4 < j * (topOf j)^(j - 1).  A finite kernel check of the remaining
pairs (j, c, b) shows that c^j - b^j is never a fourth power of an integer in
[301, 600], so a^4 + b^j = c^j is impossible.
-/

namespace Aux

def JL : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

def topOf : ℕ → ℕ
  | 5 => 402
  | 7 => 52
  | 11 => 11
  | 13 => 7
  | 17 => 5
  | 19 => 4
  | 23 => 3
  | 29 => 3
  | 31 => 3
  | 37 => 2
  | _ => 0

def isFourth (d : ℕ) : Bool :=
  let r := Nat.sqrt (Nat.sqrt d)
  r ^ 4 == d

def okb (j c b : ℕ) : Bool :=
  if b = 0 then true
  else if 301 ^ 4 ≤ c ^ j - b ^ j ∧ c ^ j - b ^ j ≤ 600 ^ 4 then
    !(isFourth (c ^ j - b ^ j))
  else true

theorem okall :
    JL.all (fun j => (List.range (topOf j + 1)).all (fun c =>
      (List.range c).all (fun b => okb j c b))) = true := by
  decide +kernel

lemma pow_ineq (x : ℕ) : ∀ j : ℕ, 1 ≤ j → x ^ j + j * x ^ (j - 1) ≤ (x + 1) ^ j
  | 0, h => by omega
  | 1, _ => by simp
  | j + 2, _ => by
    have ih : x ^ (j + 1) + (j + 1) * x ^ j ≤ (x + 1) ^ (j + 1) :=
      pow_ineq x (j + 1) (by omega)
    have h1 : (x + 1) * (x ^ (j + 1) + (j + 1) * x ^ j) ≤
        (x + 1) * (x + 1) ^ (j + 1) := Nat.mul_le_mul_left (x + 1) ih
    have key : (x + 1) * (x ^ (j + 1) + (j + 1) * x ^ j)
        = x ^ (j + 2) + (j + 2) * x ^ (j + 1) + (j + 1) * x ^ j := by
      rw [Nat.pow_succ x (j + 1), Nat.pow_succ x j]
      ring
    have rhs : (x + 1) * (x + 1) ^ (j + 1) = (x + 1) ^ (j + 2) := by
      rw [Nat.pow_succ (x + 1) (j + 1)]
      ring
    calc x ^ (j + 2) + (j + 2) * x ^ (j + 1)
        ≤ x ^ (j + 2) + (j + 2) * x ^ (j + 1) + (j + 1) * x ^ j :=
          Nat.le_add_right _ _
      _ = (x + 1) * (x ^ (j + 1) + (j + 1) * x ^ j) := key.symm
      _ ≤ (x + 1) * (x + 1) ^ (j + 1) := h1
      _ = (x + 1) ^ (j + 2) := rhs

lemma c_le_top (j c : ℕ) (hc : 1 ≤ c)
    (h : j * (c - 1) ^ (j - 1) ≤ 600 ^ 4)
    (hlim : (600 : ℕ) ^ 4 < j * (topOf j) ^ (j - 1)) : c ≤ topOf j := by
  by_contra hcon
  have hge : topOf j ≤ c - 1 := by omega
  have hp : (topOf j) ^ (j - 1) ≤ (c - 1) ^ (j - 1) := Nat.pow_le_pow_left hge _
  have hm := Nat.mul_le_mul_left j hp
  have h600 : (600 : ℕ) ^ 4 = 129600000000 := by norm_num
  rw [h600] at h hlim
  omega

lemma okb_of {j c b : ℕ} (hj : j ∈ JL) (hc : c ≤ topOf j) (hb : b < c) :
    okb j c b = true := by
  have h1 := List.all_eq_true.mp okall j hj
  have h2 := List.all_eq_true.mp h1 c (List.mem_range.mpr (Nat.lt_succ_of_le hc))
  exact List.all_eq_true.mp h2 b (List.mem_range.mpr hb)

lemma sqrt_sqrt_fourth (a : ℕ) : Nat.sqrt (Nat.sqrt (a ^ 4)) = a := by
  have h2 : a ^ 4 = (a ^ 2) ^ 2 := by ring
  rw [h2, Nat.sqrt_eq' (a ^ 2)]
  exact Nat.sqrt_eq' a

lemma noFourth {j c b a : ℕ} (hb : 1 ≤ b) (hchk : okb j c b = true)
    (hlo : 301 ^ 4 ≤ c ^ j - b ^ j) (hhi : c ^ j - b ^ j ≤ 600 ^ 4)
    (ha1 : 301 ≤ a) (ha2 : a ≤ 600) : a ^ 4 ≠ c ^ j - b ^ j := by
  have hcond : 301 ^ 4 ≤ c ^ j - b ^ j ∧ c ^ j - b ^ j ≤ 600 ^ 4 := ⟨hlo, hhi⟩
  rw [okb, if_neg (by omega : ¬ b = 0), if_pos hcond] at hchk
  have hfalse : isFourth (c ^ j - b ^ j) = false := by
    simpa using hchk
  intro he
  have htrue : isFourth (c ^ j - b ^ j) = true := by
    rw [← he]
    simp [isFourth, sqrt_sqrt_fourth a]
  rw [hfalse] at htrue
  exact Bool.noConfusion htrue

end Aux

open Aux

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro a b c j x y ha1 ha2 ha0 hb0 hc0 hx0 hy0 hjP hjOdd hj5 hbc ha2j hab hac hbcop hc2
    hpar hEa hEb hEc hxy hyodd hjy hy2j hqsupp hymod hdisj
  intro heq
  have hb1 : 1 ≤ b := hb0
  have hbc' : b ≤ c - 1 := by omega
  have hbj : b ^ j ≤ (c - 1) ^ j := Nat.pow_le_pow_left hbc' j
  have haeq : a ^ 4 = c ^ j - b ^ j := by omega
  have ha4_le : a ^ 4 ≤ 600 ^ 4 := Nat.pow_le_pow_left ha2 4
  have hc1 : 1 ≤ c - 1 := by omega
  have hp := pow_ineq (c - 1) j (by omega)
  have hcsub : c - 1 + 1 = c := by omega
  rw [hcsub] at hp
  have hjd : j * (c - 1) ^ (j - 1) ≤ a ^ 4 := by omega
  have hjd' : j * (c - 1) ^ (j - 1) ≤ 600 ^ 4 := le_trans hjd ha4_le
  have hj1 : j = (j - 1) + 1 := by omega
  have hc_eq : c ^ j = (c - 1) * c ^ (j - 1) + c ^ (j - 1) := by
    have e1 : c ^ j = c ^ (j - 1) * c := by
      have e0 : c ^ j = c ^ ((j - 1) + 1) := congrArg (fun n => c ^ n) hj1
      rw [e0, pow_succ]
    have e2 : c ^ (j - 1) * c = c ^ (j - 1) * ((c - 1) + 1) :=
      congrArg (fun z => c ^ (j - 1) * z) (by omega : c = (c - 1) + 1)
    rw [e1, e2, mul_add, mul_one, mul_comm (c ^ (j - 1)) (c - 1)]
  have h3 : (c - 1) ^ j = (c - 1) ^ (j - 1) * (c - 1) := by
    conv_lhs => rw [hj1]
    rw [pow_succ]
  have h4 : (c - 1) ^ (j - 1) ≤ c ^ (j - 1) := Nat.pow_le_pow_left (by omega) _
  have hbj' : b ^ j ≤ (c - 1) * c ^ (j - 1) := by
    calc b ^ j ≤ (c - 1) ^ j := hbj
      _ = (c - 1) ^ (j - 1) * (c - 1) := h3
      _ ≤ c ^ (j - 1) * (c - 1) := Nat.mul_le_mul_right _ h4
      _ = (c - 1) * c ^ (j - 1) := by ring
  have hcpow : c ^ (j - 1) ≤ a ^ 4 := by omega
  have h600 : (600 : ℕ) ^ 4 = 129600000000 := by norm_num
  have h2pow : 2 ^ (j - 1) ≤ 600 ^ 4 := by
    have hc2' : 2 ≤ c := hc2
    have := Nat.pow_le_pow_left hc2' (j - 1)
    exact le_trans this (le_trans hcpow ha4_le)
  have h37 : j ≤ 37 := by
    have hbig : (600 : ℕ) ^ 4 < 2 ^ 37 := by norm_num
    have hlt : 2 ^ (j - 1) < 2 ^ 37 := by omega
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt
    omega
  have hjmem : j ∈ JL := by
    interval_cases j <;> simp [JL] <;> norm_num at hjP
  have hlim : ∀ j' ∈ JL, (600 : ℕ) ^ 4 < j' * (topOf j') ^ (j' - 1) := by
    intro j' hj'
    simp only [JL, List.mem_cons, List.not_mem_nil, or_false] at hj'
    rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [topOf]
  have hctop : c ≤ topOf j := c_le_top j c (by omega) hjd' (hlim j hjmem)
  have hchk : okb j c b = true := okb_of hjmem hctop hbc
  have hlo : 301 ^ 4 ≤ c ^ j - b ^ j := by
    rw [← haeq]
    exact Nat.pow_le_pow_left (by omega : 301 ≤ a) 4
  have hhi : c ^ j - b ^ j ≤ 600 ^ 4 := by
    rw [← haeq]
    exact ha4_le
  exact noFourth hb1 hchk hlo hhi (by omega) ha2 haeq
