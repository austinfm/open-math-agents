import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
Case A of the step: from the sum identity and i < j one gets c < y and x <= 4,
and a kernel check over the possible (a, x, y, i, j) rejects every case modulo
one of the primes 3, 5, 7, 11, 13, 17, 23.  Case B has j in {5, 7, 11, 13} and
is rejected by the same residue test; checkA and checkB are both true.
-/

def P187 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181]
def P375 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373]
def qs : List ℕ := [3, 5, 7, 11, 13, 17, 23]

def okY (y j : ℕ) : Bool :=
  y % (2 * j) == 1 &&
  P375.all fun q => y % q != 0 || q % (2 * j) == 1

def cond8 (a b c : ℕ) : Bool :=
  ((a % 2 == 0 && b % 2 == 1 && c % 2 == 1) ||
   (a % 2 == 1 && b % 2 == 0 && c % 2 == 1) ||
   (a % 2 == 1 && b % 2 == 1 && c % 2 == 0)) &&
  (!(b % 2 == 0) || a % 8 == c % 8) &&
  (!(c % 2 == 0) || (a + b) % 8 == 0)

def residueOK (a ai diff j q r : ℕ) : Bool :=
  let m := 8 * q
  let bm := (r + m - diff % m) % m
  if cond8 a bm r then
    ((ai + (bm % q) ^ j % q) % q != (r % q) ^ j % q)
  else true

def okCand (a diff i j : ℕ) : Bool :=
  qs.any fun q =>
    let ai := a ^ i % q
    (List.range (8 * q)).all fun r => residueOK a ai diff j q r

def condIA (x j i : ℕ) : Bool :=
  3 ≤ i && i < j && i % 2 == 1 && P187.contains i &&
    (x = 1 || x ^ (i + 1) < 375)

def stepIA (a x j i : ℕ) : Bool :=
  if condIA x j i then okCand a (x ^ i) i j else true

def checkIA (a x j : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => stepIA a x j (k + 1) && checkIA a x j k

def condJA (a x y j : ℕ) : Bool :=
  5 ≤ j && j % 2 == 1 && 2 * j + 1 ≤ y && okY y j &&
    y % j != 0 && a % j != 0

def stepJA (a x y j : ℕ) : Bool :=
  if condJA a x y j then checkIA a x j j else true

def checkJA (a x y : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => stepJA a x y (k + 1) && checkJA a x y k

def condAx (x y : ℕ) : Bool :=
  y % 2 == 1 && Nat.gcd x y == 1

def stepAx (x a : ℕ) : Bool :=
  if a % x = 0 then
    let y := a / x
    if condAx x y then checkJA a x y 187 else true
  else true

def checkAx (x : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => stepAx x (300 + (k + 1)) && checkAx x k

def checkA0 : ℕ → Bool
  | 0 => true
  | k + 1 => checkAx (k + 1) 75 && checkA0 k

def checkA : Bool := checkA0 4

def condIB (j i : ℕ) : Bool :=
  3 ≤ i && i < j && i % 2 == 1 && P187.contains i

def checkIBR (a j x : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
      let i := k + 1
      let ok := if condIB j i then okCand a (j ^ (i - 1) * x ^ i) i j else true
      ok && checkIBR a j x k

def condBx (j x y : ℕ) : Bool :=
  y % 2 == 1 && 2 * j + 1 ≤ y && okY y j &&
    y % j != 0 && Nat.gcd x y == 1

def stepBx (j a q x : ℕ) : Bool :=
  if q % x = 0 then
    let y := q / x
    if condBx j x y then checkIBR a j x j else true
  else true

def checkBx (j a q : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => stepBx j a q (k + 1) && checkBx j a q k

def stepBa (j a : ℕ) : Bool :=
  if a % j = 0 then checkBx j a (a / j) 75 else true

def checkBj (j : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => stepBa j (300 + (k + 1)) && checkBj j k

def checkB_list : List ℕ → Bool
  | [] => true
  | j :: js => checkBj j 75 && checkB_list js

def checkB : Bool := checkB_list [5, 7, 11, 13]


lemma checkIA_step (a x j k : ℕ) :
    checkIA a x j (k + 1) = (stepIA a x j (k + 1) && checkIA a x j k) := rfl

lemma checkJA_step (a x y k : ℕ) :
    checkJA a x y (k + 1) = (stepJA a x y (k + 1) && checkJA a x y k) := rfl

lemma checkAx_step (x k : ℕ) :
    checkAx x (k + 1) = (stepAx x (300 + (k + 1)) && checkAx x k) := rfl

lemma checkA0_step (k : ℕ) :
    checkA0 (k + 1) = (checkAx (k + 1) 75 && checkA0 k) := rfl

lemma checkIBR_step (a j x k : ℕ) :
    checkIBR a j x (k + 1) =
      ((if condIB j (k + 1) then okCand a (j ^ (k + 1 - 1) * x ^ (k + 1)) (k + 1) j else true)
        && checkIBR a j x k) := rfl

lemma checkBx_step (j a q k : ℕ) :
    checkBx j a q (k + 1) = (stepBx j a q (k + 1) && checkBx j a q k) := rfl

lemma checkBj_step (j k : ℕ) :
    checkBj j (k + 1) = (stepBa j (300 + (k + 1)) && checkBj j k) := rfl

lemma checkB_list_cons (j : ℕ) (js : List ℕ) :
    checkB_list (j :: js) = (checkBj j 75 && checkB_list js) := rfl

lemma checkIA_sound (a x j : ℕ) :
    ∀ k i, checkIA a x j k = true → i ≤ k → condIA x j i = true →
      okCand a (x ^ i) i j = true := by
  intro k
  induction k with
  | zero => intro i h hi hc; rw [condIA] at hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; omega
  | succ k ih =>
      intro i h hi hc
      rw [checkIA_step] at h
      simp only [Bool.and_eq_true] at h
      by_cases hik : i ≤ k
      · exact ih i h.2 hik hc
      · have hie : i = k + 1 := by omega
        subst i
        have hs : stepIA a x j (k + 1) = true := h.1
        rw [stepIA, if_pos hc] at hs
        exact hs

lemma checkJA_sound (a x y : ℕ) :
    ∀ k j, checkJA a x y k = true → j ≤ k → condJA a x y j = true →
      checkIA a x j j = true := by
  intro k
  induction k with
  | zero => intro j h hj hc; rw [condJA] at hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; omega
  | succ k ih =>
      intro j h hj hc
      rw [checkJA_step] at h
      simp only [Bool.and_eq_true] at h
      by_cases hjk : j ≤ k
      · exact ih j h.2 hjk hc
      · have hje : j = k + 1 := by omega
        subst j
        have hs : stepJA a x y (k + 1) = true := h.1
        rw [stepJA, if_pos hc] at hs
        exact hs

lemma checkAx_sound (x : ℕ) :
    ∀ k a, checkAx x k = true → 301 ≤ a → a ≤ 300 + k → a % x = 0 →
      condAx x (a / x) = true → checkJA a x (a / x) 187 = true := by
  intro k
  induction k with
  | zero => intro a h ha1 ha2 hmod hc; omega
  | succ k ih =>
      intro a h ha1 ha2 hmod hc
      rw [checkAx_step] at h
      simp only [Bool.and_eq_true] at h
      by_cases hae : a = 300 + (k + 1)
      · subst a
        have hs : stepAx x (300 + (k + 1)) = true := h.1
        rw [stepAx, if_pos hmod] at hs
        dsimp only at hs
        rw [if_pos hc] at hs
        exact hs
      · have hal : a ≤ 300 + k := by omega
        exact ih a h.2 ha1 hal hmod hc

lemma checkA0_sound :
    ∀ k x, checkA0 k = true → 1 ≤ x → x ≤ k → checkAx x 75 = true := by
  intro k
  induction k with
  | zero => intro x h hx1 hx2; omega
  | succ k ih =>
      intro x h hx1 hx2
      rw [checkA0_step] at h
      simp only [Bool.and_eq_true] at h
      by_cases hxe : x = k + 1
      · subst x
        exact h.1
      · have hxl : x ≤ k := by omega
        exact ih x h.2 hx1 hxl

lemma checkIBR_sound (a j x : ℕ) :
    ∀ k i, checkIBR a j x k = true → i ≤ k → condIB j i = true →
      okCand a (j ^ (i - 1) * x ^ i) i j = true := by
  intro k
  induction k with
  | zero => intro i h hi hc; rw [condIB] at hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; omega
  | succ k ih =>
      intro i h hi hc
      rw [checkIBR_step] at h
      simp only [Bool.and_eq_true] at h
      by_cases hik : i ≤ k
      · exact ih i h.2 hik hc
      · have hie : i = k + 1 := by omega
        subst i
        have hs : (if condIB j (k + 1) then
            okCand a (j ^ (k + 1 - 1) * x ^ (k + 1)) (k + 1) j else true) = true := h.1
        rw [if_pos hc] at hs
        exact hs

lemma checkBx_sound (j a q : ℕ) :
    ∀ k x, checkBx j a q k = true → 1 ≤ x → x ≤ k → q % x = 0 →
      condBx j x (q / x) = true → checkIBR a j x j = true := by
  intro k
  induction k with
  | zero => intro x h hx1 hx2 hmod hc; omega
  | succ k ih =>
      intro x h hx1 hx2 hmod hc
      rw [checkBx_step] at h
      simp only [Bool.and_eq_true] at h
      by_cases hxe : x = k + 1
      · subst x
        have hs : stepBx j a q (k + 1) = true := h.1
        rw [stepBx, if_pos hmod] at hs
        dsimp only at hs
        rw [if_pos hc] at hs
        exact hs
      · have hxl : x ≤ k := by omega
        exact ih x h.2 hx1 hxl hmod hc

lemma checkBj_sound (j : ℕ) :
    ∀ k a, checkBj j k = true → 301 ≤ a → a ≤ 300 + k → a % j = 0 →
      checkBx j a (a / j) 75 = true := by
  intro k
  induction k with
  | zero => intro a h ha1 ha2 hmod; omega
  | succ k ih =>
      intro a h ha1 ha2 hmod
      rw [checkBj_step] at h
      simp only [Bool.and_eq_true] at h
      by_cases hae : a = 300 + (k + 1)
      · subst a
        have hs : stepBa j (300 + (k + 1)) = true := h.1
        rw [stepBa, if_pos hmod] at hs
        exact hs
      · have hal : a ≤ 300 + k := by omega
        exact ih a h.2 ha1 hal hmod

lemma checkB_list_sound : ∀ (l : List ℕ) (j : ℕ),
    checkB_list l = true → j ∈ l → checkBj j 75 = true := by
  intro l
  induction l with
  | nil => intro j h hj; cases hj
  | cons x xs ih =>
      intro j h hj
      rw [checkB_list_cons] at h
      simp only [Bool.and_eq_true] at h
      rcases List.mem_cons.mp hj with rfl | hjx
      · exact h.1
      · exact ih j h.2 hjx



def P375check : Bool := P375.all fun q => decide q.Prime

set_option maxRecDepth 10000 in
lemma P375check_true : P375check = true := by rfl

lemma P375_prime {q : ℕ} (hq : q ∈ P375) : q.Prime := by
  have h := List.all_eq_true.mp P375check_true q hq
  simpa using h

def P187check : Bool :=
  (List.range 188).all fun n => !(decide n.Prime) || P187.contains n

set_option maxRecDepth 10000 in
lemma P187check_true : P187check = true := by rfl

lemma P187_complete {i : ℕ} (hi : i < 188) (hip : i.Prime) : i ∈ P187 := by
  have h := List.all_eq_true.mp P187check_true i (List.mem_range.mpr hi)
  have hd : decide i.Prime = true := by simpa using hip
  have hc : P187.contains i = true := by simpa [hd] using h
  exact List.contains_iff_mem.mp hc

lemma okY_of_hyps {y j : ℕ} (hmod : y % (2 * j) = 1)
    (hfac : ∀ q : ℕ, q.Prime → q ∣ y → q % (2 * j) = 1) : okY y j = true := by
  unfold okY
  have h1 : (y % (2 * j) == 1) = true := by simpa using hmod
  rw [h1]
  simp only [Bool.true_and]
  rw [List.all_eq_true]
  intro q hq
  by_cases hdiv : y % q = 0
  · have hdvd : q ∣ y := Nat.dvd_of_mod_eq_zero hdiv
    have hqp : q.Prime := P375_prime hq
    have hq1 : q % (2 * j) = 1 := hfac q hqp hdvd
    have hqn : (y % q != 0) = false := by
      rw [hdiv]; rfl
    have hqeq : (q % (2 * j) == 1) = true := by simpa using hq1
    simp [hqn, hqeq]
  · have hqn : (y % q != 0) = true := bne_iff_ne.mpr hdiv
    simp [hqn]

lemma cond8_of_hyps {a b c : ℕ}
    (hpar : (Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨
      (Odd a ∧ Odd b ∧ Even c))
    (hpb : Even b → a % 8 = c % 8 ∧ 2 ^ 0 = 1)
    (hpc : Even c → 8 ∣ a + b) : cond8 a b c = true := by
  rcases hpar with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · have ha2 : a % 2 = 0 := by rcases ha with ⟨k, hk⟩; omega
    have hb2 : b % 2 = 1 := Nat.odd_iff.mp hb
    have hc2 : c % 2 = 1 := Nat.odd_iff.mp hc
    simp [cond8, ha2, hb2, hc2]
  · have ha2 : a % 2 = 1 := Nat.odd_iff.mp ha
    have hb2 : b % 2 = 0 := by rcases hb with ⟨k, hk⟩; omega
    have hc2 : c % 2 = 1 := Nat.odd_iff.mp hc
    have h8 : a % 8 = c % 8 := (hpb hb).1
    simp [cond8, ha2, hb2, hc2, h8]
  · have ha2 : a % 2 = 1 := Nat.odd_iff.mp ha
    have hb2 : b % 2 = 1 := Nat.odd_iff.mp hb
    have hc2 : c % 2 = 0 := by rcases hc with ⟨k, hk⟩; omega
    have h8 : 8 ∣ a + b := hpc hc
    have hsum : (a + b) % 8 = 0 := Nat.mod_eq_zero_of_dvd h8
    simp [cond8, ha2, hb2, hc2, hsum]

lemma residue_false {a diff i j q r b c : ℕ}
    (hq : q ∈ qs)
    (hres : residueOK a (a ^ i % q) diff j q r = true)
    (hr : r = c % (8 * q))
    (hcb : c = b + diff)
    (hcond : cond8 a b c = true)
    (heq : a ^ i + b ^ j = c ^ j) : False := by
  have hqpos : 0 < q := by
    have hq' : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 23 := by
      simpa [qs] using hq
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hmpos : 0 < 8 * q := by positivity
  have hrlt : r < 8 * q := by
    rw [hr]; exact Nat.mod_lt c hmpos
  have hbm : (r + 8 * q - diff % (8 * q)) % (8 * q) = b % (8 * q) := by
    have h1 : (r + 8 * q) % (8 * q) = c % (8 * q) := by
      have hrr : (r + 8 * q) % (8 * q) = r := by
        rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt hrlt
      rw [hrr, hr]
    have h2 : (r + 8 * q) ≡ b + diff [MOD 8 * q] := by
      show (r + 8 * q) % (8 * q) = (b + diff) % (8 * q)
      rw [h1, ← hcb]
    have h3 : diff % (8 * q) ≡ diff [MOD 8 * q] := Nat.mod_modEq diff (8 * q)
    have hle1 : diff % (8 * q) ≤ r + 8 * q :=
      le_trans (le_of_lt (Nat.mod_lt diff hmpos)) (Nat.le_add_left _ _)
    have hle2 : diff ≤ b + diff := Nat.le_add_left diff b
    have h4 : (r + 8 * q) - diff % (8 * q) ≡ (b + diff) - diff [MOD 8 * q] :=
      Nat.ModEq.sub hle1 hle2 h2 h3
    have h5 : (b + diff) - diff = b := by omega
    rw [h5] at h4
    exact h4
  have hbm2 : ((r + 8 * q - diff % (8 * q)) % (8 * q)) % 2 = b % 2 := by
    rw [hbm]
    exact Nat.mod_mod_of_dvd b (Nat.dvd_trans (by norm_num : 2 ∣ 8) (Nat.dvd_mul_right 8 q))
  have hbm8 : ((r + 8 * q - diff % (8 * q)) % (8 * q)) % 8 = b % 8 := by
    rw [hbm]
    exact Nat.mod_mod_of_dvd b (Nat.dvd_mul_right 8 q)
  have hbmq : ((r + 8 * q - diff % (8 * q)) % (8 * q)) % q = b % q := by
    rw [hbm]
    exact Nat.mod_mod_of_dvd b (by exact ⟨8, Nat.mul_comm 8 q⟩)
  have hr2 : r % 2 = c % 2 := by
    rw [hr]
    exact Nat.mod_mod_of_dvd c (Nat.dvd_trans (by norm_num : 2 ∣ 8) (Nat.dvd_mul_right 8 q))
  have hr8 : r % 8 = c % 8 := by
    rw [hr]
    exact Nat.mod_mod_of_dvd c (Nat.dvd_mul_right 8 q)
  have hrq : r % q = c % q := by
    rw [hr]
    exact Nat.mod_mod_of_dvd c (by exact ⟨8, Nat.mul_comm 8 q⟩)
  have hsum8 : (a + (r + 8 * q - diff % (8 * q)) % (8 * q)) % 8 = (a + b) % 8 := by
    simp [Nat.add_mod, hbm8]
  have hcond' : cond8 a ((r + 8 * q - diff % (8 * q)) % (8 * q)) r = true := by
    simp only [cond8] at hcond ⊢
    rw [hbm2, hr2, hr8, hsum8]
    exact hcond
  unfold residueOK at hres
  dsimp only at hres
  rw [if_pos hcond'] at hres
  have hne : (a ^ i % q + (((r + 8 * q - diff % (8 * q)) % (8 * q)) % q) ^ j % q) % q ≠
      (r % q) ^ j % q := by
    have := hres
    rw [bne_iff_ne] at this
    exact this
  have hrpow : c ^ j % q = (r % q) ^ j % q := by
    rw [Nat.pow_mod, ← hrq]
  have h0 : (a ^ i + b ^ j) % q = c ^ j % q := by rw [heq]
  rw [Nat.add_mod] at h0
  have hbpow := Nat.pow_mod b j q
  rw [hbpow, hrpow, ← hbmq] at h0
  exact hne h0

lemma okCand_false {a diff i j b c : ℕ}
    (hok : okCand a diff i j = true)
    (hcb : c = b + diff)
    (hcond : cond8 a b c = true)
    (heq : a ^ i + b ^ j = c ^ j) : False := by
  unfold okCand at hok
  obtain ⟨q, hq, hall⟩ := List.any_eq_true.mp hok
  have hqpos : 0 < q := by
    have hq' : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 23 := by
      simpa [qs] using hq
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  let r := c % (8 * q)
  have hmem : r ∈ List.range (8 * q) := by
    rw [List.mem_range]
    exact Nat.mod_lt c (by positivity)
  have hres : residueOK a (a ^ i % q) diff j q r = true := by
    have h := List.all_eq_true.mp hall r hmem
    simpa using h
  exact residue_false hq hres rfl hcb hcond heq

lemma checkA_sound {a x y i j : ℕ}
    (hA : checkA = true) (ha1 : 301 ≤ a) (ha2 : a ≤ 375)
    (hx1 : 1 ≤ x) (hx4 : x ≤ 4) (haxy : a = x * y)
    (hymod : y % 2 = 1) (hxycop : Nat.gcd x y = 1)
    (hj1 : 5 ≤ j) (hj2 : j ≤ 187) (hjy : 2 * j + 1 ≤ y)
    (hjodd : j % 2 = 1)
    (hy2j : y % (2 * j) = 1) (hokY : okY y j = true)
    (hnjy : y % j ≠ 0) (hnja : a % j ≠ 0)
    (hi3 : 3 ≤ i) (hij : i < j) (hiod : i % 2 = 1)
    (hip : i ∈ P187) (hpow : x = 1 ∨ x ^ (i + 1) < 375) :
    okCand a (x ^ i) i j = true := by
  have h0 : checkA0 4 = true := hA
  have hAx : checkAx x 75 = true := checkA0_sound 4 x h0 hx1 hx4
  have hxpos : 0 < x := by omega
  have hmodx : a % x = 0 := by
    rw [haxy]
    exact Nat.mul_mod_right x y
  have hydiv : a / x = y := by
    rw [haxy]
    exact Nat.mul_div_right y hxpos
  have hcondAx : condAx x y = true := by
    simp [condAx, hymod, hxycop]
  have hcondAx' : condAx x (a / x) = true := by rw [hydiv]; exact hcondAx
  have hJA : checkJA a x y 187 = true := by
    have h := checkAx_sound x 75 a hAx ha1 (by omega) hmodx hcondAx'
    rwa [hydiv] at h
  have hyj_ne : (y % j != 0) = true := bne_iff_ne.mpr hnjy
  have haj_ne : (a % j != 0) = true := bne_iff_ne.mpr hnja
  have hcondJ : condJA a x y j = true := by
    simp [condJA, hj1, hjodd, hjy, hokY, hyj_ne, haj_ne]
  have hIA : checkIA a x j j = true := checkJA_sound a x y 187 j hJA (by omega) hcondJ
  have hipc : P187.contains i = true := by
    rw [List.contains_eq_mem]
    simp [hip]
  have hcondI : condIA x j i = true := by
    simp [condIA, hi3, hij, hiod, hipc, hip, hpow]
  exact checkIA_sound a x j j i hIA (by omega) hcondI

lemma checkB_sound {a x y i j : ℕ}
    (hB : checkB = true) (ha1 : 301 ≤ a) (ha2 : a ≤ 375)
    (hx1 : 1 ≤ x) (hx75 : x ≤ 75) (haxy : a = j * x * y)
    (hjlist : j = 5 ∨ j = 7 ∨ j = 11 ∨ j = 13)
    (hymod : y % 2 = 1) (hjy : 2 * j + 1 ≤ y)
    (hy2j : y % (2 * j) = 1) (hokY : okY y j = true)
    (hnjy : y % j ≠ 0) (hgcd : Nat.gcd x y = 1)
    (hi3 : 3 ≤ i) (hij : i < j) (hiod : i % 2 = 1)
    (hip : i ∈ P187) :
    okCand a (j ^ (i - 1) * x ^ i) i j = true := by
  have hjmem : j ∈ ([5, 7, 11, 13] : List ℕ) := by
    rcases hjlist with rfl | rfl | rfl | rfl <;> simp
  have hBj : checkBj j 75 = true := checkB_list_sound [5, 7, 11, 13] j hB hjmem
  have hjpos : 0 < j := by rcases hjlist with rfl | rfl | rfl | rfl <;> norm_num
  have haeq : a = j * (x * y) := by rw [haxy]; ring
  have hmodj : a % j = 0 := by
    rw [haeq]
    exact Nat.mul_mod_right j (x * y)
  have hqeq : a / j = x * y := by
    rw [haeq]
    exact Nat.mul_div_right (x * y) hjpos
  have hBx : checkBx j a (a / j) 75 = true :=
    checkBj_sound j 75 a hBj ha1 (by omega) hmodj
  have hqxmod : (a / j) % x = 0 := by
    rw [hqeq]
    exact Nat.mul_mod_right x y
  have hydiv : (a / j) / x = y := by
    rw [hqeq]
    exact Nat.mul_div_right y (by omega : 0 < x)
  have hyj_ne : (y % j != 0) = true := bne_iff_ne.mpr hnjy
  have hcondBx : condBx j x y = true := by
    simp [condBx, hymod, hjy, hokY, hyj_ne, hgcd]
  have hcondBx' : condBx j x ((a / j) / x) = true := by rw [hydiv]; exact hcondBx
  have hIB : checkIBR a j x j = true :=
    checkBx_sound j a (a / j) 75 x hBx hx1 hx75 hqxmod hcondBx'
  have hipc : P187.contains i = true := by
    rw [List.contains_eq_mem]
    simp [hip]
  have hcondI : condIB j i = true := by
    simp [condIB, hi3, hij, hiod, hipc, hip]
  exact checkIBR_sound a j x j i hIB (by omega) hcondI

theorem beal_solve (hA : checkA = true) (hB : checkB = true) :
    OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro a b c i j x y hlo ha2 ha0 hb0 hc0 hx0 hy0
    hab hac hbc hip hiodd hi3 hjp hjodd hij hj5
    hbclt hja h1332 hc2 hpar hpa hpb hpc hxycop hyodd hnjy hjy hyfac hymod hdisj heq
  rcases hdisj with ⟨hnja, haxy, hcb, hsum⟩ | ⟨hja, hjuv, haxy, hcb, hsum⟩
  · -- Case A
    have ha1 : 301 ≤ a := by omega
    have hxpos : 0 < x := hx0
    have hclt : c < y := by
      have hsum_gt : c ^ (j - 1) < y ^ i := by
        rw [← hsum]
        let f := fun k => c ^ k * b ^ (j - 1 - k)
        have hmem : j - 1 ∈ Finset.range j := Finset.mem_range.mpr (by omega)
        have h0mem : 0 ∈ (Finset.range j).erase (j - 1) := by
          rw [Finset.mem_erase, Finset.mem_range]
          constructor <;> omega
        have hpos0 : 0 < f 0 := by
          dsimp [f]
          simpa using pow_pos hb0 (j - 1)
        have hrest : 0 < ∑ k ∈ (Finset.range j).erase (j - 1), f k :=
          lt_of_lt_of_le hpos0 (Finset.single_le_sum (f := f) (fun i hi => Nat.zero_le _) h0mem)
        have hsplit := Finset.add_sum_erase (Finset.range j) f hmem
        have hftop : f (j - 1) = c ^ (j - 1) := by
          dsimp [f]
          rw [Nat.sub_self, pow_zero, mul_one]
        rw [← hsplit, hftop]
        omega
      by_contra hge
      push_neg at hge
      have h1 : y ^ (j - 1) ≤ c ^ (j - 1) := pow_le_pow_left₀ (Nat.zero_le y) hge (j - 1)
      have h2 : y ^ i ≤ y ^ (j - 1) := pow_le_pow_right' (by omega : 1 ≤ y) (by omega)
      omega
    have hdiff_lt : x ^ i < c := by omega
    have hxm : x ^ (i + 1) < 375 := by
      have h1 : x ^ (i + 1) = x ^ i * x := by rw [pow_succ]
      have h2 : x ^ i * x < c * x := Nat.mul_lt_mul_of_pos_right hdiff_lt hxpos
      have h3 : c * x < y * x := Nat.mul_lt_mul_of_pos_right hclt hxpos
      have h4 : y * x = a := by rw [Nat.mul_comm y x]; exact haxy.symm
      omega
    have hx4 : x ≤ 4 := by
      by_contra hh
      push_neg at hh
      have h5 : 5 ≤ x := by omega
      have h1 : 5 ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) h5 4
      have h2 : x ^ 4 ≤ x ^ (i + 1) := pow_le_pow_right' (by omega : 1 ≤ x) (by omega)
      have h3 : (5 : ℕ) ^ 4 ≤ 375 := le_trans (le_trans h1 h2) (le_of_lt hxm)
      norm_num at h3
    have hjmax : j ≤ 187 := by omega
    have hx1 : 1 ≤ x := by omega
    have hgcd : Nat.gcd x y = 1 := Nat.coprime_iff_gcd_eq_one.mp hxycop
    have hymod2 : y % 2 = 1 := Nat.odd_iff.mp hyodd
    have hjoddm : j % 2 = 1 := Nat.odd_iff.mp hjodd
    have hioddm : i % 2 = 1 := Nat.odd_iff.mp hiodd
    have hipmem : i ∈ P187 := P187_complete (by omega) hip
    have hnjy' : y % j ≠ 0 := by
      intro h0; exact hnjy (Nat.dvd_of_mod_eq_zero h0)
    have hnja' : a % j ≠ 0 := by
      intro h0; exact hnja (Nat.dvd_of_mod_eq_zero h0)
    have hokY : okY y j = true := okY_of_hyps hymod hyfac
    have hok : okCand a (x ^ i) i j = true :=
      checkA_sound hA ha1 ha2 hx1 hx4 haxy hymod2 hgcd hj5 hjmax hjy hjoddm
        hymod hokY hnjy' hnja' hi3 hij hioddm hipmem (Or.inr hxm)
    have hcb_eq : c = b + x ^ i := by omega
    have hcond8 : cond8 a b c = true := by
      apply cond8_of_hyps hpar
      · intro hb; exact ⟨(hpb hb).1, rfl⟩
      · intro hc; exact (hpc hc).1
    exact okCand_false hok hcb_eq hcond8 heq
  · -- Case B
    have ha1 : 301 ≤ a := by omega
    have hjmax13 : j ≤ 13 := by
      by_contra hh
      push_neg at hh
      have hj14 : 14 ≤ j := by omega
      have hprod : 14 * (2 * 14 + 1) ≤ j * (2 * j + 1) :=
        Nat.mul_le_mul hj14 (by omega : 2 * 14 + 1 ≤ 2 * j + 1)
      norm_num at hprod
      omega
    have hjlist : j = 5 ∨ j = 7 ∨ j = 11 ∨ j = 13 := by
      have hjoddm : j % 2 = 1 := Nat.odd_iff.mp hjodd
      interval_cases j
      all_goals norm_num at hjp
      all_goals simp
    have hx75 : x ≤ 75 := by
      have hy11 : 11 ≤ y := by omega
      have ha55 : 55 * x ≤ a := by
        have h1 : 5 * x ≤ j * x := Nat.mul_le_mul_right x hj5
        have h2 : (5 * x) * y ≤ (j * x) * y := Nat.mul_le_mul_right y h1
        have h3 : 11 * (5 * x) ≤ y * (5 * x) := Nat.mul_le_mul_right (5 * x) hy11
        rw [haxy]
        calc 55 * x = 11 * (5 * x) := by ring
          _ ≤ y * (5 * x) := h3
          _ = (5 * x) * y := Nat.mul_comm _ _
          _ ≤ (j * x) * y := h2
          _ = j * x * y := by ring
      omega
    have hx1 : 1 ≤ x := by omega
    have hgcd : Nat.gcd x y = 1 := Nat.coprime_iff_gcd_eq_one.mp hxycop
    have hymod2 : y % 2 = 1 := Nat.odd_iff.mp hyodd
    have hioddm : i % 2 = 1 := Nat.odd_iff.mp hiodd
    have hipmem : i ∈ P187 := P187_complete (by omega) hip
    have hnjy' : y % j ≠ 0 := by
      intro h0; exact hnjy (Nat.dvd_of_mod_eq_zero h0)
    have hokY : okY y j = true := okY_of_hyps hymod hyfac
    have hok : okCand a (j ^ (i - 1) * x ^ i) i j = true :=
      checkB_sound hB ha1 ha2 hx1 hx75 haxy hjlist hymod2 hjy hymod hokY
        hnjy' hgcd hi3 hij hioddm hipmem
    have hcb_eq : c = b + j ^ (i - 1) * x ^ i := by omega
    have hcond8 : cond8 a b c = true := by
      apply cond8_of_hyps hpar
      · intro hb; exact ⟨(hpb hb).1, rfl⟩
      · intro hc; exact (hpc hc).1
    exact okCand_false hok hcb_eq hcond8 heq

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkA_true : checkA = true := by rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkB_true : checkB = true := by rfl

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 :=
  beal_solve checkA_true checkB_true
