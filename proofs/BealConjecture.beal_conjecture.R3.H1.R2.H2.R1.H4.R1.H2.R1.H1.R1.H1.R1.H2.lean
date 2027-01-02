import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1

/-!
The equation a^i + b^j = N^j with the given factorisation has no solution for 75 < a <= 150.
Write a = x y (or a = j x y) and N - b = x^i (or j^(i-1) x^i).  The cofactor sum
sum_{k < j} N^k b^(j-1-k) is at least N^(j-1) and equals y^i (or j y^i), so N < 150 and
x^i < N give x <= 5; also 2 j + 1 <= a <= 150 gives j <= 74 and y divides a, so y <= 150
with all prime factors of y congruent to 1 mod 2j.  A finite kernel check over the three
literal lists below (candidate j, candidate (j, y), odd i and x in [0,5]) rules out every
remaining tuple using only x -> N^j - (N - x)^j, which is strictly below N^j.
-/

namespace Aux

def jl : List Nat := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]

def il : List Nat := [3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63, 65, 67, 69, 71, 73]

def pl : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149]

def yl : List (Nat × Nat) := [(5, 11), (5, 31), (5, 41), (5, 61), (5, 71), (5, 101), (5, 121), (5, 131), (7, 29), (7, 43), (7, 71), (7, 113), (7, 127), (11, 23), (11, 67), (11, 89), (13, 53), (13, 79), (13, 131), (17, 103), (17, 137), (23, 47), (23, 139), (29, 59), (37, 149), (41, 83), (53, 107)]

def isP (t : Nat) : Bool :=
  decide (2 ≤ t) && (List.range 50).all (fun q => decide ((q + 2) * (q + 2) > t) || (t % (q + 2) != 0))

theorem isP_prime {t : Nat} (ht : t ≤ 2608) (h : isP t = true) : t.Prime := by
  rw [isP, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h2, hall⟩ := h
  have ht2 : 2 ≤ t := of_decide_eq_true h2
  by_contra hnp
  obtain ⟨p, hp, q, hq⟩ := Nat.exists_prime_and_dvd (by omega : t ≠ 1)
  have hpne : p ≠ t := fun he => hnp (he ▸ hp)
  have hpdvd : p ∣ t := ⟨q, hq⟩
  have hq2 : 2 ≤ q := by
    rcases Nat.lt_or_ge q 2 with h' | h'
    · have hq01 : q = 0 ∨ q = 1 := by omega
      rcases hq01 with h0 | h1
      · rw [h0, mul_zero] at hq; omega
      · rw [h1, mul_one] at hq; exact absurd hq.symm hpne
    · exact h'
  obtain ⟨r, hr, s, hs⟩ := Nat.exists_prime_and_dvd (by omega : q ≠ 1)
  have hprdvd : p * r ∣ t := ⟨s, by rw [hq, hs, mul_assoc]⟩
  have htpos : 0 < t := by omega
  have hprle : p * r ≤ t := Nat.le_of_dvd htpos hprdvd
  have hrvd : r ∣ t := ⟨p * s, by rw [hq, hs]; ac_rfl⟩
  have hmin_dvd : min p r ∣ t := by
    rcases le_total p r with hle | hle
    · rw [min_eq_left hle]; exact hpdvd
    · rw [min_eq_right hle]; exact hrvd
  have hmin_sq : min p r * min p r ≤ p * r := by
    rcases le_total p r with hle | hle
    · rw [min_eq_left hle]; exact Nat.mul_le_mul_left p hle
    · rw [min_eq_right hle]; exact Nat.mul_le_mul_right r hle
  have hmin_le : min p r ≤ 51 := by
    by_contra hgt
    have h52 : 52 ≤ min p r := by omega
    have h1 : 52 * 52 ≤ min p r * min p r := Nat.mul_le_mul h52 h52
    omega
  have hmem : min p r - 2 ∈ List.range 50 := by rw [List.mem_range]; omega
  have hz := hall (min p r - 2) hmem
  rw [Bool.or_eq_true] at hz
  have heq : min p r - 2 + 2 = min p r := by
    have h2' : 2 ≤ min p r := by
      rcases le_total p r with hle | hle
      · rw [min_eq_left hle] at *; exact hp.two_le
      · rw [min_eq_right hle] at *; exact hr.two_le
    omega
  rw [heq] at hz
  rcases hz with hgt | hmod
  · have hc : min p r * min p r > t := of_decide_eq_true hgt
    omega
  · have hne : t % min p r ≠ 0 := by simpa using hmod
    exact hne (Nat.mod_eq_zero_of_dvd hmin_dvd)

theorem isP_of_prime {t : Nat} (hp : t.Prime) : isP t = true := by
  rw [isP, Bool.and_eq_true, List.all_eq_true]
  refine ⟨by simp [hp.two_le], fun q hq => ?_⟩
  by_cases hgt : (q + 2) * (q + 2) > t
  · simp [hgt]
  · have hle : (q + 2) * (q + 2) ≤ t := by omega
    have hnd : ¬ (q + 2) ∣ t := by
      intro hd
      rcases (Nat.dvd_prime hp).mp hd with h1 | h1
      · omega
      · rw [← h1] at hle
        have hle' : (q + 2) * (q + 2) ≤ (q + 2) * 1 := by rw [mul_one]; exact hle
        have h2 := Nat.le_of_mul_le_mul_left hle' (by omega : 0 < q + 2)
        omega
    have hmod : t % (q + 2) ≠ 0 := fun h' => hnd (Nat.dvd_of_mod_eq_zero h')
    simp [hgt, hmod]

set_option maxRecDepth 100000 in
theorem jl_cover : (List.range 75).all (fun t => !(isP t && (t % 2 == 1) && decide (5 ≤ t)) || decide (t ∈ jl)) = true := by
  decide

theorem mem_jl {j : Nat} (hp : j.Prime) (hjodd : j % 2 = 1) (h5 : 5 ≤ j) (h74 : j ≤ 74) : j ∈ jl := by
  have h := List.all_eq_true.mp jl_cover j (List.mem_range.mpr (by omega))
  have hc : (isP j && (j % 2 == 1) && decide (5 ≤ j)) = true := by
    simp [isP_of_prime hp, hjodd, h5]
  rw [hc, Bool.not_true, Bool.false_or] at h
  exact of_decide_eq_true h

set_option maxRecDepth 100000 in
theorem il_cover : (List.range 74).all (fun t => !(decide (3 ≤ t) && (t % 2 == 1)) || decide (t ∈ il)) = true := by
  decide

theorem mem_il {i : Nat} (h3 : 3 ≤ i) (hodd : i % 2 = 1) (h72 : i ≤ 73) : i ∈ il := by
  have h := List.all_eq_true.mp il_cover i (List.mem_range.mpr (by omega))
  have hc : (decide (3 ≤ i) && (i % 2 == 1)) = true := by simp [h3, hodd]
  rw [hc, Bool.not_true, Bool.false_or] at h
  exact of_decide_eq_true h

set_option maxRecDepth 100000 in
theorem pl_cover : (List.range 151).all (fun t => !(isP t) || decide (t ∈ pl)) = true := by
  decide

theorem mem_pl {q : Nat} (hp : q.Prime) (h150 : q ≤ 150) : q ∈ pl := by
  have h := List.all_eq_true.mp pl_cover q (List.mem_range.mpr (by omega))
  have hc : isP q = true := isP_of_prime hp
  rw [hc, Bool.not_true, Bool.false_or] at h
  exact of_decide_eq_true h

set_option maxRecDepth 100000 in
theorem pl_prime : pl.all isP = true := by decide

theorem pl_prime' {q : Nat} (hq : q ∈ pl) : q.Prime := by
  have h := List.all_eq_true.mp pl_prime q hq
  have h150 : q ≤ 149 := by
    have hmem := hq
    -- every member is at most 149
    have hall : pl.all (fun t => decide (t ≤ 149)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hall q hq)
  exact isP_prime (by omega) h

set_option maxRecDepth 100000 in
theorem yl_cover : jl.all (fun j => (List.range 151).all (fun y =>
    !(decide (2 * j + 1 ≤ y)) || !(decide (y ≤ 150)) || !(y % (2 * j) == 1) ||
      !(pl.all (fun q => (y % q != 0) || (q % (2 * j) == 1))) || decide ((j, y) ∈ yl))) = true := by
  decide

theorem mem_yl {j y : Nat} (hj : j ∈ jl) (hy1 : 2 * j + 1 ≤ y) (hy2 : y ≤ 150)
    (hmod : y % (2 * j) = 1)
    (hpf : (pl.all (fun q => (y % q != 0) || (q % (2 * j) == 1))) = true) : (j, y) ∈ yl := by
  have h1 := List.all_eq_true.mp yl_cover j hj
  have h := List.all_eq_true.mp h1 y (List.mem_range.mpr (by omega))
  have c1 : decide (2 * j + 1 ≤ y) = true := by simp [hy1]
  have c2 : decide (y ≤ 150) = true := by simp [hy2]
  have c3 : (y % (2 * j) == 1) = true := by simp [hmod]
  rw [c1, c2, c3, hpf] at h
  simp only [Bool.not_true, Bool.false_or] at h
  exact of_decide_eq_true h

theorem pfall {j y : Nat} (hyq : ∀ q : Nat, q.Prime → q ∣ y → q % (2 * j) = 1) :
    (pl.all (fun q => (y % q != 0) || (q % (2 * j) == 1))) = true := by
  rw [List.all_eq_true]
  intro q hq
  by_cases hqy : y % q = 0
  · rw [Bool.or_eq_true]
    right
    have hqdvd : q ∣ y := Nat.dvd_of_mod_eq_zero hqy
    have := hyq q (pl_prime' hq) hqdvd
    simp [this]
  · rw [Bool.or_eq_true]
    left
    simp [hqy]


def chkN (j bnd c target : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, n =>
    if n ^ (j - 1) ≤ bnd then
      (!(decide (c < n)) || (n ^ j - (n - c) ^ j != target)) && chkN j bnd c target fuel (n + 1)
    else true

theorem chkN_spec (j bnd c target : Nat) :
    ∀ (fuel n0 : Nat), chkN j bnd c target fuel n0 = true →
      ∀ n : Nat, n0 ≤ n → n < n0 + fuel → n ^ (j - 1) ≤ bnd →
        (c < n → n ^ j - (n - c) ^ j ≠ target) := by
  intro fuel
  induction fuel with
  | zero => intro n0 h n hn1 hn2 _; omega
  | succ fuel ih =>
    intro n0 h n hn1 hn2 hnb
    simp only [chkN] at h
    by_cases hle : n0 ^ (j - 1) ≤ bnd
    · rw [if_pos hle] at h
      rw [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      by_cases hn0 : n = n0
      · intro hc
        rw [← hn0] at h1
        have hc' : decide (c < n) = true := decide_eq_true hc
        rw [hc'] at h1
        simp only [Bool.not_true, Bool.false_or] at h1
        intro heq
        rw [heq] at h1
        simp at h1
      · have hgt : n0 + 1 ≤ n := by omega
        exact ih (n0 + 1) h2 n hgt (by omega) hnb
    · rw [if_neg hle] at h
      exfalso
      have hmono : n0 ^ (j - 1) ≤ n ^ (j - 1) := Nat.pow_le_pow_left hn1 (j - 1)
      omega

def ok1 (j i x y : Nat) : Bool :=
  !(decide (75 < x * y)) || !(decide (x * y ≤ 150)) || !(Nat.gcd x y == 1) ||
    !(decide (x ^ i < 150)) || !(decide ((x * y) ^ i ≤ 149 ^ j)) ||
      chkN j (y ^ i) (x ^ i) ((x * y) ^ i) 150 1

def ok2 (j i x y : Nat) : Bool :=
  !(decide (j ≤ 8)) || !(decide (75 < j * x * y)) || !(decide (j * x * y ≤ 150)) ||
    !(Nat.gcd x y == 1) || !(decide (j ^ (i - 1) * x ^ i < 150)) ||
      !(decide ((j * x * y) ^ i ≤ 149 ^ j)) ||
      chkN j (j * y ^ i) (j ^ (i - 1) * x ^ i) ((j * x * y) ^ i) 150 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem main_check : yl.all (fun p => il.all (fun i => (List.range 6).all (fun x =>
    ok1 p.1 i x p.2 && ok2 p.1 i x p.2))) = true := by
  decide

end Aux

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro a b u t i j x y h75 h150 ha0 hb0 hu0 ht0 hx0 hy0 hcopab hcopa hcopb hip hiodd hi3
    hjp hjodd hij hj5 hbN ha2j hN1332 hN2 huper hpar0 hpar1 hpar2 hpar3 hcopxy hyodd
    hjy hy2j hyq hy1 hdecomp
  set N := u * t ^ (i * j) with hNdef
  by_contra hEq
  have hj74 : j ≤ 74 := by omega
  have hjmod : j % 2 = 1 := by
    obtain ⟨k, hk⟩ := hjodd
    omega
  have himod : i % 2 = 1 := by
    obtain ⟨k, hk⟩ := hiodd
    omega
  have hij2 : i ≤ j - 2 := by
    obtain ⟨k, hk⟩ := hiodd
    obtain ⟨l, hl⟩ := hjodd
    omega
  have hjl : j ∈ Aux.jl := Aux.mem_jl hjp hjmod hj5 hj74
  have hsum_ge : N ^ (j - 1) ≤ ∑ k ∈ Finset.range j, N ^ k * b ^ (j - 1 - k) := by
    have hmem : j - 1 ∈ Finset.range j := Finset.mem_range.mpr (by omega)
    have h := Finset.single_le_sum (f := fun k => N ^ k * b ^ (j - 1 - k))
      (fun k _ => Nat.zero_le _) hmem
    have hexp : j - 1 - (j - 1) = 0 := by omega
    rw [hexp, pow_zero, mul_one] at h
    exact h
  have hNlt : N < 150 := by
    by_contra hge
    have h150le : 150 ≤ N := by omega
    have h1 : 150 ^ (j - 1) ≤ N ^ (j - 1) := Nat.pow_le_pow_left h150le (j - 1)
    have h2 : 150 ^ (j - 2) < 150 ^ (j - 1) :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    rcases hdecomp with ⟨_, haxy, hNb, hsum⟩ | ⟨_, _, haxy, hNb, hsum⟩
    · have hyle : y ≤ 150 := by
        have hx1 : 1 ≤ x := hx0
        have : y ≤ x * y := Nat.le_mul_of_pos_left y hx0
        omega
      have hs : N ^ (j - 1) ≤ y ^ i := le_trans hsum_ge (le_of_eq hsum)
      have h3 : y ^ i ≤ 150 ^ i := Nat.pow_le_pow_left hyle i
      have h4 : 150 ^ i ≤ 150 ^ (j - 2) := Nat.pow_le_pow_right (by decide) hij2
      omega
    · have hyle : y ≤ 150 := by
        have hpos : 1 ≤ j * x := Nat.mul_pos (by omega) hx0
        have h1' : y ≤ (j * x) * y := by
          calc y = 1 * y := (one_mul y).symm
            _ ≤ (j * x) * y := Nat.mul_le_mul_right y hpos
        omega
      have hs : N ^ (j - 1) ≤ j * y ^ i := le_trans hsum_ge (le_of_eq hsum)
      have h3 : y ^ i ≤ 150 ^ i := Nat.pow_le_pow_left hyle i
      have h4 : 150 ^ i ≤ 150 ^ (j - 2) := Nat.pow_le_pow_right (by decide) hij2
      have hj8 : j ≤ 8 := by
        by_contra h9
        have h9' : 9 ≤ j := by omega
        have hm : 9 * 19 ≤ j * (2 * j + 1) := Nat.mul_le_mul h9' (by omega)
        omega
      have ha1 : y ^ i ≤ 150 ^ (j - 2) := le_trans h3 h4
      have h5 : j * y ^ i ≤ j * 150 ^ (j - 2) := Nat.mul_le_mul_left j ha1
      have h6 : j * 150 ^ (j - 2) ≤ 8 * 150 ^ (j - 2) :=
        Nat.mul_le_mul_right _ hj8
      have hmul : 150 ^ (j - 1) = 150 * 150 ^ (j - 2) := by
        rw [show j - 1 = (j - 2) + 1 by omega, pow_succ']
      have h7 : 8 * 150 ^ (j - 2) < 150 ^ (j - 1) := by
        rw [hmul]
        exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide))
      omega
  have hpfall : (Aux.pl.all (fun q => (y % q != 0) || (q % (2 * j) == 1))) = true :=
    Aux.pfall (j := j) (y := y) hyq
  have hil : i ∈ Aux.il := Aux.mem_il hi3 himod (by omega)
  rcases hdecomp with ⟨hnjd, haxy, hNb, hsum⟩ | ⟨hdvda, hajb, haxy, hNb, hsum⟩
  · have hy150 : y ≤ 150 := by
      have : y ≤ x * y := Nat.le_mul_of_pos_left y hx0
      omega
    have hxi_lt : x ^ i < N := by omega
    have hx5 : x ≤ 5 := by
      by_contra hx6
      have h6 : 6 ≤ x := by omega
      have h1 : 6 ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left h6 3
      have h2 : x ^ 3 ≤ x ^ i := Nat.pow_le_pow_right hx0 (by omega)
      have h3 : (6 : Nat) ^ 3 = 216 := by decide
      omega
    have hsum3 : N ^ (j - 1) ≤ y ^ i := le_trans hsum_ge (le_of_eq hsum)
    have hyl : (j, y) ∈ Aux.yl := Aux.mem_yl hjl hy2j hy150 hy1 hpfall
    have hc := List.all_eq_true.mp Aux.main_check (j, y) hyl
    have hc2 := List.all_eq_true.mp hc i hil
    have hc3 := List.all_eq_true.mp hc2 x (List.mem_range.mpr (by omega : x < 6))
    rw [Bool.and_eq_true] at hc3
    obtain ⟨hok1, hok2⟩ := hc3
    rw [Aux.ok1, Bool.or_eq_true] at hok1
    rcases hok1 with hok1 | hck
    · rw [Bool.or_eq_true] at hok1
      rcases hok1 with hok1 | hE
      · rw [Bool.or_eq_true] at hok1
        rcases hok1 with hok1 | hD
        · rw [Bool.or_eq_true] at hok1
          rcases hok1 with hok1 | hC
          · rw [Bool.or_eq_true] at hok1
            rcases hok1 with hA | hB
            · have hp : decide (75 < x * y) = true := decide_eq_true (by omega)
              rw [hp] at hA
              simp at hA
            · have hp : decide (x * y ≤ 150) = true := decide_eq_true (by omega)
              rw [hp] at hB
              simp at hB
          · have hg : Nat.gcd x y = 1 := hcopxy
            have hp : (Nat.gcd x y == 1) = true := by simp [hg]
            rw [hp] at hC
            simp at hC
        · have hp : decide (x ^ i < 150) = true := decide_eq_true (by omega)
          rw [hp] at hD
          simp at hD
      · have hp : decide ((x * y) ^ i ≤ 149 ^ j) = true := by
          apply decide_eq_true
          have hb_eq : b = N - x ^ i := by omega
          have hkey : (x * y) ^ i + b ^ j = N ^ j := by
            rw [← haxy]
            exact hEq
          have h1 : N ^ j - b ^ j = (x * y) ^ i := by omega
          have hpN : N ^ j ≤ 149 ^ j := Nat.pow_le_pow_left (by omega) j
          rw [hb_eq] at h1
          rw [← h1]
          omega
        rw [hp] at hE
        simp at hE
    · have hspec := Aux.chkN_spec j (y ^ i) (x ^ i) ((x * y) ^ i) 150 1 hck N
        (by omega) (by omega) hsum3
      have hne := hspec hxi_lt
      apply hne
      have hb_eq : b = N - x ^ i := by omega
      have hkey : (x * y) ^ i + b ^ j = N ^ j := by
        rw [← haxy]
        exact hEq
      have h1 : N ^ j - b ^ j = (x * y) ^ i := by omega
      rw [hb_eq] at h1
      exact h1
  · have hj8 : j ≤ 8 := by
      by_contra h9
      have h9' : 9 ≤ j := by omega
      have hm : 9 * 19 ≤ j * (2 * j + 1) := Nat.mul_le_mul h9' (by omega)
      omega
    have hy150 : y ≤ 150 := by
      have hpos : 1 ≤ j * x := Nat.mul_pos (by omega) hx0
      have h1' : y ≤ (j * x) * y := by
        calc y = 1 * y := (one_mul y).symm
          _ ≤ (j * x) * y := Nat.mul_le_mul_right y hpos
      omega
    have hc_lt : j ^ (i - 1) * x ^ i < N := by omega
    have hxi_lt : x ^ i < N := by
      have h2 : 1 ≤ j ^ (i - 1) := Nat.one_le_pow _ _ (by omega)
      have h1 : x ^ i ≤ j ^ (i - 1) * x ^ i := by
        calc x ^ i = 1 * x ^ i := (one_mul _).symm
          _ ≤ j ^ (i - 1) * x ^ i := Nat.mul_le_mul_right _ h2
      omega
    have hx5 : x ≤ 5 := by
      by_contra hx6
      have h6 : 6 ≤ x := by omega
      have h1 : 6 ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left h6 3
      have h2 : x ^ 3 ≤ x ^ i := Nat.pow_le_pow_right hx0 (by omega)
      have h3 : (6 : Nat) ^ 3 = 216 := by decide
      omega
    have hsum3 : N ^ (j - 1) ≤ j * y ^ i := le_trans hsum_ge (le_of_eq hsum)
    have hyl : (j, y) ∈ Aux.yl := Aux.mem_yl hjl hy2j hy150 hy1 hpfall
    have hc := List.all_eq_true.mp Aux.main_check (j, y) hyl
    have hc2 := List.all_eq_true.mp hc i hil
    have hc3 := List.all_eq_true.mp hc2 x (List.mem_range.mpr (by omega : x < 6))
    rw [Bool.and_eq_true] at hc3
    obtain ⟨hok1, hok2⟩ := hc3
    rw [Aux.ok2, Bool.or_eq_true] at hok2
    rcases hok2 with hok2 | hck
    · rw [Bool.or_eq_true] at hok2
      rcases hok2 with hok2 | hF
      · rw [Bool.or_eq_true] at hok2
        rcases hok2 with hok2 | hE
        · rw [Bool.or_eq_true] at hok2
          rcases hok2 with hok2 | hD
          · rw [Bool.or_eq_true] at hok2
            rcases hok2 with hok2 | hC
            · rw [Bool.or_eq_true] at hok2
              rcases hok2 with hA | hB
              · have hp : decide (j ≤ 8) = true := decide_eq_true hj8
                rw [hp] at hA
                simp at hA
              · have hp : decide (75 < j * x * y) = true := decide_eq_true (by omega)
                rw [hp] at hB
                simp at hB
            · have hp : decide (j * x * y ≤ 150) = true := decide_eq_true (by omega)
              rw [hp] at hC
              simp at hC
          · have hg : Nat.gcd x y = 1 := hcopxy
            have hp : (Nat.gcd x y == 1) = true := by simp [hg]
            rw [hp] at hD
            simp at hD
        · have hp : decide (j ^ (i - 1) * x ^ i < 150) = true := decide_eq_true (by omega)
          rw [hp] at hE
          simp at hE
      · have hp : decide ((j * x * y) ^ i ≤ 149 ^ j) = true := by
          apply decide_eq_true
          have hb_eq : b = N - j ^ (i - 1) * x ^ i := by omega
          have hkey : (j * x * y) ^ i + b ^ j = N ^ j := by
            rw [← haxy]
            exact hEq
          have h1 : N ^ j - b ^ j = (j * x * y) ^ i := by omega
          have hpN : N ^ j ≤ 149 ^ j := Nat.pow_le_pow_left (by omega) j
          rw [hb_eq] at h1
          rw [← h1]
          omega
        rw [hp] at hF
        simp at hF
    · have hspec := Aux.chkN_spec j (j * y ^ i) (j ^ (i - 1) * x ^ i) ((j * x * y) ^ i) 150 1 hck N
        (by omega) (by omega) hsum3
      have hne := hspec hc_lt
      apply hne
      have hb_eq : b = N - j ^ (i - 1) * x ^ i := by omega
      have hkey : (j * x * y) ^ i + b ^ j = N ^ j := by
        rw [← haxy]
        exact hEq
      have h1 : N ^ j - b ^ j = (j * x * y) ^ i := by omega
      rw [hb_eq] at h1
      exact h1
