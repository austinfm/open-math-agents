import OMAReductions.R_oeis_a090660_R1_H1_R1_H2_R1
import Mathlib

/-!
For even n with 304 < n <= 608, n + 1 composite and n! + 1 prime, (n + 1)! + 1 is composite.
A divisor d <= 10^8 of n! + 1 is listed for 115 values of n (checked by n! mod d = d - 1);
for the 35 remaining n, and for (n+1)! + 1 at n = 320 and at n = 340, the base 2 is a Fermat
witness: 2^(N-1) mod N is neither 0 nor 1, so N is composite.  One kernel computation checks
the whole table; every stored d is below 10^8 < 20! <= n! < n! + 1.
-/

namespace Aux

/-- n! mod p, one modular multiplication per step. -/
def factMod (p : Nat) : Nat → Nat
  | 0 => 1 % p
  | (k + 1) => factMod p k * (k + 1) % p

theorem mul_mod_mod_right (a b p : Nat) : (a % p * b) % p = (a * b) % p := by
  rw [Nat.mul_mod (a % p) b p, Nat.mod_mod, ← Nat.mul_mod a b p]

theorem factMod_eq (p : Nat) (hp : 0 < p) (n : Nat) : factMod p n = n.factorial % p := by
  induction n with
  | zero => simp [factMod, Nat.factorial]
  | succ k ih =>
    rw [factMod, ih, Nat.factorial_succ, mul_comm (k + 1)]
    exact mul_mod_mod_right (Nat.factorial k) (k + 1) p

theorem dvd_fact_add_one {p n : Nat} (hp2 : 2 ≤ p) (h : factMod p n = p - 1) :
    p ∣ n.factorial + 1 := by
  have hp : 0 < p := by omega
  have h1 : n.factorial % p = p - 1 := by
    rw [← factMod_eq p hp n]; exact h
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h1, Nat.mod_eq_of_lt (by omega : 1 < p)]
  have h3 : p - 1 + 1 = p := by omega
  rw [h3, Nat.mod_self]

theorem not_prime_of_dvd {N d : Nat} (h2 : 2 ≤ d) (hlt : d < N) (hd : d ∣ N) : ¬ N.Prime := by
  intro hP
  have h := hP.eq_one_or_self_of_dvd d hd
  omega

theorem fac20_le {n : Nat} (hn : 20 ≤ n) : 2432902008176640000 ≤ n.factorial := by
  have h1 : Nat.factorial 20 ∣ n.factorial := Nat.factorial_dvd_factorial hn
  have h2 : 0 < n.factorial := Nat.factorial_pos n
  have h3 : Nat.factorial 20 ≤ n.factorial := Nat.le_of_dvd h2 h1
  have h4 : Nat.factorial 20 = 2432902008176640000 := by norm_num [Nat.factorial]
  omega

/-- a^e mod m by repeated squaring, with fuel f. -/
def power (m : Nat) : Nat → Nat → Nat → Nat
  | 0, a, e => a ^ e % m
  | (f + 1), a, e =>
    if e = 0 then 1 % m
    else power m f (a * a % m) (e / 2) * a ^ (e % 2) % m

theorem cast_mod (m x : Nat) : ((x % m : ℕ) : ZMod m) = (x : ZMod m) :=
  (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (Nat.mod_mod _ _)

theorem power_cast (m : Nat) : ∀ (f a e : Nat), (power m f a e : ZMod m) = (a : ZMod m) ^ e := by
  intro f
  induction f with
  | zero =>
    intro a e
    rw [power, cast_mod, Nat.cast_pow]
  | succ f ih =>
    intro a e
    rw [power]
    by_cases he : e = 0
    · rw [if_pos he, he, pow_zero, cast_mod, Nat.cast_one]
    · rw [if_neg he, cast_mod, Nat.cast_mul, ih, Nat.cast_pow]
      have h2 : ((a * a % m : ℕ) : ZMod m) = (a : ZMod m) ^ 2 := by
        rw [cast_mod, Nat.cast_mul, sq]
      rw [h2, ← pow_mul, ← pow_add]
      congr 1
      exact Nat.div_add_mod e 2

theorem power_lt {m : Nat} (hm : 1 < m) : ∀ (f a e : Nat), power m f a e < m := by
  intro f
  induction f with
  | zero => intro a e; exact Nat.mod_lt _ (by omega)
  | succ f ih =>
    intro a e
    rw [power]
    split_ifs with he
    · exact Nat.mod_lt _ (by omega)
    · exact Nat.mod_lt _ (by omega)

theorem not_prime_of_witness {N a : Nat} (f : Nat) (hN : 2 ≤ N)
    (h0 : power N f a (N - 1) % N ≠ 0) (h1 : power N f a (N - 1) % N ≠ 1 % N) :
    ¬ N.Prime := by
  intro hP
  haveI : Fact N.Prime := ⟨hP⟩
  have hlt := power_lt (m := N) (by omega) f a (N - 1)
  have hcast := power_cast N f a (N - 1)
  by_cases ha : (a : ZMod N) = 0
  · rw [ha, zero_pow (by omega : N - 1 ≠ 0)] at hcast
    have hd : N ∣ power N f a (N - 1) := (ZMod.natCast_eq_zero_iff _ _).mp hcast
    have hz : power N f a (N - 1) = 0 := Nat.eq_zero_of_dvd_of_lt hd hlt
    exact h0 (by rw [hz, Nat.zero_mod])
  · have hfermat : (a : ZMod N) ^ (N - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha
    rw [hfermat] at hcast
    have hmod : power N f a (N - 1) % N = 1 % N :=
      (ZMod.natCast_eq_natCast_iff' (power N f a (N - 1)) 1 N).mp (by
        rw [Nat.cast_one]; exact hcast)
    exact h1 hmod

/-- (n, d) with d | n! + 1 and d <= 10^8 -/
def divs : List (Nat × Nat) :=
[
  (306, 307),
  (310, 311),
  (312, 313),
  (314, 887),
  (316, 317),
  (318, 661),
  (322, 131519),
  (324, 619),
  (328, 1399),
  (330, 331),
  (334, 607),
  (336, 337),
  (338, 7937),
  (342, 3313),
  (344, 11953),
  (346, 347),
  (348, 349),
  (350, 1229),
  (352, 353),
  (354, 614773),
  (356, 18379),
  (358, 359),
  (360, 571),
  (362, 127529),
  (364, 10052681),
  (366, 367),
  (370, 503),
  (372, 373),
  (374, 21839),
  (378, 379),
  (380, 12113),
  (382, 383),
  (386, 210361),
  (388, 389),
  (392, 32749),
  (394, 8337991),
  (396, 397),
  (400, 401),
  (402, 2969),
  (404, 2009713),
  (406, 46549),
  (408, 409),
  (410, 467),
  (416, 418357),
  (418, 419),
  (420, 421),
  (422, 13499),
  (424, 12203),
  (426, 577),
  (428, 33616147),
  (430, 431),
  (432, 433),
  (434, 33049),
  (438, 439),
  (442, 443),
  (444, 673),
  (446, 38603),
  (448, 449),
  (450, 727),
  (454, 1831),
  (456, 457),
  (458, 571),
  (460, 461),
  (462, 463),
  (466, 467),
  (468, 169627),
  (470, 1303),
  (472, 825413),
  (474, 3119),
  (478, 479),
  (480, 1217),
  (486, 487),
  (488, 1613),
  (490, 491),
  (492, 3449),
  (494, 55967),
  (496, 305423),
  (498, 499),
  (500, 2417),
  (502, 503),
  (504, 21925663),
  (506, 691),
  (508, 509),
  (512, 186019),
  (514, 787),
  (520, 521),
  (522, 523),
  (524, 38167),
  (526, 4027),
  (528, 3769),
  (534, 182929),
  (536, 1699),
  (540, 541),
  (542, 5791),
  (546, 547),
  (548, 809),
  (550, 3541),
  (554, 6151),
  (556, 557),
  (560, 11801),
  (562, 563),
  (568, 569),
  (570, 571),
  (576, 577),
  (582, 7523),
  (586, 587),
  (592, 593),
  (594, 14007823),
  (596, 7043),
  (598, 599),
  (600, 601),
  (602, 471073),
  (604, 8419),
  (606, 607),
  (608, 2659)
]

/-- the stored divisor of n (0 when none is stored) -/
def lookup (n : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (m, d) :: rest => if m = n then d else lookup n rest

/-- What is checked for n: a Fermat witness 2 for (n+1)! + 1 at n = 320, 340; otherwise a
stored small divisor of n! + 1, or failing that the witness 2 for n! + 1. -/
def Good (n : Nat) : Prop :=
  if n = 320 ∨ n = 340 then
    let N := (n + 1).factorial + 1
    power N 5000 2 (N - 1) % N ≠ 0 ∧ power N 5000 2 (N - 1) % N ≠ 1 % N
  else
    let d := lookup n divs
    if d = 0 then
      let N := n.factorial + 1
      power N 5000 2 (N - 1) % N ≠ 0 ∧ power N 5000 2 (N - 1) % N ≠ 1 % N
    else
      2 ≤ d ∧ d ≤ 100000000 ∧ factMod d n = d - 1

/-- kernel check over the even n of the range -/
def okN (n : Nat) : Bool :=
  if n % 2 = 0 then
    (if n = 320 ∨ n = 340 then
       decide (let N := (n + 1).factorial + 1
               let r := power N 5000 2 (N - 1) % N
               r ≠ 0 ∧ r ≠ 1 % N)
     else
       let d := lookup n divs
       if d = 0 then
         decide (let N := n.factorial + 1
                 let r := power N 5000 2 (N - 1) % N
                 r ≠ 0 ∧ r ≠ 1 % N)
       else
         decide (2 ≤ d) && decide (d ≤ 100000000) && decide (factMod d n = d - 1))
  else true

theorem allN : (List.range' 306 303).all okN = true := by decide +kernel

theorem okN_spec {n : Nat} (h : okN n = true) (he : n % 2 = 0) : Good n := by
  unfold okN at h
  rw [if_pos he] at h
  by_cases hc : n = 320 ∨ n = 340
  · rw [if_pos hc] at h
    simp only [decide_eq_true_eq] at h
    unfold Good
    rw [if_pos hc]
    exact h
  · rw [if_neg hc] at h
    by_cases hd : lookup n divs = 0
    · rw [if_pos hd] at h
      simp only [decide_eq_true_eq] at h
      unfold Good
      rw [if_neg hc, if_pos hd]
      exact h
    · rw [if_neg hd] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      unfold Good
      rw [if_neg hc, if_neg hd]
      exact ⟨h.1.1, h.1.2, h.2⟩

theorem step_H1 : OMA.R_oeis_a090660_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi heven hcomp hprime
  have he : n % 2 = 0 := Nat.even_iff.mp heven
  have hmem : n ∈ List.range' 306 303 := by
    rw [List.mem_range']
    exact ⟨n - 306, by omega, by omega⟩
  have hok : okN n = true := (List.all_eq_true.mp allN) n hmem
  have hg : Good n := okN_spec hok he
  have hfac2 : 2 ≤ n.factorial + 1 := by
    have := Nat.factorial_pos n; omega
  have hfac1 : 2 ≤ (n + 1).factorial + 1 := by
    have := Nat.factorial_pos (n + 1); omega
  by_cases hc : n = 320 ∨ n = 340
  · unfold Good at hg
    rw [if_pos hc] at hg
    exact not_prime_of_witness 5000 hfac1 hg.1 hg.2
  · unfold Good at hg
    rw [if_neg hc] at hg
    by_cases hd : lookup n divs = 0
    · rw [if_pos hd] at hg
      exact (not_prime_of_witness 5000 hfac2 hg.1 hg.2).elim hprime
    · rw [if_neg hd] at hg
      obtain ⟨h2, hle, hfm⟩ := hg
      have hdvd : lookup n divs ∣ n.factorial + 1 := dvd_fact_add_one (by omega) hfm
      have h20 := fac20_le (by omega : 20 ≤ n)
      have hlt : lookup n divs < n.factorial + 1 := by omega
      exact (not_prime_of_dvd h2 hlt hdvd).elim hprime

end Aux

theorem OMA.solution : OMA.R_oeis_a090660_R1_H1_R1_H2_R1.H1 := Aux.step_H1
