import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R3_H2_R1_H2_R1_H2_R1
import Mathlib

/-! For 300 < c <= 600 odd with every prime exponent at least two, c is one
of 343, 361, 441, 529. In each case the balanced product forces a prime of S
to occur with too high a valuation: 441 forces 5 in S and then 5^2 divides
both sides too often; 529 forces 5, 53 and 3 in S and then 3^2 divides the
left too often; 361 forces 181, 7, 13 in S and then 7^2 divides the left too
often. For 343 the forced chain 43, 11, 3 makes 2^a+1 have all prime factors
1 mod 3 although a is even and 2^a+1 is 2 mod 3. -/

namespace Aux

lemma classify : ∀ i : Fin 300,
    Odd (301 + i.val) →
    (∀ p ∈ (301 + i.val).primeFactors, 2 ≤ (301 + i.val).factorization p) →
    (301 + i.val = 343 ∨ 301 + i.val = 361 ∨ 301 + i.val = 441 ∨ 301 + i.val = 529) := by
  decide +kernel

lemma not_dvd_two_mul_pow_mul {p a c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpc : ¬ p ∣ c) : ¬ p ∣ 2 * (2^a * c) := by
  intro h
  rcases hp.dvd_mul.mp h with h2 | hc
  · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
  · rcases hp.dvd_mul.mp hc with hpow | hc'
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hpow))
    · exact hpc hc'

lemma mem_of_dvd_lhs {a c A : ℕ} {S : Finset ℕ} {p : ℕ}
    (hp : p.Prime) (hS : ∀ q ∈ S, q.Prime)
    (hnd : ¬ p ∣ 2 * (2^a * c))
    (bal : (2^a+1) * A * (∏ q ∈ S, (1+q)) = (2*(2^a*c)) * ∏ q ∈ S, q)
    (hd : p ∣ (2^a+1) * A * (∏ q ∈ S, (1+q))) : p ∈ S := by
  rw [bal] at hd
  rcases hp.dvd_mul.mp hd with hleft | hright
  · exact absurd hleft hnd
  · obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff (fun q => q)).mp hright
    have hqp : q.Prime := hS q hq
    have hpq' : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq
    subst q
    exact hq

lemma not_sq_dvd_rhs {a c : ℕ} {S : Finset ℕ} {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hpc : ¬ p ∣ c)
    (hS : ∀ q ∈ S, q.Prime) (hpS : p ∈ S) :
    ¬ p^2 ∣ (2 * (2^a * c)) * ∏ q ∈ S, q := by
  intro h
  let M := ∏ q ∈ S.erase p, q
  have hprod : p * M = ∏ q ∈ S, q := by
    dsimp [M]
    exact Finset.mul_prod_erase S (fun q => q) hpS
  have h' : p * p ∣ p * (2 * (2^a * c) * M) := by
    rw [← hprod] at h
    rw [pow_two] at h
    convert h using 1
    ring
  have hdiv : p ∣ (2 * (2^a * c)) * M := (Nat.mul_dvd_mul_iff_left hp.pos).mp h'
  rcases hp.dvd_mul.mp hdiv with hleft | hM
  · exact (not_dvd_two_mul_pow_mul hp hp2 hpc) hleft
  · obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff (fun q => q)).mp hM
    have hqmem : q ∈ S := Finset.mem_of_mem_erase hq
    have hqpr : q.Prime := hS q hqmem
    have hpq' : p = q := (Nat.prime_dvd_prime_iff_eq hp hqpr).mp hpq
    have hqp : q = p := hpq'.symm
    have hne : q ≠ p := (Finset.mem_erase.mp hq).1
    exact hne hqp

lemma two_factor_dvd_prod {S : Finset ℕ} {u v : ℕ} (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) :
    (1+u) * (1+v) ∣ ∏ q ∈ S, (1+q) := by
  have hv' : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
  have h : (1+v) ∣ ∏ q ∈ (S.erase u), (1+q) :=
    Finset.dvd_prod_of_mem (fun q => 1+q) hv'
  have h2 : (1+u) * (1+v) ∣ (1+u) * ∏ q ∈ (S.erase u), (1+q) :=
    mul_dvd_mul_left (1+u) h
  rwa [Finset.mul_prod_erase S (fun q => 1+q) hu] at h2

lemma two_pow_two_mul_mod_three (q : ℕ) : 2 ^ (2 * q) % 3 = 1 := by
  induction q with
  | zero => norm_num
  | succ q ih =>
    rw [show 2 * (q + 1) = 2*q + 2 by omega, pow_add, Nat.mul_mod, ih]
    norm_num

lemma two_pow_two_mul_succ_mod_three (q : ℕ) : 2 ^ (2 * q + 1) % 3 = 2 := by
  rw [pow_succ, Nat.mul_mod, two_pow_two_mul_mod_three]

lemma two_pow_mod_seven (a : ℕ) : 2^a % 7 = 1 ∨ 2^a % 7 = 2 ∨ 2^a % 7 = 4 := by
  induction a with
  | zero => left; norm_num
  | succ a ih =>
    rcases ih with h | h | h
    · rw [pow_succ, Nat.mul_mod, h]; right; left; norm_num
    · rw [pow_succ, Nat.mul_mod, h]; right; right; norm_num
    · rw [pow_succ, Nat.mul_mod, h]; left; norm_num

lemma prime_factors_mod_three_one {n : ℕ} (hn : n ≠ 0)
    (h : ∀ p, p.Prime → p ∣ n → p % 3 = 1) : n % 3 = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst n
      norm_num
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨m, rfl⟩ := hpd
    have hm0 : m ≠ 0 := by
      rintro rfl
      simp at hn
    have hpm : p * m % 3 = 1 := by
      have hpm1 : p % 3 = 1 := h p hp (dvd_mul_right p m)
      have hmlt : m < p * m := by
        have hpos : 0 < m := Nat.pos_of_ne_zero hm0
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      have hm1 : m % 3 = 1 := ih m hmlt hm0 (fun q hq hqm =>
        h q hq (dvd_mul_of_dvd_right hqm p |> fun z => by simpa [mul_comm] using z))
      rw [Nat.mul_mod, hpm1, hm1]
    exact hpm

end Aux

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro c h30 h600 hodd hpow hne
  have hc_cases : c = 343 ∨ c = 361 ∨ c = 441 ∨ c = 529 := by
    let i : Fin 300 := ⟨c - 301, by omega⟩
    have h := Aux.classify i (by
      have : 301 + i.val = c := by dsimp [i]; omega
      rw [this]; exact hodd) (by
      have : 301 + i.val = c := by dsimp [i]; omega
      rw [this]; exact hpow)
    have hval : 301 + i.val = c := by dsimp [i]; omega
    simpa [hval] using h
  refine ⟨0, ?_⟩
  intro a S ha hS4 hp bal
  have hSprime : ∀ q ∈ S, q.Prime := fun q hq => (hp q hq).1
  rcases hc_cases with hc | hc | hc | hc
  · subst c
    exfalso
    have hA : (∏ q ∈ (343:ℕ).primeFactors, (1 + q ^ (343:ℕ).factorization q)) = 344 := by
      decide +kernel
    rw [hA] at bal
    have hp43 : Nat.Prime 43 := by norm_num
    have hnd43 : ¬ (43:ℕ) ∣ 2 * (2^a * 343) :=
      Aux.not_dvd_two_mul_pow_mul hp43 (by decide) (by norm_num)
    have hd43 : (43:ℕ) ∣ (2^a+1) * 344 * (∏ q ∈ S, (1+q)) := by
      have h344 : (43:ℕ) ∣ 344 := by norm_num
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h344 (2^a+1)) _
    have h43S : (43:ℕ) ∈ S :=
      Aux.mem_of_dvd_lhs hp43 hSprime hnd43 bal hd43
    have hp11 : Nat.Prime 11 := by norm_num
    have hnd11 : ¬ (11:ℕ) ∣ 2 * (2^a * 343) :=
      Aux.not_dvd_two_mul_pow_mul hp11 (by decide) (by norm_num)
    have hd11 : (11:ℕ) ∣ (2^a+1) * 344 * (∏ q ∈ S, (1+q)) := by
      have hfac : (1+43) ∣ ∏ q ∈ S, (1+q) :=
        Finset.dvd_prod_of_mem (fun q => 1+q) h43S
      have h11 : (11:ℕ) ∣ 1+43 := by norm_num
      exact dvd_mul_of_dvd_right (h11.trans hfac) ((2^a+1) * 344)
    have h11S : (11:ℕ) ∈ S :=
      Aux.mem_of_dvd_lhs hp11 hSprime hnd11 bal hd11
    have hp3 : Nat.Prime 3 := by norm_num
    have hnd3 : ¬ (3:ℕ) ∣ 2 * (2^a * 343) :=
      Aux.not_dvd_two_mul_pow_mul hp3 (by decide) (by norm_num)
    have hd3 : (3:ℕ) ∣ (2^a+1) * 344 * (∏ q ∈ S, (1+q)) := by
      have hfac : (1+11) ∣ ∏ q ∈ S, (1+q) :=
        Finset.dvd_prod_of_mem (fun q => 1+q) h11S
      have h3 : (3:ℕ) ∣ 1+11 := by norm_num
      exact dvd_mul_of_dvd_right (h3.trans hfac) ((2^a+1) * 344)
    have h3S : (3:ℕ) ∈ S :=
      Aux.mem_of_dvd_lhs hp3 hSprime hnd3 bal hd3
    have hR3 : ¬ (3:ℕ)^2 ∣ (2*(2^a*343)) * ∏ q ∈ S, q :=
      Aux.not_sq_dvd_rhs hp3 (by decide) (by norm_num) hSprime h3S
    have hR11 : ¬ (11:ℕ)^2 ∣ (2*(2^a*343)) * ∏ q ∈ S, q :=
      Aux.not_sq_dvd_rhs hp11 (by decide) (by norm_num) hSprime h11S
    have hprod3 : (3:ℕ) ∣ ∏ q ∈ S, (1+q) := by
      have hfac : (1+11) ∣ ∏ q ∈ S, (1+q) :=
        Finset.dvd_prod_of_mem (fun q => 1+q) h11S
      exact (by norm_num : (3:ℕ) ∣ 1+11).trans hfac
    have h3n : ¬ (3:ℕ) ∣ 2^a + 1 := by
      intro h3d
      have h9base : (3^2:ℕ) ∣ (2^a+1) * (∏ q ∈ S, (1+q)) := by
        have hmul : (3*3:ℕ) ∣ (2^a+1) * (∏ q ∈ S, (1+q)) :=
          Nat.mul_dvd_mul h3d hprod3
        simpa [pow_two] using hmul
      have h9L : (3^2:ℕ) ∣ (2^a+1) * 344 * (∏ q ∈ S, (1+q)) := by
        have := dvd_mul_of_dvd_right h9base 344
        simpa [mul_assoc, mul_comm, mul_left_comm] using this
      rw [bal] at h9L
      exact hR3 h9L
    have ha_mod2 : a % 2 = 0 := by
      have h3mod : (2^a + 1) % 3 ≠ 0 := fun h => h3n (Nat.dvd_of_mod_eq_zero h)
      have hlt : a % 2 < 2 := Nat.mod_lt a (by decide)
      by_cases h1 : a % 2 = 1
      · exfalso
        have hd := Nat.div_add_mod a 2
        rw [h1] at hd
        have haeq : a = 2 * (a/2) + 1 := by omega
        have hmod0 : (2^a + 1) % 3 = 0 := by
          rw [haeq, Nat.add_mod, Aux.two_pow_two_mul_succ_mod_three]
        exact h3mod hmod0
      · omega
    have h2a_mod3 : 2^a % 3 = 1 := by
      have hd := Nat.div_add_mod a 2
      rw [ha_mod2] at hd
      have haeq : a = 2 * (a/2) := by omega
      rw [haeq, Aux.two_pow_two_mul_mod_three]
    have h2a1_mod3 : (2^a + 1) % 3 = 2 := by
      rw [Nat.add_mod, h2a_mod3]
    have hprod11 : (11:ℕ) ∣ ∏ q ∈ S, (1+q) := by
      have hfac : (1+43) ∣ ∏ q ∈ S, (1+q) :=
        Finset.dvd_prod_of_mem (fun q => 1+q) h43S
      exact (by norm_num : (11:ℕ) ∣ 1+43).trans hfac
    have h11n : ¬ (11:ℕ) ∣ 2^a + 1 := by
      intro h11d
      have h121base : (11^2:ℕ) ∣ (2^a+1) * (∏ q ∈ S, (1+q)) := by
        have hmul : (11*11:ℕ) ∣ (2^a+1) * (∏ q ∈ S, (1+q)) :=
          Nat.mul_dvd_mul h11d hprod11
        simpa [pow_two] using hmul
      have h121L : (11^2:ℕ) ∣ (2^a+1) * 344 * (∏ q ∈ S, (1+q)) := by
        have := dvd_mul_of_dvd_right h121base 344
        simpa [mul_assoc, mul_comm, mul_left_comm] using this
      rw [bal] at h121L
      exact hR11 h121L
    have h7n : ¬ (7:ℕ) ∣ 2^a + 1 := by
      intro h7d
      have h7mod : (2^a + 1) % 7 = 0 := Nat.mod_eq_zero_of_dvd h7d
      rw [Nat.add_mod] at h7mod
      rcases Aux.two_pow_mod_seven a with h | h | h <;> rw [h] at h7mod <;> norm_num at h7mod
    have hprime_in_S : ∀ r, r.Prime → r ∣ 2^a + 1 → r ∈ S := by
      intro r hr hrd
      have hr2 : r ≠ 2 := by
        rintro rfl
        have hodd2 : ¬ (2:ℕ) ∣ 2^a + 1 := by
          intro h2d
          have hmod : (2^a + 1) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2d
          have hpow : 2^a % 2 = 0 :=
            Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
          rw [Nat.add_mod, hpow] at hmod
          norm_num at hmod
        exact hodd2 hrd
      have hrc : ¬ r ∣ 343 := by
        intro h
        have h73 : (343:ℕ) = 7^3 := by norm_num
        rw [h73] at h
        have hr7d : r ∣ 7 := hr.dvd_of_dvd_pow h
        have hr7 : r = 7 := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 7)).mp hr7d
        subst r
        exact h7n hrd
      have hndr : ¬ r ∣ 2 * (2^a * 343) :=
        Aux.not_dvd_two_mul_pow_mul hr hr2 hrc
      have hdL : r ∣ (2^a+1) * 344 * (∏ q ∈ S, (1+q)) :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hrd 344) (∏ q ∈ S, (1+q))
      exact Aux.mem_of_dvd_lhs hr hSprime hndr bal hdL
    have hno3q : ∀ q ∈ S, q ≠ 11 → ¬ (3:ℕ) ∣ q+1 := by
      intro q hq hq11 h3d
      have h9fac : (3^2:ℕ) ∣ (1+11) * (1+q) := by
        have h3d' : (3:ℕ) ∣ 1+q := by simpa [Nat.add_comm] using h3d
        have hmul : (3*3:ℕ) ∣ (1+11) * (1+q) :=
          Nat.mul_dvd_mul (by norm_num) h3d'
        simpa [pow_two] using hmul
      have hfac : (1+11) * (1+q) ∣ ∏ r ∈ S, (1+r) :=
        Aux.two_factor_dvd_prod h11S hq (fun h => hq11 h.symm)
      have h9prod : (3^2:ℕ) ∣ ∏ r ∈ S, (1+r) := h9fac.trans hfac
      have h9L : (3^2:ℕ) ∣ (2^a+1) * 344 * (∏ r ∈ S, (1+r)) :=
        dvd_mul_of_dvd_right h9prod _
      rw [bal] at h9L
      exact hR3 h9L
    have hqmod : ∀ q ∈ S, q ≠ 11 → q ≠ 3 → q % 3 = 1 := by
      intro q hq hq11 hq3
      have hlt : q % 3 < 3 := Nat.mod_lt q (by decide)
      have hqpr : q.Prime := hSprime q hq
      have hne0 : q % 3 ≠ 0 := by
        intro h0
        have h3dq : (3:ℕ) ∣ q := Nat.dvd_of_mod_eq_zero h0
        have heq := (Nat.prime_dvd_prime_iff_eq hp3 hqpr).mp h3dq
        exact hq3 heq.symm
      have hne2 : q % 3 ≠ 2 := by
        intro h2
        apply hno3q q hq hq11
        exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h2])
      omega
    have hfac1 : ∀ r, r.Prime → r ∣ 2^a + 1 → r % 3 = 1 := by
      intro r hr hrd
      have hrS := hprime_in_S r hr hrd
      by_cases hr11 : r = 11
      · subst r
        exact (h11n hrd).elim
      by_cases hr3 : r = 3
      · subst r
        exact (h3n hrd).elim
      exact hqmod r hrS hr11 hr3
    have hmod1 : (2^a+1) % 3 = 1 :=
      Aux.prime_factors_mod_three_one (by positivity) hfac1
    rw [h2a1_mod3] at hmod1
    norm_num at hmod1
  · subst c
    exfalso
    have hA : (∏ q ∈ (361:ℕ).primeFactors, (1 + q ^ (361:ℕ).factorization q)) = 362 := by
      decide +kernel
    rw [hA] at bal
    have hp181 : Nat.Prime 181 := by norm_num
    have hnd181 : ¬ (181:ℕ) ∣ 2 * (2^a * 361) :=
      Aux.not_dvd_two_mul_pow_mul hp181 (by decide) (by norm_num)
    have hd181 : (181:ℕ) ∣ (2^a+1) * 362 * (∏ q ∈ S, (1+q)) := by
      have h362 : (181:ℕ) ∣ 362 := by norm_num
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h362 (2^a+1)) _
    have h181S : (181:ℕ) ∈ S :=
      Aux.mem_of_dvd_lhs hp181 hSprime hnd181 bal hd181
    have hp7 : Nat.Prime 7 := by norm_num
    have hnd7 : ¬ (7:ℕ) ∣ 2 * (2^a * 361) :=
      Aux.not_dvd_two_mul_pow_mul hp7 (by decide) (by norm_num)
    have hd7 : (7:ℕ) ∣ (2^a+1) * 362 * (∏ q ∈ S, (1+q)) := by
      have hfac : (1+181) ∣ ∏ q ∈ S, (1+q) :=
        Finset.dvd_prod_of_mem (fun q => 1+q) h181S
      have h7 : (7:ℕ) ∣ 1+181 := by norm_num
      exact dvd_mul_of_dvd_right (h7.trans hfac) ((2^a+1) * 362)
    have h7S : (7:ℕ) ∈ S :=
      Aux.mem_of_dvd_lhs hp7 hSprime hnd7 bal hd7
    have hp13 : Nat.Prime 13 := by norm_num
    have hnd13 : ¬ (13:ℕ) ∣ 2 * (2^a * 361) :=
      Aux.not_dvd_two_mul_pow_mul hp13 (by decide) (by norm_num)
    have hd13 : (13:ℕ) ∣ (2^a+1) * 362 * (∏ q ∈ S, (1+q)) := by
      have hfac : (1+181) ∣ ∏ q ∈ S, (1+q) :=
        Finset.dvd_prod_of_mem (fun q => 1+q) h181S
      have h13 : (13:ℕ) ∣ 1+181 := by norm_num
      exact dvd_mul_of_dvd_right (h13.trans hfac) ((2^a+1) * 362)
    have h13S : (13:ℕ) ∈ S :=
      Aux.mem_of_dvd_lhs hp13 hSprime hnd13 bal hd13
    have hR7 : ¬ (7:ℕ)^2 ∣ (2*(2^a*361)) * ∏ q ∈ S, q :=
      Aux.not_sq_dvd_rhs hp7 (by decide) (by norm_num) hSprime h7S
    have h49fac : (7^2:ℕ) ∣ (1+181) * (1+13) := by norm_num
    have hfac : (1+181) * (1+13) ∣ ∏ q ∈ S, (1+q) :=
      Aux.two_factor_dvd_prod h181S h13S (by decide)
    have h49prod : (7^2:ℕ) ∣ ∏ q ∈ S, (1+q) := h49fac.trans hfac
    have h49L : (7^2:ℕ) ∣ (2^a+1) * 362 * (∏ q ∈ S, (1+q)) :=
      dvd_mul_of_dvd_right h49prod _
    rw [bal] at h49L
    exact hR7 h49L
  · subst c
    exfalso
    have hA : (∏ q ∈ (441:ℕ).primeFactors, (1 + q ^ (441:ℕ).factorization q)) = 500 := by
      decide +kernel
    rw [hA] at bal
    have hp5 : Nat.Prime 5 := by norm_num
    have hnd5 : ¬ (5:ℕ) ∣ 2 * (2^a * 441) :=
      Aux.not_dvd_two_mul_pow_mul hp5 (by decide) (by norm_num)
    have hd5 : (5:ℕ) ∣ (2^a+1) * 500 * (∏ q ∈ S, (1+q)) := by
      have h500 : (5:ℕ) ∣ 500 := by norm_num
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h500 (2^a+1)) _
    have h5S : (5:ℕ) ∈ S :=
      Aux.mem_of_dvd_lhs hp5 hSprime hnd5 bal hd5
    have hR5 : ¬ (5:ℕ)^2 ∣ (2*(2^a*441)) * ∏ q ∈ S, q :=
      Aux.not_sq_dvd_rhs hp5 (by decide) (by norm_num) hSprime h5S
    have h25L : (5^2:ℕ) ∣ (2^a+1) * 500 * (∏ q ∈ S, (1+q)) := by
      have h500 : (5^2:ℕ) ∣ 500 := by norm_num
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h500 (2^a+1)) _
    rw [bal] at h25L
    exact hR5 h25L
  · subst c
    exfalso
    have hA : (∏ q ∈ (529:ℕ).primeFactors, (1 + q ^ (529:ℕ).factorization q)) = 530 := by
      decide +kernel
    rw [hA] at bal
    have hp5 : Nat.Prime 5 := by norm_num
    have hnd5 : ¬ (5:ℕ) ∣ 2 * (2^a * 529) :=
      Aux.not_dvd_two_mul_pow_mul hp5 (by decide) (by norm_num)
    have hd5 : (5:ℕ) ∣ (2^a+1) * 530 * (∏ q ∈ S, (1+q)) := by
      have h530 : (5:ℕ) ∣ 530 := by norm_num
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h530 (2^a+1)) _
    have h5S : (5:ℕ) ∈ S :=
      Aux.mem_of_dvd_lhs hp5 hSprime hnd5 bal hd5
    have hp53 : Nat.Prime 53 := by norm_num
    have hnd53 : ¬ (53:ℕ) ∣ 2 * (2^a * 529) :=
      Aux.not_dvd_two_mul_pow_mul hp53 (by decide) (by norm_num)
    have hd53 : (53:ℕ) ∣ (2^a+1) * 530 * (∏ q ∈ S, (1+q)) := by
      have h530 : (53:ℕ) ∣ 530 := by norm_num
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h530 (2^a+1)) _
    have h53S : (53:ℕ) ∈ S :=
      Aux.mem_of_dvd_lhs hp53 hSprime hnd53 bal hd53
    have hp3 : Nat.Prime 3 := by norm_num
    have hnd3 : ¬ (3:ℕ) ∣ 2 * (2^a * 529) :=
      Aux.not_dvd_two_mul_pow_mul hp3 (by decide) (by norm_num)
    have hd3 : (3:ℕ) ∣ (2^a+1) * 530 * (∏ q ∈ S, (1+q)) := by
      have hfac : (1+5) ∣ ∏ q ∈ S, (1+q) :=
        Finset.dvd_prod_of_mem (fun q => 1+q) h5S
      have h3 : (3:ℕ) ∣ 1+5 := by norm_num
      exact dvd_mul_of_dvd_right (h3.trans hfac) ((2^a+1) * 530)
    have h3S : (3:ℕ) ∈ S :=
      Aux.mem_of_dvd_lhs hp3 hSprime hnd3 bal hd3
    have hR3 : ¬ (3:ℕ)^2 ∣ (2*(2^a*529)) * ∏ q ∈ S, q :=
      Aux.not_sq_dvd_rhs hp3 (by decide) (by norm_num) hSprime h3S
    have h9fac : (3^2:ℕ) ∣ (1+5) * (1+53) := by norm_num
    have hfac : (1+5) * (1+53) ∣ ∏ q ∈ S, (1+q) :=
      Aux.two_factor_dvd_prod h5S h53S (by decide)
    have h9prod : (3^2:ℕ) ∣ ∏ q ∈ S, (1+q) := h9fac.trans hfac
    have h9L : (3^2:ℕ) ∣ (2^a+1) * 530 * (∏ q ∈ S, (1+q)) :=
      dvd_mul_of_dvd_right h9prod _
    rw [bal] at h9L
    exact hR3 h9L
