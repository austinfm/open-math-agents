import OMAReductions.R_oeis_a103784_R1_H2_R1_H2_R1
import Mathlib

/-!
For each k = 11, ..., 20 we exhibit 1 ≤ n ≤ (pr k)^2 such that
M = primorial (pr k) * n - 1 is prime, by Lucas certificates in Mathlib.
Then any prime divisor q of M equals M, so q^2 ≤ M is impossible.
-/

open OMA.S_oeis_a103784

namespace Aux

def powModAux (a m : Nat) : Nat -> Nat -> Nat
  | 0, _ => 1 % m
  | fuel + 1, e =>
      if e = 0 then 1 % m
      else
        let b := powModAux (a * a % m) m fuel (e / 2)
        if e % 2 = 0 then b else (b * a) % m

def powMod (a e m : Nat) : Nat := powModAux a m 128 e

theorem powModAux_spec (a m : Nat) :
    forall (fuel e : Nat), e < 2 ^ fuel -> powModAux a m fuel e = a ^ e % m := by
  intro fuel
  induction fuel generalizing a with
  | zero =>
      intro e he
      have he0 : e = 0 := by simp at he; omega
      subst he0
      rw [powModAux.eq_1]
      simp
  | succ fuel ih =>
      intro e he
      have hhalf : e / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at he
        exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr he
      have hb : powModAux (a * a % m) m fuel (e / 2) = (a * a) ^ (e / 2) % m := by
        rw [ih (a * a % m) (e / 2) hhalf, ← Nat.pow_mod]
      rw [powModAux.eq_2]
      by_cases he0 : e = 0
      · rw [if_pos he0]
        subst he0
        simp
      · rw [if_neg he0]
        dsimp only
        rw [hb]
        have hmodlt : e % 2 < 2 := Nat.mod_lt e (by decide : 0 < 2)
        rcases (by omega : e % 2 = 0 ∨ e % 2 = 1) with hpar | hpar
        · rw [if_pos hpar]
          have hee : e = 2 * (e / 2) := by
            have h := Nat.div_add_mod e 2
            omega
          rw [show a ^ e = a ^ (2 * (e / 2)) from congrArg (fun n => a ^ n) hee]
          have hp : (a * a) ^ (e / 2) = a ^ (2 * (e / 2)) := by
            rw [← Nat.pow_two a, ← Nat.pow_mul a 2 (e / 2)]
          rw [hp]
        · rw [if_neg (by omega)]
          have hee : e = 2 * (e / 2) + 1 := by
            have h := Nat.div_add_mod e 2
            omega
          rw [show a ^ e = a ^ (2 * (e / 2) + 1) from congrArg (fun n => a ^ n) hee, Nat.pow_succ]
          have hp : (a * a) ^ (e / 2) = a ^ (2 * (e / 2)) := by
            rw [← Nat.pow_two a, ← Nat.pow_mul a 2 (e / 2)]
          rw [hp]
          simp

theorem powMod_spec (a e m : Nat) (he : e < 2 ^ 128) :
    powMod a e m = a ^ e % m := powModAux_spec a m 128 e he

theorem prime_mem_of_dvd_list_prod {q : Nat} (hq : q.Prime) :
    forall {L : List Nat}, (forall p, p ∈ L -> p.Prime) -> q ∣ L.prod -> q ∈ L := by
  intro L
  induction L with
  | nil =>
      intro _ hdvd
      exact absurd (Nat.dvd_one.mp hdvd) hq.ne_one
  | cons p ps ih =>
      intro hLp hdvd
      rw [List.prod_cons] at hdvd
      rcases (hq.dvd_mul).mp hdvd with hqp | hqps
      · have hp : p.Prime := hLp p (List.mem_cons_self ..)
        have hpq : p = q := (hp.dvd_iff_eq hq.ne_one).mp hqp
        subst hpq
        exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem p (ih (fun r hr => hLp r (List.mem_cons_of_mem p hr)) hqps)

def lucasCheck (M a : Nat) (L : List Nat) : Bool :=
  decide (powMod a (M - 1) M = 1) &&
    L.all (fun q => decide (powMod a ((M - 1) / q) M ≠ 1))

theorem prime_of_lucasCheck (M a : Nat) (L : List Nat)
    (hM1 : 1 < M) (hMb : M < 2 ^ 128)
    (hLp : forall p, p ∈ L -> p.Prime) (hLprod : M - 1 = L.prod)
    (hchk : lucasCheck M a L = true) : M.Prime := by
  simp only [lucasCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨hpow, hneq⟩ := hchk
  have hexp : M - 1 < 2 ^ 128 := by omega
  have hpowm : a ^ (M - 1) % M = 1 := by
    rw [← powMod_spec a (M - 1) M hexp]
    exact hpow
  refine lucas_primality M (a : ZMod M) ?_ ?_
  · have hcast : ((a ^ (M - 1) : Nat) : ZMod M) = ((1 : Nat) : ZMod M) := by
      exact (ZMod.natCast_eq_natCast_iff' (a ^ (M - 1)) 1 M).mpr (by rw [hpowm, Nat.mod_eq_of_lt hM1])
    simpa [Nat.cast_pow] using hcast
  · intro q hq hqd
    have hmem : q ∈ L := prime_mem_of_dvd_list_prod hq hLp (by rwa [← hLprod])
    have hqne : powMod a ((M - 1) / q) M ≠ 1 := hneq q hmem
    have hexpq : (M - 1) / q < 2 ^ 128 := by
      exact lt_of_le_of_lt (le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)) hMb
    have hspecq : powMod a ((M - 1) / q) M = a ^ ((M - 1) / q) % M := powMod_spec a _ M hexpq
    intro hz
    have hcast : ((a ^ ((M - 1) / q) : Nat) : ZMod M) = ((1 : Nat) : ZMod M) := by
      simpa [Nat.cast_pow] using hz
    have hmod : a ^ ((M - 1) / q) % M = 1 % M :=
      (ZMod.natCast_eq_natCast_iff' (a ^ ((M - 1) / q)) 1 M).mp hcast
    rw [Nat.mod_eq_of_lt hM1] at hmod
    exact hqne (by rw [hspecq, hmod])

def isPrimeOddAux (n d : Nat) : Nat -> Bool
  | 0 => true
  | rem + 1 =>
      if d * d > n then true
      else if n % d = 0 then false
      else isPrimeOddAux n (d + 2) rem

theorem isPrimeOddAux_sound (n : Nat) :
    forall (d rem : Nat), isPrimeOddAux n d rem = true ->
      forall k : Nat, d ≤ k -> k < d + 2 * rem -> k % 2 = d % 2 ->
        k * k ≤ n -> ¬ k ∣ n := by
  intro d rem
  induction rem generalizing d with
  | zero =>
      intro h k hdk hklt
      simp at hklt
      omega
  | succ rem ih =>
      intro h k hdk hklt hpar hksq hdvd
      rw [isPrimeOddAux.eq_2] at h
      by_cases hgt : d * d > n
      · rw [if_pos hgt] at h
        exfalso
        have h1 : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
        omega
      · rw [if_neg hgt] at h
        by_cases hmod : n % d = 0
        · rw [if_pos hmod] at h
          exact absurd h (by decide : (false : Bool) ≠ true)
        · rw [if_neg hmod] at h
          by_cases hkd : k = d
          · have hdn : d ∣ n := by rw [← hkd]; exact hdvd
            exact hmod (Nat.mod_eq_zero_of_dvd hdn)
          · have hk2 : d + 2 ≤ k := by omega
            have hlt2 : k < (d + 2) + 2 * rem := by omega
            have hpar2 : k % 2 = (d + 2) % 2 := by omega
            exact ih (d + 2) h k hk2 hlt2 hpar2 hksq hdvd


def isPrimeOdd (n : Nat) : Bool :=
  decide (2 ≤ n) && decide (n % 2 = 1) && isPrimeOddAux n 3 22000

theorem isPrimeOdd_sound {n : Nat} (hn : n ≤ 1900000000) (h : isPrimeOdd n = true) : n.Prime := by
  simp only [isPrimeOdd, Bool.and_eq_true, decide_eq_true_eq] at h
  have h2 : 2 ≤ n := h.1.1
  have hodd : n % 2 = 1 := h.1.2
  have haux : isPrimeOddAux n 3 22000 = true := h.2
  by_contra hnp
  have hmp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hsq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (n := n) (by omega) hnp
  have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hm2 : n.minFac ≠ 2 := by
    intro hm
    have h2dvd : 2 ∣ n := by rw [← hm]; exact hdvd
    have := Nat.mod_eq_zero_of_dvd h2dvd
    omega
  have hm3 : 3 ≤ n.minFac := by
    have h := hmp.two_le
    omega
  have hmin2 : n.minFac * n.minFac ≤ 1900000000 := le_trans hsq hn
  have hmlt : n.minFac < 3 + 2 * 22000 := by
    by_contra hge
    have hge2 : 44003 ≤ n.minFac := by omega
    have hsq2 : 44003 * 44003 ≤ n.minFac * n.minFac := Nat.mul_le_mul hge2 hge2
    norm_num at hsq2
    omega
  have hpar : n.minFac % 2 = 3 % 2 := by
    rcases hmp.eq_two_or_odd with h2 | h1
    · exact absurd h2 hm2
    · omega
  exact isPrimeOddAux_sound n 3 22000 haux n.minFac hm3 hmlt hpar hsq hdvd

def isPrimeB (n : Nat) : Bool :=
  decide (n = 2) || (decide (n ≤ 1900000000) && isPrimeOdd n)

theorem isPrimeB_sound {n : Nat} (h : isPrimeB n = true) : n.Prime := by
  simp only [isPrimeB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h2 | ⟨hle, hodd⟩
  · subst h2; norm_num
  · exact isPrimeOdd_sound hle hodd

def checkCase (M a : Nat) (L : List Nat) : Bool :=
  decide (M - 1 = L.prod) && L.all isPrimeB && lucasCheck M a L

theorem pr_val (k q : Nat) (hq : q.Prime) (hc : Nat.count Nat.Prime q = k - 1) : pr k = q := by
  unfold pr
  rw [← hc]
  exact Nat.nth_count hq

theorem pr11 : pr 11 = 31 := pr_val 11 31 (by norm_num) (by decide +kernel)
theorem pr12 : pr 12 = 37 := pr_val 12 37 (by norm_num) (by decide +kernel)
theorem pr13 : pr 13 = 41 := pr_val 13 41 (by norm_num) (by decide +kernel)
theorem pr14 : pr 14 = 43 := pr_val 14 43 (by norm_num) (by decide +kernel)
theorem pr15 : pr 15 = 47 := pr_val 15 47 (by norm_num) (by decide +kernel)
theorem pr16 : pr 16 = 53 := pr_val 16 53 (by norm_num) (by decide +kernel)
theorem pr17 : pr 17 = 59 := pr_val 17 59 (by norm_num) (by decide +kernel)
theorem pr18 : pr 18 = 61 := pr_val 18 61 (by norm_num) (by decide +kernel)
theorem pr19 : pr 19 = 67 := pr_val 19 67 (by norm_num) (by decide +kernel)
theorem pr20 : pr 20 = 71 := pr_val 20 71 (by norm_num) (by decide +kernel)

theorem pm11 : primorial 31 = 200560490130 := by decide +kernel
theorem pm12 : primorial 37 = 7420738134810 := by decide +kernel
theorem pm13 : primorial 41 = 304250263527210 := by decide +kernel
theorem pm14 : primorial 43 = 13082761331670030 := by decide +kernel
theorem pm15 : primorial 47 = 614889782588491410 := by decide +kernel
theorem pm16 : primorial 53 = 32589158477190044730 := by decide +kernel
theorem pm17 : primorial 59 = 1922760350154212639070 := by decide +kernel
theorem pm18 : primorial 61 = 117288381359406970983270 := by decide +kernel
theorem pm19 : primorial 67 = 7858321551080267055879090 := by decide +kernel
theorem pm20 : primorial 71 = 557940830126698960967415390 := by decide +kernel

set_option maxRecDepth 100000 in
theorem caseOK11 : checkCase 47131715180549 2 [2, 2, 53, 199, 337, 1231, 2693] = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem caseOK12 : checkCase 4934790859648649 3 [2, 2, 2, 257, 379, 1181, 1399, 3833] = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem caseOK13 : checkCase 502012934819896499 2 [2, 101, 127, 127, 239, 251, 1193, 2153] = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem caseOK14 : checkCase 11238091983904555769 3 [2, 2, 2, 449, 953, 5779, 12479, 45523] = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem caseOK15 : checkCase 1077901788877625441729 3 [2, 2, 2, 2, 2, 2, 53, 2389, 6967, 64439, 296287] = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem caseOK16 : checkCase 68274287009713143709349 2 [2, 2, 61, 389, 1583, 7723, 136379, 431423] = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem caseOK17 : checkCase 290336812873286108499569 3 [2, 2, 2, 2, 563, 11731, 35267, 83003, 938591] = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem caseOK18 : checkCase 49143831789591520841990129 3 [2, 2, 2, 2, 11971, 33349, 73471, 144659, 723893] = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem caseOK19 : checkCase 6954614572706036344452994649 3 [2, 2, 2, 1433, 3323, 13967, 138569, 239263, 394241] = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem caseOK20 : checkCase 176309302320036871665703263239 73 [2, 109, 487, 59473, 75533, 214589, 1722763793] = true := by decide +kernel

end Aux

theorem OMA.solution : OMA.R_oeis_a103784_R1_H2_R1_H2_R1.H1 := by
  intro k hk10 hk20
  interval_cases k
  · refine ⟨235, by norm_num, ?_, ?_⟩
    · rw [Aux.pr11]; norm_num
    · have hN : primorial (pr 11) * 235 - 1 = 47131715180549 := by
        rw [Aux.pr11, Aux.pm11]
      have hc : Aux.checkCase 47131715180549 2 [2, 2, 53, 199, 337, 1231, 2693] = true := Aux.caseOK11
      simp only [Aux.checkCase, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
      obtain ⟨⟨hprod, hall⟩, hchk⟩ := hc
      have hLp : forall p, p ∈ ([2, 2, 53, 199, 337, 1231, 2693] : List Nat) -> p.Prime := fun p hp =>
        Aux.isPrimeB_sound (hall p hp)
      have hprime : (47131715180549 : Nat).Prime :=
        Aux.prime_of_lucasCheck 47131715180549 2 [2, 2, 53, 199, 337, 1231, 2693] (by norm_num) (by norm_num) hLp hprod hchk
      intro q hq _ hqsq hqdvd
      rw [hN] at hqsq hqdvd
      have hqM : q = 47131715180549 := by
        rcases hprime.eq_one_or_self_of_dvd q hqdvd with h1 | hM
        · exact absurd h1 hq.ne_one
        · exact hM
      rw [hqM, pow_two] at hqsq
      have hMpos : 0 < 47131715180549 := by omega
      have hlt : 47131715180549 < 47131715180549 * 47131715180549 := by
        have hmul := Nat.mul_lt_mul_of_pos_left (by omega : 1 < 47131715180549) hMpos
        simpa using hmul
      omega
  · refine ⟨665, by norm_num, ?_, ?_⟩
    · rw [Aux.pr12]; norm_num
    · have hN : primorial (pr 12) * 665 - 1 = 4934790859648649 := by
        rw [Aux.pr12, Aux.pm12]
      have hc : Aux.checkCase 4934790859648649 3 [2, 2, 2, 257, 379, 1181, 1399, 3833] = true := Aux.caseOK12
      simp only [Aux.checkCase, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
      obtain ⟨⟨hprod, hall⟩, hchk⟩ := hc
      have hLp : forall p, p ∈ ([2, 2, 2, 257, 379, 1181, 1399, 3833] : List Nat) -> p.Prime := fun p hp =>
        Aux.isPrimeB_sound (hall p hp)
      have hprime : (4934790859648649 : Nat).Prime :=
        Aux.prime_of_lucasCheck 4934790859648649 3 [2, 2, 2, 257, 379, 1181, 1399, 3833] (by norm_num) (by norm_num) hLp hprod hchk
      intro q hq _ hqsq hqdvd
      rw [hN] at hqsq hqdvd
      have hqM : q = 4934790859648649 := by
        rcases hprime.eq_one_or_self_of_dvd q hqdvd with h1 | hM
        · exact absurd h1 hq.ne_one
        · exact hM
      rw [hqM, pow_two] at hqsq
      have hMpos : 0 < 4934790859648649 := by omega
      have hlt : 4934790859648649 < 4934790859648649 * 4934790859648649 := by
        have hmul := Nat.mul_lt_mul_of_pos_left (by omega : 1 < 4934790859648649) hMpos
        simpa using hmul
      omega
  · refine ⟨1650, by norm_num, ?_, ?_⟩
    · rw [Aux.pr13]; norm_num
    · have hN : primorial (pr 13) * 1650 - 1 = 502012934819896499 := by
        rw [Aux.pr13, Aux.pm13]
      have hc : Aux.checkCase 502012934819896499 2 [2, 101, 127, 127, 239, 251, 1193, 2153] = true := Aux.caseOK13
      simp only [Aux.checkCase, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
      obtain ⟨⟨hprod, hall⟩, hchk⟩ := hc
      have hLp : forall p, p ∈ ([2, 101, 127, 127, 239, 251, 1193, 2153] : List Nat) -> p.Prime := fun p hp =>
        Aux.isPrimeB_sound (hall p hp)
      have hprime : (502012934819896499 : Nat).Prime :=
        Aux.prime_of_lucasCheck 502012934819896499 2 [2, 101, 127, 127, 239, 251, 1193, 2153] (by norm_num) (by norm_num) hLp hprod hchk
      intro q hq _ hqsq hqdvd
      rw [hN] at hqsq hqdvd
      have hqM : q = 502012934819896499 := by
        rcases hprime.eq_one_or_self_of_dvd q hqdvd with h1 | hM
        · exact absurd h1 hq.ne_one
        · exact hM
      rw [hqM, pow_two] at hqsq
      have hMpos : 0 < 502012934819896499 := by omega
      have hlt : 502012934819896499 < 502012934819896499 * 502012934819896499 := by
        have hmul := Nat.mul_lt_mul_of_pos_left (by omega : 1 < 502012934819896499) hMpos
        simpa using hmul
      omega
  · refine ⟨859, by norm_num, ?_, ?_⟩
    · rw [Aux.pr14]; norm_num
    · have hN : primorial (pr 14) * 859 - 1 = 11238091983904555769 := by
        rw [Aux.pr14, Aux.pm14]
      have hc : Aux.checkCase 11238091983904555769 3 [2, 2, 2, 449, 953, 5779, 12479, 45523] = true := Aux.caseOK14
      simp only [Aux.checkCase, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
      obtain ⟨⟨hprod, hall⟩, hchk⟩ := hc
      have hLp : forall p, p ∈ ([2, 2, 2, 449, 953, 5779, 12479, 45523] : List Nat) -> p.Prime := fun p hp =>
        Aux.isPrimeB_sound (hall p hp)
      have hprime : (11238091983904555769 : Nat).Prime :=
        Aux.prime_of_lucasCheck 11238091983904555769 3 [2, 2, 2, 449, 953, 5779, 12479, 45523] (by norm_num) (by norm_num) hLp hprod hchk
      intro q hq _ hqsq hqdvd
      rw [hN] at hqsq hqdvd
      have hqM : q = 11238091983904555769 := by
        rcases hprime.eq_one_or_self_of_dvd q hqdvd with h1 | hM
        · exact absurd h1 hq.ne_one
        · exact hM
      rw [hqM, pow_two] at hqsq
      have hMpos : 0 < 11238091983904555769 := by omega
      have hlt : 11238091983904555769 < 11238091983904555769 * 11238091983904555769 := by
        have hmul := Nat.mul_lt_mul_of_pos_left (by omega : 1 < 11238091983904555769) hMpos
        simpa using hmul
      omega
  · refine ⟨1753, by norm_num, ?_, ?_⟩
    · rw [Aux.pr15]; norm_num
    · have hN : primorial (pr 15) * 1753 - 1 = 1077901788877625441729 := by
        rw [Aux.pr15, Aux.pm15]
      have hc : Aux.checkCase 1077901788877625441729 3 [2, 2, 2, 2, 2, 2, 53, 2389, 6967, 64439, 296287] = true := Aux.caseOK15
      simp only [Aux.checkCase, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
      obtain ⟨⟨hprod, hall⟩, hchk⟩ := hc
      have hLp : forall p, p ∈ ([2, 2, 2, 2, 2, 2, 53, 2389, 6967, 64439, 296287] : List Nat) -> p.Prime := fun p hp =>
        Aux.isPrimeB_sound (hall p hp)
      have hprime : (1077901788877625441729 : Nat).Prime :=
        Aux.prime_of_lucasCheck 1077901788877625441729 3 [2, 2, 2, 2, 2, 2, 53, 2389, 6967, 64439, 296287] (by norm_num) (by norm_num) hLp hprod hchk
      intro q hq _ hqsq hqdvd
      rw [hN] at hqsq hqdvd
      have hqM : q = 1077901788877625441729 := by
        rcases hprime.eq_one_or_self_of_dvd q hqdvd with h1 | hM
        · exact absurd h1 hq.ne_one
        · exact hM
      rw [hqM, pow_two] at hqsq
      have hMpos : 0 < 1077901788877625441729 := by omega
      have hlt : 1077901788877625441729 < 1077901788877625441729 * 1077901788877625441729 := by
        have hmul := Nat.mul_lt_mul_of_pos_left (by omega : 1 < 1077901788877625441729) hMpos
        simpa using hmul
      omega
  · refine ⟨2095, by norm_num, ?_, ?_⟩
    · rw [Aux.pr16]; norm_num
    · have hN : primorial (pr 16) * 2095 - 1 = 68274287009713143709349 := by
        rw [Aux.pr16, Aux.pm16]
      have hc : Aux.checkCase 68274287009713143709349 2 [2, 2, 61, 389, 1583, 7723, 136379, 431423] = true := Aux.caseOK16
      simp only [Aux.checkCase, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
      obtain ⟨⟨hprod, hall⟩, hchk⟩ := hc
      have hLp : forall p, p ∈ ([2, 2, 61, 389, 1583, 7723, 136379, 431423] : List Nat) -> p.Prime := fun p hp =>
        Aux.isPrimeB_sound (hall p hp)
      have hprime : (68274287009713143709349 : Nat).Prime :=
        Aux.prime_of_lucasCheck 68274287009713143709349 2 [2, 2, 61, 389, 1583, 7723, 136379, 431423] (by norm_num) (by norm_num) hLp hprod hchk
      intro q hq _ hqsq hqdvd
      rw [hN] at hqsq hqdvd
      have hqM : q = 68274287009713143709349 := by
        rcases hprime.eq_one_or_self_of_dvd q hqdvd with h1 | hM
        · exact absurd h1 hq.ne_one
        · exact hM
      rw [hqM, pow_two] at hqsq
      have hMpos : 0 < 68274287009713143709349 := by omega
      have hlt : 68274287009713143709349 < 68274287009713143709349 * 68274287009713143709349 := by
        have hmul := Nat.mul_lt_mul_of_pos_left (by omega : 1 < 68274287009713143709349) hMpos
        simpa using hmul
      omega
  · refine ⟨151, by norm_num, ?_, ?_⟩
    · rw [Aux.pr17]; norm_num
    · have hN : primorial (pr 17) * 151 - 1 = 290336812873286108499569 := by
        rw [Aux.pr17, Aux.pm17]
      have hc : Aux.checkCase 290336812873286108499569 3 [2, 2, 2, 2, 563, 11731, 35267, 83003, 938591] = true := Aux.caseOK17
      simp only [Aux.checkCase, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
      obtain ⟨⟨hprod, hall⟩, hchk⟩ := hc
      have hLp : forall p, p ∈ ([2, 2, 2, 2, 563, 11731, 35267, 83003, 938591] : List Nat) -> p.Prime := fun p hp =>
        Aux.isPrimeB_sound (hall p hp)
      have hprime : (290336812873286108499569 : Nat).Prime :=
        Aux.prime_of_lucasCheck 290336812873286108499569 3 [2, 2, 2, 2, 563, 11731, 35267, 83003, 938591] (by norm_num) (by norm_num) hLp hprod hchk
      intro q hq _ hqsq hqdvd
      rw [hN] at hqsq hqdvd
      have hqM : q = 290336812873286108499569 := by
        rcases hprime.eq_one_or_self_of_dvd q hqdvd with h1 | hM
        · exact absurd h1 hq.ne_one
        · exact hM
      rw [hqM, pow_two] at hqsq
      have hMpos : 0 < 290336812873286108499569 := by omega
      have hlt : 290336812873286108499569 < 290336812873286108499569 * 290336812873286108499569 := by
        have hmul := Nat.mul_lt_mul_of_pos_left (by omega : 1 < 290336812873286108499569) hMpos
        simpa using hmul
      omega
  · refine ⟨419, by norm_num, ?_, ?_⟩
    · rw [Aux.pr18]; norm_num
    · have hN : primorial (pr 18) * 419 - 1 = 49143831789591520841990129 := by
        rw [Aux.pr18, Aux.pm18]
      have hc : Aux.checkCase 49143831789591520841990129 3 [2, 2, 2, 2, 11971, 33349, 73471, 144659, 723893] = true := Aux.caseOK18
      simp only [Aux.checkCase, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
      obtain ⟨⟨hprod, hall⟩, hchk⟩ := hc
      have hLp : forall p, p ∈ ([2, 2, 2, 2, 11971, 33349, 73471, 144659, 723893] : List Nat) -> p.Prime := fun p hp =>
        Aux.isPrimeB_sound (hall p hp)
      have hprime : (49143831789591520841990129 : Nat).Prime :=
        Aux.prime_of_lucasCheck 49143831789591520841990129 3 [2, 2, 2, 2, 11971, 33349, 73471, 144659, 723893] (by norm_num) (by norm_num) hLp hprod hchk
      intro q hq _ hqsq hqdvd
      rw [hN] at hqsq hqdvd
      have hqM : q = 49143831789591520841990129 := by
        rcases hprime.eq_one_or_self_of_dvd q hqdvd with h1 | hM
        · exact absurd h1 hq.ne_one
        · exact hM
      rw [hqM, pow_two] at hqsq
      have hMpos : 0 < 49143831789591520841990129 := by omega
      have hlt : 49143831789591520841990129 < 49143831789591520841990129 * 49143831789591520841990129 := by
        have hmul := Nat.mul_lt_mul_of_pos_left (by omega : 1 < 49143831789591520841990129) hMpos
        simpa using hmul
      omega
  · refine ⟨885, by norm_num, ?_, ?_⟩
    · rw [Aux.pr19]; norm_num
    · have hN : primorial (pr 19) * 885 - 1 = 6954614572706036344452994649 := by
        rw [Aux.pr19, Aux.pm19]
      have hc : Aux.checkCase 6954614572706036344452994649 3 [2, 2, 2, 1433, 3323, 13967, 138569, 239263, 394241] = true := Aux.caseOK19
      simp only [Aux.checkCase, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
      obtain ⟨⟨hprod, hall⟩, hchk⟩ := hc
      have hLp : forall p, p ∈ ([2, 2, 2, 1433, 3323, 13967, 138569, 239263, 394241] : List Nat) -> p.Prime := fun p hp =>
        Aux.isPrimeB_sound (hall p hp)
      have hprime : (6954614572706036344452994649 : Nat).Prime :=
        Aux.prime_of_lucasCheck 6954614572706036344452994649 3 [2, 2, 2, 1433, 3323, 13967, 138569, 239263, 394241] (by norm_num) (by norm_num) hLp hprod hchk
      intro q hq _ hqsq hqdvd
      rw [hN] at hqsq hqdvd
      have hqM : q = 6954614572706036344452994649 := by
        rcases hprime.eq_one_or_self_of_dvd q hqdvd with h1 | hM
        · exact absurd h1 hq.ne_one
        · exact hM
      rw [hqM, pow_two] at hqsq
      have hMpos : 0 < 6954614572706036344452994649 := by omega
      have hlt : 6954614572706036344452994649 < 6954614572706036344452994649 * 6954614572706036344452994649 := by
        have hmul := Nat.mul_lt_mul_of_pos_left (by omega : 1 < 6954614572706036344452994649) hMpos
        simpa using hmul
      omega
  · refine ⟨316, by norm_num, ?_, ?_⟩
    · rw [Aux.pr20]; norm_num
    · have hN : primorial (pr 20) * 316 - 1 = 176309302320036871665703263239 := by
        rw [Aux.pr20, Aux.pm20]
      have hc : Aux.checkCase 176309302320036871665703263239 73 [2, 109, 487, 59473, 75533, 214589, 1722763793] = true := Aux.caseOK20
      simp only [Aux.checkCase, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
      obtain ⟨⟨hprod, hall⟩, hchk⟩ := hc
      have hLp : forall p, p ∈ ([2, 109, 487, 59473, 75533, 214589, 1722763793] : List Nat) -> p.Prime := fun p hp =>
        Aux.isPrimeB_sound (hall p hp)
      have hprime : (176309302320036871665703263239 : Nat).Prime :=
        Aux.prime_of_lucasCheck 176309302320036871665703263239 73 [2, 109, 487, 59473, 75533, 214589, 1722763793] (by norm_num) (by norm_num) hLp hprod hchk
      intro q hq _ hqsq hqdvd
      rw [hN] at hqsq hqdvd
      have hqM : q = 176309302320036871665703263239 := by
        rcases hprime.eq_one_or_self_of_dvd q hqdvd with h1 | hM
        · exact absurd h1 hq.ne_one
        · exact hM
      rw [hqM, pow_two] at hqsq
      have hMpos : 0 < 176309302320036871665703263239 := by omega
      have hlt : 176309302320036871665703263239 < 176309302320036871665703263239 * 176309302320036871665703263239 := by
        have hmul := Nat.mul_lt_mul_of_pos_left (by omega : 1 < 176309302320036871665703263239) hMpos
        simpa using hmul
      omega

