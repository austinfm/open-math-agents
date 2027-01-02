import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
For odd `u` with `1200 < u ≤ 2400`, machine computation checks the 600
possible odd values: none having at least three prime factors of odd
multiplicity satisfies `φ(u+6) = φ(u) + 12`. The odd-exponent filter
condition on the factorization yields at least three such prime factors
in `primeFactorsList`, so the hypotheses are contradictory.
-/

namespace Aux

def oddLen (n : ℕ) : ℕ :=
  ((n.primeFactorsList.filter fun q => n.primeFactorsList.count q % 2 == 1)).length

def ok (n : ℕ) : Bool :=
  if 3 ≤ oddLen n then (n + 6).totient != n.totient + 12 else true

end Aux

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem allA : (List.range 100).all (fun i => Aux.ok (2 * i + 1201)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem allB : (List.range 100).all (fun i => Aux.ok (2 * i + 1401)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem allC : (List.range 100).all (fun i => Aux.ok (2 * i + 1601)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem allD : (List.range 100).all (fun i => Aux.ok (2 * i + 1801)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem allE : (List.range 100).all (fun i => Aux.ok (2 * i + 2001)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
private theorem allF : (List.range 100).all (fun i => Aux.ok (2 * i + 2201)) = true := by
  decide +kernel

private lemma ok_of_all (base u : ℕ)
    (hall : (List.range 100).all (fun i => Aux.ok (2 * i + base)) = true)
    (hlo : base ≤ u) (hhi : u < base + 200) (hodd : Odd u) (hbaseodd : Odd base) :
    Aux.ok u = true := by
  let i : ℕ := (u - base) / 2
  have himem : i ∈ List.range 100 := by
    rw [List.mem_range]
    have := Nat.odd_iff.mp hodd
    dsimp [i]
    omega
  have h := (List.all_eq_true.mp hall) i himem
  have he : 2 * i + base = u := by
    have hu := Nat.odd_iff.mp hodd
    have hb := Nat.odd_iff.mp hbaseodd
    dsimp [i]
    omega
  simpa [he] using h

theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro u r s j d hlo hhi odd _ _ _ _ _ _ _ _ heq ht _ hcard
  have hP : ∀ q, Odd (u.factorization q) ↔ u.primeFactorsList.count q % 2 = 1 := by
    intro q
    rw [Nat.primeFactorsList_count_eq, Nat.odd_iff]
  have hcard2 : 3 ≤ (u.primeFactorsList.toFinset.filter
      fun q => u.primeFactorsList.count q % 2 = 1).card := by
    have hf : (u.primeFactors.filter fun q => Odd (u.factorization q))
        = (u.primeFactorsList.toFinset.filter
            fun q => u.primeFactorsList.count q % 2 = 1) := by
      rw [Nat.toFinset_factors]
      exact Finset.filter_congr fun q _ => hP q
    rw [← hf]
    exact hcard
  have hfilter : ((u.primeFactorsList.filter
      fun q => u.primeFactorsList.count q % 2 == 1).toFinset)
      = (u.primeFactorsList.toFinset.filter
          fun q => u.primeFactorsList.count q % 2 = 1) := by
    rw [List.toFinset_filter]
    congr 1
    funext q
    simp [beq_iff_eq]
  have hlen : 3 ≤ Aux.oddLen u := by
    dsimp [Aux.oddLen]
    have hcard3 : 3 ≤ ((u.primeFactorsList.filter
        fun q => u.primeFactorsList.count q % 2 == 1).toFinset).card := by
      rw [hfilter]
      exact hcard2
    have hle := List.toFinset_card_le (l := u.primeFactorsList.filter
      fun q => u.primeFactorsList.count q % 2 == 1)
    omega
  obtain ⟨kp, hkp⟩ := odd
  have hok : Aux.ok u = true := by
    by_cases h1 : u ≤ 1399
    · exact ok_of_all 1201 u allA (by omega) (by omega) ⟨kp, hkp⟩ ⟨600, by norm_num⟩
    · by_cases h2 : u ≤ 1599
      · exact ok_of_all 1401 u allB (by omega) (by omega) ⟨kp, hkp⟩ ⟨700, by norm_num⟩
      · by_cases h3 : u ≤ 1799
        · exact ok_of_all 1601 u allC (by omega) (by omega) ⟨kp, hkp⟩ ⟨800, by norm_num⟩
        · by_cases h4 : u ≤ 1999
          · exact ok_of_all 1801 u allD (by omega) (by omega) ⟨kp, hkp⟩ ⟨900, by norm_num⟩
          · by_cases h5 : u ≤ 2199
            · exact ok_of_all 2001 u allE (by omega) (by omega) ⟨kp, hkp⟩ ⟨1000, by norm_num⟩
            · exact ok_of_all 2201 u allF (by omega) (by omega) ⟨kp, hkp⟩ ⟨1100, by norm_num⟩
  unfold Aux.ok at hok
  rw [if_pos hlen] at hok
  have hne : (u + 6).totient ≠ u.totient + 12 := by
    simpa using hok
  exact hne ht
