import OMAReductions.R_OeisA238568_conjecture_3_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
Split 4276 ≤ x ≤ 8550 into five chunks; in each, a list of primes with consecutive
gaps at most K (30, 30, 32, 30, 34) puts a prime within K of every x. Primality is
proved by norm_num; the gap and endpoint checks use kernel evaluation, and log x is
bounded via log 2, log 3, log 5 at 4608, 5120, 6144, 8192 and 9216.
-/

namespace Aux

def nextIn : List ℕ → ℕ → ℕ
  | [], _ => 0
  | p :: ps, x => if x < p then p else nextIn ps x

lemma nextIn_mem : ∀ (P : List ℕ) (x : ℕ), nextIn P x ≠ 0 → nextIn P x ∈ P
  | [], x, h => by simp [nextIn] at h
  | p :: ps, x, h => by
      by_cases hx : x < p
      · simp [nextIn, hx]
      · have h' : nextIn ps x ≠ 0 := by simpa [nextIn, hx] using h
        have hm := nextIn_mem ps x h'
        have hgoal : nextIn (p :: ps) x ∈ p :: ps := by
          simpa [nextIn, hx] using List.mem_cons_of_mem p hm
        exact hgoal

lemma nextIn_gt {P : List ℕ} {x : ℕ} (hex : ∃ p ∈ P, x < p) :
    x < nextIn P x := by
  induction P with
  | nil =>
      obtain ⟨p, hp, _⟩ := hex
      simp at hp
  | cons p ps ih =>
      by_cases hx : x < p
      · simpa [nextIn, hx] using hx
      · have hex' : ∃ q ∈ ps, x < q := by
          obtain ⟨q, hq, hxq⟩ := hex
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · omega
          · exact ⟨q, hq, hxq⟩
        have hgt := ih hex'
        simpa [nextIn, hx] using hgt

def firstP : List ℕ → ℕ
  | [] => 0
  | p :: _ => p

def lastP : List ℕ → ℕ
  | [] => 0
  | [p] => p
  | _ :: ps => lastP ps

lemma lastP_mem : ∀ (P : List ℕ), P ≠ [] → lastP P ∈ P
  | [], h => (h rfl).elim
  | [p], _ => by simp [lastP]
  | p :: q :: rest, _ => by
      have hmem := lastP_mem (q :: rest) (by simp)
      simpa [lastP] using List.mem_cons_of_mem p hmem

def gapsOK (K : ℕ) : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (b ≤ a + K) && gapsOK K (b :: rest)

lemma gapsOK_tail {K a b : ℕ} {rest : List ℕ}
    (h : gapsOK K (a :: b :: rest) = true) :
    b ≤ a + K ∧ gapsOK K (b :: rest) = true := by
  unfold gapsOK at h
  rw [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1, h.2⟩

lemma nextIn_le_of_gaps {K x : ℕ} : ∀ {P : List ℕ},
    gapsOK K P = true →
    (P = [] ∨ firstP P ≤ x + K) →
    (∃ p ∈ P, x < p) →
    nextIn P x ≤ x + K := by
  intro P
  induction P with
  | nil =>
      intro hg hf hex
      obtain ⟨p, hp, _⟩ := hex
      simp at hp
  | cons p ps ih =>
      intro hg hf hex
      by_cases hx : x < p
      · have hp_le : p ≤ x + K := by
          rcases hf with h0 | hle
          · simp at h0
          · simpa [firstP] using hle
        simpa [nextIn, hx] using hp_le
      · have hpx : p ≤ x := by omega
        have hg' : gapsOK K ps = true := by
          cases ps with
          | nil => rfl
          | cons b rest => exact (gapsOK_tail hg).2
        have hf' : ps = [] ∨ firstP ps ≤ x + K := by
          cases ps with
          | nil => exact Or.inl rfl
          | cons b rest =>
              have hgap := gapsOK_tail hg
              have hb : b ≤ p + K := hgap.1
              exact Or.inr (by
                have : firstP (b :: rest) = b := rfl
                omega)
        have hex' : ∃ q ∈ ps, x < q := by
          obtain ⟨q, hq, hxq⟩ := hex
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · omega
          · exact ⟨q, hq, hxq⟩
        have hrec := ih hg' hf' hex'
        simpa [nextIn, hx] using hrec

lemma prime_of_mem_all {P : List ℕ} {q : ℕ}
    (hP : ∀ p ∈ P, p.Prime)
    (hq : q ∈ P) : q.Prime := hP q hq

lemma prime_of_cert {P : List ℕ} {lo hi K x : ℕ}
    (hP : ∀ p ∈ P, p.Prime)
    (hgap : gapsOK K P = true)
    (hfirst : firstP P ≤ lo + K)
    (hlast : hi < lastP P)
    (hlo : lo ≤ x) (hhi : x ≤ hi) :
    ∃ q, x < q ∧ q ≤ x + K ∧ q.Prime := by
  have hne : P ≠ [] := by
    intro h
    subst h
    simp [lastP] at hlast
  have hmemlast : lastP P ∈ P := lastP_mem P hne
  have hex : ∃ p ∈ P, x < p := ⟨lastP P, hmemlast, by omega⟩
  have hgt := nextIn_gt hex
  have hmemq : nextIn P x ∈ P := nextIn_mem P x (by omega)
  have hfirst' : P = [] ∨ firstP P ≤ x + K := by
    refine Or.inr ?_
    omega
  have hle := nextIn_le_of_gaps hgap hfirst' hex
  exact ⟨nextIn P x, hgt, hle, prime_of_mem_all hP hmemq⟩

lemma log_le_of_le {x m : ℕ} (hx : 0 < x) (hxm : x ≤ m) :
    Real.log (x : Real) ≤ Real.log (m : Real) := by
  exact Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast hxm)

lemma chunk_of_bound {x K : ℕ} {L : Real} (hx1 : 1 < x)
    (hKpos : 0 < (K : Real)) (hLpos : 0 < L)
    (hnum : 2 * (K : Real) * L ^ 2 ≤ (x : Real))
    (hlog : Real.log (x : Real) ≤ L)
    (hprime : ∃ q, x < q ∧ q ≤ x + K ∧ q.Prime) :
    ∃ q : ℕ, q.Prime ∧ x < q ∧
      (q : Real) ≤ (x : Real) * (1 + 1 / (2 * Real.log (x : Real) ^ 2)) := by
  obtain ⟨q, hxq, hqK, hpq⟩ := hprime
  have hlogpos : 0 < Real.log (x : Real) := Real.log_pos (by exact_mod_cast hx1)
  have hsq : (Real.log (x : Real)) ^ 2 ≤ L ^ 2 :=
    pow_le_pow_left₀ hlogpos.le hlog 2
  have hKle : (K : Real) ≤ (x : Real) / (2 * Real.log (x : Real) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [hnum, hsq, hKpos]
  have hqle : (q : Real) ≤ (x : Real) + (K : Real) := by exact_mod_cast hqK
  refine ⟨q, hpq, hxq, ?_⟩
  calc (q : Real) ≤ (x : Real) + (K : Real) := hqle
    _ ≤ (x : Real) + (x : Real) / (2 * Real.log (x : Real) ^ 2) := by linarith
    _ = (x : Real) * (1 + 1 / (2 * Real.log (x : Real) ^ 2)) := by ring


def PA : List ℕ := [4297, 4327, 4357, 4373, 4397, 4423, 4451, 4481, 4507, 4523, 4549, 4567, 4597, 4621]
lemma pA : ∀ p ∈ PA, p.Prime := by
  intro p hp
  simp only [PA, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num
lemma gapA : gapsOK 30 PA = true := by
  decide +kernel
lemma endA : firstP PA ≤ 4276 + 30 ∧ 4608 < lastP PA := by
  decide +kernel
def PB : List ℕ := [4639, 4663, 4691, 4721, 4751, 4759, 4789, 4817, 4831, 4861, 4889, 4919, 4943, 4973, 5003, 5023, 5051, 5081, 5107, 5119, 5147]
lemma pB : ∀ p ∈ PB, p.Prime := by
  intro p hp
  simp only [PB, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num
lemma gapB : gapsOK 30 PB = true := by
  decide +kernel
lemma endB : firstP PB ≤ 4609 + 30 ∧ 5120 < lastP PB := by
  decide +kernel
def PC : List ℕ := [5153, 5179, 5209, 5237, 5261, 5281, 5309, 5333, 5351, 5381, 5413, 5443, 5471, 5503, 5531, 5563, 5591, 5623, 5653, 5683, 5711, 5743, 5749, 5779, 5807, 5839, 5869, 5897, 5927, 5953, 5981, 6011, 6043, 6073, 6101, 6133, 6151]
lemma pC : ∀ p ∈ PC, p.Prime := by
  intro p hp
  simp only [PC, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num
lemma gapC : gapsOK 32 PC = true := by
  decide +kernel
lemma endC : firstP PC ≤ 5121 + 32 ∧ 6144 < lastP PC := by
  decide +kernel
def PD : List ℕ := [6173, 6203, 6229, 6257, 6287, 6317, 6343, 6373, 6397, 6427, 6451, 6481, 6491, 6521, 6551, 6581, 6607, 6637, 6661, 6691, 6719, 6737, 6763, 6793, 6823, 6841, 6871, 6899, 6917, 6947, 6977, 7001, 7027, 7057, 7079, 7109, 7129, 7159, 7187, 7213, 7243, 7253, 7283, 7309, 7333, 7351, 7369, 7393, 7417, 7433, 7459, 7489, 7517, 7547, 7577, 7607, 7621, 7649, 7673, 7703, 7727, 7757, 7759, 7789, 7817, 7841, 7867, 7883, 7907, 7937, 7963, 7993, 8017, 8039, 8069, 8093, 8123, 8147, 8171, 8191, 8209]
lemma pD : ∀ p ∈ PD, p.Prime := by
  intro p hp
  simp only [PD, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num
lemma gapD : gapsOK 30 PD = true := by
  decide +kernel
lemma endD : firstP PD ≤ 6145 + 30 ∧ 8192 < lastP PD := by
  decide +kernel
def PE : List ℕ := [8221, 8243, 8273, 8297, 8329, 8363, 8389, 8423, 8447, 8467, 8501, 8527, 8543, 8563]
lemma pE : ∀ p ∈ PE, p.Prime := by
  intro p hp
  simp only [PE, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num
lemma gapE : gapsOK 34 PE = true := by
  decide +kernel
lemma endE : firstP PE ≤ 8193 + 34 ∧ 8550 < lastP PE := by
  decide +kernel

end Aux

open Aux in
theorem OMA.solution :
    OMA.R_OeisA238568_conjecture_3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro x hx1 hx2
  have hx4276 : 4276 ≤ x := by omega
  by_cases hA : x ≤ 4608
  · have hlog : Real.log (x : Real) ≤ 8.436 := by
      refine le_trans (log_le_of_le (m := 4608) (by omega) hA) ?_
      have hm : ((4608 : ℕ) : Real) = 3 ^ 2 * 2 ^ 9 := by norm_num
      rw [hm, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
      nlinarith [Real.log_three_lt_d9, Real.log_two_lt_d9]
    have hprime := prime_of_cert (P := PA) (lo := 4276) (hi := 4608) (K := 30) (x := x)
      pA gapA endA.1 endA.2 hx4276 hA
    have hnum : 2 * (30 : Real) * (8.436 : Real) ^ 2 ≤ (x : Real) := by
      have hxr : (4276 : Real) ≤ x := by exact_mod_cast hx4276
      nlinarith
    exact chunk_of_bound (by omega) (by norm_num) (by norm_num) hnum hlog hprime
  · by_cases hB : x ≤ 5120
    · have hlog : Real.log (x : Real) ≤ 8.541 := by
        refine le_trans (log_le_of_le (m := 5120) (by omega) hB) ?_
        have hm : ((5120 : ℕ) : Real) = 5 * 2 ^ 10 := by norm_num
        rw [hm, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
        nlinarith [Real.log_five_lt_d9, Real.log_two_lt_d9]
      have hprime := prime_of_cert (P := PB) (lo := 4609) (hi := 5120) (K := 30) (x := x)
        pB gapB endB.1 endB.2 (by omega) hB
      have hnum : 2 * (30 : Real) * (8.541 : Real) ^ 2 ≤ (x : Real) := by
        have hxr : (4609 : Real) ≤ x := by exact_mod_cast (show 4609 ≤ x by omega)
        nlinarith
      exact chunk_of_bound (by omega) (by norm_num) (by norm_num) hnum hlog hprime
    · by_cases hC : x ≤ 6144
      · have hlog : Real.log (x : Real) ≤ 8.724 := by
          refine le_trans (log_le_of_le (m := 6144) (by omega) hC) ?_
          have hm : ((6144 : ℕ) : Real) = 3 * 2 ^ 11 := by norm_num
          rw [hm, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
          nlinarith [Real.log_three_lt_d9, Real.log_two_lt_d9]
        have hprime := prime_of_cert (P := PC) (lo := 5121) (hi := 6144) (K := 32) (x := x)
          pC gapC endC.1 endC.2 (by omega) hC
        have hnum : 2 * (32 : Real) * (8.724 : Real) ^ 2 ≤ (x : Real) := by
          have hxr : (5121 : Real) ≤ x := by exact_mod_cast (show 5121 ≤ x by omega)
          nlinarith
        exact chunk_of_bound (by omega) (by norm_num) (by norm_num) hnum hlog hprime
      · by_cases hD : x ≤ 8192
        · have hlog : Real.log (x : Real) ≤ 9.011 := by
            refine le_trans (log_le_of_le (m := 8192) (by omega) hD) ?_
            have hm : ((8192 : ℕ) : Real) = 2 ^ 13 := by norm_num
            rw [hm, Real.log_pow]
            nlinarith [Real.log_two_lt_d9]
          have hprime := prime_of_cert (P := PD) (lo := 6145) (hi := 8192) (K := 30) (x := x)
            pD gapD endD.1 endD.2 (by omega) hD
          have hnum : 2 * (30 : Real) * (9.011 : Real) ^ 2 ≤ (x : Real) := by
            have hxr : (6145 : Real) ≤ x := by exact_mod_cast (show 6145 ≤ x by omega)
            nlinarith
          exact chunk_of_bound (by omega) (by norm_num) (by norm_num) hnum hlog hprime
        · have hlog : Real.log (x : Real) ≤ 9.129 := by
            refine le_trans (log_le_of_le (m := 9216) (by omega) (by omega)) ?_
            have hm : ((9216 : ℕ) : Real) = 3 ^ 2 * 2 ^ 10 := by norm_num
            rw [hm, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
            nlinarith [Real.log_three_lt_d9, Real.log_two_lt_d9]
          have hprime := prime_of_cert (P := PE) (lo := 8193) (hi := 8550) (K := 34) (x := x)
            pE gapE endE.1 endE.2 (by omega) (by omega)
          have hnum : 2 * (34 : Real) * (9.129 : Real) ^ 2 ≤ (x : Real) := by
            have hxr : (8193 : Real) ≤ x := by exact_mod_cast (show 8193 ≤ x by omega)
            nlinarith
          exact chunk_of_bound (by omega) (by norm_num) (by norm_num) hnum hlog hprime
