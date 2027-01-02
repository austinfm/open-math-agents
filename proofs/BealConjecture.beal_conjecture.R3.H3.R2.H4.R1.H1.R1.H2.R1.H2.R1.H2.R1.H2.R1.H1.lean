import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
The bounds 1200 < u <= 2400 and v < u force 1202 <= u+v < 4800, so
u + v = s^5 gives s = 5 and hence u + v = 3125, v = 3125 - u, and
1563 <= u <= 2400. If the quotient equalled t^5, then
u^7 + v^7 = 3125 * t^5. For every u in this range some modulus among
131, 181, 11, 31 separates (u^7 + (3125-u)^7) from all residues
3125 * x^5 modulo that modulus, as verified by kernel computation.
This contradicts the equality reduced modulo that modulus.
-/

namespace Aux

def t5_131 : List ℕ :=
  [0, 1, 18, 19, 24, 32, 39, 45, 47, 51, 52, 60, 62, 63, 68, 69, 71, 79, 80,
   84, 86, 92, 99, 107, 112, 113, 130]

def t5_181 : List ℕ :=
  [0, 1, 7, 17, 19, 26, 32, 39, 43, 48, 49, 61, 62, 65, 72, 73, 80, 88, 89, 92,
   93, 101, 108, 109, 116, 119, 120, 132, 133, 138, 142, 149, 155, 162, 164,
   174, 180]

def t5_11 : List ℕ := [0, 1, 10]

def t5_31 : List ℕ := [0, 1, 5, 6, 25, 26, 30]

def rmod (p u : ℕ) : ℕ := (u ^ 7 + (3125 - u) ^ 7) % p

def notIn (r : ℕ) (l : List ℕ) : Bool := l.all (fun q => decide (r ≠ q))

def okU (u : ℕ) : Bool :=
  notIn (rmod 131 u) t5_131 ||
  notIn (rmod 181 u) t5_181 ||
  notIn (rmod 11 u) t5_11 ||
  notIn (rmod 31 u) t5_31

lemma cover131 :
    (List.range 131).all (fun x => decide ((3125 * x ^ 5) % 131 ∈ t5_131)) = true := by
  decide +kernel

lemma cover181 :
    (List.range 181).all (fun x => decide ((3125 * x ^ 5) % 181 ∈ t5_181)) = true := by
  decide +kernel

lemma cover11 :
    (List.range 11).all (fun x => decide ((3125 * x ^ 5) % 11 ∈ t5_11)) = true := by
  decide +kernel

lemma cover31 :
    (List.range 31).all (fun x => decide ((3125 * x ^ 5) % 31 ∈ t5_31)) = true := by
  decide +kernel

lemma check :
    ((List.range 838).map (fun i => 1563 + i)).all okU = true := by
  decide +kernel

lemma notIn_spec {r : ℕ} {l : List ℕ} (h : notIn r l = true) : r ∉ l := by
  unfold notIn at h
  intro hm
  have h2 := List.all_eq_true.mp h r hm
  exact (of_decide_eq_true h2) rfl

lemma in_t5 {p : ℕ} (hp : 0 < p) {L : List ℕ} {t : ℕ}
    (hcover : (List.range p).all
      (fun x => decide ((3125 * x ^ 5) % p ∈ L)) = true) :
    (3125 * t ^ 5) % p ∈ L := by
  have hx : t % p < p := Nat.mod_lt t hp
  have hm := List.all_eq_true.mp hcover (t % p) (List.mem_range.mpr hx)
  have hmem : (3125 * (t % p) ^ 5) % p ∈ L := of_decide_eq_true hm
  have hmod : (3125 * t ^ 5) % p = (3125 * (t % p) ^ 5) % p := by
    have h1 : t ≡ t % p [MOD p] := (Nat.mod_modEq t p).symm
    have h2 : 3125 * t ^ 5 ≡ 3125 * (t % p) ^ 5 [MOD p] :=
      Nat.ModEq.mul_left 3125 (Nat.ModEq.pow 5 h1)
    simpa only [Nat.ModEq] using h2
  rwa [hmod]

lemma no_res {p : ℕ} (hp : 0 < p) {L : List ℕ}
    (hcover : (List.range p).all
      (fun x => decide ((3125 * x ^ 5) % p ∈ L)) = true)
    {u v t : ℕ} (hv : v = 3125 - u)
    (heqUV : u ^ 7 + v ^ 7 = 3125 * t ^ 5)
    (hnot : notIn (rmod p u) L = true) : False := by
  have hmem_not : rmod p u ∉ L := notIn_spec hnot
  apply hmem_not
  have hm : (3125 * t ^ 5) % p ∈ L := in_t5 hp hcover
  have hr : rmod p u = (u ^ 7 + v ^ 7) % p := by
    unfold rmod
    rw [← hv]
  rw [hr, heqUV]
  exact hm

end Aux

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro u v s t hu1 hu2 hv0 hvu hcop h7uv h7s h7t hsum0 hs3 ht337 ht14 ht2
    hcopus hcvss hcst hq ht6 hs30 heq h2s h3s hquot
  have hsumlo : 1202 ≤ u + v := by omega
  have hsumhi : u + v < 4800 := by omega
  have hsge : 5 ≤ s := by
    by_contra h
    have hs4 : s ≤ 4 := by omega
    have hp : s ^ 5 ≤ 4 ^ 5 := Nat.pow_le_pow_left hs4 5
    norm_num at hp
    omega
  have hsle : s ≤ 5 := by
    by_contra h
    have hs6 : 6 ≤ s := by omega
    have hp : 6 ^ 5 ≤ s ^ 5 := Nat.pow_le_pow_left hs6 5
    norm_num at hp
    omega
  have hs5 : s = 5 := by omega
  subst hs5
  norm_num at hsum0
  have hv_eq : v = 3125 - u := by omega
  have hdvd : u + v ∣ u ^ 7 + v ^ 7 :=
    Odd.nat_add_dvd_pow_add_pow (n := 7) (h := by norm_num) (x := u) (y := v)
  have hmul := Nat.div_mul_cancel hdvd
  have heqUV : u ^ 7 + v ^ 7 = 3125 * t ^ 5 := by
    calc u ^ 7 + v ^ 7 = (u ^ 7 + v ^ 7) / (u + v) * (u + v) := hmul.symm
      _ = t ^ 5 * (u + v) := by rw [hquot]
      _ = t ^ 5 * 3125 := by rw [hsum0]
      _ = 3125 * t ^ 5 := by rw [Nat.mul_comm]
  have hu_mem : u ∈ (List.range 838).map (fun i => 1563 + i) := by
    rw [List.mem_map]
    exact ⟨u - 1563, by simp only [List.mem_range]; omega, by omega⟩
  have hok := List.all_eq_true.mp Aux.check u hu_mem
  unfold Aux.okU at hok
  simp only [Bool.or_eq_true] at hok
  rcases hok with (((h131 | h181) | h11) | h31)
  · exact Aux.no_res (by norm_num) Aux.cover131 hv_eq heqUV h131
  · exact Aux.no_res (by norm_num) Aux.cover181 hv_eq heqUV h181
  · exact Aux.no_res (by norm_num) Aux.cover11 hv_eq heqUV h11
  · exact Aux.no_res (by norm_num) Aux.cover31 hv_eq heqUV h31
