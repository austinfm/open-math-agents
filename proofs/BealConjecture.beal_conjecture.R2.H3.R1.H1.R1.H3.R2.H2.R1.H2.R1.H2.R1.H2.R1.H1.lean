import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H3_R2_H2_R1_H2_R1_H2_R1_H2_R1

/-!
For S = 2^t we have d < S because d + p*a^2 = S and p*a^2 > 0, hence
d^p <= (S-1)^p. Since t >= 5 and p >= 17, S >= 32 and S^(p-1) >= 32^16 > 2400^2 >= u^2.
The inequality (S-1)^p + S^(p-1) <= S^p follows from (S-1)^q <= S^q.
Thus u^2 + d^p < S^p = 2^(p*t).
-/

namespace Aux

lemma aux_pow_sub_add (S q : ℕ) (hS : 2 ≤ S) :
    (S - 1) ^ (q + 1) + S ^ q ≤ S ^ (q + 1) := by
  have hq : (S - 1) ^ q ≤ S ^ q := Nat.pow_le_pow_left (by omega) q
  have hS' : (S - 1) + 1 = S := by omega
  calc
    (S - 1) ^ (q + 1) + S ^ q
        = (S - 1) * (S - 1) ^ q + S ^ q := by rw [pow_succ']
    _ ≤ (S - 1) * S ^ q + S ^ q := by
          exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hq) _
    _ = ((S - 1) + 1) * S ^ q := by rw [Nat.add_mul, one_mul]
    _ = S * S ^ q := by rw [hS']
    _ = S ^ (q + 1) := by rw [pow_succ']

lemma aux_key (S p : ℕ) (hS : 2 ≤ S) (hp : 1 ≤ p) :
    (S - 1) ^ p + S ^ (p - 1) ≤ S ^ p := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  simpa using aux_pow_sub_add S q hS

end Aux

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H3_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro u d p t a z hu1 hu2 huodd hd8 hd7 hcop hp hpd hp8 ht5 htodd ha hz haodd hzodd hac hzc
    hdeq hueq h3 h5 h11 h13 h19 h29 hsq hmod24 hmod16
  have hpa : 0 < p * a ^ 2 := Nat.mul_pos (by omega) (Nat.pow_pos ha)
  have hd_lt : d < 2 ^ t := by omega
  have hd_le : d ≤ 2 ^ t - 1 := by omega
  have hS2 : 2 ≤ 2 ^ t := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hp1 : 1 ≤ p := by omega
  have hkey := Aux.aux_key (2 ^ t) p hS2 hp1
  have hdp : d ^ p ≤ (2 ^ t - 1) ^ p := Nat.pow_le_pow_left hd_le p
  have hu2 : u ^ 2 ≤ 2400 ^ 2 := by
    exact Nat.pow_le_pow_left (by omega) 2
  have hbig : 2400 ^ 2 < (2 ^ t) ^ (p - 1) := by
    have ht5 : 5 ≤ t := by omega
    have hS32 : 32 ≤ 2 ^ t := by
      calc
        32 = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht5
    have hp16 : 16 ≤ p - 1 := by omega
    have hpos : 0 < 2 ^ t := Nat.pow_pos (by norm_num)
    have hle : 32 ^ 16 ≤ (2 ^ t) ^ (p - 1) := by
      calc
        32 ^ 16 ≤ (2 ^ t) ^ 16 := Nat.pow_le_pow_left hS32 16
        _ ≤ (2 ^ t) ^ (p - 1) := Nat.pow_le_pow_right hpos hp16
    have : 2400 ^ 2 < 32 ^ 16 := by norm_num
    omega
  have hsum : u ^ 2 + d ^ p ≤ 2400 ^ 2 + (2 ^ t - 1) ^ p :=
    Nat.add_le_add hu2 hdp
  have hsum_lt : u ^ 2 + d ^ p < (2 ^ t - 1) ^ p + (2 ^ t) ^ (p - 1) := by
    have h' : 2400 ^ 2 + (2 ^ t - 1) ^ p < (2 ^ t) ^ (p - 1) + (2 ^ t - 1) ^ p :=
      Nat.add_lt_add_right hbig _
    omega
  have hfin : (2 ^ t - 1) ^ p + (2 ^ t) ^ (p - 1) ≤ (2 ^ t) ^ p := hkey
  have hpow : (2 ^ t) ^ p = 2 ^ (p * t) := by
    rw [← pow_mul, Nat.mul_comm t p]
  have hlt : u ^ 2 + d ^ p < 2 ^ (p * t) := by omega
  omega
