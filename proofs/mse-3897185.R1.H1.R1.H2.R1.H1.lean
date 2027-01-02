import OMAReductions.R_mse_3897185_R1_H1_R1_H2_R1

-- Parts of this file are adapted from proofs/mse-3897185.R1.H1.R1.H1.lean
-- by @chrisneeley: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mse-3897185.R1.H1.R1.H1.lean

/-!
For the 101 multiples of 3 in (304, 608], namely n = 306, 309, ..., 606,
a witness table gives either a small divisor d of (n - 1)^n + n or a base-2
Fermat witness 2^(X-1) mod X != 1 for X = (n - 1)^n + n. Hence X is not prime;
the congruence hypotheses are not needed.
-/

namespace Mse3897185H1Proof

private def powModAux : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, e, m => if e == 0 then some (1 % m) else none
  | fuel + 1, b, e, m =>
    if e == 0 then some (1 % m)
    else
      match powModAux fuel (b * b % m) (e / 2) m with
      | none => none
      | some half => some (if e % 2 == 1 then half * b % m else half)

private lemma powModAux_sound : ∀ (fuel b e m r : ℕ),
    powModAux fuel b e m = some r → r = b ^ e % m
  | 0, b, e, m, r, h => by
    simp only [powModAux, beq_iff_eq] at h
    split_ifs at h with he
    subst he; simp only [Option.some.injEq] at h; rw [← h, pow_zero]
  | fuel + 1, b, e, m, r, h => by
    simp only [powModAux, beq_iff_eq] at h
    by_cases he : e = 0
    · simp only [he, ↓reduceIte, Option.some.injEq] at h
      rw [← h, he, pow_zero]
    · simp only [he, ↓reduceIte] at h
      cases hrec : powModAux fuel (b * b % m) (e / 2) m with
      | none => rw [hrec] at h; simp at h
      | some half =>
        rw [hrec] at h
        simp only [Option.some.injEq] at h
        have ih := powModAux_sound fuel (b * b % m) (e / 2) m half hrec
        rw [← h]
        split_ifs with hodd
        · rw [ih]
          have he2 : e = 2 * (e / 2) + 1 := by omega
          conv_rhs => rw [he2, pow_add, pow_one, pow_mul, sq]
          simp [Nat.mul_mod, Nat.pow_mod]
        · rw [ih]
          have he2 : e = 2 * (e / 2) := by omega
          conv_rhs => rw [he2, pow_mul, sq]
          rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]

private lemma not_prime_of_dvd_lt {X d : ℕ} (hd1 : 1 < d) (hdX : d < X) (hdvd : d ∣ X) :
    ¬ Nat.Prime X := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

private lemma not_prime_of_fermat2 {X : ℕ} (hX : 2 < X) (h : 2 ^ (X - 1) % X ≠ 1) :
    ¬ Nat.Prime X := by
  intro hp
  have : Fact (Nat.Prime X) := ⟨hp⟩
  have h2ne : ((2 : ℕ) : ZMod X) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have hle : X ≤ 2 := Nat.le_of_dvd (by decide) h0
    omega
  have hflt : ((2 : ℕ) : ZMod X) ^ (X - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  rw [← Nat.cast_pow] at hflt
  have hmod : 2 ^ (X - 1) % X = 1 % X :=
    (ZMod.natCast_eq_natCast_iff' (2 ^ (X - 1)) 1 X).mp (by simpa using hflt)
  rw [Nat.mod_eq_of_lt (by omega : 1 < X)] at hmod
  exact h hmod

private def checkFermat (n : ℕ) : Bool :=
  if decide (2 < (n - 1) ^ n + n) then
    match powModAux 6000 2 ((n - 1) ^ n + n - 1) ((n - 1) ^ n + n) with
    | some r => r != 1
    | none => false
  else false

private def checkDiv (n d : ℕ) : Bool :=
  if decide (1 < d) && decide (d < (n - 1) ^ 6 + n) then
    match powModAux 12 (n - 1) n d with
    | some r => (r + n) % d == 0
    | none => false
  else false

private def checkOne (n d : ℕ) : Bool :=
  if d == 0 then checkFermat n else checkDiv n d

private lemma checkFermat_sound {n : ℕ} (h : checkFermat n = true) :
    ¬ Nat.Prime ((n - 1) ^ n + n) := by
  unfold checkFermat at h
  split_ifs at h with hlt2
  cases hpm : powModAux 6000 2 ((n - 1) ^ n + n - 1) ((n - 1) ^ n + n) with
  | none => rw [hpm] at h; simp at h
  | some r =>
    rw [hpm] at h
    simp only [bne_iff_ne, ne_eq] at h
    have hr := powModAux_sound _ _ _ _ _ hpm
    rw [hr] at h
    exact not_prime_of_fermat2 (by simpa using hlt2) h

private lemma checkDiv_sound {n d : ℕ} (hn : 6 ≤ n) (h : checkDiv n d = true) :
    ¬ Nat.Prime ((n - 1) ^ n + n) := by
  unfold checkDiv at h
  split_ifs at h with hlt2
  cases hpm : powModAux 12 (n - 1) n d with
  | none => rw [hpm] at h; simp at h
  | some r =>
    rw [hpm] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt2
    simp only [beq_iff_eq] at h
    have hr := powModAux_sound _ _ _ _ _ hpm
    rw [hr] at h
    have hpow : (n - 1) ^ 6 ≤ (n - 1) ^ n := Nat.pow_le_pow_right (by omega) hn
    have hlt : d < (n - 1) ^ n + n := by omega
    have hdvd : d ∣ (n - 1) ^ n + n := by
      rw [Nat.dvd_iff_mod_eq_zero]
      rwa [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at h
    exact not_prime_of_dvd_lt hlt2.1 hlt hdvd

private lemma checkOne_sound {n d : ℕ} (hn : 6 ≤ n) (h : checkOne n d = true) :
    ¬ Nat.Prime ((n - 1) ^ n + n) := by
  unfold checkOne at h
  split_ifs at h
  · exact checkFermat_sound h
  · exact checkDiv_sound hn h

private def checkFrom : ℕ → List ℕ → Bool
  | _, [] => true
  | n, d :: ds => checkOne n d && checkFrom (n + 3) ds

private lemma checkFrom_sound (n : ℕ) (ds : List ℕ) (hn : 6 ≤ n) (h : checkFrom n ds = true) :
    ∀ k < ds.length, ¬ Nat.Prime (((n + 3 * k) - 1) ^ (n + 3 * k) + (n + 3 * k)) := by
  induction ds generalizing n with
  | nil => intro k hk; simp at hk
  | cons d ds ih =>
    simp only [checkFrom, Bool.and_eq_true] at h
    intro k hk
    cases k with
    | zero =>
      simpa using checkOne_sound hn h.1
    | succ k' =>
      have hk' : k' < ds.length := by simpa using hk
      have hres := ih (n + 3) (by omega) h.2 k' hk'
      have heq : n + 3 + 3 * k' = n + 3 * (k' + 1) := by omega
      rwa [heq] at hres
private def wit : List ℕ := [23, 47, 29, 307, 617, 137, 5, 101, 331, 5, 11, 31, 7, 134191, 11, 131, 713291867, 761, 19, 17, 367, 2897916336677, 157, 203630005519, 379, 17, 5, 2699, 349, 5, 53, 67, 80703484074523, 809, 101, 13, 43, 17, 421, 587, 7, 19, 433, 307, 97, 881, 5, 2604703, 11, 5, 79, 0, 463, 23, 7, 29, 349, 109, 13, 71, 487, 977, 4951549, 14369, 499, 11, 5, 37, 7, 5, 18043, 0, 47, 1049, 23, 19, 947, 11, 17, 0, 547, 1097, 7, 0, 171763, 157, 5, 13, 97, 5, 577, 0, 41, 173, 193, 79, 7, 1193, 367, 0, 251]

private lemma lenWit : wit.length = 101 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000 in
private lemma chkWit : checkFrom 306 wit = true := by decide

end Mse3897185H1Proof

theorem OMA.solution : OMA.R_mse_3897185_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi hmod _ _ _ _ _
  have hn6 : 6 ≤ n := by omega
  have hn306 : 306 ≤ n := by omega
  have hn606 : n ≤ 606 := by omega
  have hk : (n - 306) / 3 < Mse3897185H1Proof.wit.length := by
    rw [Mse3897185H1Proof.lenWit]
    omega
  have hres := Mse3897185H1Proof.checkFrom_sound 306 Mse3897185H1Proof.wit
    (by omega) Mse3897185H1Proof.chkWit ((n - 306) / 3) hk
  have heq : 306 + 3 * ((n - 306) / 3) = n := by omega
  rwa [heq] at hres
