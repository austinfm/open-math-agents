import OMAReductions.R_oeis_a284672_R1_H2_R1_H1_R1_H2_R1

/-!
For every even k with 11000 < k <= 22000, the last 110 decimal digits of 7^k
contain all ten digits.  Starting from 7^11002 modulo 10^110, a scan multiplies
by 49 through the 5500 even exponents up to 22000 and records the decimal digit
set of every residue in a ten-bit mask, using 20-digit chunks with early stop;
one kernel check verifies that every mask is 1023.  Membership of a digit in a
decimal suffix lifts to the full expansion of 7^k.
-/

namespace Aux

private def M : ℕ := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private lemma Mpos : 0 < M := by norm_num [M]
private lemma Meq : M = 10 ^ 110 := by norm_num [M]

private def B : ℕ := 100000000000000000000

private lemma Beq : B = 10 ^ 20 := by norm_num [B]
private lemma Bpos : 0 < B := by norm_num [B]

private lemma digits_suffix (n k d : ℕ) (hd : d ∈ Nat.digits 10 (n % 10 ^ k)) :
    d ∈ Nat.digits 10 n := by
  induction k generalizing n with
  | zero => simp [Nat.mod_one, Nat.digits_zero] at hd
  | succ k ih =>
    by_cases hz : n % 10 ^ (k + 1) = 0
    · simp [hz] at hd
    have hn : n ≠ 0 := by
      intro h
      exact hz (by simp [h])
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hz, List.mem_cons] at hd
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn, List.mem_cons]
    rcases hd with hd | hd
    · left
      rwa [Nat.mod_mod_of_dvd _ (dvd_pow_self 10 (by omega))] at hd
    · right
      have he : n % 10 ^ (k + 1) / 10 = (n / 10) % 10 ^ k := by
        rw [pow_succ', Nat.mod_mul_right_div_self]
      rw [he] at hd
      exact ih _ hd

private lemma digits_div_mem (x s d : ℕ)
    (h : d ∈ Nat.digits 10 (x / 10 ^ s)) : d ∈ Nat.digits 10 x := by
  induction s generalizing x with
  | zero => simpa using h
  | succ s ih =>
    have h' : d ∈ Nat.digits 10 ((x / 10) / 10 ^ s) := by
      rwa [Nat.div_div_eq_div_mul, ← pow_succ']
    have h1 := ih (x := x / 10) h'
    by_cases hx : x = 0
    · subst x
      simp at h1
    · rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hx]
      exact List.mem_cons_of_mem _ h1

private def dmSmallAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, m => m
  | f + 1, n, m =>
      if m = 1023 then 1023
      else if n = 0 then m
      else dmSmallAux f (n / 10) (m ||| 2 ^ (n % 10))

private def dmSmall (n : ℕ) : ℕ := dmSmallAux 20 n 0

private lemma dmSmallAux_bit : ∀ (f n m d : ℕ), d < 10 →
    Nat.testBit (dmSmallAux f n m) d = true →
    d ∈ Nat.digits 10 n ∨ Nat.testBit m d = true := by
  intro f
  induction f with
  | zero => intro n m d hd h; exact Or.inr h
  | succ f ih =>
    intro n m d hd h
    by_cases hm : m = 1023
    · have ht : Nat.testBit (1023 : ℕ) d = true := by simpa [dmSmallAux, hm] using h
      right
      rw [hm]
      exact ht
    · by_cases hn : n = 0
      · have h' : Nat.testBit m d = true := by simpa [dmSmallAux, hm, hn] using h
        exact Or.inr h'
      · have h' : Nat.testBit (dmSmallAux f (n / 10) (m ||| 2 ^ (n % 10))) d = true := by
          simpa [dmSmallAux, hm, hn] using h
        rcases ih (n / 10) (m ||| 2 ^ (n % 10)) d hd h' with hN | hM
        · left
          rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn]
          exact List.mem_cons_of_mem _ hN
        · rw [Nat.testBit_lor] at hM
          rcases Bool.or_eq_true_iff.mp hM with hmold | hbit
          · exact Or.inr hmold
          · left
            rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn]
            have hb := hbit
            rw [Nat.testBit_two_pow] at hb
            have hdeq : d = n % 10 := (of_decide_eq_true hb).symm
            simp [hdeq]

private lemma dmSmall_bit {n d : ℕ} (hd : d < 10)
    (h : Nat.testBit (dmSmall n) d = true) : d ∈ Nat.digits 10 n := by
  have hres := dmSmallAux_bit 20 n 0 d hd (by simpa [dmSmall] using h)
  rcases hres with hN | hm
  · exact hN
  · simp at hm

private def dmAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, m => m
  | f + 1, y, m =>
      if m = 1023 then 1023
      else if y = 0 then m
      else dmAux f (y / B) (m ||| dmSmall (y % B))

private def dm (x : ℕ) : ℕ := dmAux 6 x 0

private lemma dmAux_bit : ∀ (f y m d : ℕ), d < 10 →
    Nat.testBit (dmAux f y m) d = true →
    d ∈ Nat.digits 10 y ∨ Nat.testBit m d = true := by
  intro f
  induction f with
  | zero => intro y m d hd h; exact Or.inr h
  | succ f ih =>
    intro y m d hd h
    by_cases hm : m = 1023
    · have ht : Nat.testBit (1023 : ℕ) d = true := by simpa [dmAux, hm] using h
      right
      rw [hm]
      exact ht
    · by_cases hy : y = 0
      · have h' : Nat.testBit m d = true := by simpa [dmAux, hm, hy] using h
        exact Or.inr h'
      · have h' : Nat.testBit (dmAux f (y / B) (m ||| dmSmall (y % B))) d = true := by
          simpa [dmAux, hm, hy] using h
        rcases ih (y / B) (m ||| dmSmall (y % B)) d hd h' with hN | hM
        · left
          have hN' : d ∈ Nat.digits 10 (y / 10 ^ 20) := by
            simpa [Beq] using hN
          exact digits_div_mem y 20 d hN'
        · rw [Nat.testBit_lor] at hM
          rcases Bool.or_eq_true_iff.mp hM with hmold | hsmall
          · exact Or.inr hmold
          · left
            have hdig : d ∈ Nat.digits 10 (y % B) := dmSmall_bit hd hsmall
            have hdig' : d ∈ Nat.digits 10 (y % 10 ^ 20) := by simpa [Beq] using hdig
            exact digits_suffix y 20 d hdig'

private def hasAll (n : ℕ) : Bool := decide (dm n = 1023)

private lemma digits_of_hasAll {n : ℕ} (h : hasAll n = true) :
    ∀ d < 10, d ∈ Nat.digits 10 n := by
  intro d hd
  have hdm : dm n = 1023 := of_decide_eq_true h
  have hbit : Nat.testBit (dm n) d = true := by
    rw [hdm, show (1023 : ℕ) = 2 ^ 10 - 1 by norm_num, Nat.testBit_two_pow_sub_one]
    simp [hd]
  have hres := dmAux_bit 6 n 0 d hd (by simpa [dm] using hbit)
  rcases hres with hN | hm
  · exact hN
  · simp at hm

private def scan : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, x => hasAll x && scan n (x * 49 % M)

private lemma scan_true {n x : ℕ} (hx : x < M) (h : scan n x = true) :
    ∀ i < n, hasAll ((x * 49 ^ i) % M) = true := by
  induction n generalizing x with
  | zero => intro i hi; omega
  | succ n ih =>
    simp only [scan, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    intro i hi
    cases i with
    | zero => simpa [Nat.mod_eq_of_lt hx] using h1
    | succ j =>
      have hj : j < n := by omega
      have hx' : x * 49 % M < M := Nat.mod_lt _ Mpos
      have hstep := ih hx' h2 j hj
      have heq : ((x * 49 % M) * 49 ^ j) % M = (x * 49 ^ (j + 1)) % M := by
        rw [Nat.mod_mul_mod, mul_assoc, ← pow_succ']
      rwa [heq] at hstep

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem scan_ok : scan 5500 (7 ^ 11002 % M) = true := by
  decide +kernel

end Aux

theorem OMA.solution : OMA.R_oeis_a284672_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro k hlo hle he _
  obtain ⟨r, hr⟩ := he
  let i := r - 5501
  have hi : i < 5500 := by omega
  have hk : k = 11002 + 2 * i := by omega
  have hres := Aux.scan_true (n := 5500) (x := 7 ^ 11002 % Aux.M)
    (Nat.mod_lt _ Aux.Mpos) Aux.scan_ok i hi
  have heq : ((7 ^ 11002 % Aux.M) * 49 ^ i) % Aux.M = 7 ^ k % Aux.M := by
    rw [Nat.mod_mul_mod]
    rw [show (49 : ℕ) = 7 ^ 2 by norm_num, ← pow_mul, ← pow_add, hk]
  rw [heq] at hres
  intro d hd
  have hd' := Aux.digits_of_hasAll hres d hd
  have h110 : 7 ^ k % Aux.M = 7 ^ k % 10 ^ 110 := by rw [Aux.Meq]
  rw [h110] at hd'
  exact Aux.digits_suffix (7 ^ k) 110 d hd'

