import OMAReductions.R_OeisA232616_conjecture_3_R1_H1_R2_H1_R1_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1

/-!
Nothing meets the hypotheses for 1200 < x ≤ 2400: z² - t² = x^n splits as
a·b = x with 50 ≤ a < b (a kernel sieve over 3 ≤ a ≤ 49, b-a < 48, 3 ≤ t ≤ 19
rules out the rest), so 2550 ≤ a·b = x.  Adapted, with the bound 1200 replaced by
2400, from the published proof of the sibling step
OeisA232616.conjecture_3.R1.H1.R2.H1.R1.H1.R2.H1.R1.H2.R1.H2.R1.H1 (no author line in that source).
-/
namespace SquareFactorGap

private lemma complementary {A B g C D : ℕ} (hB : 0 < B) (hg : g ∣ B)
    (hp : A * B = C * D) (hd : B / g ∣ D) : C ∣ g * A := by
  obtain ⟨k, hk⟩ := hd
  refine ⟨k, Nat.eq_of_mul_eq_mul_left hB ?_⟩
  calc
    B * (g * A) = (A * B) * g := by ring
    _ = C * (B / g * k) * g := by rw [hp, hk]
    _ = g * (B / g) * (C * k) := by ring
    _ = B * (C * k) := by rw [Nat.mul_div_cancel' hg]

private lemma split_pair {A B x n : ℕ} (ha : 0 < A) (hb : 0 < B)
    (hp : A * B = x ^ n) :
    ∃ a b : ℕ, a * b = x ∧ a ^ n ∣ (B - A) * A ∧ b ^ n ∣ (B - A) * B := by
  let g := A.gcd B
  have hg : 0 < g := Nat.gcd_pos_of_pos_left B ha
  have ga : g ∣ A := Nat.gcd_dvd_left _ _
  have gb : g ∣ B := Nat.gcd_dvd_right _ _
  have gd : g ∣ B - A := Nat.dvd_sub gb ga
  let a := (A / g).gcd x
  let b := x / a
  have he : a * b = x := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hp' : A * B = a ^ n * b ^ n := by rw [← mul_pow, he, hp]
  have hau : A / g ∣ x ^ n := hp ▸ dvd_mul_of_dvd_left (Nat.div_dvd_of_dvd ga) B
  have hbv : B / g ∣ x ^ n := hp ▸ dvd_mul_of_dvd_right (Nat.div_dvd_of_dvd gb) A
  have hua : A / g ∣ a ^ n := by
    have h : gcd (A / g) (x ^ n) ∣ gcd (A / g) x ^ n := gcd_pow_right_dvd_pow_gcd
    rw [gcd_eq_nat_gcd, gcd_eq_nat_gcd, Nat.gcd_eq_left_iff_dvd.mpr hau] at h
    exact h
  have hvb : B / g ∣ b ^ n := by
    have huv : (A / g).Coprime (B / g) := Nat.coprime_div_gcd_div_gcd hg
    have hva : (B / g).Coprime a := huv.symm.coprime_dvd_right (Nat.gcd_dvd_left _ _)
    apply (hva.pow_right n).dvd_of_dvd_mul_left
    rw [← mul_pow, he]
    exact hbv
  refine ⟨a, b, he, (complementary hb gb hp' hvb).trans (Nat.mul_dvd_mul gd (dvd_refl _)), ?_⟩
  have hp'' : B * A = b ^ n * a ^ n := by rw [mul_comm B, hp', mul_comm]
  exact (complementary ha ga hp'' hua).trans (Nat.mul_dvd_mul gd (dvd_refl _))

/-- The two coefficients are complementary divisors of the square of the gap. -/
private lemma coefficients {x z n t : ℕ} (hx : 0 < x) (ht : n = t ^ 2)
    (hs : ¬ IsSquare x) (he : x ^ n + n = z ^ 2) :
    ∃ a b p q : ℕ, a * b = x ∧ a < b ∧ p * q = 4 * n ∧
      (b ^ n * q = a ^ n * p + 4 * n ∨ a ^ n * p = b ^ n * q + 4 * n) := by
  have hxp : 0 < x ^ n := pow_pos hx _
  have htz : t < z := by
    by_contra! hn
    have := Nat.pow_le_pow_left hn 2
    omega
  let A := z - t
  let B := z + t
  have hA : 0 < A := by dsimp [A]; omega
  have hB : 0 < B := by dsimp [B]; omega
  have hgap : B - A = 2 * t := by dsimp [A, B]; omega
  have hsum : A + t = z := by dsimp [A]; omega
  have hBA : B = A + 2 * t := by dsimp [A, B]; omega
  have hp : A * B = x ^ n := by
    rw [hBA]
    rw [← hsum] at he
    nlinarith only [he, ht]
  obtain ⟨a, b, hab, ⟨p, hpA⟩, ⟨q, hqB⟩⟩ := split_pair hA hB hp
  rw [hgap] at hpA hqB
  have hd : b ^ n * q = a ^ n * p + 4 * n := by
    rw [← hqB, ← hpA, hBA, ht]
    ring
  have hprod : p * q = 4 * n := by
    apply Nat.eq_of_mul_eq_mul_left hxp
    calc
      x ^ n * (p * q) = a ^ n * p * (b ^ n * q) := by rw [← hab, mul_pow]; ring
      _ = A * B * (4 * n) := by rw [← hpA, ← hqB, ht]; ring
      _ = x ^ n * (4 * n) := by rw [hp]
  rcases lt_trichotomy a b with h | h | h
  · exact ⟨a, b, p, q, hab, h, hprod, Or.inl hd⟩
  · exact (hs ⟨a, by rw [← hab, h]⟩).elim
  · exact ⟨b, a, q, p, (mul_comm _ _).trans hab, h, (mul_comm _ _).trans hprod, Or.inr hd⟩

private lemma growth {d e : ℕ} (hde : d ≤ e)
    (h0 : 8 * e * d ^ e < (d + 1) ^ e) (n : ℕ) (hn : e ≤ n) :
    8 * n * d ^ n < (d + 1) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => exact h0
  | succ n hn ih =>
    rw [pow_succ, pow_succ]
    calc
      8 * (n + 1) * (d ^ n * d) = 8 * ((n + 1) * d) * d ^ n := by ring
      _ ≤ 8 * (n * (d + 1)) * d ^ n := by
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul_left
        nlinarith
      _ = 8 * n * d ^ n * (d + 1) := by ring
      _ < (d + 1) ^ n * (d + 1) := Nat.mul_lt_mul_of_pos_right ih (by omega)

private lemma too_far {a b n d : ℕ} (ha : 0 < a) (hab : a < b) (had : a ≤ d)
    (h : b ^ n ≤ 8 * n * a ^ n) (hpow : 8 * n * d ^ n < (d + 1) ^ n) : False := by
  have hcomp : (d + 1) * a ≤ b * d := by nlinarith
  have hpos : 0 < a ^ n := pow_pos ha _
  apply (Nat.not_lt_of_le (Nat.pow_le_pow_left hcomp n))
  rw [mul_pow, mul_pow]
  calc
    b ^ n * d ^ n ≤ 8 * n * a ^ n * d ^ n := Nat.mul_le_mul_right _ h
    _ = 8 * n * d ^ n * a ^ n := by ring
    _ < (d + 1) ^ n * a ^ n := Nat.mul_lt_mul_of_pos_right hpow hpos

private lemma window {a b n : ℕ} (hab : a < b) (hx : 6 < a * b)
    (hn : 9 ≤ n) (h : b ^ n ≤ 8 * n * a ^ n) (ha : a ≤ 49) :
    3 ≤ a ∧ b < 2 * a ∧ n < 400 := by
  have ha0 : 0 < a := Nat.pos_of_ne_zero (by intro he; rw [he, zero_mul] at hx; omega)
  have hb : b < 2 * a := by
    have h2 := growth (d := 1) (e := 9) (by decide) (by decide) n hn
    rw [one_pow, mul_one, show (1 : ℕ) + 1 = 2 by decide] at h2
    by_contra! hge
    have hle := (Nat.pow_le_pow_left hge n).trans h
    rw [mul_pow] at hle
    exact Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right h2 (pow_pos ha0 n)) hle
  refine ⟨?_, hb, ?_⟩
  · by_contra! hl
    have := Nat.mul_le_mul (show a ≤ 2 by omega) (show b ≤ 3 by omega)
    omega
  · by_contra! hl
    exact too_far ha0 hab ha h (growth (d := 49) (e := 400)
      (by decide) (by decide +kernel) n hl)

-- The box uses a = 3..49, b = a + 1 + j with j < 48, and t = 3,5,...,19.
set_option maxHeartbeats 4000000 in
private theorem sieve : ∀ i : Fin 47, ∀ j : Fin 48, ∀ k : Fin 9,
    let a := i.val + 3
    let b := a + 1 + j.val
    let n := (2 * k.val + 3) ^ 2
    let s := 4 * n * a ^ n % b ^ n
    (4 * n) ^ 2 < s ∧ s + (4 * n) ^ 2 < b ^ n := by
  decide +kernel

/-- If Bq = Ap ± c and pq = c, then cA is within c² of Bq². -/
private lemma remainder_gap {A B p q c : ℕ} (hc : 0 < c) (hpq : p * q = c)
    (h : B * q = A * p + c ∨ A * p = B * q + c)
    (lo : c ^ 2 < c * A % B) (hi : c * A % B + c ^ 2 < B) : False := by
  have hq : q ≤ c := Nat.le_of_dvd hc ⟨p, hpq.symm.trans (mul_comm _ _)⟩
  have he : c * q ≤ c ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left c hq
  have hlt : c * q < B := by omega
  rcases h with h | h
  · have eq : c * A + c * q = B * (q * q) := by
      calc
        c * A + c * q = (A * p + c) * q := by rw [← hpq]; ring
        _ = B * (q * q) := by rw [← h, mul_assoc]
    have hm := congrArg (fun k => k % B) eq
    change (c * A + c * q) % B = B * (q * q) % B at hm
    rw [Nat.mul_mod_right, Nat.add_mod, Nat.mod_eq_of_lt hlt,
      Nat.mod_eq_of_lt (show c * A % B + c * q < B by omega)] at hm
    omega
  · have eq : c * A = c * q + q * q * B := by
      calc
        c * A = (A * p) * q := by rw [← hpq]; ring
        _ = c * q + q * q * B := by rw [h]; ring
    rw [eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt] at lo
    omega

private lemma exclude {a b p q n t : ℕ} (hab : a < b) (hx : 6 < a * b)
    (hn : 1 < n) (ho : ¬ 2 ∣ n) (ht : n = t ^ 2) (hpq : p * q = 4 * n)
    (hd : b ^ n * q = a ^ n * p + 4 * n ∨ a ^ n * p = b ^ n * q + 4 * n) :
    50 ≤ a := by
  have htodd : t % 2 = 1 := by
    by_contra! he
    have h2 : 2 ∣ t := Nat.dvd_of_mod_eq_zero (by omega)
    apply ho
    rw [ht, sq]
    exact dvd_mul_of_dvd_left h2 t
  have ht3 : 3 ≤ t := by
    by_contra! hh
    have he := Nat.pow_le_pow_left (show t ≤ 1 by omega) 2
    omega
  have hn9 : 9 ≤ n := by rw [ht]; exact Nat.pow_le_pow_left ht3 2
  have ha : 0 < a := Nat.pos_of_ne_zero (by intro he; rw [he, zero_mul] at hx; omega)
  have hq : 0 < q := Nat.pos_of_ne_zero (by intro he; rw [he, mul_zero] at hpq; omega)
  have hp : p ≤ 4 * n := Nat.le_of_dvd (by omega) ⟨q, hpq.symm⟩
  have hbound : b ^ n ≤ 8 * n * a ^ n := by
    calc
      b ^ n ≤ b ^ n * q := Nat.le_mul_of_pos_right _ hq
      _ ≤ a ^ n * p + 4 * n := by omega
      _ ≤ a ^ n * (4 * n) + a ^ n * (4 * n) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hp) (Nat.le_mul_of_pos_left _ (pow_pos ha _))
      _ = 8 * n * a ^ n := by ring
  by_contra! hsmall
  obtain ⟨ha3, hb, hn4⟩ := window hab hx hn9 hbound (by omega)
  have ht19 : t ≤ 19 := by
    by_contra! h20
    have hle := Nat.pow_le_pow_left (show 20 ≤ t by omega) 2
    omega
  let i : Fin 47 := ⟨a - 3, by omega⟩
  let j : Fin 48 := ⟨b - (a + 1), by omega⟩
  let k : Fin 9 := ⟨(t - 3) / 2, by omega⟩
  have hs := sieve i j k
  dsimp only at hs
  rw [show i.val + 3 = a by dsimp [i]; omega,
    show a + 1 + j.val = b by dsimp [j]; omega,
    show 2 * k.val + 3 = t by dsimp [k]; omega, ← ht] at hs
  exact remainder_gap (by omega) hpq hd hs.1 hs.2

/-- For any nonsquare base greater than six, a solution with an odd square
exponent would force a factorization with both factors at least fifty. -/
private lemma large_factors {x z n t : ℕ} (hx : 6 < x) (hn : 1 < n)
    (ho : ¬ 2 ∣ n) (hs : ¬ IsSquare x) (ht : n = t ^ 2) (he : x ^ n + n = z ^ 2) :
    ∃ a b : ℕ, a * b = x ∧ 50 ≤ a ∧ a < b := by
  obtain ⟨a, b, p, q, hab, hlt, hpq, hd⟩ := coefficients (by omega) ht hs he
  exact ⟨a, b, hab, exclude hlt (hab.symm ▸ hx) hn ho ht hpq hd, hlt⟩

end SquareFactorGap

theorem OMA.solution : OMA.R_OeisA232616_conjecture_3_R1_H1_R2_H1_R1_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro x z n t hlo hhi _ _ hn ho _ _ hs _ _ ht _ _ _ he
  obtain ⟨a, b, hab, ha, hlt⟩ := SquareFactorGap.large_factors (by omega) hn ho hs ht he
  have hmin := Nat.mul_le_mul ha (show 51 ≤ b by omega)
  omega
