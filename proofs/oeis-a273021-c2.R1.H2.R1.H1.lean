import OMAReductions.R_oeis_a273021_c2_R1_H2_R1
import Mathlib
-- Parts of this file are adapted from reductions/oeis-a273021-c2.R1.lean
-- by @huynd2210: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a273021-c2.R1.lean

/-!
Every prime factor r of N = m / 2 is 3 or 1 mod 3. Factoring out primes one by one and using
that each prime p = 1 mod 3 is represented by x^2 + x*y + y^2 (via a cube root of unity modulo p
and pigeonhole) gives N = a^2 + 3*b^2. Converting to w^2 + w*z + z^2 with 0 < w, z and w != z,
the tuples (0, w+z, z, w) with t = z and (0, w+z, w, z) with t = w are two distinct witnesses.
-/

namespace Aux

lemma eisenstein_prime_rep {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    ∃ a b : ℤ, a ^ 2 + a * b + b ^ 2 = p := by
  have : Fact p.Prime := ⟨hp⟩
  have h3dvd : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]; omega
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 h3dvd
  have hpow3 : (u : ZMod p) ^ 3 = 1 := by
    have h1 : u ^ 3 = 1 := by rw [← hu]; exact pow_orderOf_eq_one u
    rw [← Units.val_pow_eq_pow_val, h1]; rfl
  have hne1 : (u : ZMod p) ≠ 1 := by
    intro h; have : u = 1 := Units.ext h; rw [this, orderOf_one] at hu; omega
  have hquad : (u : ZMod p) ^ 2 + (u : ZMod p) + 1 = 0 := by
    have hfac : ((u : ZMod p) - 1) * ((u : ZMod p) ^ 2 + (u : ZMod p) + 1) = 0 := by
      linear_combination hpow3
    rcases mul_eq_zero.mp hfac with h | h
    · exact absurd (sub_eq_zero.mp h) hne1
    · exact h
  let r : ℕ := (u : ZMod p).val
  have hr_eq : (r : ZMod p) = (u : ZMod p) := ZMod.natCast_zmod_val _
  have hr_quad : (p : ℤ) ∣ (r : ℤ) ^ 2 + r + 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hr_eq]; exact hquad
  let k : ℕ := Nat.sqrt p
  have hk_lt : k * k < p := by
    have hle : k * k ≤ p := Nat.sqrt_le p
    refine lt_of_le_of_ne hle ?_
    intro heq
    rcases hp.eq_one_or_self_of_dvd k ⟨k, heq.symm⟩ with h1 | hs
    · rw [h1] at heq; nlinarith [hp.one_lt]
    · rw [hs] at heq; nlinarith [hp.one_lt]
  have hcard : Fintype.card (ZMod p) < Fintype.card (Fin (k + 1) × Fin (k + 1)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]; simpa using Nat.lt_succ_sqrt p
  let f : Fin (k + 1) × Fin (k + 1) → ZMod p :=
    fun v => (v.1.val : ZMod p) - (r : ZMod p) * (v.2.val : ZMod p)
  obtain ⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let x : ℤ := (i₁.val : ℤ) - i₂.val
  let y : ℤ := (j₁.val : ℤ) - j₂.val
  have hxy_ne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h; push Not at h; apply hne
    have h1 : i₁.val = i₂.val := by dsimp only [x] at h; omega
    have h2 : j₁.val = j₂.val := by dsimp only [y] at h; omega
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have hdiv : (p : ℤ) ∣ x - (r : ℤ) * y := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; dsimp [x, y]; push_cast; dsimp [f] at heq
    linear_combination heq
  have hdvdQ : (p : ℤ) ∣ x ^ 2 + x * y + y ^ 2 := by
    obtain ⟨t, ht⟩ := hdiv; obtain ⟨s, hs⟩ := hr_quad
    refine ⟨t * (x + (r : ℤ) * y + y) + s * y ^ 2, ?_⟩
    linear_combination (x + (r : ℤ) * y + y) * ht + y ^ 2 * hs
  have hQpos : 0 < x ^ 2 + x * y + y ^ 2 := by
    rcases hxy_ne with hx | hy
    · by_cases h0 : y = 0
      · rw [h0]; nlinarith [sq_pos_of_ne_zero hx]
      · nlinarith [sq_nonneg (2 * x + y), sq_pos_of_ne_zero h0]
    · nlinarith [sq_nonneg (2 * x + y), sq_pos_of_ne_zero hy]
  have hx_bd : |x| ≤ k := by have := i₁.isLt; have := i₂.isLt; rw [abs_le]; constructor <;> omega
  have hy_bd : |y| ≤ k := by have := j₁.isLt; have := j₂.isLt; rw [abs_le]; constructor <;> omega
  have hQlt : x ^ 2 + x * y + y ^ 2 < 3 * (p : ℤ) := by
    have h1 : x ^ 2 ≤ (k : ℤ) ^ 2 := by nlinarith [abs_le.mp hx_bd]
    have h2 : y ^ 2 ≤ (k : ℤ) ^ 2 := by nlinarith [abs_le.mp hy_bd]
    have h3 : x * y ≤ (k : ℤ) ^ 2 := by nlinarith [abs_le.mp hx_bd, abs_le.mp hy_bd]
    have hk_lt_z : (k : ℤ) ^ 2 < p := by
      have : (k : ℤ) * k < p := by exact_mod_cast hk_lt
      nlinarith
    linarith
  obtain ⟨c, hc⟩ := hdvdQ
  have hc_pos : 0 < c := by nlinarith [hp.pos]
  have hc_lt : c < 3 := by nlinarith [hp.pos]
  rcases (show c = 1 ∨ c = 2 by omega) with rfl | rfl
  · exact ⟨x, y, by linarith⟩
  · exfalso
    have hp_odd : (p : ℤ) % 2 = 1 := by
      have : p ≠ 2 := by intro h; subst h; omega
      have := hp.eq_two_or_odd.resolve_left this; omega
    have hmod4 : (x ^ 2 + x * y + y ^ 2) % 4 ≠ 2 := by
      have hx_split : x = 2 * (x / 2) + x % 2 := by omega
      have hy_split : y = 2 * (y / 2) + y % 2 := by omega
      rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with hx2 | hx2 <;>
        rcases (show y % 2 = 0 ∨ y % 2 = 1 by omega) with hy2 | hy2 <;>
        (rw [hx_split, hy_split, hx2, hy2]; ring_nf; omega)
    omega

lemma prime_rep_three_sq {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ p = a ^ 2 + 3 * b ^ 2 := by
  obtain ⟨x, y, hxy⟩ := eisenstein_prime_rep hp hp3
  have hz : ∃ u v : ℤ, u ^ 2 + 3 * v ^ 2 = p := by
    by_cases hy : (2 : ℤ) ∣ y
    · obtain ⟨v, rfl⟩ := hy
      exact ⟨x + v, v, by linarith⟩
    · by_cases hx : (2 : ℤ) ∣ x
      · obtain ⟨v, rfl⟩ := hx
        exact ⟨y + v, v, by linarith⟩
      · have h1 : (2 : ℤ) ∣ x - y := by omega
        have h2 : (2 : ℤ) ∣ x + y := by omega
        obtain ⟨u, hu⟩ := h1; obtain ⟨v, hv⟩ := h2
        exact ⟨u, v, by linarith [show (2 * u) ^ 2 + 3 * (2 * v) ^ 2 = 4 * (x ^ 2 + x * y + y ^ 2) by rw [← hu, ← hv]; ring]⟩
  obtain ⟨u, v, huv⟩ := hz
  let a := Int.natAbs u; let b := Int.natAbs v
  have hab : p = a ^ 2 + 3 * b ^ 2 := by zify; dsimp [a, b]; rw [Int.natCast_natAbs, sq_abs, Int.natCast_natAbs, sq_abs]; linarith
  have ha : 0 < a := by
    by_contra h; have ha0 : a = 0 := by omega
    rw [ha0] at hab; simp at hab
    have : 3 ∣ p := ⟨b ^ 2, by linarith⟩
    rcases hp.eq_one_or_self_of_dvd 3 this with h1 | hs <;> (have := hp.one_lt; omega)
  have hb : 0 < b := by
    by_contra h; have hb0 : b = 0 := by omega
    rw [hb0] at hab; simp [pow_two] at hab
    rcases hp.eq_one_or_self_of_dvd a ⟨a, hab⟩ with h1 | hs
    · rw [h1] at hab; have := hp.one_lt; omega
    · rw [hs] at hab; nlinarith [hp.one_lt]
  exact ⟨a, b, ha, hb, hab⟩

lemma three_sq_of_all_three_or_one_mod_three {k : ℕ} (hk : 1 < k) (hsf : Squarefree k)
    (hpr : ∀ r : ℕ, r.Prime → r ∣ k → r = 3 ∨ r % 3 = 1) :
    ∃ a b : ℕ, 0 < b ∧ k = a ^ 2 + 3 * b ^ 2 := by
  by_cases h3 : 3 ∣ k
  · obtain ⟨r, rfl⟩ := h3
    have hr_ge : 1 ≤ r := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (by intro h; simp [h] at hk))
    rcases eq_or_lt_of_le hr_ge with rfl | hr
    · exact ⟨0, 1, by norm_num, by norm_num⟩
    · have hrsf : Squarefree r := hsf.squarefree_of_dvd ⟨3, by ring⟩
      have hrpr : ∀ q : ℕ, q.Prime → q ∣ r → q = 3 ∨ q % 3 = 1 :=
        fun q hq hqr => hpr q hq (dvd_mul_of_dvd_right hqr 3)
      obtain ⟨c, d, hd, hcd⟩ := three_sq_of_all_three_or_one_mod_three hr hrsf hrpr
      have h3_nd_r : ¬ (3 ∣ r) := by
        intro h3r
        have : IsUnit 3 := hsf 3 (by obtain ⟨t, ht⟩ := h3r; exact ⟨t, by rw [ht]; ring⟩)
        exact Nat.prime_three.not_isUnit this
      have hc_pos : 0 < c := by
        by_contra h; have : c = 0 := by omega
        subst this; simp at hcd; exact h3_nd_r ⟨d ^ 2, by linarith⟩
      exact ⟨3 * d, c, hc_pos, by rw [hcd]; ring⟩
  · induction k using Nat.strong_induction_on with
    | _ k ih =>
      obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
      have hp3 : p % 3 = 1 := (hpr p hp hpk).resolve_left (by intro h; subst h; exact h3 hpk)
      obtain ⟨a, b, ha, hb, hab⟩ := prime_rep_three_sq hp hp3
      obtain ⟨q, rfl⟩ := hpk
      have hq_ge : 1 ≤ q := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (by intro h; simp [h] at hk))
      rcases eq_or_lt_of_le hq_ge with rfl | hq
      · exact ⟨a, b, hb, by rw [mul_one, hab]⟩
      · have hqlt : q < p * q := lt_mul_of_one_lt_left (by omega) hp.one_lt
        have hqsf : Squarefree q := hsf.squarefree_of_dvd ⟨p, by ring⟩
        have h3q : ¬ (3 ∣ q) := fun h => h3 (dvd_mul_of_dvd_right h p)
        have hqpr : ∀ r : ℕ, r.Prime → r ∣ q → r = 3 ∨ r % 3 = 1 :=
          fun r hr hrq => hpr r hr (dvd_mul_of_dvd_right hrq p)
        obtain ⟨c, d, hd, hcd⟩ := ih q hqlt hq hqsf hqpr h3q
        have hc_pos : 0 < c := by
          by_contra h; have : c = 0 := by omega
          subst this; simp at hcd; exact h3q ⟨d ^ 2, by linarith⟩
        have hp_nd_q : ¬ (p ∣ q) := by
          intro hpq
          have : IsUnit p := hsf p (by obtain ⟨t, ht⟩ := hpq; exact ⟨t, by rw [ht]; ring⟩)
          exact hp.not_isUnit this
        have hpb : ¬ (p ∣ b) := by
          intro h; have hle : p ≤ b := Nat.le_of_dvd hb h; nlinarith [hab, hp.one_lt]
        have hy_ne : a * d ≠ b * c := by
          intro heq
          have hmul : p * d ^ 2 = b ^ 2 * q := by
            calc p * d ^ 2 = (a ^ 2 + 3 * b ^ 2) * d ^ 2 := by rw [← hab]
              _ = (a * d) ^ 2 + 3 * (b * d) ^ 2 := by ring
              _ = (b * c) ^ 2 + 3 * (b * d) ^ 2 := by rw [heq]
              _ = b ^ 2 * (c ^ 2 + 3 * d ^ 2) := by ring
              _ = b ^ 2 * q := by rw [← hcd]
          exact hp_nd_q ((hp.dvd_mul.mp ⟨d ^ 2, hmul.symm⟩).resolve_left (fun h => hpb (hp.dvd_of_dvd_pow h)))
        exact ⟨a * c + 3 * b * d, Int.natAbs ((a : ℤ) * d - b * c),
          Int.natAbs_pos.mpr (by intro h; exact hy_ne (by omega)),
          by zify; rw [sq_abs, hab, hcd]; push_cast; ring⟩
termination_by k

lemma to_eisenstein {N a b : ℕ} (hN : N = a ^ 2 + 3 * b ^ 2)
    (hsf : Squarefree N) (hNgt : 4095 < N) (ha : 0 < a) (hb : 0 < b) :
    ∃ w z : ℕ, 0 < w ∧ 0 < z ∧ w ≠ z ∧ N = w ^ 2 + w * z + z ^ 2 := by
  by_cases hab : b ≤ a
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    have hd : 0 < d := by
      by_contra h
      have hd0 : d = 0 := by omega
      subst hd0
      have hb2 : b * b ∣ N := ⟨4, by rw [hN]; ring⟩
      have hu : IsUnit b := hsf b hb2
      have hb1 : b = 1 := Nat.isUnit_iff.mp hu
      subst hb1
      rw [hN] at hNgt
      norm_num at hNgt
    have hdz : d ≠ 2 * b := by
      intro heq
      have hb2 : b * b ∣ N := ⟨12, by rw [hN, heq]; ring⟩
      have hu : IsUnit b := hsf b hb2
      have hb1 : b = 1 := Nat.isUnit_iff.mp hu
      subst hb1
      rw [hN, heq] at hNgt
      norm_num at hNgt
    refine ⟨d, 2 * b, hd, by omega, hdz, ?_⟩
    rw [hN]
    ring
  · have hlt : a < b := by omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_of_lt hlt)
    have hd : 0 < d := by omega
    refine ⟨2 * a + d, d, by omega, hd, ?_, ?_⟩
    · intro heq
      have : a = 0 := by omega
      omega
    · rw [hN]
      ring

end Aux

theorem OMA.solution : OMA.R_oeis_a273021_c2_R1_H2_R1.H1 := by
  intro m hgt hsf hm4 hpr
  set N := m / 2 with hNdef
  have hm2 : m = 2 * N := by omega
  have hNgt : 4095 < N := by omega
  have hNsf : Squarefree N := by
    have h : Squarefree (2 * N) := by rwa [← hm2]
    exact h.of_mul_right
  have hprN : ∀ r : ℕ, r.Prime → r ∣ N → r = 3 ∨ r % 3 = 1 := by
    intro r hr hrdvd
    exact hpr r hr (by simpa [hNdef] using hrdvd)
  obtain ⟨a, b, hb, hNab⟩ := Aux.three_sq_of_all_three_or_one_mod_three
    (by omega : 1 < N) hNsf hprN
  have ha : 0 < a := by
    by_contra h
    have ha0 : a = 0 := by omega
    subst ha0
    simp at hNab
    have hb2 : b * b ∣ N := ⟨3, by rw [hNab]; ring⟩
    have hu : IsUnit b := hNsf b hb2
    have hb1 : b = 1 := Nat.isUnit_iff.mp hu
    subst hb1
    rw [hNab] at hNgt
    norm_num at hNgt
  obtain ⟨w, z, hw, hz, hne, hNwz⟩ := Aux.to_eisenstein hNab hNsf hNgt ha hb
  have hmwz : m = 2 * (w ^ 2 + w * z + z ^ 2) := by rw [hm2, hNwz]
  refine ⟨0, w + z, z, w, z, 0, w + z, w, z, w, hw, Nat.zero_le _,
    ?_, ?_, hz, Nat.zero_le _, ?_, ?_, ?_⟩
  · rw [hmwz]; ring
  · ring
  · rw [hmwz]; ring
  · ring
  · intro h
    simp only [Prod.mk.injEq] at h
    exact hne h.2.2.1.symm
