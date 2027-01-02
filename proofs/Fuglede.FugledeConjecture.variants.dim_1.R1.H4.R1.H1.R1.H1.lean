import OMAReductions.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1_H1_R1
import Mathlib

/-!
Clearing denominators.  Write every γ ∈ Γ as c γ / D with a common denominator D,
choose M larger than the total spread of the integer sets in 𝒜, put N = D * M and
Λ = {M * c γ mod N}.  Reducing k : ℤ modulo N is injective on every S ∈ 𝒜 because
N exceeds all pairwise differences.  Two distinct γ's in Γ cannot differ by an
integer, else the sum over the nonempty S₀ ∈ 𝒜 would equal its cardinality p ≠ 0;
hence γ ↦ M * c γ is injective on Γ, so Λ.card = p.  Finally M * c γ ≡ D * M * γ
modulo N, so the two arguments of each exponential differ by an integer, and the
sums over every S ∈ 𝒜 agree with those for Γ, hence vanish.  When 𝒜 is empty,
ZMod p with Λ = univ works.
-/

namespace Aux

lemma exp_int_shift (z : ℂ) (t : ℤ) :
    Complex.exp (z + (t : ℂ) * (2 * Real.pi * Complex.I)) = Complex.exp z := by
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I t, mul_one]

lemma exp_eq_of_real_diff_int (a b : ℝ) (t : ℤ) (h : a = b + (t : ℝ)) :
    Complex.exp (2 * Real.pi * Complex.I * a) =
      Complex.exp (2 * Real.pi * Complex.I * b) := by
  rw [h]
  have h2 : 2 * Real.pi * Complex.I * ((b + (t : ℝ) : ℝ) : ℂ) =
      (2 * Real.pi * Complex.I * b) + (t : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h2]
  exact exp_int_shift _ t

end Aux

open Finset

theorem OMA.solution :
    OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1_H1_R1.H1 := by
  classical
  intro p hp Γ 𝒜 hΓ h𝒜
  by_cases hne : 𝒜.Nonempty
  · obtain ⟨S₀, hS₀⟩ := hne
    have hS₀p : S₀.card = p := (h𝒜 S₀ hS₀).1
    -- 1. distinct elements of Γ do not differ by an integer
    have hnonint : ∀ γ₁ ∈ Γ, ∀ γ₂ ∈ Γ, γ₁ ≠ γ₂ → ∀ m : ℤ, γ₁ - γ₂ ≠ (m : ℚ) := by
      intro γ₁ h1 γ₂ h2 h12 m hm
      have hsum := (h𝒜 S₀ hS₀).2 γ₁ h1 γ₂ h2 h12
      have hcast : ((γ₁ : ℝ) - (γ₂ : ℝ)) = (m : ℝ) := by
        have h := congrArg (fun q : ℚ => (q : ℝ)) hm
        simpa using h
      have hterm : ∀ k : ℤ, Complex.exp (2 * Real.pi * Complex.I *
          ((γ₁ : ℝ) - (γ₂ : ℝ)) * (k : ℝ)) = 1 := by
        intro k
        have hcastC : ((γ₁ : ℝ) : ℂ) - ((γ₂ : ℝ) : ℂ) = ((m : ℝ) : ℂ) := by
          have hh := congrArg (fun q : ℝ => (q : ℂ)) hcast
          simpa using hh
        have ha : 2 * Real.pi * Complex.I * ((γ₁ : ℝ) - (γ₂ : ℝ)) * (k : ℝ) =
            2 * Real.pi * Complex.I * (m : ℝ) * (k : ℝ) := by rw [hcastC]
        rw [ha]
        have heq : 2 * Real.pi * Complex.I * (m : ℝ) * (k : ℝ) =
            (((m * k : ℤ)) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast
          ring
        rw [heq, Complex.exp_int_mul_two_pi_mul_I]
      rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_const, nsmul_eq_mul,
        mul_one, hS₀p] at hsum
      exact absurd hsum (by exact_mod_cast (show p ≠ 0 by omega))
    -- 2. common denominator
    let D : ℕ := ∏ γ ∈ Γ, γ.den
    have hDpos : 0 < D := Finset.prod_pos (fun γ _ => γ.den_pos)
    have hDdvd : ∀ γ ∈ Γ, γ.den ∣ D := fun γ hγ => Finset.dvd_prod_of_mem _ hγ
    let c : ℚ → ℤ := fun γ => γ.num * ((D / γ.den : ℕ) : ℤ)
    have hc : ∀ γ ∈ Γ, (c γ : ℚ) = (D : ℚ) * (γ : ℚ) := by
      intro γ hγ
      have hdvd := hDdvd γ hγ
      have hmul : (γ.den : ℕ) * (D / γ.den) = D := Nat.mul_div_cancel' hdvd
      have hmulq : (γ.den : ℚ) * ((D / γ.den : ℕ) : ℚ) = (D : ℚ) := by
        exact_mod_cast hmul
      have hrat : (γ : ℚ) = (γ.num : ℚ) / (γ.den : ℚ) := by
        simpa using Rat.cast_def (K := ℚ) γ
      have hden : (γ.den : ℚ) ≠ 0 := by positivity
      have hnum : (γ.den : ℚ) * (γ : ℚ) = (γ.num : ℚ) := by
        have h1 := congrArg (fun q : ℚ => (γ.den : ℚ) * q) hrat
        rw [h1]
        field_simp
      simp only [c]
      push_cast
      calc (γ.num : ℚ) * ((D / γ.den : ℕ) : ℚ)
          = ((γ.den : ℚ) * ((D / γ.den : ℕ) : ℚ)) * (γ : ℚ) := by rw [← hnum]; ring
        _ = (D : ℚ) * (γ : ℚ) := by rw [hmulq]
    -- 3. the spread bound and the moduli
    let B : ℕ := ∑ S ∈ 𝒜, ∑ k ∈ S, k.natAbs
    have hB : ∀ S ∈ 𝒜, ∀ k ∈ S, k.natAbs ≤ B := by
      intro S hS k hk
      have h1 : k.natAbs ≤ ∑ k ∈ S, k.natAbs :=
        Finset.single_le_sum (f := fun k : ℤ => k.natAbs) (fun i _ => Nat.zero_le _) hk
      have h2 : ∑ k ∈ S, k.natAbs ≤ B :=
        Finset.single_le_sum (f := fun S' : Finset ℤ => ∑ k ∈ S', k.natAbs)
          (fun i _ => Nat.zero_le _) hS
      omega
    let M : ℕ := 2 * B + 2
    have hMpos : 0 < M := by omega
    let N : ℕ := D * M
    have hNpos : 0 < N := Nat.mul_pos hDpos hMpos
    haveI hNz : NeZero N := ⟨by omega⟩
    have hMN : M ≤ N := by
      calc M = 1 * M := (one_mul M).symm
        _ ≤ D * M := Nat.mul_le_mul_right M hDpos
    have hNbig : 2 * B < N := by
      calc 2 * B < M := by omega
        _ ≤ N := hMN
    let f : ℚ → ZMod N := fun γ => ((M : ℕ) : ZMod N) * (c γ : ZMod N)
    have hfcast : ∀ γ : ℚ, f γ = (((M : ℤ) * c γ : ℤ) : ZMod N) := by
      intro γ
      simp only [f]
      push_cast
      rfl
    -- 4. injectivity of f on Γ
    have hfinj : ∀ γ₁ ∈ Γ, ∀ γ₂ ∈ Γ, f γ₁ = f γ₂ → γ₁ = γ₂ := by
      intro γ₁ h1 γ₂ h2 heq
      by_contra h12
      rw [hfcast, hfcast] at heq
      have hmod := (ZMod.intCast_eq_intCast_iff _ _ N).mp heq
      rw [Int.modEq_iff_dvd] at hmod
      have hNcast : (N : ℤ) = (D : ℤ) * (M : ℤ) := by
        simp only [N]
        push_cast
        rfl
      have hdvd : (N : ℤ) ∣ ((M : ℤ) * c γ₂ - (M : ℤ) * c γ₁) := hmod
      have h3 : (M : ℤ) * c γ₂ - (M : ℤ) * c γ₁ = (c γ₂ - c γ₁) * (M : ℤ) := by ring
      rw [h3, hNcast] at hdvd
      have hMint : (M : ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt hMpos)
      have hdvd2 : (D : ℤ) ∣ (c γ₂ - c γ₁) := (mul_dvd_mul_iff_right hMint).mp hdvd
      obtain ⟨t, ht⟩ := hdvd2
      have hbase : (c γ₂ : ℚ) - (c γ₁ : ℚ) = (D : ℚ) * (t : ℚ) := by
        have hh := congrArg (fun z : ℤ => (z : ℚ)) ht
        push_cast at hh
        linarith [hh]
      rw [hc γ₂ h2, hc γ₁ h1] at hbase
      have hDnz : (D : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hDpos)
      have hdiff : γ₂ - γ₁ = (t : ℚ) := by
        have h2' : (D : ℚ) * (γ₂ - γ₁) = (D : ℚ) * (t : ℚ) := by linarith [hbase]
        exact mul_left_cancel₀ hDnz h2'
      exact hnonint γ₁ h1 γ₂ h2 h12 (-t) (by push_cast; linarith [hdiff])
    refine ⟨N, hNz, Γ.image f, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn (fun a ha b hb h => hfinj a ha b hb h), hΓ]
    · intro S hS
      constructor
      · -- 5. the reduction k ↦ k mod N is injective on S
        intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.mem_coe] at hk₁ hk₂
        have hcast : ((k₁ : ℤ) : ZMod N) = ((k₂ : ℤ) : ZMod N) := heq
        have hmod := (ZMod.intCast_eq_intCast_iff _ _ N).mp hcast
        rw [Int.modEq_iff_dvd] at hmod
        by_contra hkne
        have hb1 := hB S hS k₁ hk₁
        have hb2 := hB S hS k₂ hk₂
        have hle : |(k₂ : ℤ) - k₁| ≤ ((2 * B : ℕ) : ℤ) := by
          have hb1Z : (k₁.natAbs : ℤ) ≤ (B : ℤ) := by exact_mod_cast hb1
          have hb2Z : (k₂.natAbs : ℤ) ≤ (B : ℤ) := by exact_mod_cast hb2
          have k1a : k₁ ≤ (B : ℤ) := by have := Int.le_natAbs (a := k₁); omega
          have k1b : -(B : ℤ) ≤ k₁ := by
            have := Int.le_natAbs (a := -k₁)
            rw [Int.natAbs_neg] at this
            omega
          have k2a : k₂ ≤ (B : ℤ) := by have := Int.le_natAbs (a := k₂); omega
          have k2b : -(B : ℤ) ≤ k₂ := by
            have := Int.le_natAbs (a := -k₂)
            rw [Int.natAbs_neg] at this
            omega
          have hcast2 : ((2 * B : ℕ) : ℤ) = 2 * (B : ℤ) := by push_cast; ring
          rw [hcast2, abs_le]
          omega
        have hlt : |(k₂ : ℤ) - k₁| < (N : ℤ) :=
          lt_of_le_of_lt hle (by exact_mod_cast hNbig)
        have hNnonneg : (0 : ℤ) ≤ (N : ℤ) := by omega
        obtain ⟨t, ht⟩ := hmod
        have hge : (N : ℤ) ≤ |(k₂ : ℤ) - k₁| := by
          have hmul : |(k₂ : ℤ) - k₁| = (N : ℤ) * |t| := by
            rw [ht, abs_mul, abs_of_nonneg hNnonneg]
          rw [hmul]
          have ht1 : (1 : ℤ) ≤ |t| := by
            by_contra hcon
            push_neg at hcon
            have h0 : |t| = 0 := by
              have := abs_nonneg t
              omega
            rw [h0, mul_zero] at hmul
            have hk : (k₂ : ℤ) - k₁ = 0 := abs_eq_zero.mp hmul
            exact hkne (by omega)
          calc (N : ℤ) = (N : ℤ) * 1 := (mul_one _).symm
            _ ≤ (N : ℤ) * |t| := mul_le_mul_of_nonneg_left ht1 hNnonneg
        exact absurd hge (not_le.mpr hlt)
      · -- 6. the exponential sums agree with those for Γ
        intro ξ₁ hξ₁ ξ₂ hξ₂ hξne
        obtain ⟨γ₁, hγ₁, hξ₁'⟩ := Finset.mem_image.mp hξ₁
        obtain ⟨γ₂, hγ₂, hξ₂'⟩ := Finset.mem_image.mp hξ₂
        have hγne : γ₁ ≠ γ₂ := fun h => hξne (by rw [← hξ₁', ← hξ₂', h])
        have hsum := (h𝒜 S hS).2 γ₁ hγ₁ γ₂ hγ₂ hγne
        rw [← hsum, ← hξ₁', ← hξ₂']
        apply Finset.sum_congr rfl
        intro k hk
        -- the residue values differ from M * c γ by multiples of N
        have hval : ∃ t : ℤ, ((f γ₁).val : ℤ) - (f γ₂).val =
            (M : ℤ) * (c γ₁ - c γ₂) + (N : ℤ) * t := by
          have hz : ((((M : ℤ) * c γ₁ - (M : ℤ) * c γ₂) -
              (((f γ₁).val : ℤ) - (f γ₂).val) : ℤ) : ZMod N) = 0 := by
            have e1 : (((M : ℤ) * c γ₁ : ℤ) : ZMod N) = (((f γ₁).val : ℤ) : ZMod N) := by
              rw [show (((M : ℤ) * c γ₁ : ℤ) : ZMod N) = f γ₁ from (hfcast γ₁).symm,
                  show (((f γ₁).val : ℤ) : ZMod N) = f γ₁ from by
                    push_cast; exact ZMod.natCast_zmod_val _]
            have e2 : (((M : ℤ) * c γ₂ : ℤ) : ZMod N) = (((f γ₂).val : ℤ) : ZMod N) := by
              rw [show (((M : ℤ) * c γ₂ : ℤ) : ZMod N) = f γ₂ from (hfcast γ₂).symm,
                  show (((f γ₂).val : ℤ) : ZMod N) = f γ₂ from by
                    push_cast; exact ZMod.natCast_zmod_val _]
            rw [Int.cast_sub, Int.cast_sub, Int.cast_sub, e1, e2]
            ring
          obtain ⟨t0, ht0⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hz
          refine ⟨-t0, ?_⟩
          have h1 : (M : ℤ) * (c γ₁ - c γ₂) = (M : ℤ) * c γ₁ - (M : ℤ) * c γ₂ := by ring
          rw [h1]
          linarith [ht0]
        -- the value of k in ZMod N is k plus a multiple of N
        have hkval : ∃ s : ℤ, (((k : ZMod N).val : ℤ)) = k + (N : ℤ) * s := by
          have h1 : ((((k : ZMod N).val : ℤ) : ZMod N)) = ((k : ℤ) : ZMod N) := by
            rw [show ((((k : ZMod N).val : ℤ) : ZMod N)) = (((k : ZMod N).val : ℕ) : ZMod N) by
              push_cast; rfl, ZMod.natCast_zmod_val]
          have h2 := (ZMod.intCast_eq_intCast_iff _ _ N).mp h1
          rw [Int.modEq_iff_dvd] at h2
          obtain ⟨s0, hs0⟩ := h2
          exact ⟨-s0, by linarith [hs0]⟩
        obtain ⟨t, ht⟩ := hval
        obtain ⟨s, hs⟩ := hkval
        set E : ℤ := (M : ℤ) * (c γ₁ - c γ₂) * s + t * k + (N : ℤ) * (s * t) with hE
        -- the real identity, proved over ℚ first
        have hQ : (((f γ₁).val : ℚ) - ((f γ₂).val : ℚ)) * (((k : ZMod N).val : ℚ)) /
            (N : ℚ) = ((γ₁ : ℚ) - (γ₂ : ℚ)) * (k : ℚ) +
              ((E : ℤ) : ℚ) := by
          have htQ : ((f γ₁).val : ℚ) - ((f γ₂).val : ℚ) =
              (M : ℚ) * ((c γ₁ : ℚ) - (c γ₂ : ℚ)) + (N : ℚ) * (t : ℚ) := by
            have hh := congrArg (fun z : ℤ => (z : ℚ)) ht
            push_cast at hh ⊢
            linarith [hh]
          have hsQ : (((k : ZMod N).val : ℕ) : ℚ) = (k : ℚ) + (N : ℚ) * (s : ℚ) := by
            have hh := congrArg (fun z : ℤ => (z : ℚ)) hs
            push_cast at hh ⊢
            linarith [hh]
          have hNQ : (N : ℚ) = (D : ℚ) * (M : ℚ) := by
            simp only [N]
            push_cast
            rfl
          have hDnz : (D : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hDpos)
          have hMnz : (M : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hMpos)
          have hc1 := hc γ₁ hγ₁
          have hc2 := hc γ₂ hγ₂
          rw [hE]
          push_cast
          rw [htQ, hsQ, hNQ, hc1, hc2]
          field_simp
          ring
        have hA : (((f γ₁).val : ℝ) - ((f γ₂).val : ℝ)) * ((k : ZMod N).val : ℝ) / (N : ℝ) =
            ((γ₁ : ℝ) - (γ₂ : ℝ)) * (k : ℝ) + (E : ℝ) := by
          have hR := congrArg (fun q : ℚ => (q : ℝ)) hQ
          push_cast at hR
          simpa using hR
        have hgoal := Aux.exp_eq_of_real_diff_int
          ((((f γ₁).val : ℝ) - ((f γ₂).val : ℝ)) * ((k : ZMod N).val : ℝ) / (N : ℝ))
          (((γ₁ : ℝ) - (γ₂ : ℝ)) * (k : ℝ)) E hA
        convert hgoal using 1 <;> push_cast <;> ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    haveI hNz : NeZero p := ⟨by omega⟩
    refine ⟨p, hNz, Finset.univ, ?_, ?_⟩
    · rw [Finset.card_univ, ZMod.card]
    · intro S hS
      rw [hne] at hS
      simp at hS
