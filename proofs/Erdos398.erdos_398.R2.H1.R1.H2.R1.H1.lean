import OMAReductions.R_Erdos398_erdos_398_R2_H1_R1_H2_R1
import Mathlib

-- Parts of this file are adapted from proofs/Erdos398.erdos_398.R2.H1.R1.H1.lean
-- by @emirhanbakir: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos398.erdos_398.R2.H1.R1.H1.lean

/-!
For 308 < p ≤ 616, direct modular factorial verification shows that p = 563 is the
only integer with p^2 ∣ (p-1)! + 1.  For p = 563, Wilson modulo 569 gives
562! ≡ 260 and 563^2 ≡ 36, so the quotient is 434 modulo 569; 434 is a quadratic
nonresidue modulo 569.
-/

namespace Aux

private def factMod : ℕ → ℕ → ℕ
  | 0, m => 1 % m
  | n + 1, m => ((n + 1) * factMod n m) % m

private theorem factMod_eq (n m : ℕ) : factMod n m = n.factorial % m := by
  induction n with
  | zero => simp [factMod]
  | succ n ih =>
    simp only [factMod, Nat.factorial_succ, ih, Nat.mul_mod_mod]

private def okWilson (p : ℕ) : Bool :=
  p == 563 || (factMod (p - 1) (p * p) + 1) % (p * p) != 0

private def checkRange : ℕ → ℕ → ℕ → Bool
  | 0, lo, hi => lo >= hi
  | d + 1, lo, hi =>
    if lo >= hi then true
    else if lo + 1 = hi then okWilson lo
    else
      let mid := (lo + hi) / 2
      checkRange d lo mid && checkRange d mid hi

private theorem checkRange_spec :
    ∀ d lo hi, checkRange d lo hi = true → ∀ p, lo ≤ p → p < hi → okWilson p = true := by
  intro d
  induction d with
  | zero =>
    intro lo hi h p hlo hhi
    simp [checkRange] at h
    omega
  | succ d ih =>
    intro lo hi h p hlo hhi
    unfold checkRange at h
    split_ifs at h with h1 h2
    · omega
    · have hp : p = lo := by omega
      subst hp
      exact h
    · simp only [Bool.and_eq_true] at h
      by_cases hlt : p < (lo + hi) / 2
      · exact ih lo ((lo + hi) / 2) h.1 p hlo hlt
      · exact ih ((lo + hi) / 2) hi h.2 p (by omega) hhi

private theorem check_309_369 : checkRange 8 309 369 = true := by decide +kernel
private theorem check_369_429 : checkRange 8 369 429 = true := by decide +kernel
private theorem check_429_489 : checkRange 8 429 489 = true := by decide +kernel
private theorem check_489_549 : checkRange 8 489 549 = true := by decide +kernel
private theorem check_549_617 : checkRange 8 549 617 = true := by decide +kernel

private theorem ok_all (p : ℕ) (hlo : 308 < p) (hhi : p ≤ 616) : okWilson p = true := by
  by_cases h1 : p < 369
  · exact checkRange_spec 8 309 369 check_309_369 p (by omega) h1
  · by_cases h2 : p < 429
    · exact checkRange_spec 8 369 429 check_369_429 p (by omega) h2
    · by_cases h3 : p < 489
      · exact checkRange_spec 8 429 489 check_429_489 p (by omega) h3
      · by_cases h4 : p < 549
        · exact checkRange_spec 8 489 549 check_489_549 p (by omega) h4
        · exact checkRange_spec 8 549 617 check_549_617 p (by omega) (by omega)

end Aux

theorem OMA.solution :
    OMA.R_Erdos398_erdos_398_R2_H1_R1_H2_R1.H1 := by
  intro p hlo hhi hp hdvd k
  have hok := Aux.ok_all p hlo hhi
  unfold Aux.okWilson at hok
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hok
  rcases hok with hp563 | hne
  · subst p
    have hsub : 563 - 1 = 562 := by norm_num
    rw [hsub] at hdvd ⊢
    let N := ((562 : ℕ).factorial + 1) / 563 ^ 2
    have hdvd' : 563 ^ 2 ∣ (562 : ℕ).factorial + 1 := hdvd
    have hmul : 563 ^ 2 * N = (562 : ℕ).factorial + 1 := by
      dsimp [N]
      exact Nat.mul_div_cancel' hdvd'
    have hf : Aux.factMod 562 569 = 260 := by decide +kernel
    have hmod260 : (562 : ℕ).factorial % 569 = 260 := by
      rw [← Aux.factMod_eq]
      exact hf
    have hmod261 : ((562 : ℕ).factorial + 1) % 569 = 261 := by
      rw [Nat.add_mod, hmod260]
    have hmulmod : (563 ^ 2 * N) % 569 = 261 := by
      rw [hmul, hmod261]
    have hstep : (36 * (N % 569)) % 569 = 261 := by
      have h := hmulmod
      rw [Nat.mul_mod] at h
      have h563 : 563 ^ 2 % 569 = 36 := by norm_num
      rw [h563] at h
      exact h
    have hlook : ∀ i : Fin 569, (36 * i.val) % 569 = 261 → i.val = 434 := by
      decide +kernel
    have hNmod : N % 569 = 434 := by
      have := hlook ⟨N % 569, Nat.mod_lt N (by norm_num)⟩ hstep
      simpa using this
    intro heq
    have hkmod : k ^ 2 % 569 = 434 := by
      rw [← heq]
      exact hNmod
    have hkmod2 : (k % 569) ^ 2 % 569 = 434 := by
      simpa [Nat.pow_mod] using hkmod
    have hnon : ∀ i : Fin 569, (i.val ^ 2) % 569 ≠ 434 := by decide +kernel
    exact hnon ⟨k % 569, Nat.mod_lt k (by norm_num)⟩ hkmod2
  · exfalso
    apply hne
    have hsq : p * p ∣ (p - 1).factorial + 1 := by simpa [sq] using hdvd
    rw [Aux.factMod_eq, Nat.mod_add_mod]
    exact Nat.mod_eq_zero_of_dvd hsq
