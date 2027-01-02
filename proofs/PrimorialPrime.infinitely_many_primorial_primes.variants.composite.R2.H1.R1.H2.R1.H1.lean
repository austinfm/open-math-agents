import OMAReductions.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_R2_H1_R1_H2_R1

-- Parts of this file are adapted from proofs/PrimorialPrime.infinitely_many_primorial_primes.variants.composite.R2.H1.R1.H1.R1.H1.lean
-- by @SultanovIlnur: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/PrimorialPrime.infinitely_many_primorial_primes.variants.composite.R2.H1.R1.H1.R1.H1.lean

/-!
For every B with 300 < B <= 600 the single choice n = 601 works: the 601st primorial
P = 2*3*...*4421 satisfies P % 9833 = 1, so 9833 divides P - 1, and 1 < 9833 < P - 1
because P >= 2*3*5*7*11*13.  Thus q + 1 = P forces q = P - 1, which is a multiple of 9833
strictly bigger than 9833, hence composite.  The kernel checks the first 601 primes.
-/

private def isPrimeB (p : ℕ) : Bool := 2 ≤ p && Nat.minFac p == p

private lemma isPrimeB_iff (p : ℕ) : isPrimeB p = true ↔ p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨hp, hm⟩
    have h1 : p ≠ 1 := by omega
    rw [← hm]
    exact Nat.minFac_prime h1
  · intro hp
    exact ⟨hp.two_le, Nat.Prime.minFac_eq hp⟩

private def scanPrimes : ℕ → List ℕ
  | 0 => []
  | n + 1 => if isPrimeB n then n :: scanPrimes n else scanPrimes n

private lemma mem_scanPrimes : ∀ n x : ℕ, x ∈ scanPrimes n ↔ x < n ∧ x.Prime
  | 0, x => by simp [scanPrimes]
  | n + 1, x => by
    simp only [scanPrimes]
    split_ifs with h
    · rw [List.mem_cons, mem_scanPrimes, isPrimeB_iff] at *
      constructor
      · rintro (rfl | ⟨hlt, hp⟩)
        · exact ⟨Nat.lt_succ_self _, h⟩
        · exact ⟨Nat.lt_succ_of_lt hlt, hp⟩
      · rintro ⟨hlt, hp⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt | rfl
        · exact Or.inr ⟨hlt, hp⟩
        · exact Or.inl rfl
    · rw [mem_scanPrimes]
      constructor
      · rintro ⟨hlt, hp⟩
        exact ⟨Nat.lt_succ_of_lt hlt, hp⟩
      · rintro ⟨hlt, hp⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt | rfl
        · exact ⟨hlt, hp⟩
        · exact absurd ((isPrimeB_iff x).mpr hp) h

private lemma nodup_scanPrimes : ∀ n : ℕ, (scanPrimes n).Nodup
  | 0 => by simp [scanPrimes]
  | n + 1 => by
    simp only [scanPrimes]
    split_ifs
    · rw [List.nodup_cons]
      refine ⟨?_, nodup_scanPrimes n⟩
      intro hmem
      have := (mem_scanPrimes n n).mp hmem
      omega
    · exact nodup_scanPrimes n

private def prodMod (m : ℕ) : List ℕ → ℕ
  | [] => 1 % m
  | a :: l => (a * prodMod m l) % m

private lemma prodMod_eq (m : ℕ) : ∀ l : List ℕ, prodMod m l = l.prod % m
  | [] => rfl
  | a :: l => by
    simp only [prodMod, List.prod_cons]
    rw [prodMod_eq m l, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private lemma scan_check :
    (scanPrimes 4422).length = 601 ∧ prodMod 9833 (scanPrimes 4422) = 1 := by
  decide +kernel

private lemma kthPrimorial_mono {a b : ℕ} (h : a ≤ b) :
    Nat.kthPrimorial a ≤ Nat.kthPrimorial b := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [Nat.kthPrimorial_succ]
    exact le_trans ih (Nat.le_mul_of_pos_right _ (Nat.prime_nth_prime m).pos)

private lemma witness_601 :
    ¬ ∃ q : ℕ, q.Prime ∧ (q + 2).Prime ∧ q + 1 = Nat.kthPrimorial 601 := by
  have hnodup : (scanPrimes 4422).Nodup := nodup_scanPrimes 4422
  let S : Finset ℕ := (scanPrimes 4422).toFinset
  have hS_eq : S = (Finset.range 4422).filter Nat.Prime := by
    ext x
    simp [S, mem_scanPrimes]
  have hS_card : S.card = 601 := by
    rw [List.toFinset_card_of_nodup hnodup, scan_check.1]
  have hcnt : Nat.count Nat.Prime 4422 = 601 := by
    rw [Nat.count_eq_card_filter_range, ← hS_eq, hS_card]
  let T : Finset ℕ := (Finset.range 601).image (Nat.nth Nat.Prime)
  have hTS : T ⊆ S := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    rw [hS_eq, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, Nat.prime_nth_prime i⟩
    have hi' : i < Nat.count Nat.Prime 4422 := by omega
    exact Nat.nth_lt_of_lt_count hi'
  have hinj : Function.Injective (Nat.nth Nat.Prime) :=
    Nat.nth_injective Nat.infinite_setOfPred_prime
  have hT_card : T.card = 601 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hT_eq_S : T = S := Finset.eq_of_subset_of_card_le hTS (by omega)
  have hP_eq : Nat.kthPrimorial 601 = (scanPrimes 4422).prod := by
    unfold Nat.kthPrimorial
    have himg : ∏ x ∈ T, x = ∏ i ∈ Finset.range 601, Nat.nth Nat.Prime i :=
      Finset.prod_image (f := fun x : ℕ => x) (g := Nat.nth Nat.Prime) (fun a _ b _ h => hinj h)
    rw [← himg, hT_eq_S]
    simpa [S] using List.prod_toFinset (fun x : ℕ => x) hnodup
  have hmod : Nat.kthPrimorial 601 % 9833 = 1 := by
    rw [hP_eq, ← prodMod_eq 9833 (scanPrimes 4422), scan_check.2]
  have hdvd : 9833 ∣ Nat.kthPrimorial 601 - 1 := by
    refine ⟨Nat.kthPrimorial 601 / 9833, ?_⟩
    have hdiv := Nat.div_add_mod (Nat.kthPrimorial 601) 9833
    rw [hmod] at hdiv
    omega
  have h6 : Nat.kthPrimorial 6 = 30030 := by
    rw [Nat.kthPrimorial_succ, Nat.kthPrimorial_five, Nat.nth_prime_five_eq_thirteen]
  have hbig : 9833 < Nat.kthPrimorial 601 - 1 := by
    have hle : Nat.kthPrimorial 6 ≤ Nat.kthPrimorial 601 := kthPrimorial_mono (by omega)
    omega
  rintro ⟨q, hq1, hq2, hqeq⟩
  have hq_eq : q = Nat.kthPrimorial 601 - 1 := by omega
  rw [hq_eq] at hq1
  rcases hq1.eq_one_or_self_of_dvd 9833 hdvd with h1 | hself <;> omega

theorem OMA.solution : OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_R2_H1_R1_H2_R1.H1 := by
  intro B hB1 hB2
  exact ⟨601, by omega, witness_601⟩
