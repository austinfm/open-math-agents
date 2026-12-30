import OMAReductions.R_oeis_a056777_R1_H2_R1_H3_R1_H2_R1

/-!
For odd `n` with `301 < n ≤ 602`, the two equations `φ(n+12) = φ(n) + 12` and `σ(n+12) = σ(n) + 12`
hold only for 18 values of `n`, all of them prime, hence squarefree. This contradicts
`¬ Squarefree n`.
-/

set_option maxRecDepth 100000 in
theorem OMA.sol_survivors : ∀ n ∈ Finset.Icc 302 602, n % 2 = 1 →
    (n + 12).totient = n.totient + 12 →
    ∑ d ∈ (n + 12).divisors, d = ∑ d ∈ n.divisors, d + 12 →
    n ∈ [337, 347, 367, 389, 397, 409, 419, 421, 431, 449, 467, 479, 487, 491, 509, 557, 587,
      601] := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a056777_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro n h1 h2 hodd hns _ _ _ _ _ _ hphi hsig
  rw [ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply] at hsig
  have h := OMA.sol_survivors n (Finset.mem_Icc.mpr ⟨h1, h2⟩) (Nat.odd_iff.mp hodd) hphi hsig
  apply hns
  have hp : n.Prime := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      subst h <;> norm_num
  exact hp.prime.squarefree
