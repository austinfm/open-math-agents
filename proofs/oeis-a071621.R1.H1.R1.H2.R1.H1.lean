import OMAReductions.R_oeis_a071621_R1_H1_R1_H2_R1

/-!
For each prime r with 300 < r <= 600 we exhibit four primes a, b, c, d with
a*b + c*d = r. There are 47 such primes. When r - 4 is a product of two primes
we take (a,b)=(2,2); the remaining cases use an explicitly listed prime quadruple.
-/

theorem OMA.solution : OMA.R_oeis_a071621_R1_H1_R1_H2_R1.H1 := by
  intro r h300 hr600 hprime h17
  interval_cases r
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · refine ⟨2, 2, 3, 101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · refine ⟨2, 3, 5, 61, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime
  · refine ⟨2, 2, 3, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · refine ⟨2, 7, 3, 101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · refine ⟨2, 2, 3, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · refine ⟨2, 5, 3, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · refine ⟨2, 3, 11, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime
  · refine ⟨2, 5, 3, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · refine ⟨2, 7, 3, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · refine ⟨2, 2, 5, 71, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · refine ⟨2, 3, 19, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · refine ⟨2, 17, 3, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · refine ⟨2, 7, 5, 73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · refine ⟨2, 3, 13, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · refine ⟨2, 17, 5, 71, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · refine ⟨2, 2, 3, 131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · refine ⟨2, 3, 5, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · refine ⟨2, 3, 13, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · refine ⟨2, 2, 5, 83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime
  · refine ⟨2, 2, 3, 139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · refine ⟨2, 2, 7, 61, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime
  · refine ⟨2, 3, 7, 61, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · refine ⟨2, 11, 3, 139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · refine ⟨2, 3, 19, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · refine ⟨2, 2, 5, 89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · refine ⟨2, 2, 3, 151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · refine ⟨2, 5, 11, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime
  · refine ⟨2, 5, 3, 151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · refine ⟨2, 7, 3, 151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · refine ⟨2, 3, 11, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · refine ⟨2, 3, 13, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · refine ⟨2, 3, 5, 97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · refine ⟨2, 3, 17, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · refine ⟨2, 3, 7, 71, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · refine ⟨2, 2, 5, 101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · refine ⟨2, 2, 11, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime
  · refine ⟨2, 2, 3, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · refine ⟨2, 2, 3, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · refine ⟨2, 2, 3, 181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · refine ⟨2, 2, 7, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · refine ⟨2, 2, 13, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · refine ⟨2, 2, 5, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime
  · refine ⟨2, 3, 5, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · refine ⟨2, 2, 3, 191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · refine ⟨2, 2, 11, 53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · refine ⟨2, 2, 19, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · exfalso; norm_num at hprime
  · refine ⟨2, 5, 19, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hprime