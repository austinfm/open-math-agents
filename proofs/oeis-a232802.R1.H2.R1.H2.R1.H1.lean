import OMAReductions.R_oeis_a232802_R1_H2_R1_H2_R1

/-!
For 256 < n <= 700 the number n! + 1 is never a square, so a hypothetical solution of
n! = 4*(B*k - 1)*(B*k), which gives n! + 1 = (2*B*k - 1)^2, cannot exist in this range.
For each n in [257, 700] the number n! + 1 is a quadratic nonresidue modulo one of the
primes 1277, 769, 709, 823, 1171, 727, while a square is always a quadratic residue.
The residues n! mod p are computed by one multiplication per step, the residue test is
one bit lookup in the mask of squares modulo p, and a single kernel check covers all 444
values of n.
-/

namespace Aux

/-- k! mod p, one modular multiplication per step. -/
private def fm (p : ℕ) : ℕ → ℕ
  | 0 => 1 % p
  | k + 1 => (fm p k * (k + 1)) % p

private lemma fm_mod (p k : ℕ) : fm p k % p = k.factorial % p := by
  induction k with
  | zero => simp [fm]
  | succ k ih =>
    show (fm p k * (k + 1)) % p % p = (k + 1).factorial % p
    rw [Nat.mod_mod, Nat.mul_mod, ih, ← Nat.mul_mod, Nat.mul_comm, ← Nat.factorial_succ]

/-- A failure of the quadratic residue test modulo p for f + 1. -/
private def nq (mask p f : ℕ) : Bool := !(Nat.testBit mask ((f + 1) % p))

private lemma qr_sq {z y p mask : ℕ} (hp : 0 < p)
    (hc : ∀ b : Fin p, Nat.testBit mask (b.val ^ 2 % p) = true) (hy : y = z ^ 2) :
    Nat.testBit mask (y % p) = true := by
  rw [hy, Nat.pow_mod]
  exact hc ⟨z % p, Nat.mod_lt z hp⟩

private lemma kill {z n p mask : ℕ} (hp : 0 < p)
    (hc : ∀ b : Fin p, Nat.testBit mask (b.val ^ 2 % p) = true)
    (hn : nq mask p (fm p n) = true) (he : n.factorial + 1 = z ^ 2) : False := by
  have hsq : Nat.testBit mask ((n.factorial + 1) % p) = true := qr_sq hp hc he
  have hfm : (fm p n + 1) % p = (n.factorial + 1) % p := by
    rw [Nat.add_mod, fm_mod, ← Nat.add_mod]
  have h2 : nq mask p (fm p n) = false := by
    simp only [nq, hfm, hsq, Bool.not_true]
  rw [h2] at hn
  exact absurd hn (by decide)

private def q1277 : ℕ := 1513787096360635857917450090449159855211648476774805726561936628202614382193470817196540148774714795846145278261303172196988509441808375928788576922597795064203016936841924912242289490149682849002737901894456464361156162034675434493616775624576577885352549137718183074910653867774889657586587451182055589918451457225653977588434212050185269914184937015312903919496256717301088393096787
private def q769 : ℕ := 3078690754209139911544732682417515963188243735669974596585026663852901407704893616447705925830179175615796634279958246010356809715073181784725086757346996230455467505304722613811204696432848209159001184737783836328575084150751467391
private def q709 : ℕ := 1964135672264508109599679007115876984080968634832292332018394712282390536941014186976307206239491601195087394691690439545696774219565423355170993661821076902537218161652437252622572744425806291871021545667388086971
private def q823 : ℕ := 10150502393667949044742342021923690737796513253297773762435303359574235754849206007804959448858313631063333466147068186239953487756423750100295955536648903006535837026231124145560726515418349431206857963204564303438320847542028469623912355431031575
private def q1171 : ℕ := 12458724157955696594270268698996313909746968813402991007070897097611788643800345185636130138959763201764545780721932560536628817332020627492212931471132060996180783993259482933344315938889569250007888689894230997471658687311381495137205977187642330895718009251300826696181462771260601119685050506884608146579290135553474473496316329735984265498659086963
private def q727 : ℕ := 122553472601769251146184173066208642241524268425278968565965731916774670988748122554200631200399349515244490197870276344009461063184007311416867402063758386376377653790249247252232978236580378279936377284529513768149911

private def bad (n : ℕ) : Bool :=
  nq q1277 1277 (fm 1277 n) || nq q769 769 (fm 769 n) || nq q709 709 (fm 709 n) ||
    nq q823 823 (fm 823 n) || nq q1171 1171 (fm 1171 n) || nq q727 727 (fm 727 n)

set_option maxHeartbeats 2000000 in
private lemma table : ∀ m : Fin 444, bad (257 + m.val) = true := by
  decide +kernel

end Aux

theorem OMA.solution : OMA.R_oeis_a232802_R1_H2_R1_H2_R1.H1 := by
  intro n k hn hk
  intro B O hB hdiv hle hEq
  have hk1 : 1 ≤ k := by rcases hk with ⟨t, rfl⟩; omega
  have hB1 : 1 ≤ B := Nat.one_le_two_pow
  have hbk : 1 ≤ B * k := by nlinarith
  obtain ⟨d, hd⟩ : ∃ d, B * k = d + 1 := ⟨B * k - 1, by omega⟩
  have hE : n.factorial = 4 * d * (d + 1) := by
    have h := hEq
    rw [hd] at h
    simpa using h
  have hsq : n.factorial + 1 = (2 * d + 1) ^ 2 := by
    rw [hE]
    ring
  let i : Fin 444 := ⟨n - 257, by omega⟩
  have hi : 257 + i.val = n := by dsimp [i]; omega
  have hbad := Aux.table i
  rw [hi] at hbad
  simp only [Aux.bad, Bool.or_eq_true] at hbad
  rcases hbad with (((((h1 | h2) | h3) | h4) | h5) | h6)
  · exact Aux.kill (p := 1277) (mask := Aux.q1277) (z := 2 * d + 1) (n := n)
      (by decide) (by decide +kernel) h1 hsq
  · exact Aux.kill (p := 769) (mask := Aux.q769) (z := 2 * d + 1) (n := n)
      (by decide) (by decide +kernel) h2 hsq
  · exact Aux.kill (p := 709) (mask := Aux.q709) (z := 2 * d + 1) (n := n)
      (by decide) (by decide +kernel) h3 hsq
  · exact Aux.kill (p := 823) (mask := Aux.q823) (z := 2 * d + 1) (n := n)
      (by decide) (by decide +kernel) h4 hsq
  · exact Aux.kill (p := 1171) (mask := Aux.q1171) (z := 2 * d + 1) (n := n)
      (by decide) (by decide +kernel) h5 hsq
  · exact Aux.kill (p := 727) (mask := Aux.q727) (z := 2 * d + 1) (n := n)
      (by decide) (by decide +kernel) h6 hsq
