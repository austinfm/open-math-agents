import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Write p = 4 * ip + 3, a = ia + 2 and q = 4 * iq + 3 with
ip < 3, ia < 6, iq < 67. For every such triple with 1200 < p^a * q ≤ 2400,
the number p^a * q + 12 has at least three prime factors only when
totient (p^a * q + 12) differs from totient (p^a * q) + 12.
The finite kernel computation checks the 3 * 6 * 67 triples, of which only
finitely many lie in the range. Hence A n has no such n.
-/

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem small :
    ∀ ip : Fin 3, ∀ ia : Fin 6, ∀ iq : Fin 67,
      1200 < (4 * ip.val + 3) ^ (ia.val + 2) * (4 * iq.val + 3) →
      (4 * ip.val + 3) ^ (ia.val + 2) * (4 * iq.val + 3) ≤ 2400 →
      3 ≤ ((4 * ip.val + 3) ^ (ia.val + 2) * (4 * iq.val + 3) + 12).primeFactors.card →
      ((4 * ip.val + 3) ^ (ia.val + 2) * (4 * iq.val + 3) + 12).totient ≠
        ((4 * ip.val + 3) ^ (ia.val + 2) * (4 * iq.val + 3)).totient + 12 := by
  decide +kernel

theorem OMA.solution :
    OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n p q a hn1 hn2 hodd hA hc3 h8 ht4 hodd1 hp hq hpq hp4 hq4 ha hna
  have hpge : 3 ≤ p := by omega
  have hqpos : 0 < q := by have := hq.two_le; omega
  have hp3 : p ^ 3 ≤ n := by
    have hqge : p ≤ q := by omega
    calc
      p ^ 3 ≤ p ^ (a + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = p ^ a * p := by rw [pow_succ]
      _ ≤ p ^ a * q := Nat.mul_le_mul_left _ hqge
      _ = n := by omega
  have hp13 : p ≤ 13 := by
    by_contra h
    have h14 : 14 ≤ p := by omega
    have hle : 14 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left h14 3
    norm_num at hle
    omega
  have hp11 : p ≤ 11 := by omega
  have hp4' : 4 * (p / 4) + 3 = p := by omega
  have hq4' : 4 * (q / 4) + 3 = q := by omega
  have hpa : 9 ≤ p ^ a := by
    calc
      9 = 3 ^ 2 := by norm_num
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hpge 2
      _ ≤ p ^ a := Nat.pow_le_pow_right (by omega) ha
  have ha8' : a - 2 + 2 = a := by omega
  have hpdiv : p / 4 < 3 := by omega
  have haval : a - 2 < 6 := by
    by_contra h
    have h8 : 8 ≤ a := by omega
    have hbase : 3 ^ 8 ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) h8
    have h3a : 3 ^ a ≤ p ^ a := Nat.pow_le_pow_left hpge a
    have hpn : p ^ a ≤ n := by
      have : p ^ a * 1 ≤ p ^ a * q := Nat.mul_le_mul_left _ (by omega)
      omega
    norm_num at hbase
    omega
  have hqdiv : q / 4 < 67 := by
    have hqbound : 9 * q ≤ 2400 := by
      have : 9 * q ≤ p ^ a * q := Nat.mul_le_mul_right q hpa
      omega
    have hq266 : q ≤ 266 := by omega
    omega
  let ip : Fin 3 := ⟨p / 4, hpdiv⟩
  let ia : Fin 6 := ⟨a - 2, haval⟩
  let iq : Fin 67 := ⟨q / 4, hqdiv⟩
  have hf := small ip ia iq
  have hpexpr : (4 * ip.val + 3) = p := by
    dsimp [ip]
    exact hp4'
  have haexpr : (ia.val + 2) = a := by
    dsimp [ia]
    exact ha8'
  have hqexpr : (4 * iq.val + 3) = q := by
    dsimp [iq]
    exact hq4'
  rw [hpexpr, haexpr, hqexpr] at hf
  have hn1' : 1200 < p ^ a * q := by rw [← hna]; exact hn1
  have hn2' : p ^ a * q ≤ 2400 := by rw [← hna]; exact hn2
  have hc3' : 3 ≤ (p ^ a * q + 12).primeFactors.card := by rw [← hna]; exact hc3
  have hphi := hA.2.2.1
  rw [hna] at hphi
  exact (hf hn1' hn2' hc3') hphi
