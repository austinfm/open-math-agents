import OMAReductions.R_oeis_a352991_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

-- Parts of this file are adapted from proofs/oeis-a352991.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.lean
-- by @BAIPIAOKER: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a352991.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.lean

-- Parts of this file are adapted from proofs/oeis-a352991.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.lean
-- by @tharunekam: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a352991.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.lean

-- Source: https://oeis.org/A001292 and https://oeis.org/A352991
-- Credit: the prefix decomposition and fifth-power residue masks are adapted from
-- proofs/oeis-a352991.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.lean (PR #404518).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/15697e3cdcdda372593d30d5a5fac43cba4c19dc/proofs/oeis-a352991.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.lean
-- Adapted for the band 1200 < m <= 2400 from
-- proofs/oeis-a352991.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.lean (same method and attribution).
/-!
For each prefix keep its value and its decimal scale modulo a common
multiple of the test moduli. The cut after r entries has residue
A(m) W(r) + (1 - W(m)) A(r). This formula works across the change from
three to four digits. We enumerate cuts by their last two digits and the
mod 8 and mod 125 conditions, using only the mod 9 and mod 100 conditions
of the reduction.
-/

open OMA.S_oeis_a352991 (concat)
open OMA.R_oeis_a352991_R1 (concat_snoc range'_snoc)
open OMA.R_oeis_a352991_R1_H2_R1 (concat_append)

namespace RotationSieve

private def modulus : ℕ := 1106945828791

private def radix (n : ℕ) : ℕ :=
  if n < 10 then 10 else if n < 100 then 100 else if n < 1000 then 1000 else 10000

private def value : ℕ → ℕ
  | 0 => 0
  | n+1 => (n+1 + radix (n+1) * value n) % modulus

private def scale : ℕ → ℕ
  | 0 => 1
  | n+1 => (radix (n+1) * scale n) % modulus

private def cut (m r : ℕ) : ℕ :=
  scale r * value m + (modulus + 1 - scale m) * value r

private def mask (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => mask p i ||| (1 <<< (i^5 % p))

private def miss (p v : ℕ) : Bool := !(mask p p).testBit (v%p)

private def reject (v : ℕ) : Bool :=
  miss 11 v || miss 31 v || miss 41 v || miss 61 v || miss 71 v ||
  miss 101 v || miss 181 v
private def endings : List ℕ := [0,1,7,24,25,32,43,49,51,57,68,75,76,93,99]

private def cuts : List ℕ := [
  0, 1, 2, 3, 6, 7, 9, 24, 25, 32, 43, 49,
  51, 57, 68, 75, 76, 93, 99, 101, 107, 125, 143, 149,
  151, 157, 168, 176, 193, 199, 201, 207, 224, 232, 243, 249,
  251, 257, 293, 299, 301, 307, 343, 349, 351, 357, 368, 375,
  376, 393, 399, 401, 407, 424, 432, 443, 449, 451, 457, 493,
  499, 501, 507, 543, 549, 551, 557, 568, 576, 593, 599, 601,
  607, 624, 625, 632, 643, 649, 651, 657, 693, 699, 701, 707,
  743, 749, 751, 757, 768, 776, 793, 799, 801, 807, 824, 832,
  843, 849, 851, 857, 875, 893, 899, 901, 907, 943, 949, 951,
  957, 968, 976, 993, 999, 1000, 1001, 1007, 1024, 1032, 1043, 1049,
  1051, 1057, 1093, 1099, 1101, 1107, 1125, 1143, 1149, 1151, 1157, 1168,
  1176, 1193, 1199, 1201, 1207, 1224, 1232, 1243, 1249, 1251, 1257, 1293,
  1299, 1301, 1307, 1343, 1349, 1351, 1357, 1368, 1375, 1376, 1393, 1399,
  1401, 1407, 1424, 1432, 1443, 1449, 1451, 1457, 1493, 1499, 1501, 1507,
  1543, 1549, 1551, 1557, 1568, 1576, 1593, 1599, 1601, 1607, 1624, 1625,
  1632, 1643, 1649, 1651, 1657, 1693, 1699, 1701, 1707, 1743, 1749, 1751,
  1757, 1768, 1776, 1793, 1799, 1801, 1807, 1824, 1832, 1843, 1849, 1851,
  1857, 1875, 1893, 1899, 1901, 1907, 1943, 1949, 1951, 1957, 1968, 1976,
  1993, 1999, 2000, 2001, 2007, 2024, 2032, 2043, 2049, 2051, 2057, 2093,
  2099, 2101, 2107, 2125, 2143, 2149, 2151, 2157, 2168, 2176, 2193, 2199,
  2201, 2207, 2224, 2232, 2243, 2249, 2251, 2257, 2293, 2299, 2301, 2307,
  2343, 2349, 2351, 2357, 2368, 2375, 2376, 2393, 2399
]

private def row (m : ℕ) : Bool :=
  !decide (m%9 ∈ ([0,1,4,7,8] : List ℕ)) ||
    cuts.all (fun r => decide (m ≤ r) || reject (cut m r))

private def shift (l : List ℕ) : ℕ :=
  10 ^ (l.reverse.flatMap (Nat.digits 10)).length

private theorem radix_eq (n : ℕ) (lo : 1 ≤ n) (hi : n < 10000) :
    10 ^ (Nat.digits 10 n).length = radix n := by
  unfold radix
  have len (k : ℕ) (a : 10^k ≤ n) (b : n < 10^(k+1)) :
      (Nat.digits 10 n).length = k + 1 := by
    have h := (Nat.lt_digits_length_iff (b := 10) (k := k) (by decide) n).mpr a
    have e := (Nat.digits_length_le_iff (b := 10) (k := k+1) (by decide) n).mpr b
    omega
  split
  · rw [len 0 (by omega) (by omega)]; rfl
  split
  · rw [len 1 (by omega) (by omega)]; rfl
  split
  · rw [len 2 (by omega) (by omega)]; rfl
  · rw [len 3 (by omega) (by omega)]; rfl

private theorem shift_append (l t : List ℕ) : shift (l ++ t) = shift t * shift l := by
  simp only [shift, List.reverse_append, List.flatMap_append, List.length_append, pow_add]

private theorem prefix_mod (m : ℕ) (hm : m < 10000) :
    concat (List.range' 1 m) ≡ value m [MOD modulus] ∧
    shift (List.range' 1 m) ≡ scale m [MOD modulus] := by
  induction m with
  | zero => exact ⟨.rfl, .rfl⟩
  | succ m ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    have w := radix_eq (m+1) (by omega) hm
    have s : shift [m+1] = radix (m+1) := by simpa [shift] using w
    rw [range'_snoc, concat_snoc, w, shift_append, s, value, scale]
    exact ⟨(Nat.ModEq.rfl.add (a.mul_left _)).trans (Nat.mod_modEq _ _).symm,
      (b.mul_left _).trans (Nat.mod_modEq _ _).symm⟩

private theorem cut_identity (m r : ℕ) (hr : r < m) :
    concat ((List.range' 1 m).rotate r) + shift (List.range' 1 m) * concat (List.range' 1 r) =
    shift (List.range' 1 r) * concat (List.range' 1 m) + concat (List.range' 1 r) := by
  let l := List.range' 1 m
  have decomp : l = List.range' 1 r ++ l.drop r := by
    have t := (List.take_append_drop r (List.range' 1 m)).symm
    rw [List.take_range'_of_length_ge (by omega)] at t
    exact t
  have join (s t : List ℕ) : concat (s ++ t) = concat t + shift t * concat s :=
    concat_append _ _
  have A := (congrArg concat decomp).trans (join _ _)
  have W := (congrArg shift decomp).trans (shift_append _ _)
  rw [List.rotate_eq_drop_append_take (by simp; omega),
    List.take_range'_of_length_ge (by omega), join]
  dsimp only [l] at A W
  rw [A, W]
  ring

private theorem cut_mod (m r : ℕ) (hr : r < m) (hm : m < 10000) :
    concat ((List.range' 1 m).rotate r) ≡ cut m r [MOD modulus] := by
  obtain ⟨am,wm⟩ := prefix_mod m hm
  obtain ⟨ar,wr⟩ := prefix_mod r (by omega)
  apply Nat.ModEq.add_right_cancel (wm.mul ar)
  rw [cut_identity m r hr]
  apply ((wr.mul am).add ar).trans
  have bd : scale m ≤ modulus + 1 := by
    cases m with
    | zero => rw [scale]; omega
    | succ i => rw [scale]; exact (Nat.mod_lt _ (by decide : 0 < modulus)).le.trans (by omega)
  rw [cut, add_assoc, ← add_mul, Nat.sub_add_cancel bd, add_mul, one_mul]
  have vanish : modulus * value r ≡ 0 [MOD modulus] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  exact Nat.ModEq.rfl.add (by simpa only [zero_add] using
    (vanish.symm.add (Nat.ModEq.rfl (a := value r))))

private theorem marked (p b i : ℕ) (h : b < i) :
    (mask p i).testBit (b^5 % p) = true := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [mask, Nat.testBit_or, Bool.or_eq_true]
    by_cases e : b = i
    · right
      subst b
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
      simp
    exact Or.inl (ih (by omega))

private theorem sound {p v b : ℕ} (hp : 0 < p) (hd : p ∣ modulus)
    (hb : b ^ 5 ≡ v [MOD modulus]) (h : miss p v = true) : False := by
  have z := marked p (b % p) p (Nat.mod_lt _ hp)
  have e : b^5 % p = v % p := hb.of_dvd hd
  rw [← Nat.pow_mod, e] at z
  simp [miss,z] at h

private theorem excluded {v b : ℕ} (h : reject v = true) (hb : b ^ 5 ≡ v [MOD modulus]) :
    False := by
  simp only [reject, Bool.or_eq_true] at h
  rcases h with ((((((h|h)|h)|h)|h)|h)|h) <;> exact sound (by decide) (by decide) hb h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem listed_kernel : ∀ r : Fin 2400, 0 < r.val →
    (r.val < 10 → r.val ∈ ([1, 2, 3, 6, 7, 9] : List ℕ)) →
    (10 ≤ r.val → r.val % 100 ∈ endings) →
    (100 ≤ r.val → (r.val % 8 = 0 ∨ r.val % 2 = 1) ∧
      (r.val % 125 = 0 ∨ r.val % 5 ≠ 0)) →
    r.val ∈ cuts := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block1201 : ∀ i : Fin 60, row (1201 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block1261 : ∀ i : Fin 60, row (1261 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block1321 : ∀ i : Fin 60, row (1321 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block1381 : ∀ i : Fin 60, row (1381 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block1441 : ∀ i : Fin 60, row (1441 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block1501 : ∀ i : Fin 60, row (1501 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block1561 : ∀ i : Fin 60, row (1561 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block1621 : ∀ i : Fin 60, row (1621 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block1681 : ∀ i : Fin 60, row (1681 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block1741 : ∀ i : Fin 60, row (1741 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block1801 : ∀ i : Fin 60, row (1801 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block1861 : ∀ i : Fin 60, row (1861 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block1921 : ∀ i : Fin 60, row (1921 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block1981 : ∀ i : Fin 60, row (1981 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block2041 : ∀ i : Fin 60, row (2041 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block2101 : ∀ i : Fin 60, row (2101 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block2161 : ∀ i : Fin 60, row (2161 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block2221 : ∀ i : Fin 60, row (2221 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block2281 : ∀ i : Fin 60, row (2281 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem block2341 : ∀ i : Fin 60, row (2341 + i.val) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem checked (m : ℕ) (lo : 1200 < m) (hi : m ≤ 2400) : row m = true := by
  by_cases h1201 : m < 1261
  · have z : row (1201 + (m - 1201)) = true := block1201 ⟨m - 1201, by omega⟩
    rwa [show 1201 + (m - 1201) = m by omega] at z
  by_cases h1261 : m < 1321
  · have z : row (1261 + (m - 1261)) = true := block1261 ⟨m - 1261, by omega⟩
    rwa [show 1261 + (m - 1261) = m by omega] at z
  by_cases h1321 : m < 1381
  · have z : row (1321 + (m - 1321)) = true := block1321 ⟨m - 1321, by omega⟩
    rwa [show 1321 + (m - 1321) = m by omega] at z
  by_cases h1381 : m < 1441
  · have z : row (1381 + (m - 1381)) = true := block1381 ⟨m - 1381, by omega⟩
    rwa [show 1381 + (m - 1381) = m by omega] at z
  by_cases h1441 : m < 1501
  · have z : row (1441 + (m - 1441)) = true := block1441 ⟨m - 1441, by omega⟩
    rwa [show 1441 + (m - 1441) = m by omega] at z
  by_cases h1501 : m < 1561
  · have z : row (1501 + (m - 1501)) = true := block1501 ⟨m - 1501, by omega⟩
    rwa [show 1501 + (m - 1501) = m by omega] at z
  by_cases h1561 : m < 1621
  · have z : row (1561 + (m - 1561)) = true := block1561 ⟨m - 1561, by omega⟩
    rwa [show 1561 + (m - 1561) = m by omega] at z
  by_cases h1621 : m < 1681
  · have z : row (1621 + (m - 1621)) = true := block1621 ⟨m - 1621, by omega⟩
    rwa [show 1621 + (m - 1621) = m by omega] at z
  by_cases h1681 : m < 1741
  · have z : row (1681 + (m - 1681)) = true := block1681 ⟨m - 1681, by omega⟩
    rwa [show 1681 + (m - 1681) = m by omega] at z
  by_cases h1741 : m < 1801
  · have z : row (1741 + (m - 1741)) = true := block1741 ⟨m - 1741, by omega⟩
    rwa [show 1741 + (m - 1741) = m by omega] at z
  by_cases h1801 : m < 1861
  · have z : row (1801 + (m - 1801)) = true := block1801 ⟨m - 1801, by omega⟩
    rwa [show 1801 + (m - 1801) = m by omega] at z
  by_cases h1861 : m < 1921
  · have z : row (1861 + (m - 1861)) = true := block1861 ⟨m - 1861, by omega⟩
    rwa [show 1861 + (m - 1861) = m by omega] at z
  by_cases h1921 : m < 1981
  · have z : row (1921 + (m - 1921)) = true := block1921 ⟨m - 1921, by omega⟩
    rwa [show 1921 + (m - 1921) = m by omega] at z
  by_cases h1981 : m < 2041
  · have z : row (1981 + (m - 1981)) = true := block1981 ⟨m - 1981, by omega⟩
    rwa [show 1981 + (m - 1981) = m by omega] at z
  by_cases h2041 : m < 2101
  · have z : row (2041 + (m - 2041)) = true := block2041 ⟨m - 2041, by omega⟩
    rwa [show 2041 + (m - 2041) = m by omega] at z
  by_cases h2101 : m < 2161
  · have z : row (2101 + (m - 2101)) = true := block2101 ⟨m - 2101, by omega⟩
    rwa [show 2101 + (m - 2101) = m by omega] at z
  by_cases h2161 : m < 2221
  · have z : row (2161 + (m - 2161)) = true := block2161 ⟨m - 2161, by omega⟩
    rwa [show 2161 + (m - 2161) = m by omega] at z
  by_cases h2221 : m < 2281
  · have z : row (2221 + (m - 2221)) = true := block2221 ⟨m - 2221, by omega⟩
    rwa [show 2221 + (m - 2221) = m by omega] at z
  by_cases h2281 : m < 2341
  · have z : row (2281 + (m - 2281)) = true := block2281 ⟨m - 2281, by omega⟩
    rwa [show 2281 + (m - 2281) = m by omega] at z
  by_cases h2341 : m < 2401
  · have z : row (2341 + (m - 2341)) = true := block2341 ⟨m - 2341, by omega⟩
    rwa [show 2341 + (m - 2341) = m by omega] at z
  omega

end RotationSieve

open RotationSieve in
theorem OMA.solution :
    OMA.R_oeis_a352991_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m r x b lo hi _ hr hx hm hx1 hx2 hx3 hexist suffix eq
  have hmem : r ∈ cuts := by
    by_cases hr0 : r = 0
    · subst r
      unfold cuts
      exact List.mem_cons_self
    · have hxr : x = r := by
        rw [hx, if_neg hr0]
      have hrpos : 0 < r := by omega
      have hc1 : r < 10 → r ∈ ([1, 2, 3, 6, 7, 9] : List ℕ) := by
        intro hlt
        have hxlt : x < 10 := by omega
        simpa [hxr] using hx3 hxlt
      have hc2 : 10 ≤ r → r % 100 ∈ endings := by
        intro hge
        have hxge : 10 ≤ x := by omega
        have hs := suffix hxge
        rw [hxr] at hs
        unfold endings
        exact hs
      have hc3 : 100 ≤ r → (r % 8 = 0 ∨ r % 2 = 1) ∧
          (r % 125 = 0 ∨ r % 5 ≠ 0) := by
        intro hge
        have hxge : 100 ≤ x := by omega
        have h := hx2 hxge
        simpa [hxr] using h
      exact listed_kernel ⟨r, by omega⟩ hrpos hc1 hc2 hc3
  have rows := checked m lo hi
  simp only [row, decide_eq_true hm, Bool.not_true, Bool.false_or] at rows
  have test := List.all_eq_true.mp rows r hmem
  have hit := cut_mod m r hr (by omega)
  rw [eq] at hit
  apply excluded _ hit
  simpa only [decide_eq_false (not_le.mpr hr), Bool.false_or] using test
