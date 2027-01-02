import OMAReductions.R_OeisA109671_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Parts of this file are adapted from proofs/OeisA109671.conjecture.R1.H2.R1.H2.R1.H2.R1.H1.lean
-- by @parton69: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA109671.conjecture.R1.H2.R1.H2.R1.H2.R1.H1.lean
-- Problem: OeisA109671.conjecture.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @parton69
-- Uses: @walterreade for the split in receipt 164678.
-- Uses: @Haruzame0 and @amp2600 for the power-of-two anchors, following Daniel Larsen.
-- Uses: @chrisneeley for the verified row construction and lookup lemmas.
-- The witnesses and variable prefix lengths below are new for this interval.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63d782740a8165ef3853879f8073ce7e0bd37966/proofs/OeisA109671.conjecture.R1.H2.R1.H1.R1.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/367366
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/109704
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/29672
-- Source: https://oeis.org/A109671

/-!
# Occurrences of values congruent to two modulo three in 600 < m <= 1200

At level k, keep only the prefix needed to recover the next level. Each needed
child takes its even entry from its parent and its odd entry from the recursion.
For all 199 values except m = 728 (whose successor 729 is a power of three) the
table below certifies an occurrence at index 2^k + j.
-/

namespace Aux

open OeisA109671
open OMA.R_OeisA109671_conjecture_R1 (a_even a_odd)
open private firstValue oddAnchor evenAnchor from OMAReductions.R_OeisA109671_conjecture_R1_H2_R1

private def needed (k : ℕ) : ℕ :=
  ([1, 1, 1, 1, 1, 1, 1, 1, 2, 4, 7, 14, 27, 53, 105, 210, 420, 839, 1678, 1030, 2059, 3102, 2266, 2484, 2629, 2117, 4234] : List ℕ).getD k 0

private def stepA (p h : ℕ) : ℕ :=
  if p > h then p - h else p + h

private def aPow2m1 (k : ℕ) : ℕ :=
  if k % 2 = 1 then 3 ^ ((k - 1) / 2) else 2 * 3 ^ (k / 2 - 1)

private lemma aPow2m1_eq (k : ℕ) (hk : 0 < k) : a (2 ^ k - 1) = aPow2m1 k := by
  unfold aPow2m1
  by_cases hodd : k % 2 = 1
  · rw [if_pos hodd]
    have hk' : k = 2 * ((k - 1) / 2) + 1 := by omega
    conv_lhs => rw [hk']
    exact oddAnchor ((k - 1) / 2)
  · rw [if_neg hodd]
    have hk' : k = 2 * (k / 2 - 1) + 2 := by omega
    conv_lhs => rw [hk']
    exact evenAnchor (k / 2 - 1)

private def nextRowAux : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, p =>
    let y := stepA p x
    x :: y :: nextRowAux xs y

private lemma nextRowAux_spec (k : ℕ) (hk : 0 < k) :
    ∀ (prev : List ℕ) (off : ℕ),
      (∀ i (hi : i < prev.length), prev[i] = a (2 ^ (k - 1) + (off + i))) →
      ∀ p, p = a (2 ^ k + 2 * off - 1) →
      ∀ j (hj : j < (nextRowAux prev p).length),
        (nextRowAux prev p)[j] = a (2 ^ k + (2 * off + j)) := by
  intro prev
  induction prev with
  | nil =>
    intro off _ p _ j hj
    simp [nextRowAux] at hj
  | cons x xs ih =>
    intro off hprev p hp j hj
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      cases k with
      | zero => omega
      | succ k' => simp [pow_succ']
    have hx : x = a (2 ^ (k - 1) + off) := by
      have h0 := hprev 0 (by simp)
      simpa [List.getElem_cons_zero] using h0
    have hpos : 0 < 2 ^ (k - 1) + off := by
      have : 0 < 2 ^ (k - 1) := Nat.two_pow_pos (k - 1)
      omega
    have hy : stepA p x = a (2 ^ k + (2 * off + 1)) := by
      have h1 : 2 ^ k + (2 * off + 1) = 2 * (2 ^ (k - 1) + off) + 1 := by omega
      have h2 : 2 ^ k + 2 * off - 1 = 2 * (2 ^ (k - 1) + off) - 1 := by omega
      rw [h1, a_odd _ hpos, ← h2, ← hp, ← hx]
      rfl
    cases j with
    | zero =>
      simp only [nextRowAux, List.getElem_cons_zero]
      rw [hx]
      have h0 : 2 ^ k + (2 * off + 0) = 2 * (2 ^ (k - 1) + off) := by omega
      rw [h0, a_even]
    | succ j1 =>
      cases j1 with
      | zero =>
        simp only [nextRowAux, List.getElem_cons_succ, List.getElem_cons_zero]
        exact hy
      | succ j2 =>
        simp only [nextRowAux, List.getElem_cons_succ]
        have hxs : ∀ i (hi : i < xs.length), xs[i] = a (2 ^ (k - 1) + (off + 1 + i)) := by
          intro i hi
          have h := hprev (i + 1) (by simpa using Nat.succ_lt_succ hi)
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
        have hy' : stepA p x = a (2 ^ k + 2 * (off + 1) - 1) := by
          rw [hy]; congr 1
        have hrec := ih (off + 1) hxs (stepA p x) hy' j2 (by simpa [nextRowAux] using hj)
        exact hrec.trans (by congr 1; omega)

private def row : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => nextRowAux ((row k).take (needed k)) (aPow2m1 (k + 1))

private lemma row_spec : ∀ k j (hj : j < (row k).length), (row k)[j] = a (2 ^ k + j) := by
  intro k
  induction k with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by simpa [row] using hj
    subst hj0
    simp [row, firstValue]
  | succ k ih =>
    intro j hj
    have htake : ∀ i (hi : i < ((row k).take (needed k)).length),
        ((row k).take (needed k))[i] = a (2 ^ ((k + 1) - 1) + (0 + i)) := by
      intro i hi
      rw [List.getElem_take]
      have hi' : i < (row k).length := by simp [List.length_take] at hi; omega
      simpa using ih i hi'
    have hp : aPow2m1 (k + 1) = a (2 ^ (k + 1) + 2 * 0 - 1) := by
      simpa using (aPow2m1_eq (k + 1) (Nat.succ_pos k)).symm
    have h := nextRowAux_spec (k + 1) (Nat.succ_pos k) ((row k).take (needed k)) 0 htake
      (aPow2m1 (k + 1)) hp j (by simpa [row] using hj)
    exact h.trans (by congr 1; omega)

private def buildRows : ℕ → List (List ℕ)
  | 0 => [[1]]
  | k + 1 =>
    let rs := buildRows k
    match rs with
    | [] => []
    | r :: _ => nextRowAux (r.take (needed k)) (aPow2m1 (k + 1)) :: rs

private lemma buildRows_head : ∀ k, (buildRows k).head? = some (row k) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [buildRows]
    cases h : buildRows k with
    | nil => simp [h] at ih
    | cons r rs =>
      simp only [h, List.head?_cons, Option.some.injEq] at ih
      subst ih
      rfl

private lemma buildRows_getElem? : ∀ k i, i ≤ k → (buildRows k)[k - i]? = some (row i) := by
  intro k
  induction k with
  | zero =>
    intro i hi
    have : i = 0 := by omega
    subst this
    rfl
  | succ k ih =>
    intro i hi
    have hhead := buildRows_head k
    cases h : buildRows k with
    | nil => simp [h] at hhead
    | cons r rs =>
      simp only [h, List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      by_cases hik : i = k + 1
      · subst hik
        simp [buildRows, h, row]
      · have hik' : i ≤ k := by omega
        have hsub : k + 1 - i = (k - i) + 1 := by omega
        rw [hsub]
        simp only [buildRows, h, List.getElem?_cons_succ]
        rw [← h]
        exact ih i hik'

private def allRows : List (List ℕ) := buildRows 27

private def witnesses : List (ℕ × ℕ × ℕ) :=
  [(602, 26, 2843), (605, 22, 4021),
 (608, 18, 503), (611, 20, 207),
 (614, 21, 613), (617, 23, 539),
 (620, 20, 1715), (623, 17, 255),
 (626, 21, 2617), (629, 19, 3317),
 (632, 19, 3355), (635, 20, 663),
 (638, 24, 2675), (641, 21, 573),
 (644, 20, 185), (647, 21, 2381),
 (650, 21, 2095), (653, 23, 891),
 (656, 21, 907), (659, 20, 171),
 (662, 19, 859), (665, 17, 353),
 (668, 21, 571), (671, 20, 855),
 (674, 24, 1931), (677, 24, 841),
 (680, 23, 2077), (683, 19, 359),
 (686, 23, 3559), (689, 17, 161),
 (692, 22, 1037), (695, 20, 277),
 (698, 18, 1247), (701, 21, 1305),
 (704, 21, 541), (707, 20, 111),
 (710, 18, 101), (713, 20, 117),
 (716, 20, 89), (719, 21, 1355),
 (722, 16, 53), (725, 18, 39),
 (731, 17, 9), (734, 19, 37),
 (737, 19, 81), (740, 20, 1313),
 (743, 21, 1019), (746, 19, 97),
 (749, 21, 177), (752, 17, 109),
 (755, 19, 147), (758, 21, 145),
 (761, 21, 189), (764, 23, 2209),
 (767, 21, 165), (770, 23, 3973),
 (773, 19, 201), (776, 19, 217),
 (779, 27, 753), (782, 26, 1505),
 (785, 21, 237), (788, 19, 493),
 (791, 21, 273), (794, 21, 499),
 (797, 22, 385), (800, 27, 8467),
 (803, 19, 279), (806, 19, 265),
 (809, 24, 2209), (812, 27, 8437),
 (815, 20, 409), (818, 21, 1585),
 (821, 22, 1353), (824, 21, 811),
 (827, 21, 285), (830, 23, 751),
 (833, 20, 531), (836, 21, 277),
 (839, 22, 373), (842, 19, 253),
 (845, 22, 1329), (848, 24, 1895),
 (851, 22, 2491), (854, 21, 733),
 (857, 22, 589), (860, 20, 305),
 (863, 19, 297), (866, 21, 289),
 (869, 26, 1891), (872, 22, 1709),
 (875, 19, 839), (878, 24, 1889),
 (881, 22, 1261), (884, 25, 4285),
 (887, 21, 3201), (890, 21, 553),
 (893, 22, 355), (896, 22, 3413),
 (899, 22, 513), (902, 23, 1645),
 (905, 17, 479), (908, 21, 799),
 (911, 22, 1597), (914, 21, 325),
 (917, 25, 765), (920, 19, 301),
 (923, 21, 2063), (926, 19, 1735),
 (929, 21, 369), (932, 22, 719),
 (935, 24, 471), (938, 24, 4967),
 (941, 26, 789), (944, 23, 3031),
 (947, 21, 647), (950, 27, 7255),
 (953, 22, 1021), (956, 24, 1241),
 (959, 22, 3535), (962, 19, 673),
 (965, 17, 455), (968, 23, 4531),
 (971, 20, 805), (974, 25, 3019),
 (977, 23, 2043), (980, 22, 665),
 (983, 22, 331), (986, 24, 1757),
 (989, 17, 119), (992, 22, 6203),
 (995, 24, 1441), (998, 21, 1861),
 (1001, 24, 459), (1004, 21, 505),
 (1007, 24, 477), (1010, 22, 1691),
 (1013, 24, 1399), (1016, 23, 1531),
 (1019, 18, 237), (1022, 21, 661),
 (1025, 24, 1717), (1028, 21, 1213),
 (1031, 21, 857), (1034, 23, 1867),
 (1037, 22, 2005), (1040, 21, 973),
 (1043, 19, 671), (1046, 26, 3701),
 (1049, 24, 1077), (1052, 26, 2597),
 (1055, 19, 485), (1058, 19, 1219),
 (1061, 24, 447), (1064, 22, 5369),
 (1067, 20, 325), (1070, 25, 5101),
 (1073, 20, 489), (1076, 24, 971),
 (1079, 21, 4091), (1082, 23, 4303),
 (1085, 20, 949), (1088, 23, 2233),
 (1091, 22, 1191), (1094, 21, 385),
 (1097, 22, 2059), (1100, 22, 1085),
 (1103, 25, 1925), (1106, 21, 3367),
 (1109, 23, 2705), (1112, 21, 4117),
 (1115, 24, 2427), (1118, 22, 479),
 (1121, 20, 931), (1124, 21, 781),
 (1127, 23, 581), (1130, 25, 2311),
 (1133, 22, 949), (1136, 25, 5257),
 (1139, 21, 2025), (1142, 22, 3017),
 (1145, 20, 717), (1148, 21, 1741),
 (1151, 26, 1501), (1154, 21, 3223),
 (1157, 22, 1345), (1160, 21, 1309),
 (1163, 25, 1131), (1166, 21, 1765),
 (1169, 18, 153), (1172, 25, 1141),
 (1175, 18, 705), (1178, 26, 2231),
 (1181, 23, 1157), (1184, 22, 635),
 (1187, 18, 129), (1190, 23, 1003),
 (1193, 22, 1095), (1196, 24, 1205),
 (1199, 18, 105)]

private def checkWit (rs : List (List ℕ)) (w : ℕ × ℕ × ℕ) : Bool :=
  let (m, k, j) := w
  k ≤ 27 &&
  match rs[27 - k]? with
  | some r => r[j]? == some m
  | none => false

private def checkAll : Bool :=
  witnesses.all (checkWit allRows) &&
  (List.range 1201).all fun m =>
    !(600 < m && m % 3 == 2 && decide (m ≠ 728)) ||
      witnesses.any (fun w => w.1 == m)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
private lemma checkAll_true : checkAll = true := by decide +kernel

theorem covers : ∀ m : ℕ, 600 < m → m ≤ 1200 → m % 3 = 2 →
    (∀ j : ℕ, m + 1 ≠ 3 ^ j) → ∃ n : ℕ, 0 < n ∧ a n = m := by
  intro m hm0 hm1200 hm3 hpow
  have hm728 : m ≠ 728 := by
    intro h
    apply hpow 6
    rw [h]
    norm_num
  have ⟨hW, hC⟩ := Bool.and_eq_true_iff.mp checkAll_true
  have hm_mem : m ∈ List.range 1201 := List.mem_range.mpr (by omega)
  have hcov := List.all_eq_true.mp hC m hm_mem
  have hcond : (600 < m && m % 3 == 2 && decide (m ≠ 728)) = true := by
    simp [hm0, hm3, hm728]
  simp only [hcond, Bool.not_true, Bool.false_or] at hcov
  obtain ⟨⟨m', k, j⟩, hw_mem, hm_eq⟩ := List.any_eq_true.mp hcov
  have hm' : m' = m := by simpa using hm_eq
  rw [hm'] at hw_mem
  have hchk := List.all_eq_true.mp hW (m, k, j) hw_mem
  simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hk27, hmatch⟩ := hchk
  have hrow : allRows[27 - k]? = some (row k) := buildRows_getElem? 27 k hk27
  rw [hrow] at hmatch
  simp only [beq_iff_eq] at hmatch
  obtain ⟨hj, hget⟩ := List.getElem?_eq_some_iff.mp hmatch
  refine ⟨2 ^ k + j, by have := Nat.two_pow_pos k; omega, ?_⟩
  rw [← row_spec k j hj, hget]
end Aux

theorem OMA.solution : OMA.R_OeisA109671_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m h0 h1 hm hpow
  exact Aux.covers m h0 h1 hm hpow
