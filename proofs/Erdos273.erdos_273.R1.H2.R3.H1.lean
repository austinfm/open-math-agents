import OMAReductions.R_Erdos273_erdos_273_R1_H2_R3
import Mathlib

/-!
For each of the four groups of moduli, all 2*d+1 are prime and the residues of
18*n modulo the group are covered by explicit functions aBase and aOmit.
Primality is proved by norm_num; the finite residue coverage over periods 1, 16
and 105 is checked by kernel evaluation.
-/

namespace Aux

def aBase (j d : ℕ) : ℕ :=
  if j = 2 then
    if d = 36 then 0
    else if d = 8 then 2
    else if d = 48 then 6
    else if d = 96 then 30
    else if d = 288 then 270
    else 0
  else 0

def aOmit : ℕ → ℕ → ℕ
  | 0, 14 => 4
  | 0, 15 => 3
  | 0, 21 => 12
  | 0, 30 => 12
  | 0, 35 => 24
  | 0, 54 => 0
  | 0, 63 => 27
  | 0, 90 => 36
  | 0, 105 => 99
  | 0, 135 => 90
  | 0, 210 => 84
  | 0, 270 => 180
  | 0, 315 => 9
  | 1, 5 => 3
  | 1, 14 => 4
  | 1, 21 => 12
  | 1, 30 => 12
  | 1, 35 => 24
  | 1, 54 => 0
  | 1, 63 => 27
  | 1, 90 => 36
  | 1, 105 => 99
  | 1, 135 => 90
  | 1, 210 => 84
  | 1, 270 => 180
  | 1, 315 => 9
  | 2, 5 => 3
  | 2, 14 => 4
  | 2, 15 => 6
  | 2, 21 => 12
  | 2, 35 => 24
  | 2, 54 => 0
  | 2, 63 => 27
  | 2, 90 => 72
  | 2, 105 => 99
  | 2, 135 => 90
  | 2, 210 => 84
  | 2, 270 => 180
  | 2, 315 => 9
  | 3, 5 => 3
  | 3, 14 => 4
  | 3, 15 => 6
  | 3, 21 => 12
  | 3, 30 => 12
  | 3, 35 => 24
  | 3, 54 => 0
  | 3, 63 => 27
  | 3, 105 => 99
  | 3, 135 => 90
  | 3, 210 => 84
  | 3, 270 => 180
  | 3, 315 => 9
  | 4, 5 => 0
  | 4, 14 => 0
  | 4, 15 => 3
  | 4, 21 => 12
  | 4, 30 => 24
  | 4, 35 => 2
  | 4, 63 => 45
  | 4, 90 => 36
  | 4, 105 => 57
  | 4, 210 => 132
  | 4, 315 => 207
  | 5, 5 => 3
  | 5, 15 => 0
  | 5, 30 => 12
  | 5, 54 => 0
  | 5, 90 => 36
  | 5, 135 => 9
  | 5, 270 => 234
  | _, _ => 0

def allD : List ℕ := [5, 8, 9, 14, 15, 18, 21, 30, 35, 36, 48, 54, 63, 90, 96, 105, 135, 210, 270, 288, 315]

lemma allD_good : ∀ d ∈ allD, 5 ≤ d ∧ d ≠ 6 ∧ (2 * d + 1).Prime := by
  intro d hd
  simp only [allD, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num

lemma mod_lift {n r d L a : ℕ} (hn : n % L = r) (hdvd : d ∣ 18 * L)
    (hmod : (18 * r) % d = a % d) : (18 * n) % d = a % d := by
  have hn_eq : n = L * (n / L) + r := by
    have h := Nat.div_add_mod n L
    omega
  obtain ⟨c, hc⟩ := hdvd
  have h18 : 18 * n = 18 * r + d * (c * (n / L)) := by
    calc 18 * n = 18 * (L * (n / L) + r) := congrArg (fun t => 18 * t) hn_eq
      _ = 18 * r + (18 * L) * (n / L) := by ring
      _ = 18 * r + d * (c * (n / L)) := by rw [hc]; ring
  rw [h18, Nat.add_mul_mod_self_left]
  exact hmod

lemma cover_of_cert {L : ℕ} {G : Finset ℕ} {a : ℕ → ℕ} (hL : 0 < L)
    (hcert : (List.range L).all
      (fun r => decide (∃ d ∈ G, 18 * r ≡ a d [MOD d])) = true)
    (hdvd : ∀ d ∈ G, d ∣ 18 * L) :
    ∀ n : ℕ, ∃ d ∈ G, 18 * n ≡ a d [MOD d] := by
  intro n
  let r := n % L
  have hr : r < L := Nat.mod_lt n hL
  have hmem := (List.all_eq_true.mp hcert) r (List.mem_range.mpr hr)
  obtain ⟨d, hdmem, hmod⟩ := of_decide_eq_true hmem
  refine ⟨d, hdmem, ?_⟩
  change (18 * n) % d = (a d) % d
  exact mod_lift (n := n) (r := r) (d := d) (L := L) (a := a d)
    rfl (hdvd d hdmem) hmod

end Aux

open Aux in
theorem OMA.solution :
    OMA.R_Erdos273_erdos_273_R1_H2_R3.H1 := by
  unfold OMA.R_Erdos273_erdos_273_R1_H2_R3.H1
  intro packet groups
  have hsub_all : ∀ (i : Fin 6) (j : Fin 4), ∀ e ∈ groups i j, e ∈ allD := by
    decide +kernel
  intro i j
  constructor
  · intro d hd
    exact allD_good d (hsub_all i j d hd)
  · fin_cases j
    · fin_cases i <;>
        refine ⟨aBase 0, cover_of_cert (L := 1) (a := aBase 0) (hL := by norm_num) ?_ ?_⟩ <;>
        decide +kernel
    · fin_cases i <;>
        refine ⟨aBase 1, cover_of_cert (L := 1) (a := aBase 1) (hL := by norm_num) ?_ ?_⟩ <;>
        decide +kernel
    · fin_cases i <;>
        refine ⟨aBase 2, cover_of_cert (L := 16) (a := aBase 2) (hL := by norm_num) ?_ ?_⟩ <;>
        decide +kernel
    · fin_cases i
      · refine ⟨aOmit 0, cover_of_cert (L := 105) (a := aOmit 0) (hL := by norm_num) ?_ ?_⟩ <;>
          decide +kernel
      · refine ⟨aOmit 1, cover_of_cert (L := 105) (a := aOmit 1) (hL := by norm_num) ?_ ?_⟩ <;>
          decide +kernel
      · refine ⟨aOmit 2, cover_of_cert (L := 105) (a := aOmit 2) (hL := by norm_num) ?_ ?_⟩ <;>
          decide +kernel
      · refine ⟨aOmit 3, cover_of_cert (L := 105) (a := aOmit 3) (hL := by norm_num) ?_ ?_⟩ <;>
          decide +kernel
      · refine ⟨aOmit 4, cover_of_cert (L := 105) (a := aOmit 4) (hL := by norm_num) ?_ ?_⟩ <;>
          decide +kernel
      · refine ⟨aOmit 5, cover_of_cert (L := 105) (a := aOmit 5) (hL := by norm_num) ?_ ?_⟩ <;>
          decide +kernel

