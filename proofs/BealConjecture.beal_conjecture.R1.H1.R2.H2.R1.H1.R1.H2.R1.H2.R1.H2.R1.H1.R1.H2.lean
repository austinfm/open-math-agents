import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-!
With `u + v = s ^ 3`, `900 < u ≤ 1200` and `0 < v < u` we get `10 ≤ s ≤ 13`, and `¬ 3 ∣ s`
excludes `s = 12`, so `s ∈ {10, 11, 13}`. Then `u` runs over `901..999` (`s = 10`),
`901..1200` (`s = 11`) or `1099..1200` (`s = 13`) with `v = s ^ 3 - u`.

For `Q = (u ^ 7 + v ^ 7) / (u + v)` a kernel check over those 501 pairs shows that either
`Q % 56 ≠ 15` (`s = 10`, where `t % 56 = 15`) or one of `Q % 13`, `Q % 19`, `Q % 31`,
`Q % 37`, `Q % 67`, `Q % 73` is not a cube residue; since `t ^ 3 = Q` would make every
one of them a cube residue, no such `t` exists. The quadratic-form equation is not needed.
-/

namespace Aux

private def Q (u v : ℕ) : ℕ := (u ^ 7 + v ^ 7) / (u + v)

private def cubes13 : List ℕ := [0, 1, 5, 8, 12]
private def cubes19 : List ℕ := [0, 1, 7, 8, 11, 12, 18]
private def cubes31 : List ℕ := [0, 1, 2, 4, 8, 15, 16, 23, 27, 29, 30]
private def cubes37 : List ℕ := [0, 1, 6, 8, 10, 11, 14, 23, 26, 27, 29, 31, 36]
private def cubes67 : List ℕ :=
  [0, 1, 3, 5, 8, 9, 14, 15, 22, 24, 25, 27, 40, 42, 43, 45, 52, 53, 58, 59, 62, 64, 66]
private def cubes73 : List ℕ :=
  [0, 1, 3, 7, 8, 9, 10, 17, 21, 22, 24, 27, 30, 43, 46, 49, 51, 52, 56, 63, 64, 65, 66, 70, 72]

private abbrev Rej (s u v : ℕ) : Prop :=
  (s = 10 ∧ Q u v % 56 ≠ 15) ∨ Q u v % 13 ∉ cubes13 ∨ Q u v % 19 ∉ cubes19 ∨
    Q u v % 31 ∉ cubes31 ∨ Q u v % 37 ∉ cubes37 ∨ Q u v % 67 ∉ cubes67 ∨
    Q u v % 73 ∉ cubes73

private lemma mem13 : ∀ a : Fin 13, a.val ^ 3 % 13 ∈ cubes13 := by decide

private lemma mem19 : ∀ a : Fin 19, a.val ^ 3 % 19 ∈ cubes19 := by decide

private lemma mem31 : ∀ a : Fin 31, a.val ^ 3 % 31 ∈ cubes31 := by decide

private lemma mem37 : ∀ a : Fin 37, a.val ^ 3 % 37 ∈ cubes37 := by decide

private lemma mem67 : ∀ a : Fin 67, a.val ^ 3 % 67 ∈ cubes67 := by decide

private lemma mem73 : ∀ a : Fin 73, a.val ^ 3 % 73 ∈ cubes73 := by decide

private lemma check10 : ∀ i : Fin 99, Rej 10 (901 + i.val) (1000 - (901 + i.val)) := by
  decide +kernel

private lemma check11 : ∀ i : Fin 300, Rej 11 (901 + i.val) (1331 - (901 + i.val)) := by
  decide +kernel

private lemma check13 : ∀ i : Fin 102, Rej 13 (1099 + i.val) (2197 - (1099 + i.val)) := by
  decide +kernel

private lemma sound (s u v t : ℕ) (ht14 : t % 14 = 1) (ht56 : Even s → t % 56 = 15)
    (hQ : t ^ 3 = Q u v) (hr : Rej s u v) : False := by
  rcases hr with ⟨rfl, h⟩ | h | h | h | h | h | h
  · have h1 : t ^ 3 % 56 = 15 := by
      calc t ^ 3 % 56 = (t % 56) ^ 3 % 56 := Nat.pow_mod t 3 56
        _ = 15 ^ 3 % 56 := by rw [ht56 ⟨5, by norm_num⟩]
        _ = 15 := by norm_num
    rw [← hQ] at h
    exact h h1
  · have h1 : (t % 13) ^ 3 % 13 = Q u v % 13 := by
      rw [← Nat.pow_mod, hQ]
    exact h (h1 ▸ mem13 ⟨t % 13, Nat.mod_lt _ (by norm_num)⟩)
  · have h1 : (t % 19) ^ 3 % 19 = Q u v % 19 := by
      rw [← Nat.pow_mod, hQ]
    exact h (h1 ▸ mem19 ⟨t % 19, Nat.mod_lt _ (by norm_num)⟩)
  · have h1 : (t % 31) ^ 3 % 31 = Q u v % 31 := by
      rw [← Nat.pow_mod, hQ]
    exact h (h1 ▸ mem31 ⟨t % 31, Nat.mod_lt _ (by norm_num)⟩)
  · have h1 : (t % 37) ^ 3 % 37 = Q u v % 37 := by
      rw [← Nat.pow_mod, hQ]
    exact h (h1 ▸ mem37 ⟨t % 37, Nat.mod_lt _ (by norm_num)⟩)
  · have h1 : (t % 67) ^ 3 % 67 = Q u v % 67 := by
      rw [← Nat.pow_mod, hQ]
    exact h (h1 ▸ mem67 ⟨t % 67, Nat.mod_lt _ (by norm_num)⟩)
  · have h1 : (t % 73) ^ 3 % 73 = Q u v % 73 := by
      rw [← Nat.pow_mod, hQ]
    exact h (h1 ▸ mem73 ⟨t % 73, Nat.mod_lt _ (by norm_num)⟩)

end Aux

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro u v s t hlo hhi hv0 hvu huv hs4 ht1051 htodd ht14 hst hus hvs h3s h7s h7t hprime14
    htlt hsize hs3 hquad h56 hne
  have hQ : t ^ 3 = Aux.Q u v := hne.symm
  have hs_hi : s ≤ 13 := by
    by_contra h
    have h1 : 14 ≤ s := by omega
    have h2 : 14 ^ 3 ≤ s ^ 3 := Nat.pow_le_pow_left h1 3
    norm_num at h2
    omega
  have hs_lo : 10 ≤ s := by
    by_contra h
    have h1 : s ≤ 9 := by omega
    have h2 : s ^ 3 ≤ 9 ^ 3 := Nat.pow_le_pow_left h1 3
    norm_num at h2
    omega
  have hne12 : s ≠ 12 := fun h => h3s (by rw [h]; norm_num)
  rcases (by omega : s = 10 ∨ s = 11 ∨ s = 13) with rfl | rfl | rfl
  · have huv' : u + v = 1000 := by rw [hs3]; norm_num
    have hi : u - 901 < 99 := by omega
    have hU : 901 + (u - 901) = u := by omega
    have hV : 1000 - u = v := by omega
    have hr := Aux.check10 ⟨u - 901, hi⟩
    rw [hU, hV] at hr
    exact Aux.sound 10 u v t ht14 h56 hQ hr
  · have huv' : u + v = 1331 := by rw [hs3]; norm_num
    have hi : u - 901 < 300 := by omega
    have hU : 901 + (u - 901) = u := by omega
    have hV : 1331 - u = v := by omega
    have hr := Aux.check11 ⟨u - 901, hi⟩
    rw [hU, hV] at hr
    exact Aux.sound 11 u v t ht14 h56 hQ hr
  · have huv' : u + v = 2197 := by rw [hs3]; norm_num
    have h1099 : 1099 ≤ u := by omega
    have hi : u - 1099 < 102 := by omega
    have hU : 1099 + (u - 1099) = u := by omega
    have hV : 2197 - u = v := by omega
    have hr := Aux.check13 ⟨u - 1099, hi⟩
    rw [hU, hV] at hr
    exact Aux.sound 13 u v t ht14 h56 hQ hr
