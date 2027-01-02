import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-!
Band 375 < a <= 450.  Both disjuncts give c^j - b^j = a^i via (c-b) * sum_{k<j} c^k b^(j-1-k)
= c^j - b^j, so a^i + b^j = c^j.  Then c <= 450 because (c-1)^(j-1) <= a^i <= 450^(j-2).
The finitely many tuples (i,j,x,y) left are enumerated by Aux.allOK, and for each one the
equation b^j + a^i = (b+d)^j is refuted modulo a small prime p (no residue works);
Aux.anyRes_sound turns the kernel check Aux.allOK = true into the contradiction.
-/


namespace Aux

def bpowAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
      if e = 0 then acc
      else if e % 2 = 0 then bpowAux fuel (b * b) (e / 2) acc
      else bpowAux fuel (b * b) (e / 2) (acc * b)

theorem bpowAux_eq : ∀ (fuel acc b e : ℕ), e < 2 ^ fuel → bpowAux fuel b e acc = b ^ e * acc := by
  intro fuel
  induction fuel with
  | zero =>
      intro acc b e h
      have he : e = 0 := by omega
      subst he
      simp [bpowAux]
  | succ f ih =>
      intro acc b e h
      rw [bpowAux]
      by_cases he : e = 0
      · subst he; simp
      · have hlt : e / 2 < 2 ^ f := by
          rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)]
          calc e < 2 ^ (f + 1) := h
            _ = 2 ^ f * 2 := by ring
        rw [if_neg he]
        by_cases hpar : e % 2 = 0
        · rw [if_pos hpar, ih acc (b * b) (e / 2) hlt]
          have hb : (b * b) ^ (e / 2) = b ^ e := by
            rw [mul_pow, ← pow_add]
            congr 1
            omega
          rw [hb]
        · rw [if_neg hpar, ih (acc * b) (b * b) (e / 2) hlt]
          have hb : (b * b) ^ (e / 2) = b ^ (e - 1) := by
            rw [mul_pow, ← pow_add]
            congr 1
            omega
          rw [hb]
          have hstep : b ^ (e - 1) * b = b ^ e := by
            rw [← pow_succ]
            congr 1
            omega
          rw [show b ^ (e - 1) * (acc * b) = (b ^ (e - 1) * b) * acc by ring, hstep]

def mpowAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc, m => acc % m
  | fuel + 1, b, e, acc, m =>
      if e = 0 then acc % m
      else if e % 2 = 0 then mpowAux fuel (b * b % m) (e / 2) acc m
      else mpowAux fuel (b * b % m) (e / 2) (acc * b % m) m

theorem mpowAux_eq : ∀ (fuel b e acc m : ℕ), 0 < m → e < 2 ^ fuel →
    mpowAux fuel b e acc m = (b ^ e * acc) % m := by
  intro fuel
  induction fuel with
  | zero =>
      intro b e acc m hm h
      have he : e = 0 := by omega
      subst he
      simp [mpowAux]
  | succ f ih =>
      intro b e acc m hm h
      rw [mpowAux]
      by_cases he : e = 0
      · subst he; simp
      · have hlt : e / 2 < 2 ^ f := by
          rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)]
          calc e < 2 ^ (f + 1) := h
            _ = 2 ^ f * 2 := by ring
        rw [if_neg he]
        by_cases hpar : e % 2 = 0
        · rw [if_pos hpar, ih (b * b % m) (e / 2) acc m hm hlt]
          have hmul : (b * b % m) ^ (e / 2) * acc ≡ (b * b) ^ (e / 2) * acc [MOD m] :=
            ((Nat.mod_modEq (b * b) m).pow (e / 2)).mul_right acc
          have hb : (b * b) ^ (e / 2) = b ^ e := by
            rw [mul_pow, ← pow_add]
            congr 1
            omega
          rw [hb] at hmul
          exact hmul
        · rw [if_neg hpar, ih (b * b % m) (e / 2) (acc * b % m) m hm hlt]
          have hmm : (b * b % m) ^ (e / 2) * (acc * b % m) ≡ (b * b) ^ (e / 2) * (acc * b) [MOD m] :=
            ((Nat.mod_modEq (b * b) m).pow (e / 2)).mul (Nat.mod_modEq (acc * b) m)
          have hb : (b * b) ^ (e / 2) * (acc * b) = b ^ e * acc := by
            have h2 : (b * b) ^ (e / 2) = b ^ (e - 1) := by
              rw [mul_pow, ← pow_add]
              congr 1
              omega
            rw [h2]
            have hstep : b ^ (e - 1) * b = b ^ e := by
              rw [← pow_succ]
              congr 1
              omega
            rw [show b ^ (e - 1) * (acc * b) = (b ^ (e - 1) * b) * acc by ring, hstep]
          rw [hb] at hmm
          exact hmm

end Aux

namespace Aux

def mpow (b e m : ℕ) : ℕ := mpowAux 12 b e 1 m

theorem mpow_eq (b e m : ℕ) (hm : 0 < m) (he : e < 4096) : mpow b e m = b ^ e % m := by
  have h := mpowAux_eq 12 b e 1 m hm (by norm_num at he ⊢; omega)
  simpa [mpow] using h

def bpow (b e : ℕ) : ℕ := bpowAux 12 b e 1

theorem bpow_eq (b e : ℕ) (he : e < 4096) : bpow b e = b ^ e := by
  have h := bpowAux_eq 12 1 b e (by norm_num at he ⊢; omega)
  simpa [bpow] using h

def plist : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

def resOK (j d T p : ℕ) : Bool :=
  (List.range p).all (fun r => ((mpow r j p + T % p) % p) != mpow (r + d) j p)

theorem resOK_sound {j d T p : ℕ} (hp : 0 < p) (hj : j < 4096)
    (h : resOK j d T p = true) : ∀ b : ℕ, b ^ j + T ≠ (b + d) ^ j := by
  intro b hEq
  have hmod : (b ^ j + T) % p = (b + d) ^ j % p := by rw [hEq]
  have hlt : b % p < p := Nat.mod_lt b hp
  have hmem : b % p ∈ List.range p := List.mem_range.mpr hlt
  have hval : (((mpow (b % p) j p + T % p) % p) != mpow (b % p + d) j p) = true :=
    List.all_eq_true.mp h (b % p) hmem
  have hne : ((mpow (b % p) j p + T % p) % p) ≠ mpow (b % p + d) j p := by
    simpa using hval
  apply hne
  have h2 : (b % p) ^ j ≡ b ^ j [MOD p] := by
    show (b % p) ^ j % p = b ^ j % p
    exact (Nat.pow_mod b j p).symm
  have hL : (mpow (b % p) j p + T % p) % p = (b ^ j + T) % p := by
    rw [mpow_eq (b % p) j p hp (by omega), ← Nat.add_mod ((b % p) ^ j) T p]
    exact Nat.ModEq.add_right T h2
  have hr : (b % p + d) % p = (b + d) % p := by
    rw [Nat.add_mod (b % p) d p, Nat.add_mod b d p, Nat.mod_mod]
  have hR : mpow (b % p + d) j p = (b + d) ^ j % p := by
    rw [mpow_eq _ _ _ hp (by omega), Nat.pow_mod, hr, ← Nat.pow_mod]
  rw [hL, hR, hmod]

def anyRes (j d T : ℕ) : Bool := plist.any (fun p => resOK j d T p)

theorem anyRes_sound {j d T : ℕ} (hj : j < 4096) (h : anyRes j d T = true) :
    ∀ b : ℕ, b ^ j + T ≠ (b + d) ^ j := by
  rw [anyRes] at h
  rcases List.any_eq_true.mp h with ⟨p, hp, hres⟩
  have hp3 : 0 < p := by
    simp only [plist, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact resOK_sound hp3 hj hres

def js : List ℕ :=
  ((List.range 110).filter (fun t => decide (Nat.Prime (2 * t + 5)))).map (fun t => 2 * t + 5)

def ys (j : ℕ) : List ℕ :=
  ((List.range 45).filter (fun t => decide (2 * j * t + 1 ≤ 450))).map (fun t => 2 * j * t + 1)

def xs (j y : ℕ) : List ℕ :=
  (List.range 41).filter (fun x => decide (1 ≤ x ∧ Nat.gcd x y = 1 ∧
    ((375 < x * y ∧ x * y ≤ 450) ∨
      (375 < j * (x * y) ∧ j * (x * y) ≤ 450 ∧ j * (2 * j + 1) ≤ j * (x * y)))))

def ilist (j : ℕ) : List ℕ :=
  (List.range j).filter (fun i => decide (3 ≤ i ∧ i % 2 = 1 ∧ Nat.Prime i))

def tupleOK (i j x y : ℕ) : Bool :=
  let a := x * y
  (if 375 < a ∧ a ≤ 450 then
      (let d := bpow x i
       if d ≤ 449 then anyRes j d (bpow a i) else true)
    else true) &&
  (if 375 < j * a ∧ j * a ≤ 450 ∧ j * (2 * j + 1) ≤ j * a then
      (let d := bpow j (i - 1) * bpow x i
       if d ≤ 449 then anyRes j d (bpow (j * a) i) else true)
    else true)

def allOK : Bool :=
  js.all (fun j => (ys j).all (fun y => (xs j y).all (fun x => (ilist j).all (fun i => tupleOK i j x y))))

end Aux

namespace Aux

theorem pow_succ_bound (x j : ℕ) (hj : 1 ≤ j) : x ^ j + x ^ (j - 1) ≤ (x + 1) ^ j := by
  have h1 : x ^ j = x * x ^ (j - 1) := by
    conv_lhs => rw [show j = (j - 1) + 1 by omega]
    rw [pow_succ]; ring
  have h2 : (x + 1) ^ j = (x + 1) * (x + 1) ^ (j - 1) := by
    conv_lhs => rw [show j = (j - 1) + 1 by omega]
    rw [pow_succ]; ring
  rw [h1, h2]
  calc x * x ^ (j - 1) + x ^ (j - 1) = (x + 1) * x ^ (j - 1) := by ring
    _ ≤ (x + 1) * (x + 1) ^ (j - 1) :=
        Nat.mul_le_mul_left (x + 1) (Nat.pow_le_pow_left (Nat.le_succ x) (j - 1))

theorem bound_c {a b c i j : ℕ} (ha : a ≤ 450) (hltbc : b < c) (hj : 5 ≤ j)
    (hi : i ≤ j - 2) (hkey : b ^ j + a ^ i = c ^ j) : c ≤ 450 := by
  have hle : b ^ j ≤ c ^ j := by omega
  have haeq : a ^ i = c ^ j - b ^ j := by omega
  have hbj : b ^ j ≤ (c - 1) ^ j := Nat.pow_le_pow_left (by omega) j
  have hstep := pow_succ_bound (c - 1) j (by omega)
  have hc1 : (c - 1) + 1 = c := by omega
  rw [hc1] at hstep
  have hge : (c - 1) ^ (j - 1) ≤ a ^ i := by omega
  have hai : a ^ i ≤ 450 ^ i := Nat.pow_le_pow_left ha i
  have h450i : (450 : ℕ) ^ i ≤ 450 ^ (j - 2) := Nat.pow_le_pow_right (by norm_num) hi
  have hfinal : (c - 1) ^ (j - 1) ≤ 450 ^ (j - 2) := by omega
  by_contra hc
  have hc1ge : (450 : ℕ) ≤ c - 1 := by omega
  have hmono : (450 : ℕ) ^ (j - 1) ≤ (c - 1) ^ (j - 1) := Nat.pow_le_pow_left hc1ge (j - 1)
  have hpow : (450 : ℕ) ^ (j - 1) = 450 ^ (j - 2) * 450 := by
    rw [show j - 1 = (j - 2) + 1 by omega, pow_succ]
  rw [hpow] at hmono
  have hpos : 0 < (450 : ℕ) ^ (j - 2) := pow_pos (by norm_num) _
  have hgt : 450 ^ (j - 2) < 450 ^ (j - 2) * 450 := by
    have h := Nat.mul_lt_mul_of_pos_left (by norm_num : 1 < 450) hpos
    simpa using h
  omega

theorem allOK_true : allOK = true := by decide +kernel

theorem branch1_false {a b c i j x y : ℕ}
    (h375 : 375 < a) (h450 : a ≤ 450) (h0b : 0 < b) (h0x : 0 < x)
    (hpi : i.Prime) (hpj : j.Prime)
    (hoi : Odd i) (hi3 : 3 ≤ i) (hoj : Odd j) (hij : i < j) (hj5 : 5 ≤ j)
    (hltbc : b < c) (hy2j : 2 * j + 1 ≤ y) (hymod : y % (2 * j) = 1)
    (hcop : x.Coprime y)
    (haxy : a = x * y) (hd : c - b = x ^ i)
    (hkey : b ^ j + a ^ i = c ^ j) : False := by
  have hoi' : i % 2 = 1 := Nat.odd_iff.mp hoi
  have hoj' : j % 2 = 1 := Nat.odd_iff.mp hoj
  have hi2 : i ≤ j - 2 := by omega
  have hcle : c ≤ 450 := bound_c h450 hltbc hj5 hi2 hkey
  have hxy450 : x * y ≤ 450 := by omega
  have hx40 : x ≤ 40 := by
    have h11 : 11 ≤ y := by omega
    have h1 : x * 11 ≤ x * y := Nat.mul_le_mul_left x h11
    have h3 : x * 11 ≤ 450 := le_trans h1 hxy450
    omega
  have hy450 : y ≤ 450 := by
    have h1 : y ≤ x * y := by
      have := Nat.mul_le_mul_right y (show 1 ≤ x by omega)
      simpa using this
    omega
  have hj224 : j ≤ 223 := by omega
  set t := y / (2 * j) with ht
  have hyt : 2 * j * t + 1 = y := by
    have h := Nat.div_add_mod' y (2 * j)
    rw [hymod] at h
    rw [← ht] at h
    calc 2 * j * t + 1 = t * (2 * j) + 1 := by ring
      _ = y := h
  have ht45 : t < 45 := by
    by_contra hcon
    have h1 : 45 ≤ t := by omega
    have h2 : 2 * j * 45 ≤ 2 * j * t := Nat.mul_le_mul_left (2 * j) h1
    have h3 : 2 * j * t + 1 ≤ 450 := by omega
    have h4 : 5 * 45 ≤ j * 45 := Nat.mul_le_mul_right 45 hj5
    have h5 : 2 * (5 * 45) ≤ 2 * (j * 45) := Nat.mul_le_mul_left 2 h4
    have h6 : 2 * j * 45 = 2 * (j * 45) := by ring
    omega
  have hjmem : j ∈ js := by
    have hj5' : 2 * ((j - 5) / 2) + 5 = j := by omega
    rw [js]
    refine List.mem_map.mpr ⟨(j - 5) / 2, ?_, hj5'⟩
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true (by simpa [hj5'] using hpj)⟩
  have hymem : y ∈ ys j := by
    rw [ys]
    refine List.mem_map.mpr ⟨t, ?_, hyt⟩
    exact List.mem_filter.mpr ⟨List.mem_range.mpr ht45, decide_eq_true (by omega)⟩
  have hxmem : x ∈ xs j y := by
    rw [xs]
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true ?_⟩
    refine ⟨by omega, ?_, Or.inl ⟨?_, ?_⟩⟩
    · exact Nat.coprime_iff_gcd_eq_one.mp hcop
    · rw [← haxy]; exact h375
    · rw [← haxy]; exact h450
  have himem : i ∈ ilist j := by
    rw [ilist]
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true ⟨hi3, hoi', hpi⟩⟩
  have ha1 := List.all_eq_true.mp allOK_true j hjmem
  have ha2 := List.all_eq_true.mp ha1 y hymem
  have ha3 := List.all_eq_true.mp ha2 x hxmem
  have ha4 := List.all_eq_true.mp ha3 i himem
  rw [tupleOK] at ha4
  have hxy375 : 375 < x * y := by rw [← haxy]; exact h375
  have hxy450 : x * y ≤ 450 := by rw [← haxy]; exact h450
  have hcond1 : 375 < x * y ∧ x * y ≤ 450 := ⟨hxy375, hxy450⟩
  rw [if_pos hcond1] at ha4
  dsimp only at ha4
  have hdb : bpow x i = c - b := by
    rw [bpow_eq x i (by omega)]
    omega
  have hd449 : bpow x i ≤ 449 := by omega
  rw [if_pos hd449] at ha4
  have ha5 : anyRes j (bpow x i) (bpow (x * y) i) = true := (Bool.and_eq_true_iff.mp ha4).1
  have hTeq : bpow (x * y) i = a ^ i := by
    rw [bpow_eq (x * y) i (by omega)]
    congr 1
    omega
  have hsnd := anyRes_sound (j := j) (d := bpow x i) (T := bpow (x * y) i) (by omega) ha5 b
  rw [hTeq, hdb] at hsnd
  have hbc : b + (c - b) = c := by omega
  rw [hbc] at hsnd
  exact hsnd hkey

theorem branch2_false {a b c i j x y : ℕ}
    (h375 : 375 < a) (h450 : a ≤ 450) (h0b : 0 < b) (h0x : 0 < x)
    (hpi : i.Prime) (hpj : j.Prime)
    (hoi : Odd i) (hi3 : 3 ≤ i) (hoj : Odd j) (hij : i < j) (hj5 : 5 ≤ j)
    (hltbc : b < c) (hy2j : 2 * j + 1 ≤ y) (hymod : y % (2 * j) = 1)
    (hcop : x.Coprime y)
    (hj2 : j * (2 * j + 1) ≤ a) (haxy : a = j * x * y) (hd : c - b = j ^ (i - 1) * x ^ i)
    (hkey : b ^ j + a ^ i = c ^ j) : False := by
  have hoi' : i % 2 = 1 := Nat.odd_iff.mp hoi
  have hoj' : j % 2 = 1 := Nat.odd_iff.mp hoj
  have hi2 : i ≤ j - 2 := by omega
  have hcle : c ≤ 450 := bound_c h450 hltbc hj5 hi2 hkey
  have hjx : j * (x * y) = a := by rw [← mul_assoc, ← haxy]
  have hxy90 : x * y ≤ 90 := by
    have h1 : 5 * (x * y) ≤ j * (x * y) := Nat.mul_le_mul_right (x * y) hj5
    rw [hjx] at h1
    omega
  have hx40 : x ≤ 40 := by
    have h1 : x * 11 ≤ x * y := Nat.mul_le_mul_left x (by omega : 11 ≤ y)
    omega
  have hy450 : y ≤ 450 := by
    have h1 : y ≤ x * y := by
      have := Nat.mul_le_mul_right y (show 1 ≤ x by omega)
      simpa using this
    have h2 : x * y ≤ j * (x * y) := by
      have := Nat.mul_le_mul_right (x * y) (show 1 ≤ j by omega)
      simpa using this
    omega
  have hj224 : j ≤ 223 := by omega
  set t := y / (2 * j) with ht
  have hyt : 2 * j * t + 1 = y := by
    have h := Nat.div_add_mod' y (2 * j)
    rw [hymod] at h
    rw [← ht] at h
    calc 2 * j * t + 1 = t * (2 * j) + 1 := by ring
      _ = y := h
  have ht45 : t < 45 := by
    by_contra hcon
    have h1 : 45 ≤ t := by omega
    have h2 : 2 * j * 45 ≤ 2 * j * t := Nat.mul_le_mul_left (2 * j) h1
    have h3 : 2 * j * t + 1 ≤ 450 := by omega
    have h4 : 5 * 45 ≤ j * 45 := Nat.mul_le_mul_right 45 hj5
    have h5 : 2 * (5 * 45) ≤ 2 * (j * 45) := Nat.mul_le_mul_left 2 h4
    have h6 : 2 * j * 45 = 2 * (j * 45) := by ring
    omega
  have hjmem : j ∈ js := by
    have hj5' : 2 * ((j - 5) / 2) + 5 = j := by omega
    rw [js]
    refine List.mem_map.mpr ⟨(j - 5) / 2, ?_, hj5'⟩
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true (by simpa [hj5'] using hpj)⟩
  have hymem : y ∈ ys j := by
    rw [ys]
    refine List.mem_map.mpr ⟨t, ?_, hyt⟩
    exact List.mem_filter.mpr ⟨List.mem_range.mpr ht45, decide_eq_true (by omega)⟩
  have hxmem : x ∈ xs j y := by
    rw [xs]
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true ?_⟩
    refine ⟨by omega, ?_, Or.inr ⟨by omega, by omega, ?_⟩⟩
    · exact Nat.coprime_iff_gcd_eq_one.mp hcop
    · omega
  have himem : i ∈ ilist j := by
    rw [ilist]
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true ⟨by omega, hoi', hpi⟩⟩
  have ha1 := List.all_eq_true.mp allOK_true j hjmem
  have ha2 := List.all_eq_true.mp ha1 y hymem
  have ha3 := List.all_eq_true.mp ha2 x hxmem
  have ha4 := List.all_eq_true.mp ha3 i himem
  rw [tupleOK] at ha4
  have hcond2 : 375 < j * (x * y) ∧ j * (x * y) ≤ 450 ∧ j * (2 * j + 1) ≤ j * (x * y) := by
    refine ⟨by omega, by omega, ?_⟩
    omega
  have ha4' := (Bool.and_eq_true_iff.mp ha4).2
  rw [if_pos hcond2] at ha4'
  dsimp only at ha4'
  have hdb : bpow j (i - 1) * bpow x i = c - b := by
    rw [bpow_eq j (i - 1) (by omega), bpow_eq x i (by omega)]
    omega
  have hd449 : bpow j (i - 1) * bpow x i ≤ 449 := by omega
  rw [if_pos hd449] at ha4'
  have ha5 : anyRes j (bpow j (i - 1) * bpow x i) (bpow (j * (x * y)) i) = true := ha4'
  have hTeq : bpow (j * (x * y)) i = a ^ i := by
    rw [bpow_eq (j * (x * y)) i (by omega), hjx]
  have hsnd := anyRes_sound (j := j) (d := bpow j (i - 1) * bpow x i) (T := bpow (j * (x * y)) i) (by omega) ha5 b
  rw [hTeq, hdb] at hsnd
  have hbc : b + (c - b) = c := by omega
  rw [hbc] at hsnd
  exact hsnd hkey

theorem main_proof : ∀ a b c i j x y : ℕ, 375 < a → a ≤ 450 → 0 < a → 0 < b → 0 < c → 0 < x → 0 < y →
    a.Coprime b → a.Coprime c → b.Coprime c →
    i.Prime → Odd i → 3 ≤ i → j.Prime → Odd j → i < j → 5 ≤ j →
    b < c → 2 * j + 1 ≤ a → 1332 ≤ c ^ j →
    2 ≤ c →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨
      (Odd a ∧ Odd b ∧ Even c)) →
    (Even a → 2 ^ i ∣ c - b ∧ 8 ∣ c - b ∧
      (5 ≤ i → 32 ∣ c - b)) →
    (Even b → a % 8 = c % 8 ∧ 2 ^ j ∣ c ^ j - a ^ i) →
    (Even c → 8 ∣ a + b ∧ 2 ^ j ∣ a ^ i + b ^ j) →
    x.Coprime y → Odd y → ¬ j ∣ y → 2 * j + 1 ≤ y →
    (∀ q : ℕ, q.Prime → q ∣ y → q % (2 * j) = 1) → y % (2 * j) = 1 →
    ((¬ j ∣ a ∧ a = x * y ∧ c - b = x ^ i ∧
        (∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k)) = y ^ i) ∨
      (j ∣ a ∧ j * (2 * j + 1) ≤ a ∧ a = j * x * y ∧
        c - b = j ^ (i - 1) * x ^ i ∧
        (∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k)) = j * y ^ i)) →
    a ^ i + b ^ j ≠ c ^ j := by
  intro a b c i j x y h375 h450 h0a h0b h0c h0x h0y hab hac hbc hpi hoi hi3 hpj hoj hij hj5
    hltbc h2ja h1332 hc2 hpar hpa hpb hpc hcxy hoy hndvd hy2j hyq hymod hdisj
  have hgeom : (∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k)) * (c - b) = c ^ j - b ^ j := by
    have hstep : (∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k)) =
        ∑ k ∈ Finset.range j, b ^ k * c ^ (j - 1 - k) := by
      rw [← Finset.sum_range_reflect (fun k => c ^ k * b ^ (j - 1 - k)) j]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      have hk' : j - 1 - (j - 1 - k) = k := by omega
      rw [hk', mul_comm]
    rw [hstep]
    exact geom_sum₂_mul_of_le (le_of_lt hltbc) j
  have hkey : b ^ j + a ^ i = c ^ j := by
    have hbjle : b ^ j ≤ c ^ j := Nat.pow_le_pow_left (le_of_lt hltbc) j
    rcases hdisj with ⟨_, haxy, hd, hs⟩ | ⟨_, hj2, haxy, hd, hs⟩
    · have h1 : (∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k)) * (c - b) = y ^ i * x ^ i := by
        rw [hs, hd]
      have h2 : y ^ i * x ^ i = a ^ i := by
        rw [← mul_pow]
        have hyx : y * x = a := by rw [mul_comm, ← haxy]
        rw [hyx]
      have h3 : a ^ i = c ^ j - b ^ j := by omega
      omega
    · have h1 : (∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k)) * (c - b) =
          (j * y ^ i) * (j ^ (i - 1) * x ^ i) := by
        rw [hs, hd]
      have h2 : (j * y ^ i) * (j ^ (i - 1) * x ^ i) = a ^ i := by
        have hjpow : j ^ (i - 1) * j = j ^ i := by
          conv_rhs => rw [show i = (i - 1) + 1 by omega]
          rw [pow_succ]
        rw [haxy]
        calc (j * y ^ i) * (j ^ (i - 1) * x ^ i)
            = (j ^ (i - 1) * j) * (x ^ i * y ^ i) := by ring
          _ = j ^ i * (x * y) ^ i := by rw [hjpow, ← mul_pow]
          _ = (j * (x * y)) ^ i := (mul_pow j (x * y) i).symm
          _ = (j * x * y) ^ i := by rw [show j * (x * y) = j * x * y by ring]
      have h3 : a ^ i = c ^ j - b ^ j := by omega
      omega
  rintro heq
  have hkey' : b ^ j + a ^ i = c ^ j := by omega
  rcases hdisj with ⟨_, haxy, hd, _⟩ | ⟨_, hj2, haxy, hd, _⟩
  · exact branch1_false h375 h450 h0b h0x hpi hpj hoi hi3 hoj hij hj5 hltbc hy2j hymod hcxy haxy hd hkey'
  · exact branch2_false h375 h450 h0b h0x hpi hpj hoi hi3 hoj hij hj5 hltbc hy2j hymod hcxy hj2 haxy hd hkey'

end Aux

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2
  exact Aux.main_proof
