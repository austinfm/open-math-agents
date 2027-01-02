import OMAReductions.R_oeis_a321610_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Parts of this file are adapted from proofs/oeis-a321610.R1.H2.R1.H2.R1.H1.lean
-- by @mattdax: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a321610.R1.H2.R1.H2.R1.H1.lean

/-!
For every `m` with `51 ≤ m ≤ 100` we give an explicit permutation of `Fin m`
whose every `Q x y = x^2 + x*y + y^2` value is prime, read off packed tables.
Primality is checked by division by all primes below 348, since `Q ≤ 120601`.
-/

namespace Aux

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/249422 (via LTS Wiki)
-- Credit: @NickPlaysCrypto for checkTree and its soundness proof.
def checkTree (f : Nat -> Bool) : Nat -> Nat -> Bool
  | 0, i => f i
  | d + 1, i => checkTree f d i && checkTree f d (i + 2 ^ d)

theorem checkTree_sound (f : Nat -> Bool) (d i : Nat) (h : checkTree f d i = true) :
    forall t, i ≤ t -> t < i + 2 ^ d -> f t = true := by
  induction d generalizing i with
  | zero =>
    intro t h1 h2
    have : t = i := by omega
    subst this; exact h
  | succ d ih =>
    intro t h1 h2
    unfold checkTree at h
    rw [Bool.and_eq_true] at h
    by_cases hmid : t < i + 2 ^ d
    · exact ih i h.1 t h1 hmid
    · exact ih (i + 2 ^ d) h.2 t (by omega) (by rw [Nat.pow_succ] at h2; omega)

theorem checkTree_merge (f : Nat -> Bool) (d i : Nat)
    (h1 : checkTree f d i = true) (h2 : checkTree f d (i + 2 ^ d) = true) :
    checkTree f (d + 1) i = true := by
  unfold checkTree
  rw [h1, h2]
  rfl

-- Credit: @kent234535
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/218150 (via LTS Wiki)
/-- Every prime below 348 divides one of the listed primes. -/
def smallPrimes : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347]

def bigL : Nat := 749417494676758388331264226535081599786496989276363517363454269937199368732678212673604332988336116135490825788665595769374375572699465130

theorem bigL_eq : bigL = smallPrimes.prod := by decide +kernel

theorem dvd_list_prod_of_mem (p : Nat) :
    forall (L : List Nat), p ∈ L -> p ∣ L.prod := by
  intro L
  induction L with
  | nil => intro h; simp at h
  | cons q qs ih =>
    intro h
    rw [List.prod_cons]
    rcases List.mem_cons.mp h with rfl | hq
    · exact Nat.dvd_mul_right p qs.prod
    · exact Nat.dvd_mul_left_of_dvd (ih hq) q

set_option maxRecDepth 4000 in
theorem prime_mem_smallPrimes {p : Nat} (hp : p.Prime) (hle : p ≤ 347) : p ∈ smallPrimes := by
  have hall : (List.range 348).all (fun x => !decide x.Prime || decide (x ∈ smallPrimes)) = true := by decide
  have h := List.all_eq_true.mp hall p (List.mem_range.mpr (by omega))
  simp [hp] at h
  exact h

set_option maxRecDepth 4000 in
theorem mem_smallPrimes_prime {p : Nat} (hp : p ∈ smallPrimes) : p.Prime := by
  have hall : smallPrimes.all (fun x => decide x.Prime) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hall p hp)

def isPrimeSmall (n : Nat) : Bool :=
  decide (2 ≤ n) && (decide (Nat.gcd n bigL = 1) || decide (n ∈ smallPrimes))

theorem isPrimeSmall_sound {n : Nat} (hn : n ≤ 120601) (h : isPrimeSmall n = true) : n.Prime := by
  simp only [isPrimeSmall, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  have hn2 : 2 ≤ n := h.1
  rcases h.2 with hgcd | hmem
  · by_contra hnp
    have hmp : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hsq : n.minFac * n.minFac ≤ n := by
      simpa [sq] using Nat.minFac_sq_le_self (n := n) (by omega) hnp
    have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hle : n.minFac ≤ 347 := by
      by_contra hgt
      have h348 : 348 ≤ n.minFac := by omega
      have hsq2 : 348 * 348 ≤ n.minFac * n.minFac := Nat.mul_le_mul h348 h348
      norm_num at hsq2
      omega
    have hmem : n.minFac ∈ smallPrimes := prime_mem_smallPrimes hmp hle
    have hbig : n.minFac ∣ bigL := by
      rw [bigL_eq]
      exact dvd_list_prod_of_mem n.minFac smallPrimes hmem
    have hg : n.minFac ∣ Nat.gcd n bigL := Nat.dvd_gcd hdvd hbig
    rw [hgcd] at hg
    have h1 : n.minFac = 1 := Nat.dvd_one.mp hg
    have := hmp.two_le
    omega
  · exact mem_smallPrimes_prime hmem

-- Each row k stores the permutation of size 51+k, and its inverse, in 100 seven-bit slots.
def forwardBlock (i : Nat) : Nat :=
  cond (Nat.blt i 5000) (cond (Nat.blt i 2500) (cond (Nat.blt i 1200) (cond (Nat.blt i 600) (cond (Nat.blt i 300) (cond (Nat.blt i 100) 0xc15831cbd72750916a24aa91a14c818b25278d1f306c99c2e44c9414596101e54689242c38c1018e850808080 (cond (Nat.blt i 200) 0xc158366bd72750916a24aa91a14c8189d5278d1f306c99c2e44c941458a901e38689242c38c101810508b1901 0x2c00c15b466bd72750916a24aa91a14c8189d5278d1f306c99c2e44c941458a901e38689242c38c10181850809901)) (cond (Nat.blt i 400) 0x192c00c15b466bd72750916a24aa91a14c8189d5278d1f306c99c2e44c941458a901e38689242c38c6a181850808401 (cond (Nat.blt i 500) 0x592c00c15b466bd72750916a24aa91a14c8189d5278d1f306c99c2e44c941458a901e38689242c38c10181b56c08284 0x6a0592c00c15b466bd72750916a24aa91a14c8189d5278d1f306c99c2e44c941458a901e38689242c38c6e181856c08404))) (cond (Nat.blt i 900) (cond (Nat.blt i 700) 0x66a0592c00c15b466bd72770916a24aa91a14c8189d5278d1f306c99c2e44c941458a901e39b89242c38c10341856c09404 (cond (Nat.blt i 800) 0x866ae592c00c15b466bd72770916a24aa91a14c8189d5278d1f306c99c2e45b941458a901e38689242c38c10641856c09404 0x100866ae592c74c15b466bd72750916a24aa91a14c8189d5278d1f306c99c2e44c941458a901e38689242c3b610301850009c37)) (cond (Nat.blt i 1000) 0xec0866ae592c74c15b466bd72750916a24aa91a14c8189d5278d38306c99c2e44c941458a901e38689242c3b610301856e08f84 (cond (Nat.blt i 1100) 0x3600ec0bc6ae592c74c15b466bd72750916a24aa91a14c8189d5278d1f30e099c2e44c941458a901e38689242c38c6e18185080841b 0x1bb600edebc6ae592c74c15b466bd72750916a24aa91a14c8189d5278d1f306c99c2e44c941458a901e38689242c38c10181850809c01)))) (cond (Nat.blt i 1800) (cond (Nat.blt i 1500) (cond (Nat.blt i 1300) 0x9bb67cedebc6ae592c74c15b466bd72750916a24aa91a14c8189d5278d1f306c99c2e44c941459c101e38689242c38c10181850854080 (cond (Nat.blt i 1400) 0x7e09bb67cedebc6ae592c74c15b466bd72750916a24aa91a14c8189d5278d1f306c99c2e44c941459c101e38689242c38c10181850854080 0x87e09bb67cedebc6ae592c74c15b466bd72750916a24aa91a14c8189d5278d1f306c99c2e44c941458a901e38689242c38c02181850801c40)) (cond (Nat.blt i 1600) 0x87e0a0b67cedebc6ae592c74c15b466bd72750916a24aa91a14c8189d5278d1f306c99c2e44c941458a908038689242c38c0218185083dc37 (cond (Nat.blt i 1700) 0x1c0087e0a0b67cedebc6ae592c74c15b466bd72750916a24aa91a14c8211d5278d1f306c99c2e44c941458a908038689242d88c0218185083dc37 0x801c0087e0a0b67cedebc6ae592c74c15b466bd72750916a24aa91a14c8211d5278d1f306c99c2e461941459c101e38689242d88c321818508540b7))) (cond (Nat.blt i 2100) (cond (Nat.blt i 1900) 0x38801c0087e09bb67cedebc6ae592c74c15b466bd72750916a24aa91a14c8211d5278d1f306c99c2e44c94145a0901e38689242d88c02181858656204 (cond (Nat.blt i 2000) 0x2138801c0087e09bb67cedebc6ae592c74c15b466bd72750916a24aa91a14c8189d5278d1f306c99c2e44c94145a0908a38689242ca8c0218185863e204 0x10e138801c0467e09bb67cedebc6ae592c74c15b466bd72750916a24aa91a14c8189d5278d1f306c99c2e44c94145a0908a38689242ca8c1018185083e201)) (cond (Nat.blt i 2300) (cond (Nat.blt i 2200) 0xd0e138801c0467e09bb67cedebc6ae592c74c15b466bd72750916a24aa91a14c8189d5278d47306c99c2e44c94145a0908a38689242ca8c107c185083e201 0xc0d0e138801c0467f21bc57cedebc6ae592c74c15b466bd72750916a24aa91a14c8189d5278d47306c99c2e44c941458a901e38689242c1b6107e085080a201) (cond (Nat.blt i 2400) 0x1490d0e138801c0467f21bb67cedebc6ae592c74c15b466bd72750916a24aa91a14c8189d5278d47306c99c2e44c941458a908a38689242c18c107e085083e201 0x110149010e138801e5467f21bb67cedebc6ae592c74c15b466bd72750916a24aa91a14c8189d5278d1f306c99c2e44c941458a908a38689242c08c101a085083e383))))) (cond (Nat.blt i 3700) (cond (Nat.blt i 3100) (cond (Nat.blt i 2800) (cond (Nat.blt i 2600) 0x110149970e138821e5467f21bb67cedebc6ae592c74c15b466bd72750916a24aa91a14c8189d5278d1f306c99c2e44c941458a901e38689242c0c5101818508323c0 (cond (Nat.blt i 2700) 0x410110149970e13881325467f21bb67cedebc6ae592c74c15b466bd72750916a24aa91a14c8189d5278d1f306c99c2e44c941458a908a38689242c38c8e18185082008f 0x23c10110149970e13881325467f21bb67cedebc6ae592c74c15b466bd72750916a24aa91a14c8189d5278d1f306c99c2e44c941458a908a38689242c38c9a18185082008f)) (cond (Nat.blt i 2900) 0x1163c19d10149970e13881325467f21bb67cedebc6ae592c74c15b466bd72750916a24aa91a14c8189d5278d1f306c99c2e44c941458a901e38689242c38c9a181850820080 (cond (Nat.blt i 3000) 0x9163c19d10149970e13881325467f21bb67cedebc6ae592c74c15b466bd72750916a24aa91a14c8189d5278d1f306c99c2e44c941458a901e386cf242c38c9a181851220080 0x4d09163c19d10149970e13881325467f21bb67cedebc6ae592c74c15b466bd72750916a24aa91a14c8189d5278d1f306c99c2e44c941458a901e386cf242c38ca0181851220080))) (cond (Nat.blt i 3400) (cond (Nat.blt i 3200) 0x28cd09163c19d10149970e13881325467f21bb67cedebc6ae592c74c15b466bd72750916a24aa91a14c8189d5278d1f306c99c2e44c941458a901e386cf242c38ca0181851220080 (cond (Nat.blt i 3300) 0x13e8cd09163c19d10149970e13881325467f21bb67cedebc6ae592c74c15b466bd72750916a24aa91a14c8189d5278d1f306c99c2e44c941458a901e3a909242c38ca0181851a20080 0xa13e8cd09163c19d10149970e13881325467f21bb67cedebc6ae592c74c15b466bd72750916a24aa91a14c8189d5278d1f306c99c2e44c941458a90a43a989242c38c10181851a3c080)) (cond (Nat.blt i 3500) 0x54a13e8cd09163c19d10149970e13881325467f21bb67cedebc6ae592c74c15b466bd72750916a24aa91a14c8189d5278d1f306c99c2e44c941458a90a43a989242c38c10181851a3c080 (cond (Nat.blt i 3600) 0x2ad4a13e8cd09163c19d10149970e13881325467f21bb67cedebc6ae592c74c15b466bd72750916a24aa91a14c8189d5278d1f306c99c2e44c941458a90a43a989242c38c10181851a3c080 0xead4a13e8cdad163c19d10149970e13881325467f21bb67cedebc6ae592c74c15b466bd72750916a24aa91a14c8189d5278d1f306c99c2f4cc941458a90a438689242c38c1018885083c080)))) (cond (Nat.blt i 4300) (cond (Nat.blt i 4000) (cond (Nat.blt i 3800) 0x15ead4a13e8cdad163c19d10149970e13881325467f21bb67cedebc6ae592c74c15b466bd72750916a24aa91a14c8189d5278d1f306c99c2e44c941458a90a438689242c38c101a985083c083 (cond (Nat.blt i 3900) 0x2015ead4a13e8cdad163c19d12c49970e13881325467f21bb67cedebc6ae592c74c15b466bd72750916a24aa91a14c8189d5278d1f306c99c2f4cc941458a901e38689242c38c10181850846901 0x29d9015ead4a13e8cdad163c19d12c49970e13881325467f21bb67cedebc6ae592c74c15b466bd72750916a24aa91a14c8189d5278d1f306c99c2e44c941458a901e38689242c38c1018185080a901)) (cond (Nat.blt i 4100) 0x14a9d9b55ead4a13e8cdad163c19d12c49970e13881325467f21bb67cedebc6ae592c74c15b466bd72750916a24aa91a14c8189d5278d1f306c99c2e44c941458a901e38689242c38c10181850808080 (cond (Nat.blt i 4200) 0xb74a9d9b55ead4a13e8cdad163c19d12c49970e13881325467f21bb67cedebc6ae592c74c15b466bd72750916a24aa91a14c8189d5278d1f306c99c2e44c941458a901e38689242c38c10181850808080 0x5cb74a9d9b55ead4a13e8cdad163c19d12c49970e13881325467f21bb67cedebc6ae592c74c15b466bd72750916a24aa91a14c8189d5278d1f306c99c2e44c941458a901e38689242c38c10181850808080))) (cond (Nat.blt i 4600) (cond (Nat.blt i 4400) 0xdcb74a9d9b55ead4a13e8cdad163c19d12c49970e13881325467f21bb67cedebc6ae592c74c15b466bd72750916a24aa91a14c8189d5278d1f306c99cba44c941458a901e38689242c38c10181970808280 (cond (Nat.blt i 4500) 0x80dcb74a9d9b55ead4a13e8cdad163c19d12c49970e13881325467f21bb67cedebc6ae592c74c15b466bd72750916a24aa91a14c8189d5278d1f306c99c2e44c94145ae901e38689242c38cbc181850854400 0xbb7c0dcb74a9d9b55ead4a13e8cdad163c19d12c49970e13881325467f21bb67cedebc6ae592c74c15b466bd72750916a24aa91a14c8189d5278d1f306c99c2e44c941458a901e38689242c38cbc181850808400)) (cond (Nat.blt i 4800) (cond (Nat.blt i 4700) 0x1bb7f05cb74a9d9b55ead4a13e8cdad163c19d12c49970e13881325467f21bb67cedebc6ae592c74c15b466bd72750916a24aa91a14c8189d5278d1f306c99c2e44c941458a901e38689242c38cbc181850808400 0x2f61bb7f05cb74a9d9b55ead4a13e8cdad163c19d12c49970e13881325467f21bb67cedebc6ae592c74c15b466bd72750916a24aa91a14c8189d5278d1f306c99c2e44c941458a901e38689242c38c10181850808080) (cond (Nat.blt i 4900) 0xef61bb7f05cb74a9d9b55ead4a13e8cdad163c19d12c49970e13881325467f21bb67cedebc6ae592c74c313466bd72750916a24aa91a14c8189d5278d1f306c99c2e44c941458a901e38689242c38c101800508080ab 0x20ef61bb7f05cb74a9d9b55ead4a13e8cdad163c19d12c49970e13881325467f21bb67cedebc6ae592c74c15b466bd72750916a24aa91a14c8189d5278d1f306c99c2e44c941458a901e38689242c38cc4180050808463)))))) 0

def forward (i : Nat) : Nat :=
  (forwardBlock i >>> (7 * (i % 100))) % 128

def backwardBlock (i : Nat) : Nat :=
  cond (Nat.blt i 5000) (cond (Nat.blt i 2500) (cond (Nat.blt i 1200) (cond (Nat.blt i 600) (cond (Nat.blt i 300) (cond (Nat.blt i 100) 0x810b25cb54916298fab588d3aa4aa122238782983474a9b2e48714322cb101ebc688144c60712182036008080 (cond (Nat.blt i 200) 0x5e050b25cb54826298fab588d3aa4aa122238790183474a9b2e48894322cb101e38688144c60712182036014033 0x305e050b25cb54b46298fab588d3aa4aa122238790183474a9b2e48894322cb101e38688144c60712182030a08033)) (cond (Nat.blt i 400) 0x3b05ed50b25cb54b46298fab588d3aa4aa122238790183474a9b2e48894322cb101e38688144c60112182030a08033 (cond (Nat.blt i 500) 0xc2305ed50b25cb54b46298fab588d3aa4aa122238790183474a9b2e48894322cb101e38688144c60712180800a09b33 0xe0dbb05ed50b25cb54b46298fab588d3aa4aa122238790183474a9b2e48894322cb101e38688144c60112182000a09b33))) (cond (Nat.blt i 900) (cond (Nat.blt i 700) 0x2b1a0dbb05ed50b25cb54b46298f81588d3aa4aa122238790183474a9b2e48894322cb101e38308144c60712e02000a09b33 (cond (Nat.blt i 800) 0x1b2b2a0dbb05ed50b25cb54b46298f81588d3aa4aa12223879018347431b2e48894322cb101e38688144c60712e02000a09cb3 0xcdb010021bb05ed50b25cb54b46298fab588d3aa4aa122238790183474a9b2e48894322cb101e38686144c60712e023a0a09c83)) (cond (Nat.blt i 1000) 0x74cdb1c0621bb05ed50b25cb54b46298fab588d3aa4aa122202790183474a9b2e48894322cb101e38686144c60712e02000a09cbb (cond (Nat.blt i 1100) 0x3874cdb1a0ef1bb05ed50b25cb54b46298fab588d3aa4aa122238790180074a9b2e48894322cb101e38688144c60112182030a09cbb 0x1cb874cdb017af1bb05ed50b25cb54b46298fab588d3aa4aa122238790183474a9b2e48894322cb101e38688144c60712182030a0803b)))) (cond (Nat.blt i 1800) (cond (Nat.blt i 1500) (cond (Nat.blt i 1300) 0xedcb874cdb117af1bb05ed50b25cb54b46298fab588d3aa4aa122238790183474a9b2e48114322cb101e38688144c60712182030af8080 (cond (Nat.blt i 1400) 0x7eedcb874cdb117af1bb05ed50b25cb54b46298fab588d3aa4aa122238790183474a9b2e48114322cb101e38688144c60712182030af8080 0x7eedcb874cdb017af1bb05ed50b25cb54b46298fab588d3aa4aa122238790183474a9b2e48894322cb101e38688144c64012182030af8382)) (cond (Nat.blt i 1600) 0x1e8f7eedcb874cdb0100f1bb05ed50b25cb54b46298fab588d3aa4aa122238790183474a9b2e48894322cb100438688144c64012182030af83c1 (cond (Nat.blt i 1700) 0x85e8f7eedcb874cdb0100f1bb05ed44b25cb54b46298fab588d3aa4aa122238790183474a9b2e48894322cb100438688144c64084182030af83c1 0x2a85ec37eedcb874cdb1100f1bb05ed44b25cb54b46298fab588d3aa4aa12223879018347439b2e48114322cb101e38688144c64084182030af80c1))) (cond (Nat.blt i 2100) (cond (Nat.blt i 1900) 0x106848c37eedcb874cdb447af1bb05ed44b25cb54b46298fab588d3aa4aa122238790183474a9b2e48114322cb101e38688144c64084182000af83c1 (cond (Nat.blt i 2000) 0x78107148c37eedcb874cdb447af1bb05ed50b25cb54b46298fab588d3aa4aa122238790183474a9b2e48494322cb100438688144c64084182000af83c1 0x1007818d148c37eedcb874cdb447af1bb05ed50b25cb54b46298fab588d3aa4aa122238790183474a9b2e48494322cb100438688144c60784182030af8041)) (cond (Nat.blt i 2300) (cond (Nat.blt i 2200) 0x39007818d148c37eedcb874cdb447af1bb05ed50b25cb54b46298fab588d3aa4aa12220c790183474a9b2e48494322cb100438688144c607851c2030af8041 0x3e3901e018d142c37eedcb874cdb447a21bb05ed50b25cb54b46298fab588d3aa4aa12220c790183474a9b2e48894322cb101e386c8144c607851c2031208041) (cond (Nat.blt i 2400) 0x243e39007818d142c37eedcb874cdb447af1bb05ed50b25cb54b46298fab588d3aa4aa12220c790183474a9b2e48894322cb100438688144c607851c2031324041 0x10643e03007ca8d142c37eedcb874cdb447af1bb05ed50b25cb54b46298fab588d3aa4aa122238790183474a9b2e48894322cb100438688144c607841820301244c7))))) (cond (Nat.blt i 3700) (cond (Nat.blt i 3100) (cond (Nat.blt i 2800) (cond (Nat.blt i 2600) 0x8f0643e030044a8d161807eedcb874cdb447af1bb05ed50b25cb54b46298fab588d3aa4aa122238790183474a9b2e48894322cb101e38682144c60784182030b244cb (cond (Nat.blt i 2700) 0x428f0643e0f007ca8d166437eedcb874cdb447af1bb05ed50b25cb54b46298fab588d3aa4aa122238790183474a9b2e48894322cb100038688144c60212182030b240cb 0x3c28f0643e9b007ca8d166437eedcb874cdb447af1bb05ed50b25cb54b46298fab588d3aa4aa122238790183474a9b2e48894322cb100038688144c60212182030b240cb)) (cond (Nat.blt i 2900) 0x12c3c28f0643e9b0274a8d166437eedcb874cdb447af1bb05ed50b25cb54b46298fab588d3aa4aa122238790183474a9b2e48894322cb101e38688144c60212182030b24080 (cond (Nat.blt i 3000) 0x192c3c28f0643e9b0274a8d166437eedcb874cdb447af1bb05ed50b25cb54b46298fab588d3aa4aa122238790183474a9b2e48894322cb101e38688144c182121824f0b24080 0x7192e8428f0643e9b0274a8d166437eedcb874cdb447af1bb05ed50b25cb54b46298fab588d3aa4aa122238790183474a9b2e48894322cb101e38688144c182121824f0b24080))) (cond (Nat.blt i 3400) (cond (Nat.blt i 3200) 0x2887192e8428f0643e9b0274a8d166437eedcb874cdb447af1bb05ed50b25cb54b46298fab588d3aa4aa122238790183474a9b2e48894322cb101e38688144c182121824f0b24080 (cond (Nat.blt i 3300) 0x36887a52e8428f0643e9b0274a8d166437eedcb874cdb447af1bb05ed50b25cb54b46298fab588d3aa4aa122238790183474a9b2e48894322cb101e38188144c602121824f0b24080 0x1a3e8d3a52e8428f0643e9b0274a8d166437eedcb874cdb447af1bb05ed50b25cb54b46298fab588d3aa4aa122238790183474a9b2e48894322cb100438188144c607121824f0b24080)) (cond (Nat.blt i 3500) 0x541a3e8d3a52e8428f0643e9b0274a8d166437eedcb874cdb447af1bb05ed50b25cb54b46298fab588d3aa4aa122238790183474a9b2e48894322cb100438188144c607121824f0b24080 (cond (Nat.blt i 3600) 0x2ad41a3e8d3a52e8428f0643e9b0274a8d166437eedcb874cdb447af1bb05ed50b25cb54b46298fab588d3aa4aa122238790183474a9b2e48894322cb100438188144c607121824f0b24080 0x13ead42c3e8d3a52e8428f0643e9b0274a8d166437eedcb874cdb447af1bb05ed50b25cb54b46298fab588d3aa4aa122238790183474a9b2e48894322c2900438688144c6071218203ad24080)))) (cond (Nat.blt i 4300) (cond (Nat.blt i 4000) (cond (Nat.blt i 3800) 0xad3ead40a3e8d3a52e8428f0643e9b0274a8d166437eedcb874cdb447af1bb05ed50b25cb54b46298fab588d3aa4aa122238790183474a9b2e48894322cb100438688144c607121820301240d7 (cond (Nat.blt i 3900) 0x49ad3ead42c068d3a52e8428f0643e9b0274a8d166437eedcb874cdb447af1bb05ed50b25cb54b46298fab588d3aa4aa122238790183474a9b2e48894322c1101e38688144c60712182030b60057 0x2c49ad3ead4b2068d3a52e8428f0643e9b0274a8d166437eedcb874cdb447af1bb05ed50b25cb54b46298fab588d3aa4aa122238790183474a9b2e48894322cb101e38688144c60712182030a08057)) (cond (Nat.blt i 4100) 0x15ec49ad3ead4b36a8d3a52e8428f0643e9b0274a8d166437eedcb874cdb447af1bb05ed50b25cb54b46298fab588d3aa4aa122238790183474a9b2e48894322cb101e38688144c60712182030a08080 (cond (Nat.blt i 4200) 0xb75ec49ad3ead4b36a8d3a52e8428f0643e9b0274a8d166437eedcb874cdb447af1bb05ed50b25cb54b46298fab588d3aa4aa122238790183474a9b2e48894322cb101e38688144c60712182030a08080 0x5cb75ec49ad3ead4b36a8d3a52e8428f0643e9b0274a8d166437eedcb874cdb447af1bb05ed50b25cb54b46298fab588d3aa4aa122238790183474a9b2e48894322cb101e38688144c60712182030a08080))) (cond (Nat.blt i 4600) (cond (Nat.blt i 4400) 0xbdcb75ec49ad3ead4b36a8d3a52e8428f0643e9b0274a8d166437eedcb874cdb447af1bb05ed50b25cb54b46298fab588d3aa4aa122238790183474a9b0848894322cb101e38688144c60712180830a0ae80 (cond (Nat.blt i 4500) 0x1c8dcb75ec49ad3ead4b36a8d3a52e8428f0643e9b0274a8d166437eedcb874cdb447af1bb05ed50b25cb54b46298fab588d3aa4aa122238790183474a9b2e48114322cb101e38688144c60112182030b7ae80 0xbc1efdcb75ec49ad3ead4b36a8d3a52e8428f0643e9b0274a8d166437eedcb874cdb447af1bb05ed50b25cb54b46298fab588d3aa4aa122238790183474a9b2e48894322cb101e38688144c60112182030a0ae80)) (cond (Nat.blt i 4800) (cond (Nat.blt i 4700) 0x5dbc1efdcb75ec49ad3ead4b36a8d3a52e8428f0643e9b0274a8d166437eedcb874cdb447af1bb05ed50b25cb54b46298fab588d3aa4aa122238790183474a9b2e48894322cb101e38688144c60112182030a0b000 0x305dbd86fdcb75ec49ad3ead4b36a8d3a52e8428f0643e9b0274a8d166437eedcb874cdb447af1bb05ed50b25cb54b46298fab588d3aa4aa122238790183474a9b2e48894322cb101e38688144c60712182030a08080) (cond (Nat.blt i 4900) 0xc705dbd86fdcb75ec49ad3ead4b36a8d3a52e8428f0643e9b0274a8d166437eedcb874cdb447af1bb05ed50b25cb54b40098fab588d3aa4aa122238790183474a9b2e48894322cb101e38688144c6071218203c408085 0x1f05dbd86fdcb75ec49ad3ead4b36a8d3a52e8428f0643e9b0274a8d166437eedcb874cdb447af1bb05ed50b25cb54b46298fab588d3aa4aa122238790183474a9b2e48894322cb101e38688144c6011218203c40b185)))))) 0

def backward (i : Nat) : Nat :=
  (backwardBlock i >>> (7 * (i % 100))) % 128

def F (k i : Nat) : Nat := forward (100 * k + i)
def G (k i : Nat) : Nat := backward (100 * k + i)
def Q (i j : Nat) : Nat := (2*i+3)^2 + (2*i+3)*(2*j+2) + (2*j+2)^2

def test (k i : Nat) : Bool :=
  let m := 51 + k
  let j := F k i
  let t := G k i
  decide (m ≤ i) ||
    (decide (j < m ∧ t < m ∧ G k j = i ∧ F k t = i ∧ Q i j ≤ 120601) &&
      isPrimeSmall (Q i j))

def good (k : Nat) : Bool :=
  decide (50 ≤ k) || checkTree (test k) 7 0

theorem checked_0_0 : checkTree good 0 0 = true :=
  by decide +kernel
theorem checked_0_1 : checkTree good 0 1 = true :=
  by decide +kernel
theorem checked_0_2 : checkTree good 0 2 = true :=
  by decide +kernel
theorem checked_0_3 : checkTree good 0 3 = true :=
  by decide +kernel
theorem checked_0_4 : checkTree good 0 4 = true :=
  by decide +kernel
theorem checked_0_5 : checkTree good 0 5 = true :=
  by decide +kernel
theorem checked_0_6 : checkTree good 0 6 = true :=
  by decide +kernel
theorem checked_0_7 : checkTree good 0 7 = true :=
  by decide +kernel
theorem checked_0_8 : checkTree good 0 8 = true :=
  by decide +kernel
theorem checked_0_9 : checkTree good 0 9 = true :=
  by decide +kernel
theorem checked_0_10 : checkTree good 0 10 = true :=
  by decide +kernel
theorem checked_0_11 : checkTree good 0 11 = true :=
  by decide +kernel
theorem checked_0_12 : checkTree good 0 12 = true :=
  by decide +kernel
theorem checked_0_13 : checkTree good 0 13 = true :=
  by decide +kernel
theorem checked_0_14 : checkTree good 0 14 = true :=
  by decide +kernel
theorem checked_0_15 : checkTree good 0 15 = true :=
  by decide +kernel
theorem checked_0_16 : checkTree good 0 16 = true :=
  by decide +kernel
theorem checked_0_17 : checkTree good 0 17 = true :=
  by decide +kernel
theorem checked_0_18 : checkTree good 0 18 = true :=
  by decide +kernel
theorem checked_0_19 : checkTree good 0 19 = true :=
  by decide +kernel
theorem checked_0_20 : checkTree good 0 20 = true :=
  by decide +kernel
theorem checked_0_21 : checkTree good 0 21 = true :=
  by decide +kernel
theorem checked_0_22 : checkTree good 0 22 = true :=
  by decide +kernel
theorem checked_0_23 : checkTree good 0 23 = true :=
  by decide +kernel
theorem checked_0_24 : checkTree good 0 24 = true :=
  by decide +kernel
theorem checked_0_25 : checkTree good 0 25 = true :=
  by decide +kernel
theorem checked_0_26 : checkTree good 0 26 = true :=
  by decide +kernel
theorem checked_0_27 : checkTree good 0 27 = true :=
  by decide +kernel
theorem checked_0_28 : checkTree good 0 28 = true :=
  by decide +kernel
theorem checked_0_29 : checkTree good 0 29 = true :=
  by decide +kernel
theorem checked_0_30 : checkTree good 0 30 = true :=
  by decide +kernel
theorem checked_0_31 : checkTree good 0 31 = true :=
  by decide +kernel
theorem checked_0_32 : checkTree good 0 32 = true :=
  by decide +kernel
theorem checked_0_33 : checkTree good 0 33 = true :=
  by decide +kernel
theorem checked_0_34 : checkTree good 0 34 = true :=
  by decide +kernel
theorem checked_0_35 : checkTree good 0 35 = true :=
  by decide +kernel
theorem checked_0_36 : checkTree good 0 36 = true :=
  by decide +kernel
theorem checked_0_37 : checkTree good 0 37 = true :=
  by decide +kernel
theorem checked_0_38 : checkTree good 0 38 = true :=
  by decide +kernel
theorem checked_0_39 : checkTree good 0 39 = true :=
  by decide +kernel
theorem checked_0_40 : checkTree good 0 40 = true :=
  by decide +kernel
theorem checked_0_41 : checkTree good 0 41 = true :=
  by decide +kernel
theorem checked_0_42 : checkTree good 0 42 = true :=
  by decide +kernel
theorem checked_0_43 : checkTree good 0 43 = true :=
  by decide +kernel
theorem checked_0_44 : checkTree good 0 44 = true :=
  by decide +kernel
theorem checked_0_45 : checkTree good 0 45 = true :=
  by decide +kernel
theorem checked_0_46 : checkTree good 0 46 = true :=
  by decide +kernel
theorem checked_0_47 : checkTree good 0 47 = true :=
  by decide +kernel
theorem checked_0_48 : checkTree good 0 48 = true :=
  by decide +kernel
theorem checked_0_49 : checkTree good 0 49 = true :=
  by decide +kernel
theorem checked_0_50 : checkTree good 0 50 = true :=
  by decide +kernel
theorem checked_0_51 : checkTree good 0 51 = true :=
  by decide +kernel
theorem checked_0_52 : checkTree good 0 52 = true :=
  by decide +kernel
theorem checked_0_53 : checkTree good 0 53 = true :=
  by decide +kernel
theorem checked_0_54 : checkTree good 0 54 = true :=
  by decide +kernel
theorem checked_0_55 : checkTree good 0 55 = true :=
  by decide +kernel
theorem checked_0_56 : checkTree good 0 56 = true :=
  by decide +kernel
theorem checked_0_57 : checkTree good 0 57 = true :=
  by decide +kernel
theorem checked_0_58 : checkTree good 0 58 = true :=
  by decide +kernel
theorem checked_0_59 : checkTree good 0 59 = true :=
  by decide +kernel
theorem checked_0_60 : checkTree good 0 60 = true :=
  by decide +kernel
theorem checked_0_61 : checkTree good 0 61 = true :=
  by decide +kernel
theorem checked_0_62 : checkTree good 0 62 = true :=
  by decide +kernel
theorem checked_0_63 : checkTree good 0 63 = true :=
  by decide +kernel
theorem checked_0_64 : checkTree good 0 64 = true :=
  by decide +kernel
theorem checked_0_65 : checkTree good 0 65 = true :=
  by decide +kernel
theorem checked_0_66 : checkTree good 0 66 = true :=
  by decide +kernel
theorem checked_0_67 : checkTree good 0 67 = true :=
  by decide +kernel
theorem checked_0_68 : checkTree good 0 68 = true :=
  by decide +kernel
theorem checked_0_69 : checkTree good 0 69 = true :=
  by decide +kernel
theorem checked_0_70 : checkTree good 0 70 = true :=
  by decide +kernel
theorem checked_0_71 : checkTree good 0 71 = true :=
  by decide +kernel
theorem checked_0_72 : checkTree good 0 72 = true :=
  by decide +kernel
theorem checked_0_73 : checkTree good 0 73 = true :=
  by decide +kernel
theorem checked_0_74 : checkTree good 0 74 = true :=
  by decide +kernel
theorem checked_0_75 : checkTree good 0 75 = true :=
  by decide +kernel
theorem checked_0_76 : checkTree good 0 76 = true :=
  by decide +kernel
theorem checked_0_77 : checkTree good 0 77 = true :=
  by decide +kernel
theorem checked_0_78 : checkTree good 0 78 = true :=
  by decide +kernel
theorem checked_0_79 : checkTree good 0 79 = true :=
  by decide +kernel
theorem checked_0_80 : checkTree good 0 80 = true :=
  by decide +kernel
theorem checked_0_81 : checkTree good 0 81 = true :=
  by decide +kernel
theorem checked_0_82 : checkTree good 0 82 = true :=
  by decide +kernel
theorem checked_0_83 : checkTree good 0 83 = true :=
  by decide +kernel
theorem checked_0_84 : checkTree good 0 84 = true :=
  by decide +kernel
theorem checked_0_85 : checkTree good 0 85 = true :=
  by decide +kernel
theorem checked_0_86 : checkTree good 0 86 = true :=
  by decide +kernel
theorem checked_0_87 : checkTree good 0 87 = true :=
  by decide +kernel
theorem checked_0_88 : checkTree good 0 88 = true :=
  by decide +kernel
theorem checked_0_89 : checkTree good 0 89 = true :=
  by decide +kernel
theorem checked_0_90 : checkTree good 0 90 = true :=
  by decide +kernel
theorem checked_0_91 : checkTree good 0 91 = true :=
  by decide +kernel
theorem checked_0_92 : checkTree good 0 92 = true :=
  by decide +kernel
theorem checked_0_93 : checkTree good 0 93 = true :=
  by decide +kernel
theorem checked_0_94 : checkTree good 0 94 = true :=
  by decide +kernel
theorem checked_0_95 : checkTree good 0 95 = true :=
  by decide +kernel
theorem checked_0_96 : checkTree good 0 96 = true :=
  by decide +kernel
theorem checked_0_97 : checkTree good 0 97 = true :=
  by decide +kernel
theorem checked_0_98 : checkTree good 0 98 = true :=
  by decide +kernel
theorem checked_0_99 : checkTree good 0 99 = true :=
  by decide +kernel
theorem checked_0_100 : checkTree good 0 100 = true :=
  by decide +kernel
theorem checked_0_101 : checkTree good 0 101 = true :=
  by decide +kernel
theorem checked_0_102 : checkTree good 0 102 = true :=
  by decide +kernel
theorem checked_0_103 : checkTree good 0 103 = true :=
  by decide +kernel
theorem checked_0_104 : checkTree good 0 104 = true :=
  by decide +kernel
theorem checked_0_105 : checkTree good 0 105 = true :=
  by decide +kernel
theorem checked_0_106 : checkTree good 0 106 = true :=
  by decide +kernel
theorem checked_0_107 : checkTree good 0 107 = true :=
  by decide +kernel
theorem checked_0_108 : checkTree good 0 108 = true :=
  by decide +kernel
theorem checked_0_109 : checkTree good 0 109 = true :=
  by decide +kernel
theorem checked_0_110 : checkTree good 0 110 = true :=
  by decide +kernel
theorem checked_0_111 : checkTree good 0 111 = true :=
  by decide +kernel
theorem checked_0_112 : checkTree good 0 112 = true :=
  by decide +kernel
theorem checked_0_113 : checkTree good 0 113 = true :=
  by decide +kernel
theorem checked_0_114 : checkTree good 0 114 = true :=
  by decide +kernel
theorem checked_0_115 : checkTree good 0 115 = true :=
  by decide +kernel
theorem checked_0_116 : checkTree good 0 116 = true :=
  by decide +kernel
theorem checked_0_117 : checkTree good 0 117 = true :=
  by decide +kernel
theorem checked_0_118 : checkTree good 0 118 = true :=
  by decide +kernel
theorem checked_0_119 : checkTree good 0 119 = true :=
  by decide +kernel
theorem checked_0_120 : checkTree good 0 120 = true :=
  by decide +kernel
theorem checked_0_121 : checkTree good 0 121 = true :=
  by decide +kernel
theorem checked_0_122 : checkTree good 0 122 = true :=
  by decide +kernel
theorem checked_0_123 : checkTree good 0 123 = true :=
  by decide +kernel
theorem checked_0_124 : checkTree good 0 124 = true :=
  by decide +kernel
theorem checked_0_125 : checkTree good 0 125 = true :=
  by decide +kernel
theorem checked_0_126 : checkTree good 0 126 = true :=
  by decide +kernel
theorem checked_0_127 : checkTree good 0 127 = true :=
  by decide +kernel
theorem checked_1_0 : checkTree good 1 0 = true :=
  checkTree_merge good 0 0 checked_0_0 checked_0_1
theorem checked_1_2 : checkTree good 1 2 = true :=
  checkTree_merge good 0 2 checked_0_2 checked_0_3
theorem checked_1_4 : checkTree good 1 4 = true :=
  checkTree_merge good 0 4 checked_0_4 checked_0_5
theorem checked_1_6 : checkTree good 1 6 = true :=
  checkTree_merge good 0 6 checked_0_6 checked_0_7
theorem checked_1_8 : checkTree good 1 8 = true :=
  checkTree_merge good 0 8 checked_0_8 checked_0_9
theorem checked_1_10 : checkTree good 1 10 = true :=
  checkTree_merge good 0 10 checked_0_10 checked_0_11
theorem checked_1_12 : checkTree good 1 12 = true :=
  checkTree_merge good 0 12 checked_0_12 checked_0_13
theorem checked_1_14 : checkTree good 1 14 = true :=
  checkTree_merge good 0 14 checked_0_14 checked_0_15
theorem checked_1_16 : checkTree good 1 16 = true :=
  checkTree_merge good 0 16 checked_0_16 checked_0_17
theorem checked_1_18 : checkTree good 1 18 = true :=
  checkTree_merge good 0 18 checked_0_18 checked_0_19
theorem checked_1_20 : checkTree good 1 20 = true :=
  checkTree_merge good 0 20 checked_0_20 checked_0_21
theorem checked_1_22 : checkTree good 1 22 = true :=
  checkTree_merge good 0 22 checked_0_22 checked_0_23
theorem checked_1_24 : checkTree good 1 24 = true :=
  checkTree_merge good 0 24 checked_0_24 checked_0_25
theorem checked_1_26 : checkTree good 1 26 = true :=
  checkTree_merge good 0 26 checked_0_26 checked_0_27
theorem checked_1_28 : checkTree good 1 28 = true :=
  checkTree_merge good 0 28 checked_0_28 checked_0_29
theorem checked_1_30 : checkTree good 1 30 = true :=
  checkTree_merge good 0 30 checked_0_30 checked_0_31
theorem checked_1_32 : checkTree good 1 32 = true :=
  checkTree_merge good 0 32 checked_0_32 checked_0_33
theorem checked_1_34 : checkTree good 1 34 = true :=
  checkTree_merge good 0 34 checked_0_34 checked_0_35
theorem checked_1_36 : checkTree good 1 36 = true :=
  checkTree_merge good 0 36 checked_0_36 checked_0_37
theorem checked_1_38 : checkTree good 1 38 = true :=
  checkTree_merge good 0 38 checked_0_38 checked_0_39
theorem checked_1_40 : checkTree good 1 40 = true :=
  checkTree_merge good 0 40 checked_0_40 checked_0_41
theorem checked_1_42 : checkTree good 1 42 = true :=
  checkTree_merge good 0 42 checked_0_42 checked_0_43
theorem checked_1_44 : checkTree good 1 44 = true :=
  checkTree_merge good 0 44 checked_0_44 checked_0_45
theorem checked_1_46 : checkTree good 1 46 = true :=
  checkTree_merge good 0 46 checked_0_46 checked_0_47
theorem checked_1_48 : checkTree good 1 48 = true :=
  checkTree_merge good 0 48 checked_0_48 checked_0_49
theorem checked_1_50 : checkTree good 1 50 = true :=
  checkTree_merge good 0 50 checked_0_50 checked_0_51
theorem checked_1_52 : checkTree good 1 52 = true :=
  checkTree_merge good 0 52 checked_0_52 checked_0_53
theorem checked_1_54 : checkTree good 1 54 = true :=
  checkTree_merge good 0 54 checked_0_54 checked_0_55
theorem checked_1_56 : checkTree good 1 56 = true :=
  checkTree_merge good 0 56 checked_0_56 checked_0_57
theorem checked_1_58 : checkTree good 1 58 = true :=
  checkTree_merge good 0 58 checked_0_58 checked_0_59
theorem checked_1_60 : checkTree good 1 60 = true :=
  checkTree_merge good 0 60 checked_0_60 checked_0_61
theorem checked_1_62 : checkTree good 1 62 = true :=
  checkTree_merge good 0 62 checked_0_62 checked_0_63
theorem checked_1_64 : checkTree good 1 64 = true :=
  checkTree_merge good 0 64 checked_0_64 checked_0_65
theorem checked_1_66 : checkTree good 1 66 = true :=
  checkTree_merge good 0 66 checked_0_66 checked_0_67
theorem checked_1_68 : checkTree good 1 68 = true :=
  checkTree_merge good 0 68 checked_0_68 checked_0_69
theorem checked_1_70 : checkTree good 1 70 = true :=
  checkTree_merge good 0 70 checked_0_70 checked_0_71
theorem checked_1_72 : checkTree good 1 72 = true :=
  checkTree_merge good 0 72 checked_0_72 checked_0_73
theorem checked_1_74 : checkTree good 1 74 = true :=
  checkTree_merge good 0 74 checked_0_74 checked_0_75
theorem checked_1_76 : checkTree good 1 76 = true :=
  checkTree_merge good 0 76 checked_0_76 checked_0_77
theorem checked_1_78 : checkTree good 1 78 = true :=
  checkTree_merge good 0 78 checked_0_78 checked_0_79
theorem checked_1_80 : checkTree good 1 80 = true :=
  checkTree_merge good 0 80 checked_0_80 checked_0_81
theorem checked_1_82 : checkTree good 1 82 = true :=
  checkTree_merge good 0 82 checked_0_82 checked_0_83
theorem checked_1_84 : checkTree good 1 84 = true :=
  checkTree_merge good 0 84 checked_0_84 checked_0_85
theorem checked_1_86 : checkTree good 1 86 = true :=
  checkTree_merge good 0 86 checked_0_86 checked_0_87
theorem checked_1_88 : checkTree good 1 88 = true :=
  checkTree_merge good 0 88 checked_0_88 checked_0_89
theorem checked_1_90 : checkTree good 1 90 = true :=
  checkTree_merge good 0 90 checked_0_90 checked_0_91
theorem checked_1_92 : checkTree good 1 92 = true :=
  checkTree_merge good 0 92 checked_0_92 checked_0_93
theorem checked_1_94 : checkTree good 1 94 = true :=
  checkTree_merge good 0 94 checked_0_94 checked_0_95
theorem checked_1_96 : checkTree good 1 96 = true :=
  checkTree_merge good 0 96 checked_0_96 checked_0_97
theorem checked_1_98 : checkTree good 1 98 = true :=
  checkTree_merge good 0 98 checked_0_98 checked_0_99
theorem checked_1_100 : checkTree good 1 100 = true :=
  checkTree_merge good 0 100 checked_0_100 checked_0_101
theorem checked_1_102 : checkTree good 1 102 = true :=
  checkTree_merge good 0 102 checked_0_102 checked_0_103
theorem checked_1_104 : checkTree good 1 104 = true :=
  checkTree_merge good 0 104 checked_0_104 checked_0_105
theorem checked_1_106 : checkTree good 1 106 = true :=
  checkTree_merge good 0 106 checked_0_106 checked_0_107
theorem checked_1_108 : checkTree good 1 108 = true :=
  checkTree_merge good 0 108 checked_0_108 checked_0_109
theorem checked_1_110 : checkTree good 1 110 = true :=
  checkTree_merge good 0 110 checked_0_110 checked_0_111
theorem checked_1_112 : checkTree good 1 112 = true :=
  checkTree_merge good 0 112 checked_0_112 checked_0_113
theorem checked_1_114 : checkTree good 1 114 = true :=
  checkTree_merge good 0 114 checked_0_114 checked_0_115
theorem checked_1_116 : checkTree good 1 116 = true :=
  checkTree_merge good 0 116 checked_0_116 checked_0_117
theorem checked_1_118 : checkTree good 1 118 = true :=
  checkTree_merge good 0 118 checked_0_118 checked_0_119
theorem checked_1_120 : checkTree good 1 120 = true :=
  checkTree_merge good 0 120 checked_0_120 checked_0_121
theorem checked_1_122 : checkTree good 1 122 = true :=
  checkTree_merge good 0 122 checked_0_122 checked_0_123
theorem checked_1_124 : checkTree good 1 124 = true :=
  checkTree_merge good 0 124 checked_0_124 checked_0_125
theorem checked_1_126 : checkTree good 1 126 = true :=
  checkTree_merge good 0 126 checked_0_126 checked_0_127
theorem checked_2_0 : checkTree good 2 0 = true :=
  checkTree_merge good 1 0 checked_1_0 checked_1_2
theorem checked_2_4 : checkTree good 2 4 = true :=
  checkTree_merge good 1 4 checked_1_4 checked_1_6
theorem checked_2_8 : checkTree good 2 8 = true :=
  checkTree_merge good 1 8 checked_1_8 checked_1_10
theorem checked_2_12 : checkTree good 2 12 = true :=
  checkTree_merge good 1 12 checked_1_12 checked_1_14
theorem checked_2_16 : checkTree good 2 16 = true :=
  checkTree_merge good 1 16 checked_1_16 checked_1_18
theorem checked_2_20 : checkTree good 2 20 = true :=
  checkTree_merge good 1 20 checked_1_20 checked_1_22
theorem checked_2_24 : checkTree good 2 24 = true :=
  checkTree_merge good 1 24 checked_1_24 checked_1_26
theorem checked_2_28 : checkTree good 2 28 = true :=
  checkTree_merge good 1 28 checked_1_28 checked_1_30
theorem checked_2_32 : checkTree good 2 32 = true :=
  checkTree_merge good 1 32 checked_1_32 checked_1_34
theorem checked_2_36 : checkTree good 2 36 = true :=
  checkTree_merge good 1 36 checked_1_36 checked_1_38
theorem checked_2_40 : checkTree good 2 40 = true :=
  checkTree_merge good 1 40 checked_1_40 checked_1_42
theorem checked_2_44 : checkTree good 2 44 = true :=
  checkTree_merge good 1 44 checked_1_44 checked_1_46
theorem checked_2_48 : checkTree good 2 48 = true :=
  checkTree_merge good 1 48 checked_1_48 checked_1_50
theorem checked_2_52 : checkTree good 2 52 = true :=
  checkTree_merge good 1 52 checked_1_52 checked_1_54
theorem checked_2_56 : checkTree good 2 56 = true :=
  checkTree_merge good 1 56 checked_1_56 checked_1_58
theorem checked_2_60 : checkTree good 2 60 = true :=
  checkTree_merge good 1 60 checked_1_60 checked_1_62
theorem checked_2_64 : checkTree good 2 64 = true :=
  checkTree_merge good 1 64 checked_1_64 checked_1_66
theorem checked_2_68 : checkTree good 2 68 = true :=
  checkTree_merge good 1 68 checked_1_68 checked_1_70
theorem checked_2_72 : checkTree good 2 72 = true :=
  checkTree_merge good 1 72 checked_1_72 checked_1_74
theorem checked_2_76 : checkTree good 2 76 = true :=
  checkTree_merge good 1 76 checked_1_76 checked_1_78
theorem checked_2_80 : checkTree good 2 80 = true :=
  checkTree_merge good 1 80 checked_1_80 checked_1_82
theorem checked_2_84 : checkTree good 2 84 = true :=
  checkTree_merge good 1 84 checked_1_84 checked_1_86
theorem checked_2_88 : checkTree good 2 88 = true :=
  checkTree_merge good 1 88 checked_1_88 checked_1_90
theorem checked_2_92 : checkTree good 2 92 = true :=
  checkTree_merge good 1 92 checked_1_92 checked_1_94
theorem checked_2_96 : checkTree good 2 96 = true :=
  checkTree_merge good 1 96 checked_1_96 checked_1_98
theorem checked_2_100 : checkTree good 2 100 = true :=
  checkTree_merge good 1 100 checked_1_100 checked_1_102
theorem checked_2_104 : checkTree good 2 104 = true :=
  checkTree_merge good 1 104 checked_1_104 checked_1_106
theorem checked_2_108 : checkTree good 2 108 = true :=
  checkTree_merge good 1 108 checked_1_108 checked_1_110
theorem checked_2_112 : checkTree good 2 112 = true :=
  checkTree_merge good 1 112 checked_1_112 checked_1_114
theorem checked_2_116 : checkTree good 2 116 = true :=
  checkTree_merge good 1 116 checked_1_116 checked_1_118
theorem checked_2_120 : checkTree good 2 120 = true :=
  checkTree_merge good 1 120 checked_1_120 checked_1_122
theorem checked_2_124 : checkTree good 2 124 = true :=
  checkTree_merge good 1 124 checked_1_124 checked_1_126
theorem checked_3_0 : checkTree good 3 0 = true :=
  checkTree_merge good 2 0 checked_2_0 checked_2_4
theorem checked_3_8 : checkTree good 3 8 = true :=
  checkTree_merge good 2 8 checked_2_8 checked_2_12
theorem checked_3_16 : checkTree good 3 16 = true :=
  checkTree_merge good 2 16 checked_2_16 checked_2_20
theorem checked_3_24 : checkTree good 3 24 = true :=
  checkTree_merge good 2 24 checked_2_24 checked_2_28
theorem checked_3_32 : checkTree good 3 32 = true :=
  checkTree_merge good 2 32 checked_2_32 checked_2_36
theorem checked_3_40 : checkTree good 3 40 = true :=
  checkTree_merge good 2 40 checked_2_40 checked_2_44
theorem checked_3_48 : checkTree good 3 48 = true :=
  checkTree_merge good 2 48 checked_2_48 checked_2_52
theorem checked_3_56 : checkTree good 3 56 = true :=
  checkTree_merge good 2 56 checked_2_56 checked_2_60
theorem checked_3_64 : checkTree good 3 64 = true :=
  checkTree_merge good 2 64 checked_2_64 checked_2_68
theorem checked_3_72 : checkTree good 3 72 = true :=
  checkTree_merge good 2 72 checked_2_72 checked_2_76
theorem checked_3_80 : checkTree good 3 80 = true :=
  checkTree_merge good 2 80 checked_2_80 checked_2_84
theorem checked_3_88 : checkTree good 3 88 = true :=
  checkTree_merge good 2 88 checked_2_88 checked_2_92
theorem checked_3_96 : checkTree good 3 96 = true :=
  checkTree_merge good 2 96 checked_2_96 checked_2_100
theorem checked_3_104 : checkTree good 3 104 = true :=
  checkTree_merge good 2 104 checked_2_104 checked_2_108
theorem checked_3_112 : checkTree good 3 112 = true :=
  checkTree_merge good 2 112 checked_2_112 checked_2_116
theorem checked_3_120 : checkTree good 3 120 = true :=
  checkTree_merge good 2 120 checked_2_120 checked_2_124
theorem checked_4_0 : checkTree good 4 0 = true :=
  checkTree_merge good 3 0 checked_3_0 checked_3_8
theorem checked_4_16 : checkTree good 4 16 = true :=
  checkTree_merge good 3 16 checked_3_16 checked_3_24
theorem checked_4_32 : checkTree good 4 32 = true :=
  checkTree_merge good 3 32 checked_3_32 checked_3_40
theorem checked_4_48 : checkTree good 4 48 = true :=
  checkTree_merge good 3 48 checked_3_48 checked_3_56
theorem checked_4_64 : checkTree good 4 64 = true :=
  checkTree_merge good 3 64 checked_3_64 checked_3_72
theorem checked_4_80 : checkTree good 4 80 = true :=
  checkTree_merge good 3 80 checked_3_80 checked_3_88
theorem checked_4_96 : checkTree good 4 96 = true :=
  checkTree_merge good 3 96 checked_3_96 checked_3_104
theorem checked_4_112 : checkTree good 4 112 = true :=
  checkTree_merge good 3 112 checked_3_112 checked_3_120
theorem checked_5_0 : checkTree good 5 0 = true :=
  checkTree_merge good 4 0 checked_4_0 checked_4_16
theorem checked_5_32 : checkTree good 5 32 = true :=
  checkTree_merge good 4 32 checked_4_32 checked_4_48
theorem checked_5_64 : checkTree good 5 64 = true :=
  checkTree_merge good 4 64 checked_4_64 checked_4_80
theorem checked_5_96 : checkTree good 5 96 = true :=
  checkTree_merge good 4 96 checked_4_96 checked_4_112
theorem checked_6_0 : checkTree good 6 0 = true :=
  checkTree_merge good 5 0 checked_5_0 checked_5_32
theorem checked_6_64 : checkTree good 6 64 = true :=
  checkTree_merge good 5 64 checked_5_64 checked_5_96
theorem checked_7_0 : checkTree good 7 0 = true :=
  checkTree_merge good 6 0 checked_6_0 checked_6_64

theorem spec (k i : Nat) (hk : k < 50) (hi : i < 51 + k) :
    F k i < 51+k ∧ G k i < 51+k ∧ G k (F k i) = i ∧ F k (G k i) = i ∧
    Nat.Prime (Q i (F k i)) := by
  have ht := checkTree_sound good 7 0 checked_7_0 k (Nat.zero_le _) (by omega)
  simp only [good, Bool.or_eq_true, decide_eq_true_eq] at ht
  have hu := checkTree_sound (test k) 7 0 (ht.resolve_left (by omega)) i (Nat.zero_le _) (by omega)
  simp only [test, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hu
  obtain ⟨⟨hf, hg, hgf, hfg, hq⟩, hp⟩ := hu.resolve_left (by omega)
  exact ⟨hf, hg, hgf, hfg, isPrimeSmall_sound hq hp⟩

theorem interval (m : Nat) (hl : 51 ≤ m) (hu : m ≤ 100) :
    exists f : Fin m ≃ Fin m, forall i : Fin m,
      Nat.Prime ((2*i.val+3)^2 + (2*i.val+3)*(2*(f i).val+2) + (2*(f i).val+2)^2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
  have h (i : Fin (51+k)) := spec k i.val (by omega) i.isLt
  let f : Fin (51+k) -> Fin (51+k) := fun i => ⟨F k i.val, (h i).1⟩
  let g : Fin (51+k) -> Fin (51+k) := fun i => ⟨G k i.val, (h i).2.1⟩
  have hgf : Function.LeftInverse g f := fun i => Fin.ext (h i).2.2.1
  have hfg : Function.RightInverse g f := fun i => Fin.ext (h i).2.2.2.1
  exact ⟨⟨f, g, hgf, hfg⟩, fun i => (h i).2.2.2.2⟩

end Aux

theorem OMA.solution : OMA.R_oeis_a321610_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m hl hu
  exact Aux.interval m (by omega) hu
