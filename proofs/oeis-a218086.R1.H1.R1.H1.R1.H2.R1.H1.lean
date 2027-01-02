import OMAReductions.R_oeis_a218086_R1_H1_R1_H1_R1_H2_R1

-- Parts of this file are adapted from proofs/oeis-a218086.R1.H1.R1.H1.R1.H1.lean
-- by @qwe75983: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a218086.R1.H1.R1.H1.R1.H1.lean

-- Credit: @qwe75983 with OpenAI Codex
-- Source: A218086 by @mradon1337. We use @MonMothma1ABY's index_40576 in the parent reduction.
-- Source: The prime-count induction is adapted from our proof for A246789 (#406520).

/-!
Extend the prime-index table from 40576 to 188139 and check the two
rational band inequalities at each of the 8504 new primes. Tangents at
ten smooth anchors bound log k and log log k; kernel sweeps certify
primality of the scanned odd numbers and the bands.
-/

namespace OMA.P_oeis_a218086_R1_H1_R1_H1_R1_H2_R1_H1

/-!
The two terms containing log(log k)/log k need rather tight bounds.
Use tangents in both directions at ten anchors of the form 2^i * 3^j.
A second pair of tangents at 8 and 9 gives increasing rational functions
of log k. Clearing denominators leaves two integer checks per prime.
-/

private def anchor (k : ℕ) : ℕ × ℕ :=
  if k ≤ 4650 then (4096,83177) else if k ≤ 5900 then (5184,85533)
  else if k ≤ 7550 then (6912,88410) else if k ≤ 8504 then (8192,90109)
  else if k ≤ 9700 then (8748,90765) else if k ≤ 11000 then (10368,92464)
  else if k ≤ 13000 then (12288,94163) else if k ≤ 14700 then (13824,95341)
  else if k ≤ 16500 then (15552,96519) else (17496,97697)

private def band (k p : ℕ) : Prop :=
  let b := (anchor k).1
  let a := (anchor k).2
  let u := (a - 9999)*b + 10000*k
  let w := 10000*b
  let t := (a+10000)*k - 10000*b
  let z := 10000*k
  k * (100000*u^2 + 27757*u*w) ≤ 90000*p*u*w + 81243*k*w^2 ∧
    10000*p*t^2*z + k*(64206*t*z^2 + 80000*z^3) ≤ k*(10000*t^3 + 20794*t^2*z)

private instance (k p : ℕ) : Decidable (band k p) := by
  unfold band
  infer_instance

private def scan : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, c, d => c == d
  | f+1, p, c, d =>
    if p.gcd (Nat.factorial 436) = 1 then
      decide (band (c+1) p) && scan f (p+2) (c+1) d
    else scan f (p+2) c d

private lemma trial {p : ℕ} (hl : 40577 ≤ p) (hu : p < 190096) :
    p.gcd (Nat.factorial 436) = 1 ↔ p.Prime := by
  constructor
  · intro hc
    by_contra hn
    have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
    have h : p.minFac ≤ 436 := by nlinarith
    have hd := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial (Nat.minFac_pos p) h)
    rw [hc] at hd
    exact (Nat.minFac_prime (by omega : p ≠ 1)).ne_one (Nat.eq_one_of_dvd_one hd)
  · intro hp
    exact (hp.coprime_iff_not_dvd.mpr (fun d => by have := hp.dvd_factorial.mp d; omega)).gcd_eq_one

private def checked (p c : ℕ) : Prop :=
  Nat.count Nat.Prime p = c ∧
  ∀ k : ℕ, 4252 < k → k ≤ c → band k (Nat.nth Nat.Prime (k-1))

private lemma advance (f p c d : ℕ) (low : 40577 ≤ p) (odd : p%2 = 1)
    (lim : p+2*f ≤ 190096) (ok : checked p c)
    (h : scan f p c d = true) : checked (p+2*f) d := by
  induction f generalizing p c with
  | zero =>
    simp only [scan, beq_iff_eq] at h
    simpa using (h ▸ ok : checked p d)
  | succ f ih =>
    rw [scan] at h
    rw [show p+2*(f+1) = p+2+2*f by omega]
    have evenNext : ¬ (p+1).Prime := fun h' =>
      (by have := h'.eq_two_or_odd; omega)
    split at h
    next ht =>
      have hp := (trial low (by omega)).mp ht
      obtain ⟨hb,hr⟩ := Bool.and_eq_true_iff.mp h
      apply ih (p+2) (c+1) (by omega) (by omega) (by omega) _ hr
      refine ⟨by rw [Nat.count_succ, if_neg evenNext, Nat.add_zero, Nat.count_succ, ok.1,
        if_pos hp], ?_⟩
      intro k lo hk
      by_cases hkc : k ≤ c
      · exact ok.2 k lo hkc
      have he : k = c+1 := by omega
      have hprime : Nat.nth Nat.Prime (c+1-1) = p := by
        simpa only [Nat.add_sub_cancel, ok.1] using Nat.nth_count hp
      rw [he, hprime]
      exact of_decide_eq_true hb
    next ht =>
      have hp := mt (trial low (by omega)).mpr ht
      apply ih (p+2) c (by omega) (by omega) (by omega) _ h
      exact ⟨by rw [Nat.count_succ, if_neg evenNext, Nat.add_zero, Nat.count_succ,
        ok.1, if_neg hp, Nat.add_zero], ok.2⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep1 : scan 1000 40577 4252 4452 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep2 : scan 1000 42577 4452 4633 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep3 : scan 1000 44577 4633 4813 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep4 : scan 1000 46577 4813 4997 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep5 : scan 1000 48577 4997 5186 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep6 : scan 1000 50577 5186 5369 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep7 : scan 1000 52577 5369 5553 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep8 : scan 1000 54577 5553 5737 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep9 : scan 1000 56577 5737 5928 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep10 : scan 1000 58577 5928 6104 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep11 : scan 1000 60577 6104 6281 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep12 : scan 1000 62577 6281 6456 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep13 : scan 1000 64577 6456 6638 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep14 : scan 1000 66577 6638 6818 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep15 : scan 1000 68577 6818 6992 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep16 : scan 1000 70577 6992 7177 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep17 : scan 1000 72577 7177 7356 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep18 : scan 1000 74577 7356 7532 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep19 : scan 1000 76577 7532 7710 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep20 : scan 1000 78577 7710 7884 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep21 : scan 1000 80577 7884 8073 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep22 : scan 1000 82577 8073 8244 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep23 : scan 1000 84577 8244 8418 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep24 : scan 1000 86577 8418 8580 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep25 : scan 1000 88577 8580 8767 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep26 : scan 1000 90577 8767 8941 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep27 : scan 1000 92577 8941 9122 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep28 : scan 1000 94577 9122 9299 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep29 : scan 1000 96577 9299 9466 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep30 : scan 1000 98577 9466 9641 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep31 : scan 1000 100577 9641 9822 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep32 : scan 1000 102577 9822 9983 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep33 : scan 1000 104577 9983 10156 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep34 : scan 1000 106577 10156 10327 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep35 : scan 1000 108577 10327 10497 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep36 : scan 1000 110577 10497 10668 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep37 : scan 1000 112577 10668 10833 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep38 : scan 1000 114577 10833 11010 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep39 : scan 1000 116577 11010 11178 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep40 : scan 1000 118577 11178 11346 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep41 : scan 1000 120577 11346 11529 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep42 : scan 1000 122577 11529 11699 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep43 : scan 1000 124577 11699 11869 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep44 : scan 1000 126577 11869 12038 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep45 : scan 1000 128577 12038 12211 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep46 : scan 1000 130577 12211 12374 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep47 : scan 1000 132577 12374 12542 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep48 : scan 1000 134577 12542 12723 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep49 : scan 1000 136577 12723 12892 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep50 : scan 1000 138577 12892 13057 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep51 : scan 1000 140577 13057 13231 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep52 : scan 1000 142577 13231 13387 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep53 : scan 1000 144577 13387 13556 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep54 : scan 1000 146577 13556 13720 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep55 : scan 1000 148577 13720 13898 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep56 : scan 1000 150577 13898 14072 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep57 : scan 1000 152577 14072 14236 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep58 : scan 1000 154577 14236 14397 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep59 : scan 1000 156577 14397 14566 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep60 : scan 1000 158577 14566 14727 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep61 : scan 1000 160577 14727 14892 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep62 : scan 1000 162577 14892 15063 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep63 : scan 1000 164577 15063 15215 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep64 : scan 1000 166577 15215 15380 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep65 : scan 1000 168577 15380 15548 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep66 : scan 1000 170577 15548 15716 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep67 : scan 1000 172577 15716 15881 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep68 : scan 1000 174577 15881 16050 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep69 : scan 1000 176577 16050 16209 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep70 : scan 1000 178577 16209 16391 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep71 : scan 1000 180577 16391 16543 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep72 : scan 1000 182577 16543 16710 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep73 : scan 1000 184577 16710 16881 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
private theorem sweep74 : scan 781 186577 16881 17008 = true := by decide +kernel

private theorem certified (k : ℕ) (lo : 4252 < k) (hi : k ≤ 17008)
    (hbase : Nat.primeCounting 40576 = 4252) : band k (Nat.nth Nat.Prime (k-1)) := by
  have h0 : checked 40577 4252 := ⟨hbase, by intros; omega⟩
  have h1 : checked 42577 4452 := advance 1000 40577 4252 4452 (by decide) (by decide) (by decide) h0 sweep1
  have h2 : checked 44577 4633 := advance 1000 42577 4452 4633 (by decide) (by decide) (by decide) h1 sweep2
  have h3 : checked 46577 4813 := advance 1000 44577 4633 4813 (by decide) (by decide) (by decide) h2 sweep3
  have h4 : checked 48577 4997 := advance 1000 46577 4813 4997 (by decide) (by decide) (by decide) h3 sweep4
  have h5 : checked 50577 5186 := advance 1000 48577 4997 5186 (by decide) (by decide) (by decide) h4 sweep5
  have h6 : checked 52577 5369 := advance 1000 50577 5186 5369 (by decide) (by decide) (by decide) h5 sweep6
  have h7 : checked 54577 5553 := advance 1000 52577 5369 5553 (by decide) (by decide) (by decide) h6 sweep7
  have h8 : checked 56577 5737 := advance 1000 54577 5553 5737 (by decide) (by decide) (by decide) h7 sweep8
  have h9 : checked 58577 5928 := advance 1000 56577 5737 5928 (by decide) (by decide) (by decide) h8 sweep9
  have h10 : checked 60577 6104 := advance 1000 58577 5928 6104 (by decide) (by decide) (by decide) h9 sweep10
  have h11 : checked 62577 6281 := advance 1000 60577 6104 6281 (by decide) (by decide) (by decide) h10 sweep11
  have h12 : checked 64577 6456 := advance 1000 62577 6281 6456 (by decide) (by decide) (by decide) h11 sweep12
  have h13 : checked 66577 6638 := advance 1000 64577 6456 6638 (by decide) (by decide) (by decide) h12 sweep13
  have h14 : checked 68577 6818 := advance 1000 66577 6638 6818 (by decide) (by decide) (by decide) h13 sweep14
  have h15 : checked 70577 6992 := advance 1000 68577 6818 6992 (by decide) (by decide) (by decide) h14 sweep15
  have h16 : checked 72577 7177 := advance 1000 70577 6992 7177 (by decide) (by decide) (by decide) h15 sweep16
  have h17 : checked 74577 7356 := advance 1000 72577 7177 7356 (by decide) (by decide) (by decide) h16 sweep17
  have h18 : checked 76577 7532 := advance 1000 74577 7356 7532 (by decide) (by decide) (by decide) h17 sweep18
  have h19 : checked 78577 7710 := advance 1000 76577 7532 7710 (by decide) (by decide) (by decide) h18 sweep19
  have h20 : checked 80577 7884 := advance 1000 78577 7710 7884 (by decide) (by decide) (by decide) h19 sweep20
  have h21 : checked 82577 8073 := advance 1000 80577 7884 8073 (by decide) (by decide) (by decide) h20 sweep21
  have h22 : checked 84577 8244 := advance 1000 82577 8073 8244 (by decide) (by decide) (by decide) h21 sweep22
  have h23 : checked 86577 8418 := advance 1000 84577 8244 8418 (by decide) (by decide) (by decide) h22 sweep23
  have h24 : checked 88577 8580 := advance 1000 86577 8418 8580 (by decide) (by decide) (by decide) h23 sweep24
  have h25 : checked 90577 8767 := advance 1000 88577 8580 8767 (by decide) (by decide) (by decide) h24 sweep25
  have h26 : checked 92577 8941 := advance 1000 90577 8767 8941 (by decide) (by decide) (by decide) h25 sweep26
  have h27 : checked 94577 9122 := advance 1000 92577 8941 9122 (by decide) (by decide) (by decide) h26 sweep27
  have h28 : checked 96577 9299 := advance 1000 94577 9122 9299 (by decide) (by decide) (by decide) h27 sweep28
  have h29 : checked 98577 9466 := advance 1000 96577 9299 9466 (by decide) (by decide) (by decide) h28 sweep29
  have h30 : checked 100577 9641 := advance 1000 98577 9466 9641 (by decide) (by decide) (by decide) h29 sweep30
  have h31 : checked 102577 9822 := advance 1000 100577 9641 9822 (by decide) (by decide) (by decide) h30 sweep31
  have h32 : checked 104577 9983 := advance 1000 102577 9822 9983 (by decide) (by decide) (by decide) h31 sweep32
  have h33 : checked 106577 10156 := advance 1000 104577 9983 10156 (by decide) (by decide) (by decide) h32 sweep33
  have h34 : checked 108577 10327 := advance 1000 106577 10156 10327 (by decide) (by decide) (by decide) h33 sweep34
  have h35 : checked 110577 10497 := advance 1000 108577 10327 10497 (by decide) (by decide) (by decide) h34 sweep35
  have h36 : checked 112577 10668 := advance 1000 110577 10497 10668 (by decide) (by decide) (by decide) h35 sweep36
  have h37 : checked 114577 10833 := advance 1000 112577 10668 10833 (by decide) (by decide) (by decide) h36 sweep37
  have h38 : checked 116577 11010 := advance 1000 114577 10833 11010 (by decide) (by decide) (by decide) h37 sweep38
  have h39 : checked 118577 11178 := advance 1000 116577 11010 11178 (by decide) (by decide) (by decide) h38 sweep39
  have h40 : checked 120577 11346 := advance 1000 118577 11178 11346 (by decide) (by decide) (by decide) h39 sweep40
  have h41 : checked 122577 11529 := advance 1000 120577 11346 11529 (by decide) (by decide) (by decide) h40 sweep41
  have h42 : checked 124577 11699 := advance 1000 122577 11529 11699 (by decide) (by decide) (by decide) h41 sweep42
  have h43 : checked 126577 11869 := advance 1000 124577 11699 11869 (by decide) (by decide) (by decide) h42 sweep43
  have h44 : checked 128577 12038 := advance 1000 126577 11869 12038 (by decide) (by decide) (by decide) h43 sweep44
  have h45 : checked 130577 12211 := advance 1000 128577 12038 12211 (by decide) (by decide) (by decide) h44 sweep45
  have h46 : checked 132577 12374 := advance 1000 130577 12211 12374 (by decide) (by decide) (by decide) h45 sweep46
  have h47 : checked 134577 12542 := advance 1000 132577 12374 12542 (by decide) (by decide) (by decide) h46 sweep47
  have h48 : checked 136577 12723 := advance 1000 134577 12542 12723 (by decide) (by decide) (by decide) h47 sweep48
  have h49 : checked 138577 12892 := advance 1000 136577 12723 12892 (by decide) (by decide) (by decide) h48 sweep49
  have h50 : checked 140577 13057 := advance 1000 138577 12892 13057 (by decide) (by decide) (by decide) h49 sweep50
  have h51 : checked 142577 13231 := advance 1000 140577 13057 13231 (by decide) (by decide) (by decide) h50 sweep51
  have h52 : checked 144577 13387 := advance 1000 142577 13231 13387 (by decide) (by decide) (by decide) h51 sweep52
  have h53 : checked 146577 13556 := advance 1000 144577 13387 13556 (by decide) (by decide) (by decide) h52 sweep53
  have h54 : checked 148577 13720 := advance 1000 146577 13556 13720 (by decide) (by decide) (by decide) h53 sweep54
  have h55 : checked 150577 13898 := advance 1000 148577 13720 13898 (by decide) (by decide) (by decide) h54 sweep55
  have h56 : checked 152577 14072 := advance 1000 150577 13898 14072 (by decide) (by decide) (by decide) h55 sweep56
  have h57 : checked 154577 14236 := advance 1000 152577 14072 14236 (by decide) (by decide) (by decide) h56 sweep57
  have h58 : checked 156577 14397 := advance 1000 154577 14236 14397 (by decide) (by decide) (by decide) h57 sweep58
  have h59 : checked 158577 14566 := advance 1000 156577 14397 14566 (by decide) (by decide) (by decide) h58 sweep59
  have h60 : checked 160577 14727 := advance 1000 158577 14566 14727 (by decide) (by decide) (by decide) h59 sweep60
  have h61 : checked 162577 14892 := advance 1000 160577 14727 14892 (by decide) (by decide) (by decide) h60 sweep61
  have h62 : checked 164577 15063 := advance 1000 162577 14892 15063 (by decide) (by decide) (by decide) h61 sweep62
  have h63 : checked 166577 15215 := advance 1000 164577 15063 15215 (by decide) (by decide) (by decide) h62 sweep63
  have h64 : checked 168577 15380 := advance 1000 166577 15215 15380 (by decide) (by decide) (by decide) h63 sweep64
  have h65 : checked 170577 15548 := advance 1000 168577 15380 15548 (by decide) (by decide) (by decide) h64 sweep65
  have h66 : checked 172577 15716 := advance 1000 170577 15548 15716 (by decide) (by decide) (by decide) h65 sweep66
  have h67 : checked 174577 15881 := advance 1000 172577 15716 15881 (by decide) (by decide) (by decide) h66 sweep67
  have h68 : checked 176577 16050 := advance 1000 174577 15881 16050 (by decide) (by decide) (by decide) h67 sweep68
  have h69 : checked 178577 16209 := advance 1000 176577 16050 16209 (by decide) (by decide) (by decide) h68 sweep69
  have h70 : checked 180577 16391 := advance 1000 178577 16209 16391 (by decide) (by decide) (by decide) h69 sweep70
  have h71 : checked 182577 16543 := advance 1000 180577 16391 16543 (by decide) (by decide) (by decide) h70 sweep71
  have h72 : checked 184577 16710 := advance 1000 182577 16543 16710 (by decide) (by decide) (by decide) h71 sweep72
  have h73 : checked 186577 16881 := advance 1000 184577 16710 16881 (by decide) (by decide) (by decide) h72 sweep73
  have h74 : checked 188139 17008 := advance 781 186577 16881 17008 (by decide) (by decide) (by decide) h73 sweep74
  exact h74.2 k lo hi

open Real

private lemma tangent {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    log u - log v ≤ u/v - 1 := by
  rw [← log_div hu.ne' hv.ne']
  exact log_le_sub_one_of_pos (div_pos hu hv)

private lemma logs (k : ℕ) :
    0 < (anchor k).1 ∧ 9999 ≤ (anchor k).2 ∧
    ((anchor k).2 : ℝ)/10000 ≤ log (anchor k).1 ∧
    log (anchor k).1 ≤ ((anchor k).2 + (1 : ℝ))/10000 := by
  have aux (i j : ℕ) : log ((2 : ℝ)^i * 3^j) = i * log 2 + j * log 3 := by
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow]
  have h₁ := aux 12 0
  have h₂ := aux 6 4
  have h₃ := aux 8 3
  have h₄ := aux 13 0
  have h₅ := aux 2 7
  have h₆ := aux 7 4
  have h₇ := aux 12 1
  have h₈ := aux 9 3
  have h₉ := aux 6 5
  have h₁₀ := aux 3 7
  norm_num at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  unfold anchor
  split_ifs <;> norm_num <;> constructor <;>
    linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9]

-- Lower and upper envelopes for the two second-order expressions.
private lemma loglog {t x u : ℝ} (ht : 0 < t) (hl : t ≤ x) (hu : x ≤ u) :
    x + log x - 1 + (log x - 21/10)/x ≤ (10/9)*u + 27757/90000 - 81243/90000/u ∧
    t + 20794/10000 - 64206/10000/t - 8/t^2 ≤ x + log x - 1 + (log x - 3/2)/x := by
  have hx := ht.trans_le hl
  have h8 : (20794 : ℝ)/10000 ≤ log 8 := by
    rw [show (8 : ℝ) = 2^3 by norm_num, log_pow]
    norm_num
    linarith [log_two_gt_d9]
  have h9 : log 9 ≤ (21973 : ℝ)/10000 := by
    rw [show (9 : ℝ) = 3^2 by norm_num, log_pow]
    norm_num
    linarith [log_three_lt_d9]
  constructor
  · have hv : log x ≤ 21973/10000 + x/9 - 1 := by
      linarith only [h9,tangent hx (by norm_num : (0 : ℝ) < 9)]
    calc
      _ ≤ 10/9*x + 27757/90000 - 81243/90000/x := by
        field_simp
        linarith only [hv,mul_le_mul_of_nonneg_left hv hx.le]
      _ ≤ _ := by
        have hm := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 81243/90000) hx hu
        linarith only [hu,hm]
  · have hv : 20794/10000 + 1 - 8/x ≤ log x := by
      linarith only [h8,tangent (by norm_num : (0 : ℝ) < 8) hx]
    calc
      _ ≤ x + 20794/10000 - 64206/10000/x - 8/x^2 := by
        have h₁ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 64206/10000) ht hl
        have h₂ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 8)
          (pow_pos ht 2) (pow_le_pow_left₀ ht.le hl 2)
        linarith only [hl,h₁,h₂]
      _ ≤ _ := by
        field_simp at hv ⊢
        linarith only [hv,mul_le_mul_of_nonneg_left hv hx.le]

private lemma log_band {k b a : ℝ} (hk : 0 < k) (hb : 0 < b)
    (ha : a/10000 ≤ log b) (ha' : log b ≤ (a+1)/10000) :
    ((a+10000)*k - 10000*b)/(10000*k) ≤ log k ∧
    log k ≤ ((a-9999)*b+10000*k)/(10000*b) := by
  constructor
  · have h := tangent hb hk
    field_simp at h ⊢
    linarith only [h,mul_le_mul_of_nonneg_right ha hk.le]
  · have h := tangent hk hb
    field_simp at h ⊢
    linarith only [h,mul_le_mul_of_nonneg_right ha' hb.le]

private theorem transfer (k p u w t z : ℝ) (hk : 0 < k) (hw : 0 < w)
    (ht : 0 < t) (hz : 0 < z)
    (lo : t/z ≤ log k) (hi : log k ≤ u/w)
    (h₁ : k * (100000*u^2 + 27757*u*w) ≤ 90000*p*u*w + 81243*k*w^2)
    (h₂ : 10000*p*t^2*z + k*(64206*t*z^2 + 80000*z^3) ≤ k*(10000*t^3 + 20794*t^2*z)) :
    k * (log k + log (log k) - 1 + (log (log k) - 21/10)/log k) ≤ p ∧
    p ≤ k * (log k + log (log k) - 1 + (log (log k) - 3/2)/log k) := by
  have hpos : 0 < u := (div_pos_iff_of_pos_right hw).mp ((div_pos ht hz).trans_le (lo.trans hi))
  obtain ⟨a,b⟩ := loglog (div_pos ht hz) lo hi
  constructor
  · apply le_trans (mul_le_mul_of_nonneg_left a hk.le)
    field_simp
    linarith only [h₁]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left b hk.le)
    field_simp
    linarith only [h₂]


private theorem convert_band {k p : ℕ} (hk : 4252 < k) (h : band k p) :
    (k : ℝ) * (log k + log (log k) - 1 + (log (log k) - 21/10)/log k) ≤ (p : ℝ) ∧
    (p : ℝ) ≤ (k : ℝ) * (log k + log (log k) - 1 + (log (log k) - 3/2)/log k) := by
  let a := (anchor k).2
  let b := (anchor k).1
  let u := (a-9999)*b + 10000*k
  let w := 10000*b
  let t := (a+10000)*k - 10000*b
  let z := 10000*k
  obtain ⟨hb,ha,h₁,h₂⟩ := logs k
  have hk' : (0:ℝ) < k := by positivity
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hw : 0 < w := Nat.mul_pos (by decide) hb
  have hz : 0 < z := Nat.mul_pos (by decide) (by omega)
  have hgap : 10000*b < (a+10000)*k := by
    dsimp [a,b,anchor]
    split_ifs <;> simp <;> omega
  have ht : 0 < t := Nat.sub_pos_of_lt hgap
  have hu' : (u : ℝ) = ((a:ℝ)-9999)*b + 10000*k := by
    unfold u
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (show 9999 ≤ a from ha)]
    push_cast
    rfl
  have ht' : (t : ℝ) = ((a:ℝ)+10000)*k - 10000*b := by
    simp [t,Nat.cast_sub hgap.le]
  have hl := log_band hk' hb' h₁ h₂
  obtain ⟨hm,hn⟩ := h
  apply transfer (k : ℝ) (p : ℝ) u w t z hk' (by exact_mod_cast hw) (by exact_mod_cast ht)
    (by exact_mod_cast hz)
  · rw [ht', show (z : ℝ) = 10000*k by simp [z]]
    exact hl.1
  · rw [hu', show (w : ℝ) = 10000*b by simp [w]]
    exact hl.2
  · exact_mod_cast hm
  · exact_mod_cast hn

theorem interval (hbase : Nat.primeCounting 40576 = 4252) (k : ℕ)
    (hk : 8504 < k) (hu : k ≤ 17008) :
    let L := log k
    let v := log L
    let p : ℝ := Nat.nth Nat.Prime (k-1)
    (k : ℝ) * (L + v - 1 + (v - 21/10)/L) ≤ p ∧
      p ≤ (k : ℝ) * (L + v - 1 + (v - 3/2)/L) :=
  convert_band (by omega) (certified k (by omega) hu hbase)

end OMA.P_oeis_a218086_R1_H1_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a218086_R1_H1_R1_H1_R1_H2_R1.H1 :=
  OMA.P_oeis_a218086_R1_H1_R1_H1_R1_H2_R1_H1.interval OMA.R_oeis_a218086_R1_H1_R1.index_40576
