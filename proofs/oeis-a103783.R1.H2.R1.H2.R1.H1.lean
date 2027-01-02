import OMAReductions.R_oeis_a103783_R1_H2_R1_H2_R1
import Mathlib
import Mathlib.Tactic.NormNum.Prime

/-!
Target theorem: OMA.solution, declared near the end of this file, proves
OMA.R_oeis_a103783_R1_H2_R1_H2_R1.H1 (witnesses for k = 11..20).

For k = 11,12,13,14,15,16,17,18,19,20 take respectively
n = 3, 2, 1, 18, 11, 17, 13, 11, 25, 7, all with 1 <= n < prime(k)^2, where
prime(k) = 31,37,41,43,47,53,59,61,67,71.
For each k, N = primorial(prime(k)) * n - 1 is prime, certified below by
Pocklington order certificates (modular powers checked by repeated squaring).
If q is prime, q >= prime(k)+2, q^2 <= N and q | N, then prime N forces q = N,
which contradicts N^2 > N.
-/

namespace PartialOrderPrime

/-- Modular exponentiation by repeated squaring, with fuel; the fuel-free fallback is exact. -/
def pmf : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, e, m => a ^ e % m
  | f + 1, a, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then pmf f (a * a % m) (e / 2) m
    else a * pmf f (a * a % m) (e / 2) m % m

theorem pmf_eq (f a e m : ℕ) : pmf f a e m = a ^ e % m := by
  induction f generalizing a e with
  | zero => rfl
  | succ f ih =>
    simp only [pmf]
    split_ifs with h0 h2
    · subst h0; simp
    · rw [ih, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      congr 2; omega
    · rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_two, ← pow_mul,
        ← pow_succ']
      congr 2; omega


def test (N b : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  let F := (L.map (fun x => x.1 ^ x.2)).prod
  decide (2 ≤ N ∧ 0 < F ∧ N ≤ F^2) &&
  (pmf (Nat.size F + 1) b F N == 1) &&
  L.all (fun x => Nat.gcd (pmf (Nat.size F+1) b (F/x.1) N + N - 1) N == 1)

theorem sound {N b : ℕ} {L : List (ℕ × ℕ)} (h : test N b L = true)
    (hL : ∀ x ∈ L, x.1.Prime) : N.Prime := by
  let F := (L.map (fun x => x.1 ^ x.2)).prod
  change (decide (2 ≤ N ∧ 0 < F ∧ N ≤ F^2) && (pmf (Nat.size F+1) b F N == 1) &&
    L.all (fun x => Nat.gcd (pmf (Nat.size F+1) b (F/x.1) N + N - 1) N == 1)) = true at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,pmf_eq] at h
  obtain ⟨⟨⟨hN,hF,hsize⟩,hpow⟩,hfac⟩ := h
  by_contra hcomp
  let r := N.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have : Fact r.Prime := ⟨hr⟩
  have hd : r ∣ N := Nat.minFac_dvd _
  have hn0 : (N : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
  have reduce (v : ℕ) : ((v % N : ℕ) : ZMod r) = (v : ZMod r) := by
    have he := Nat.mod_add_div v N
    have he' := congrArg (fun x : ℕ => (x : ZMod r)) he
    simpa only [Nat.cast_add,Nat.cast_mul,hn0,zero_mul,add_zero] using he'
  have hpw : (b : ZMod r)^F = 1 := by
    rw [← Nat.cast_pow,← reduce,hpow,Nat.cast_one]
  have hne : (b : ZMod r) ≠ 0 := by
    intro he;rw [he,zero_pow hF.ne'] at hpw;exact zero_ne_one hpw
  have hor : orderOf (b : ZMod r) = F := by
    apply orderOf_eq_of_pow_and_pow_div_prime hF hpw
    intro q hq hqd he
    obtain ⟨v,hv,hqv⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    have hqx : q=x.1 := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp (hq.dvd_of_dvd_pow hqv)
    subst q
    let z := b^(F/x.1)%N
    have hz : (z : ZMod r) = 1 := by dsimp [z];rw [reduce,Nat.cast_pow];exact he
    have hd' : r ∣ z+N-1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one,hz,hn0];ring
    have hh := Nat.dvd_gcd hd' hd
    change r ∣ Nat.gcd (b^(F/x.1)%N+N-1) N at hh
    rw [hfac x hx] at hh
    exact hr.not_dvd_one hh
  have hdiv := ZMod.orderOf_dvd_card_sub_one hne
  rw [hor] at hdiv
  have hlt := Nat.le_of_dvd (by have := hr.two_le;omega : 0 < r-1) hdiv
  have hsq : r^2 ≤ N := Nat.minFac_sq_le_self (by omega) hcomp
  have hh : F < r := by omega
  have hh' : F^2 < r^2 := Nat.pow_lt_pow_left hh (by decide)
  omega

end PartialOrderPrime

namespace PrefixEightPrime

def commonMultiple : ℕ := 0x165d0f09d97c66797b2ee65ba85697c957c147bb1ffb2587188c75fb2507c9d96b7212faec6f3b5816b681cea14faaac4250d4ba94fdca3ab18c11a087913d45b1793a881d539a45bad82c879279a62988fdf0be27104ce652a41fd626386decabdddee3e2a7ef2379b125b5d64ef16a3d05eb199440e45c6a12301b8e56dfb43d874c5099a53d9075e0cfb98b448755fdd3427b0d90d90a8037cb4d926f6b9b90d065524519fd92e2183a6c705d9df2e36ba01891d8fe44f5708dc2cd6a3980df0e94c66d8322083966910eb1e60209b392c15f7ba03bc0598ad68ffb87407e932c73a8229c0e1523b129751f354eaadf780d5623c3ca69e356a0925b946a536a64cffb9ce71fb785af3334a844aee3f7c1306e21316fe962b354fafe86e39a5c9b27a4c811fd3fddfd6f703e16c73223c6b5e3f43aa3fd26cdc0534bf46aca1b6f8e659e457e66c37c5245034c69e509507d7168063fbf2cb3091ac90a7c74661ea8d9f49fd228d8dc88445f8aa6d4b505af713ace13c4cfdd0533fb005f13148b59700f13f570bdfe78e496e8caa03b53292ff8589c6d8670e28c420798854213615df32aba31783d10cd4e2054bd17f9a95c2ac4bbf65692abd5eb562a5a81694674e54f7b3dcd01bd3df1e1c54aa808a49ea0ee522cfb78f6b262f5c1b94302b6caf1f2b911be89b7d00da43a762844663b6547d9c9586e8ae79974eb4f79194c0c37dc94a4d6533fa27aaf0ae98b3e8bb5191845f9ea69f83c6216da552a78db869361b9fbb53ec11b7fe877f429d40a2c62f38f54464813fb861b5aa09e21103246eb505234329913dda252359d9f860fd58f58ea01e70acd5a6d173a763ca5a16c81d2c6e2e47f87a65b80c2729789dd259232b7d8bc971225092299d3b44ab98c69bae3e935c2492e1de0ddcf3f08d1dd14245f4db2d9e27e2184fa4df678cbcf56645d26a1a53d6760ce15d7b02a6c43b1019d2b2baff58d63b4d80716ae9224f2b209aace10f67b1d050c42cbbb3444934238e2d8abcdcaa20bf37598cb77b87f4b000064c8798d18e4b6d5c631ca8e6577723e89092d195c446efbf6399aee2a24cfc836fde8422c45549eb9edb8eeec75fabbf5321c69aec8cf157a8a7609665d82dc7b9c862ff27550e8108385eeb31d4028a3cf05f78d451b4f4b84039fba30b15604bf47191e31bd9263ad1de73f8317c8d6e4ccf3708ad11038b2000018bdc00bd2743113a3f4477e80024b3c3042b564d72fc229ae5ff9afb0abc21e14584e625002bad5a4d2240fe3393fd23556a0eb55a87763ac93217c0c54bac7f9830fc35551eebf5aa2dbbe59fa1b8b56bda24a5af2f833baa0a7aff6fe1e93a2e267e1d290bf13301e71987c5a058cdc1dacb090b37f11220904a0203d872850c2864bc76404367a0134c65cd4ee53d090bda07df56e53e928fb852610bdde1059001453030939011a0cc990bacf7d24a71b331add2dbeec79fe9e39860692f406911a603295ee5699ace033eb4112adf0f7ec0e12ac87b17650a2f1b2384e2b292d58b5fb62951120de94174246c12d034c463a5a2da21a7f41043147d8361586c5b08b33087be85f7085c68ee17b3728c2946948508a9055d566bcfab9acec606891e28d68e6e3f6269e1347d1e5fa660d21c20cd1c8e96c65cffc63d78b1a67ccb9e2f63690f88b1ac48965d1d7ef9c96db7d829b43b8e04095e28e7c107006fa8a2fb2c7b84ae4a864f03a279318dafc58806867f50bd3ae7537c089fbc3cc0534514c4e9be348d52f2e7bc9bf67e5dc0d0ecdd3c614bae0888b8217293b72aade393f5e137c657c2fb4976ee91b1bf4d3827ea3d7562bd0a85ed82e88278124685f305f0aed9f90f999acd9cffefc6da7cc643aea515116de8de467545b5116fe01e44a0aecdb582e5dda023f33a3835b2231d020b3c21a1122cf89b359eac400e895783b0fe5c33f6667b9131dfb85ca6d0dc4540d546c76e7e37bf51f2c85fcb5f93c8af2e9322604c17a39136e614bc77464c711fe8e2a2f6fa88403205db2f155a486a3367f122ea4df43acd655a21fc0e4de5b29d1017dfee50f60407836c7c4f4c5f14bfc995fedee2d9ba4381345ebce2ae48a12f3fc97fc15eb3ccafb783e6a3214b991d5ae424c153c1d3acd332e076662f674fba972bade5ebea38ffc891d071d71aa0b9859fc4041c7573f2322c5f01ffd7b6e455934a496a4ed2af7dd1c7d12598d611ecbf547bb3ccbbff855ab96c2ae1689ef2eadd67873df9d954732c2fee2110688f7360093c3c5696b78add14f5c53f7fdbb120648fc171df693ce99b3c73f19e9933849b44a087f6129db3d543aff1af9a0c98d2c6b709e8d6acfa969faed44c6da4c131c2315c5e22af10b981e33aa96f5c2dc68bf039fffa6eb1041bb11776d1a03a61d998cd09c206859a0b445c2147a26f0358e152b2e9bb1ea3abb23a8480fbb6b1d1fc61dd1c2f52f4d2cecfc77d6c223ff6fec633cca06ed7b9fb9e3d15c4a6e50de710bb8a0319a57d98cb50c39684dad86ecbcefd71272473d806c9a400606822bd0167e455d29261275e8d9b576c1ad42c794d5b37b43b97b32bd3a5324cf5652f3f63fa8edaa7e182a8e0079621ffaffadfadfcf08b76476e4e1586f1993e56c7ac0e6203b1a496f0443726b73552ba0a6992bb05935b709cf493d824d5b23f3e90958000b5cfbe8c2b0ed99141134c53ac39783ed4d2139d0c293660102cf12858df3048f68a195cfa4768037d35fce14a2276036affd696da4d0c363cdb1d3aa8bbecc8d90fb51211f5af8667781a1d4ed0c828e3a44220a15ff16dd9703fb3ad6323f3258caafc9796914d80d8d020c535a1fb43fe847a070c6dd88bc25948221236950bb6770704c9e59121c33e6ce41c5da2a2a8eff3e5ffbc3048cae5eff1f11ab45313cf5d804030facb57624059df36c304b06fd72681ec0f1d7415ee84d78787184262cdc237ca8f49534c0bf036f29e6a3881a121dd0c140b16468e51f50fa1b8fce7812f22f94805b040f25c8482dc95fb92a43e01cfba80ac49668f9aee2414d27c1676a05a7067f1dd4d114e1b25b1dcd1e05cd968d3147731ab48dd351c9008897cd72ba506cc2789c259109ed951202f1dd490982099b954079c1f35332d8af003a941dd01c1d8afb1adf49f5e78f9c74e38c52bf247cd9c825877bcb7031c97c73a2e7c31b681dc381ebaf022d7bffe9d466366199318e40f22105afdfc031d99f45e58193ee3f9885a7a54319fdb1c39cd2c386a78790066923c704cb6596afac5b8ecacdb9dccff5e8e37d97836a536ae04c6824ac30cde8a32aa589e913ef87a3f052bc9d7a11aca8e7a8e9b6a440044f6a4c2e43fbe2b552af8a16cc0a392b24207269f49a9e602ac4693cf8b869abeaccc1577e85fc6a034710ed55de172f2fffe87042e92aebd720145bcc1f09b2145e043e6e3d1430e31020c40bb8bab7fc4e3d39ffb630d6acb110fc74a2343f00912e2c2d182e4f4f091ab26375971a7548966df7bca1da318ed9b22e1e5b52e7db7d9dd7efa53b90485df1a22e7323f612260b79069d007fa01a65fcd3e12b236812a2060bd328f2e131971212f181143a86e8cfbba000cf17ca3c39572629aaf4a87a0964703bb6827ba146220d28cf45e7f7dc2d77ad4ad6a9ba86be1d9b5feabcabf385f19a6f429c4e508134adbb4c895ddd65186bf368cf5932665dcf638c63e7d4cdfa1439d63f208c8a00c38b30c3ebcc9a2bf6eb9ab4e227e4931d652e215731f5f2400e615de0124d9915b9bd92f3eebfba3353130d5750c6797781efd5a870b051f89d3b62ad7b4c9623c7d54921f6d0ca74845816831353359f88a7b091a33a4ea6460cd369df986c40d37bc2a59ac2b045a349e4a6c664bdb5a55e90378ab20afbc97a54ef8c9555a3ee90b1e4ec8d18b5d535d773a80fa677760c7b1d38c01513de9b36339156a751a6bc12115f7f13fa4580d4cb5907fac59dea7cab27158409622d55e788c6bd0a1f1c1cbb69282f87d01959724f3b3ca524471f738aae755dc708abd8df14611377435839c1b4a0bdea93ef69d142563258e070c545f23ee04f3c854c1372a320de091c75acc3d5e5e233ce946b5765ac80fc1b741292ac0cde7a8052b8945bf8b1ebb26b21a92e27acbdce1f8c84000

def shortMultiple : ℕ := 13353756090997411579403749204440236542538872688049072000

def shortTest (p : ℕ) : Bool :=
  if p ≤ 128 then decide p.Prime else
    decide (p ≤ 16384) && (Nat.gcd p shortMultiple == 1)

set_option maxRecDepth 70000 in
set_option maxHeartbeats 10000000 in
private theorem short_checked :
    ((List.range 128).all fun i => shortMultiple%(i+1)==0)=true := by decide +kernel

theorem short_sound (p : ℕ) (h : shortTest p=true) : p.Prime := by
  unfold shortTest at h
  split at h
  · simpa using h
  · rename_i hlarge
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    by_contra hc
    let q := p.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega : p ≠ 1)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hc
    change q^2 ≤ p at hs
    have bound : q ≤ 128 := by nlinarith [h.1]
    have hq0 := hq.pos
    have hmem : q-1 ∈ List.range 128 := List.mem_range.mpr (by omega)
    have div := List.all_eq_true.mp short_checked (q-1) hmem
    have dq : q ∣ shortMultiple := Nat.dvd_of_mod_eq_zero (by simpa [Nat.sub_add_cancel hq0] using div)
    have bad := Nat.dvd_gcd (Nat.minFac_dvd p) dq
    exact hq.not_dvd_one (h.2 ▸ bad)

def midTest (p : ℕ) : Bool :=
  decide (p < 268435456) && (Nat.gcd p commonMultiple == 1)

set_option maxRecDepth 70000 in
set_option maxHeartbeats 10000000 in
private theorem common_checked :
    ((List.range 16384).all fun i => commonMultiple%(i+1)==0)=true := by decide +kernel

theorem mid_sound (p : ℕ) (hlarge : ¬ p ≤ 16384) (h : midTest p=true) : p.Prime := by
  simp only [midTest,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  by_contra hc
  let q := p.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega : p ≠ 1)
  have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hc
  change q^2 ≤ p at hs
  have bound : q ≤ 16384 := by nlinarith [h.1]
  have hq0 := hq.pos
  have hmem : q-1 ∈ List.range 16384 := List.mem_range.mpr (by omega)
  have div := List.all_eq_true.mp common_checked (q-1) hmem
  have dq : q ∣ commonMultiple := Nat.dvd_of_mod_eq_zero (by simpa [Nat.sub_add_cancel hq0] using div)
  have bad := Nat.dvd_gcd (Nat.minFac_dvd p) dq
  exact hq.not_dvd_one (h.2 ▸ bad)

/-- This file has no third tier: every prime above 2^28 carries its own certificate. -/
def bigTest (_p : ℕ) : Bool := false

theorem big_sound (p : ℕ) (_hlarge : ¬ p ≤ 16384) (h : bigTest p=true) : p.Prime := by
  simp [bigTest] at h

def smallTest (p : ℕ) : Bool :=
  if p ≤ 16384 then shortTest p else
    if p < 268435456 then midTest p else bigTest p

theorem small_sound (p : ℕ) (h : smallTest p=true) : p.Prime := by
  unfold smallTest at h
  split at h
  · exact short_sound _ h
  · rename_i hlarge
    split at h
    · exact mid_sound _ hlarge h
    · exact big_sound _ hlarge h

def PrimeFactors : List (ℕ × ℕ) → Prop
  | [] => True
  | x::xs => x.1.Prime ∧ PrimeFactors xs

theorem everyFactor (fs : List (ℕ × ℕ)) (h : PrimeFactors fs) : ∀ j ∈ fs, j.1.Prime := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact h.1
    · exact ih h.2 _ hj

def factorCheck (fs : List (ℕ × ℕ)) := fs.all (fun w => smallTest w.1)

theorem bySmallOrders (p g : ℕ) (fs : List (ℕ × ℕ))
    (h : (PartialOrderPrime.test p g fs && factorCheck fs)=true) : p.Prime := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨ht,hf⟩ := h
  exact PartialOrderPrime.sound ht (fun w hw => small_sound _ (List.all_eq_true.mp hf w hw))

def PrimeEntries : List ℕ → Prop
  | [] => True
  | p::ps => p.Prime ∧ PrimeEntries ps

theorem everyEntry (ps : List ℕ) (h : PrimeEntries ps) : ∀ p ∈ ps, p.Prime := by
  induction ps with
  | nil => simp
  | cons a ps ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h.1
    · exact ih h.2 _ hp

def certified {p : ℕ} (hp : p.Prime) : {p : ℕ // p.Prime} := ⟨p,hp⟩

theorem mapped_primes (ps : List {p : ℕ // p.Prime}) : PrimeEntries (ps.map Subtype.val) := by
  induction ps with
  | nil => trivial
  | cons p ps ih => exact ⟨p.property,ih⟩

theorem order_cert (p g : ℕ) (fs : List (ℕ × ℕ)) (ps : List {p : ℕ // p.Prime})
    (h : (PartialOrderPrime.test p g fs &&
      fs.all (fun w => smallTest w.1 || (ps.map Subtype.val).contains w.1))=true) : p.Prime := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨ht,hf⟩ := h
  apply PartialOrderPrime.sound ht
  intro w hw
  have h2 := List.all_eq_true.mp hf w hw
  simp only [Bool.or_eq_true,List.contains_iff_mem] at h2
  rcases h2 with hs | hp
  · exact small_sound _ hs
  · exact everyEntry _ (mapped_primes ps) _ hp

set_option maxRecDepth 60000 in
set_option maxHeartbeats 400000000 in
private theorem p1 : Nat.Prime 0x8c1702a3b5 :=
  order_cert _ 2 [(2,2), (239,1), (271,1), (701,1), (3313,1)] [] (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 400000000 in
private theorem p2 : Nat.Prime 0xd7f8cebc633 :=
  order_cert _ 2 [(2,1), (229,1), (541,1), (1549,1), (38669,1)] [] (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 400000000 in
private theorem p3 : Nat.Prime 0x2296d91c2be5 :=
  order_cert _ 2 [(2,2), (5,2), (1709,1), (0xd439e85,1)] [] (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 400000000 in
private theorem p4 : Nat.Prime 0x114b6c8e15f29 :=
  order_cert _ 3 [(2,3), (0x2296d91c2be5,1)] [certified p3] (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 400000000 in
private theorem p5 : Nat.Prime 0x1ca9d6181 :=
  order_cert _ 19 [(2,7), (3,1), (5,1), (7,1), (0x8bc4b,1)] [] (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 400000000 in
private theorem p6 : Nat.Prime 0x344a0a35965b8fb :=
  order_cert _ 2 [(2,1), (1871,1), (8179,1), (0x1ca9d6181,1)] [certified p5] (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 400000000 in
private theorem p7 : Nat.Prime 0x36092a20a4d :=
  order_cert _ 2 [(2,2), (17,1), (19,1), (227,1), (0xc1319b,1)] [] (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 400000000 in
private theorem p8 : Nat.Prime 0x199994ff919cd3b5 :=
  order_cert _ 2 [(2,2), (0x1e521,1), (0x36092a20a4d,1)] [certified p7] (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 400000000 in
private theorem p12 : Nat.Prime 0x1bd37d4b3507b :=
  order_cert _ 2 [(2,1), (31,1), (0x47165,1), (0x19dc2e7,1)] [] (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 400000000 in
private theorem p13 : Nat.Prime 0x54b0794f62d160211c5 :=
  order_cert _ 2 [(2,2), (67,1), (0x2e841,1), (0x1bd37d4b3507b,1)] [certified p12] (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 400000000 in
private theorem p14 : Nat.Prime 0x572b3df29 :=
  order_cert _ 5 [(2,3), (3,1), (13,1), (17,2), (0x3f5b3,1)] [] (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 400000000 in
private theorem p15 : Nat.Prime 0xb8ed67342b1959 :=
  order_cert _ 5 [(2,3), (3,1), (59,1), (1571,1), (0x572b3df29,1)] [certified p14] (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 400000000 in
private theorem p16 : Nat.Prime 0x111345ff504efbeb99561 :=
  order_cert _ 3 [(2,5), (523,1), (1481,1), (0xb8ed67342b1959,1)] [certified p15] (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 400000000 in
private theorem a154 : Nat.Prime 0xea52ed7b :=
  order_cert _ 2 [(2,1), (3,1), (5,1), (23,1), (1979,1), (2879,1)] [] (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 400000000 in
private theorem a155 : Nat.Prime 0x5dddccfe6b3f0845 :=
  order_cert _ 2 [(2,2), (59,1), (0x6f3d79,1), (0xea52ed7b,1)] [certified a154] (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 400000000 in
private theorem a165 : Nat.Prime 0x105e3bf9f37 :=
  order_cert _ 13 [(2,1), (59,1), (5689,1), (0x199129,1)] [] (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 400000000 in
private theorem a166 : Nat.Prime 0x1e0883227e7efc5fd9 :=
  order_cert _ 3 [(2,3), (433,1), (0x22b6d,1), (0x105e3bf9f37,1)] [certified a165] (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 400000000 in
private theorem alt1 : Nat.Prime 0xcf86ccda9 :=
  order_cert _ 7 [(2,3), (3,1), (2081,1), (0x110507,1)] [] (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 400000000 in
private theorem alt2 : Nat.Prime 0x5140cdcfa4b2077eebd63 :=
  order_cert _ 2 [(2,1), (17,1), (0x1d66b,1), (0x19ab2eb,1), (0xcf86ccda9,1)] [certified alt1] (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 400000000 in
private theorem alt3 : Nat.Prime 0xa2819b9f49640efdd7ac61 :=
  order_cert _ 3 [(2,5), (0x5140cdcfa4b2077eebd63,1)] [certified alt2] (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 400000000 in
private theorem alt9 : Nat.Prime 0xb06cceae7 :=
  order_cert _ 7 [(2,1), (5,1), (7,1), (2683,1), (0x3d903,1)] [] (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 400000000 in
private theorem alt10 : Nat.Prime 0xc9e9ff70cb3029aac25fc91 :=
  order_cert _ 7 [(2,4), (83,1), (277,1), (571,1), (2851,1), (0x219f1,1), (0xb06cceae7,1)] [certified alt9] (by decide +kernel)

end PrefixEightPrime

open PrefixEightPrime

namespace A103783Range11to20

open OMA.S_oeis_a103783

theorem pr_eq {k p : ℕ} (hp : p.Prime) (hc : Nat.count Nat.Prime p = k - 1) : pr k = p := by
  unfold pr
  rw [← hc]
  exact Nat.nth_count hp

theorem pr11 : pr 11 = 31 := pr_eq (by norm_num) (by decide +kernel)
theorem pr12 : pr 12 = 37 := pr_eq (by norm_num) (by decide +kernel)
theorem pr13 : pr 13 = 41 := pr_eq (by norm_num) (by decide +kernel)
theorem pr14 : pr 14 = 43 := pr_eq (by norm_num) (by decide +kernel)
theorem pr15 : pr 15 = 47 := pr_eq (by norm_num) (by decide +kernel)
theorem pr16 : pr 16 = 53 := pr_eq (by norm_num) (by decide +kernel)
theorem pr17 : pr 17 = 59 := pr_eq (by norm_num) (by decide +kernel)
theorem pr18 : pr 18 = 61 := pr_eq (by norm_num) (by decide +kernel)
theorem pr19 : pr 19 = 67 := pr_eq (by norm_num) (by decide +kernel)
theorem pr20 : pr 20 = 71 := pr_eq (by norm_num) (by decide +kernel)

theorem prim31 : primorial 31 = 200560490130 := by decide +kernel
theorem prim37 : primorial 37 = 7420738134810 := by decide +kernel
theorem prim41 : primorial 41 = 304250263527210 := by decide +kernel
theorem prim43 : primorial 43 = 13082761331670030 := by decide +kernel
theorem prim47 : primorial 47 = 614889782588491410 := by decide +kernel
theorem prim53 : primorial 53 = 32589158477190044730 := by decide +kernel
theorem prim59 : primorial 59 = 1922760350154212639070 := by decide +kernel
theorem prim61 : primorial 61 = 117288381359406970983270 := by decide +kernel
theorem prim67 : primorial 67 = 7858321551080267055879090 := by decide +kernel
theorem prim71 : primorial 71 = 557940830126698960967415390 := by decide +kernel

lemma sieve_of_prime {N q : ℕ} (hN : N.Prime) (hq : q.Prime)
    (hqsq : q ^ 2 ≤ N) (hdvd : q ∣ N) : False := by
  have hqN : q = N := by
    rcases hN.eq_one_or_self_of_dvd q hdvd with h1 | h2
    · exact absurd h1 hq.ne_one
    · exact h2
  have hN2 : 2 ≤ N := hN.two_le
  rw [hqN] at hqsq
  nlinarith

end A103783Range11to20

open OMA.S_oeis_a103783

open A103783Range11to20

theorem OMA.solution : OMA.R_oeis_a103783_R1_H2_R1_H2_R1.H1 := by
  intro k hk10 hk20
  have hkcases : k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 := by omega
  rcases hkcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨3, by norm_num, by rw [pr11]; norm_num, ?_⟩
    intro q hq _ hqsq hdvd
    have hN : (primorial (pr 11) * 3 - 1).Prime := by
      rw [pr11, prim31]
      have e : 200560490130 * 3 - 1 = 0x8c1702a3b5 := by norm_num
      rw [e]
      exact p1
    exact sieve_of_prime hN hq hqsq hdvd
  · refine ⟨2, by norm_num, by rw [pr12]; norm_num, ?_⟩
    intro q hq _ hqsq hdvd
    have hN : (primorial (pr 12) * 2 - 1).Prime := by
      rw [pr12, prim37]
      have e : 7420738134810 * 2 - 1 = 0xd7f8cebc633 := by norm_num
      rw [e]
      exact p2
    exact sieve_of_prime hN hq hqsq hdvd
  · refine ⟨1, by norm_num, by rw [pr13]; norm_num, ?_⟩
    intro q hq _ hqsq hdvd
    have hN : (primorial (pr 13) * 1 - 1).Prime := by
      rw [pr13, prim41]
      have e : 304250263527210 * 1 - 1 = 0x114b6c8e15f29 := by norm_num
      rw [e]
      exact p4
    exact sieve_of_prime hN hq hqsq hdvd
  · refine ⟨18, by norm_num, by rw [pr14]; norm_num, ?_⟩
    intro q hq _ hqsq hdvd
    have hN : (primorial (pr 14) * 18 - 1).Prime := by
      rw [pr14, prim43]
      have e : 13082761331670030 * 18 - 1 = 0x344a0a35965b8fb := by norm_num
      rw [e]
      exact p6
    exact sieve_of_prime hN hq hqsq hdvd
  · refine ⟨11, by norm_num, by rw [pr15]; norm_num, ?_⟩
    intro q hq _ hqsq hdvd
    have hN : (primorial (pr 15) * 11 - 1).Prime := by
      rw [pr15, prim47]
      have e : 614889782588491410 * 11 - 1 = 0x5dddccfe6b3f0845 := by norm_num
      rw [e]
      exact a155
    exact sieve_of_prime hN hq hqsq hdvd
  · refine ⟨17, by norm_num, by rw [pr16]; norm_num, ?_⟩
    intro q hq _ hqsq hdvd
    have hN : (primorial (pr 16) * 17 - 1).Prime := by
      rw [pr16, prim53]
      have e : 32589158477190044730 * 17 - 1 = 0x1e0883227e7efc5fd9 := by norm_num
      rw [e]
      exact a166
    exact sieve_of_prime hN hq hqsq hdvd
  · refine ⟨13, by norm_num, by rw [pr17]; norm_num, ?_⟩
    intro q hq _ hqsq hdvd
    have hN : (primorial (pr 17) * 13 - 1).Prime := by
      rw [pr17, prim59]
      have e : 1922760350154212639070 * 13 - 1 = 0x54b0794f62d160211c5 := by norm_num
      rw [e]
      exact p13
    exact sieve_of_prime hN hq hqsq hdvd
  · refine ⟨11, by norm_num, by rw [pr18]; norm_num, ?_⟩
    intro q hq _ hqsq hdvd
    have hN : (primorial (pr 18) * 11 - 1).Prime := by
      rw [pr18, prim61]
      have e : 117288381359406970983270 * 11 - 1 = 0x111345ff504efbeb99561 := by norm_num
      rw [e]
      exact p16
    exact sieve_of_prime hN hq hqsq hdvd
  · refine ⟨25, by norm_num, by rw [pr19]; norm_num, ?_⟩
    intro q hq _ hqsq hdvd
    have hN : (primorial (pr 19) * 25 - 1).Prime := by
      rw [pr19, prim67]
      have e : 7858321551080267055879090 * 25 - 1 = 0xa2819b9f49640efdd7ac61 := by norm_num
      rw [e]
      exact alt3
    exact sieve_of_prime hN hq hqsq hdvd
  · refine ⟨7, by norm_num, by rw [pr20]; norm_num, ?_⟩
    intro q hq _ hqsq hdvd
    have hN : (primorial (pr 20) * 7 - 1).Prime := by
      rw [pr20, prim71]
      have e : 557940830126698960967415390 * 7 - 1 = 0xc9e9ff70cb3029aac25fc91 := by norm_num
      rw [e]
      exact alt10
    exact sieve_of_prime hN hq hqsq hdvd
