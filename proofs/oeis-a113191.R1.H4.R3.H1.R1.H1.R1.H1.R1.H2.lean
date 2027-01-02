import OMAReductions.R_oeis_a113191_R1_H4_R3_H1_R1_H1_R1_H1_R1

open OMA.S_oeis_a113191

/-!
For n in (75,150], m = n + 2k + 3 is above n with odd difference.  Modulo 720 the
Lucas sequence has periods dividing 720 for the moduli 8, 7, 19, 31, 61, 181,
241, 2521, 541, 2161, 8641 and 109441.  A finite check over n and m mod 720
shows that unless the Lucas difference is 2, 4 or 6 mod 8, for one of those
primes q the difference is not a cube modulo q, as certified by the Euler
criterion D^((q-1)/3) != 1.  Since a^3 is a cube, the equation fails.
-/

namespace Aux

open OMA.S_oeis_a113191 (lucas)

def listNth : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, k + 1 => listNth l k

def stateMod (q : ℕ) : ℕ → ℕ × ℕ
  | 0 => (2 % q, 1 % q)
  | n + 1 =>
      let s := stateMod q n
      (s.2, (s.1 + s.2) % q)

lemma stateMod_eq (q n : ℕ) :
    stateMod q n = (lucas n % q, lucas (n + 1) % q) := by
  induction n with
  | zero => simp [stateMod, lucas]
  | succ n ih =>
      simp only [stateMod, ih]
      rw [show n + 1 + 1 = n + 2 by omega]
      simp only [lucas]
      rw [← Nat.add_mod]

lemma stateMod_add_period {q p : ℕ}
    (hp : stateMod q p = (2 % q, 1 % q)) (n : ℕ) :
    stateMod q (n + p) = stateMod q n := by
  induction n with
  | zero => simpa [stateMod] using hp
  | succ n ih =>
      have h : n + 1 + p = (n + p) + 1 := by omega
      rw [h]
      simp only [stateMod, ih]

lemma lucas_period {q p : ℕ}
    (hp : stateMod q p = (2 % q, 1 % q)) (n : ℕ) :
    lucas (n + p) % q = lucas n % q := by
  have h := congrArg Prod.fst (stateMod_add_period hp n)
  simpa [stateMod_eq] using h

lemma lucas_mod_period {q p : ℕ}
    (hp : stateMod q p = (2 % q, 1 % q)) (hp0 : 0 < p) (n : ℕ) :
    lucas n % q = lucas (n % p) % q := by
  have hk : ∀ k : ℕ, lucas (n % p + k * p) % q = lucas (n % p) % q := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [show n % p + (k + 1) * p = (n % p + k * p) + p by ring]
        rw [lucas_period hp (n % p + k * p), ih]
  have hdecomp : n = n % p + (n / p) * p := by
    have h := Nat.mod_add_div n p
    rw [mul_comm p (n / p)] at h
    exact h.symm
  conv_lhs => rw [hdecomp]
  exact hk (n / p)

def powMod : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, e, m => a ^ e % m
  | f + 1, a, e, m =>
      if e = 0 then 1 % m
      else if e % 2 = 0 then powMod f (a * a % m) (e / 2) m
      else a * powMod f (a * a % m) (e / 2) m % m

lemma powMod_eq (f a e m : ℕ) : powMod f a e m = a ^ e % m := by
  induction f generalizing a e with
  | zero => rfl
  | succ f ih =>
      simp only [powMod]
      split_ifs with h0 h2
      · subst h0; simp
      · rw [ih, ← Nat.pow_mod, ← pow_two, ← pow_mul]
        congr 2
        omega
      · rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_two, ← pow_mul,
          ← pow_succ']
        congr 2
        omega

def isCubeTest (q d : ℕ) : Bool :=
  (d % q == 0) || (powMod 20 d ((q - 1) / 3) q == 1)

lemma noncube_of_test_false {q d a : ℕ} (hq : q.Prime) (hq3 : q % 3 = 1)
    (htest : isCubeTest q d = false)
    (hD : (d : ZMod q) = (a : ZMod q) ^ 3) : False := by
  unfold isCubeTest at htest
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at htest
  obtain ⟨hd0, hpow⟩ := htest
  have hq_gt1 : 1 < q := hq.one_lt
  have hdZ : (d : ZMod q) ≠ 0 := by
    intro hzero
    exact hd0 (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff d q).mp hzero))
  have haZ : (a : ZMod q) ≠ 0 := by
    intro ha0
    apply hdZ
    rw [hD, ha0]
    simp
  haveI : Fact q.Prime := ⟨hq⟩
  have hfermat : (a : ZMod q) ^ (q - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one haZ
  have hdpow : (d : ZMod q) ^ ((q - 1) / 3) = 1 := by
    rw [hD, ← pow_mul]
    have hexp : 3 * ((q - 1) / 3) = q - 1 := by omega
    rw [hexp, hfermat]
  have hmod_eq : d ^ ((q - 1) / 3) % q = 1 := by
    have hcast : ((d ^ ((q - 1) / 3) : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
      rw [Nat.cast_pow]
      simpa using hdpow
    have hmod := (ZMod.natCast_eq_natCast_iff' (d ^ ((q - 1) / 3)) 1 q).mp hcast
    simpa [Nat.mod_eq_of_lt hq_gt1] using hmod
  have hpow' : powMod 20 d ((q - 1) / 3) q = d ^ ((q - 1) / 3) % q := powMod_eq _ _ _ _
  rw [hpow'] at hpow
  exact hpow hmod_eq

lemma mod_sub_eq {q a b x y : ℕ} (hq : 0 < q) (ha : a < q) (hb : b < q)
    (hyx : y ≤ x) (hxe : x % q = a) (hye : y % q = b) :
    (a + q - b) % q = (x - y) % q := by
  have hb_le : b ≤ a + q := by omega
  have hcast : ((a + q - b : ℕ) : ZMod q) = ((x - y : ℕ) : ZMod q) := by
    rw [Nat.cast_sub hb_le, Nat.cast_add, ZMod.natCast_self, add_zero]
    rw [← hxe, ← hye, ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_sub hyx]
  exact (ZMod.natCast_eq_natCast_iff (a + q - b) (x - y) q).mp hcast

def lut8 : List ℕ := [
    2, 1, 3, 4, 7, 3, 2, 5, 7, 4, 3, 7,]
def lut7 : List ℕ := [
    2, 1, 3, 4, 0, 4, 4, 1, 5, 6, 4, 3, 0, 3, 3, 6,]
def lut19 : List ℕ := [
    2, 1, 3, 4, 7, 11, 18, 10, 9, 0, 9, 9, 18, 8, 7, 15,
    3, 18,]
def lut31 : List ℕ := [
    2, 1, 3, 4, 7, 11, 18, 29, 16, 14, 30, 13, 12, 25, 6, 0,
    6, 6, 12, 18, 30, 17, 16, 2, 18, 20, 7, 27, 3, 30,]
def lut61 : List ℕ := [
    2, 1, 3, 4, 7, 11, 18, 29, 47, 15, 1, 16, 17, 33, 50, 22,
    11, 33, 44, 16, 60, 15, 14, 29, 43, 11, 54, 4, 58, 1, 59, 60,
    58, 57, 54, 50, 43, 32, 14, 46, 60, 45, 44, 28, 11, 39, 50, 28,
    17, 45, 1, 46, 47, 32, 18, 50, 7, 57, 3, 60,]
def lut181 : List ℕ := [
    2, 1, 3, 4, 7, 11, 18, 29, 47, 76, 123, 18, 141, 159, 119, 97,
    35, 132, 167, 118, 104, 41, 145, 5, 150, 155, 124, 98, 41, 139, 180, 138,
    137, 94, 50, 144, 13, 157, 170, 146, 135, 100, 54, 154, 27, 0, 27, 27,
    54, 81, 135, 35, 170, 24, 13, 37, 50, 87, 137, 43, 180, 42, 41, 83,
    124, 26, 150, 176, 145, 140, 104, 63, 167, 49, 35, 84, 119, 22, 141, 163,
    123, 105, 47, 152, 18, 170, 7, 177, 3, 180,]
def lut241 : List ℕ := [
    2, 1, 3, 4, 7, 11, 18, 29, 47, 76, 123, 199, 81, 39, 120, 159,
    38, 197, 235, 191, 185, 135, 79, 214, 52, 25, 77, 102, 179, 40, 219, 18,
    237, 14, 10, 24, 34, 58, 92, 150, 1, 151, 152, 62, 214, 35, 8, 43,
    51, 94, 145, 239, 143, 141, 43, 184, 227, 170, 156, 85, 0, 85, 85, 170,
    14, 184, 198, 141, 98, 239, 96, 94, 190, 43, 233, 35, 27, 62, 89, 151,
    240, 150, 149, 58, 207, 24, 231, 14, 4, 18, 22, 40, 62, 102, 164, 25,
    189, 214, 162, 135, 56, 191, 6, 197, 203, 159, 121, 39, 160, 199, 118, 76,
    194, 29, 223, 11, 234, 4, 238, 1, 239, 240, 238, 237, 234, 230, 223, 212,
    194, 165, 118, 42, 160, 202, 121, 82, 203, 44, 6, 50, 56, 106, 162, 27,
    189, 216, 164, 139, 62, 201, 22, 223, 4, 227, 231, 217, 207, 183, 149, 91,
    240, 90, 89, 179, 27, 206, 233, 198, 190, 147, 96, 2, 98, 100, 198, 57,
    14, 71, 85, 156, 0, 156, 156, 71, 227, 57, 43, 100, 143, 2, 145, 147,
    51, 198, 8, 206, 214, 179, 152, 90, 1, 91, 92, 183, 34, 217, 10, 227,
    237, 223, 219, 201, 179, 139, 77, 216, 52, 27, 79, 106, 185, 50, 235, 44,
    38, 82, 120, 202, 81, 42, 123, 165, 47, 212, 18, 230, 7, 237, 3, 240,]
def lut2521 : List ℕ := [
    2, 1, 3, 4, 7, 11, 18, 29, 47, 76, 123, 199, 322, 521, 843, 1364,
    2207, 1050, 736, 1786, 1, 1787, 1788, 1054, 321, 1375, 1696, 550, 2246, 275, 0, 275,
    275, 550, 825, 1375, 2200, 1054, 733, 1787, 2520, 1786, 1785, 1050, 314, 1364, 1678, 521,
    2199, 199, 2398, 76, 2474, 29, 2503, 11, 2514, 4, 2518, 1, 2519, 2520, 2518, 2517,
    2514, 2510, 2503, 2492, 2474, 2445, 2398, 2322, 2199, 2000, 1678, 1157, 314, 1471, 1785, 735,
    2520, 734, 733, 1467, 2200, 1146, 825, 1971, 275, 2246, 0, 2246, 2246, 1971, 1696, 1146,
    321, 1467, 1788, 734, 1, 735, 736, 1471, 2207, 1157, 843, 2000, 322, 2322, 123, 2445,
    47, 2492, 18, 2510, 7, 2517, 3, 2520,]
def lut541 : List ℕ := [
    2, 1, 3, 4, 7, 11, 18, 29, 47, 76, 123, 199, 322, 521, 302, 282,
    43, 325, 368, 152, 520, 131, 110, 241, 351, 51, 402, 453, 314, 226, 540, 225,
    224, 449, 132, 40, 172, 212, 384, 55, 439, 494, 392, 345, 196, 0, 196, 196,
    392, 47, 439, 486, 384, 329, 172, 501, 132, 92, 224, 316, 540, 315, 314, 88,
    402, 490, 351, 300, 110, 410, 520, 389, 368, 216, 43, 259, 302, 20, 322, 342,
    123, 465, 47, 512, 18, 530, 7, 537, 3, 540,]
def lut2161 : List ℕ := [
    2, 1, 3, 4, 7, 11, 18, 29, 47, 76, 123, 199, 322, 521, 843, 1364,
    46, 1410, 1456, 705, 0, 705, 705, 1410, 2115, 1364, 1318, 521, 1839, 199, 2038, 76,
    2114, 29, 2143, 11, 2154, 4, 2158, 1, 2159, 2160, 2158, 2157, 2154, 2150, 2143, 2132,
    2114, 2085, 2038, 1962, 1839, 1640, 1318, 797, 2115, 751, 705, 1456, 0, 1456, 1456, 751,
    46, 797, 843, 1640, 322, 1962, 123, 2085, 47, 2132, 18, 2150, 7, 2157, 3, 2160,]
def lut8641 : List ℕ := [
    2, 1, 3, 4, 7, 11, 18, 29, 47, 76, 123, 199, 322, 521, 843, 1364,
    2207, 3571, 5778, 708, 6486, 7194, 5039, 3592, 8631, 3582, 3572, 7154, 2085, 598, 2683, 3281,
    5964, 604, 6568, 7172, 5099, 3630, 88, 3718, 3806, 7524, 2689, 1572, 4261, 5833, 1453, 7286,
    98, 7384, 7482, 6225, 5066, 2650, 7716, 1725, 800, 2525, 3325, 5850, 534, 6384, 6918, 4661,
    2938, 7599, 1896, 854, 2750, 3604, 6354, 1317, 7671, 347, 8018, 8365, 7742, 7466, 6567, 5392,
    3318, 69, 3387, 3456, 6843, 1658, 8501, 1518, 1378, 2896, 4274, 7170, 2803, 1332, 4135, 5467,
    961, 6428, 7389, 5176, 3924, 459, 4383, 4842, 584, 5426, 6010, 2795, 164, 2959, 3123, 6082,
    564, 6646, 7210, 5215, 3784, 358, 4142, 4500, 1, 4501, 4502, 362, 4864, 5226, 1449, 6675,
    8124, 6158, 5641, 3158, 158, 3316, 3474, 6790, 1623, 8413, 1395, 1167, 2562, 3729, 6291, 1379,
    7670, 408, 8078, 8486, 7923, 7768, 7050, 6177, 4586, 2122, 6708, 189, 6897, 7086, 5342, 3787,
    488, 4275, 4763, 397, 5160, 5557, 2076, 7633, 1068, 60, 1128, 1188, 2316, 3504, 5820, 683,
    6503, 7186, 5048, 3593, 0, 3593, 3593, 7186, 2138, 683, 2821, 3504, 6325, 1188, 7513, 60,
    7573, 7633, 6565, 5557, 3481, 397, 3878, 4275, 8153, 3787, 3299, 7086, 1744, 189, 1933, 2122,
    4055, 6177, 1591, 7768, 718, 8486, 563, 408, 971, 1379, 2350, 3729, 6079, 1167, 7246, 8413,
    7018, 6790, 5167, 3316, 8483, 3158, 3000, 6158, 517, 6675, 7192, 5226, 3777, 362, 4139, 4501,
    8640, 4500, 4499, 358, 4857, 5215, 1431, 6646, 8077, 6082, 5518, 2959, 8477, 2795, 2631, 5426,
    8057, 4842, 4258, 459, 4717, 5176, 1252, 6428, 7680, 5467, 4506, 1332, 5838, 7170, 4367, 2896,
    7263, 1518, 140, 1658, 1798, 3456, 5254, 69, 5323, 5392, 2074, 7466, 899, 8365, 623, 347,
    970, 1317, 2287, 3604, 5891, 854, 6745, 7599, 5703, 4661, 1723, 6384, 8107, 5850, 5316, 2525,
    7841, 1725, 925, 2650, 3575, 6225, 1159, 7384, 8543, 7286, 7188, 5833, 4380, 1572, 5952, 7524,
    4835, 3718, 8553, 3630, 3542, 7172, 2073, 604, 2677, 3281, 5958, 598, 6556, 7154, 5069, 3582,
    10, 3592, 3602, 7194, 2155, 708, 2863, 3571, 6434, 1364, 7798, 521, 8319, 199, 8518, 76,
    8594, 29, 8623, 11, 8634, 4, 8638, 1, 8639, 8640, 8638, 8637, 8634, 8630, 8623, 8612,
    8594, 8565, 8518, 8442, 8319, 8120, 7798, 7277, 6434, 5070, 2863, 7933, 2155, 1447, 3602, 5049,
    10, 5059, 5069, 1487, 6556, 8043, 5958, 5360, 2677, 8037, 2073, 1469, 3542, 5011, 8553, 4923,
    4835, 1117, 5952, 7069, 4380, 2808, 7188, 1355, 8543, 1257, 1159, 2416, 3575, 5991, 925, 6916,
    7841, 6116, 5316, 2791, 8107, 2257, 1723, 3980, 5703, 1042, 6745, 7787, 5891, 5037, 2287, 7324,
    970, 8294, 623, 276, 899, 1175, 2074, 3249, 5323, 8572, 5254, 5185, 1798, 6983, 140, 7123,
    7263, 5745, 4367, 1471, 5838, 7309, 4506, 3174, 7680, 2213, 1252, 3465, 4717, 8182, 4258, 3799,
    8057, 3215, 2631, 5846, 8477, 5682, 5518, 2559, 8077, 1995, 1431, 3426, 4857, 8283, 4499, 4141,
    8640, 4140, 4139, 8279, 3777, 3415, 7192, 1966, 517, 2483, 3000, 5483, 8483, 5325, 5167, 1851,
    7018, 228, 7246, 7474, 6079, 4912, 2350, 7262, 971, 8233, 563, 155, 718, 873, 1591, 2464,
    4055, 6519, 1933, 8452, 1744, 1555, 3299, 4854, 8153, 4366, 3878, 8244, 3481, 3084, 6565, 1008,
    7573, 8581, 7513, 7453, 6325, 5137, 2821, 7958, 2138, 1455, 3593, 5048, 0, 5048, 5048, 1455,
    6503, 7958, 5820, 5137, 2316, 7453, 1128, 8581, 1068, 1008, 2076, 3084, 5160, 8244, 4763, 4366,
    488, 4854, 5342, 1555, 6897, 8452, 6708, 6519, 4586, 2464, 7050, 873, 7923, 155, 8078, 8233,
    7670, 7262, 6291, 4912, 2562, 7474, 1395, 228, 1623, 1851, 3474, 5325, 158, 5483, 5641, 2483,
    8124, 1966, 1449, 3415, 4864, 8279, 4502, 4140, 1, 4141, 4142, 8283, 3784, 3426, 7210, 1995,
    564, 2559, 3123, 5682, 164, 5846, 6010, 3215, 584, 3799, 4383, 8182, 3924, 3465, 7389, 2213,
    961, 3174, 4135, 7309, 2803, 1471, 4274, 5745, 1378, 7123, 8501, 6983, 6843, 5185, 3387, 8572,
    3318, 3249, 6567, 1175, 7742, 276, 8018, 8294, 7671, 7324, 6354, 5037, 2750, 7787, 1896, 1042,
    2938, 3980, 6918, 2257, 534, 2791, 3325, 6116, 800, 6916, 7716, 5991, 5066, 2416, 7482, 1257,
    98, 1355, 1453, 2808, 4261, 7069, 2689, 1117, 3806, 4923, 88, 5011, 5099, 1469, 6568, 8037,
    5964, 5360, 2683, 8043, 2085, 1487, 3572, 5059, 8631, 5049, 5039, 1447, 6486, 7933, 5778, 5070,
    2207, 7277, 843, 8120, 322, 8442, 123, 8565, 47, 8612, 18, 8630, 7, 8637, 3, 8640,]
def lut109441 : List ℕ := [
    2, 1, 3, 4, 7, 11, 18, 29, 47, 76, 123, 199, 322, 521, 843, 1364,
    2207, 3571, 5778, 9349, 15127, 24476, 39603, 64079, 103682, 58320, 52561, 1440, 54001, 55441, 1, 55442,
    55443, 1444, 56887, 58331, 5777, 64108, 69885, 24552, 94437, 9548, 103985, 4092, 108077, 2728, 1364, 4092,
    5456, 9548, 15004, 24552, 39556, 64108, 103664, 58331, 52554, 1444, 53998, 55442, 109440, 55441, 55440, 1440,
    56880, 58320, 5759, 64079, 69838, 24476, 94314, 9349, 103663, 3571, 107234, 1364, 108598, 521, 109119, 199,
    109318, 76, 109394, 29, 109423, 11, 109434, 4, 109438, 1, 109439, 109440, 109438, 109437, 109434, 109430,
    109423, 109412, 109394, 109365, 109318, 109242, 109119, 108920, 108598, 108077, 107234, 105870, 103663, 100092, 94314, 84965,
    69838, 45362, 5759, 51121, 56880, 108001, 55440, 54000, 109440, 53999, 53998, 107997, 52554, 51110, 103664, 45333,
    39556, 84889, 15004, 99893, 5456, 105349, 1364, 106713, 108077, 105349, 103985, 99893, 94437, 84889, 69885, 45333,
    5777, 51110, 56887, 107997, 55443, 53999, 1, 54000, 54001, 108001, 52561, 51121, 103682, 45362, 39603, 84965,
    15127, 100092, 5778, 105870, 2207, 108077, 843, 108920, 322, 109242, 123, 109365, 47, 109412, 18, 109430,
    7, 109437, 3, 109440,]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma lut8_period : stateMod 8 12 = (2 % 8, 1 % 8) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma lut8_ok : ∀ i : Fin 12,
    listNth lut8 i.val = (stateMod 8 i.val).1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma lut7_period : stateMod 7 16 = (2 % 7, 1 % 7) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma lut7_ok : ∀ i : Fin 16,
    listNth lut7 i.val = (stateMod 7 i.val).1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma lut19_period : stateMod 19 18 = (2 % 19, 1 % 19) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma lut19_ok : ∀ i : Fin 18,
    listNth lut19 i.val = (stateMod 19 i.val).1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma lut31_period : stateMod 31 30 = (2 % 31, 1 % 31) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma lut31_ok : ∀ i : Fin 30,
    listNth lut31 i.val = (stateMod 31 i.val).1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma lut61_period : stateMod 61 60 = (2 % 61, 1 % 61) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma lut61_ok : ∀ i : Fin 60,
    listNth lut61 i.val = (stateMod 61 i.val).1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma lut181_period : stateMod 181 90 = (2 % 181, 1 % 181) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma lut181_ok : ∀ i : Fin 90,
    listNth lut181 i.val = (stateMod 181 i.val).1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma lut241_period : stateMod 241 240 = (2 % 241, 1 % 241) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma lut241_ok : ∀ i : Fin 240,
    listNth lut241 i.val = (stateMod 241 i.val).1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma lut2521_period : stateMod 2521 120 = (2 % 2521, 1 % 2521) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma lut2521_ok : ∀ i : Fin 120,
    listNth lut2521 i.val = (stateMod 2521 i.val).1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma lut541_period : stateMod 541 90 = (2 % 541, 1 % 541) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma lut541_ok : ∀ i : Fin 90,
    listNth lut541 i.val = (stateMod 541 i.val).1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma lut2161_period : stateMod 2161 80 = (2 % 2161, 1 % 2161) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma lut2161_ok : ∀ i : Fin 80,
    listNth lut2161 i.val = (stateMod 2161 i.val).1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma lut8641_period : stateMod 8641 720 = (2 % 8641, 1 % 8641) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma lut8641_ok : ∀ i : Fin 720,
    listNth lut8641 i.val = (stateMod 8641 i.val).1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma lut109441_period : stateMod 109441 180 = (2 % 109441, 1 % 109441) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma lut109441_ok : ∀ i : Fin 180,
    listNth lut109441 i.val = (stateMod 109441 i.val).1 := by decide +kernel

lemma lut8_eval (n : ℕ) :
    lucas n % 8 = listNth lut8 (n % 12) := by
  have hp0 : 0 < 12 := by decide +kernel
  have hper : stateMod 8 12 = (2 % 8, 1 % 8) := lut8_period
  have h1 := lucas_mod_period hper hp0 n
  have h2 : (stateMod 8 (n % 12)).1 = lucas (n % 12) % 8 := by
    rw [stateMod_eq]
  rw [h1, ← h2]
  exact (lut8_ok ⟨n % 12, Nat.mod_lt n hp0⟩).symm
lemma lut7_eval (n : ℕ) :
    lucas n % 7 = listNth lut7 (n % 16) := by
  have hp0 : 0 < 16 := by decide +kernel
  have hper : stateMod 7 16 = (2 % 7, 1 % 7) := lut7_period
  have h1 := lucas_mod_period hper hp0 n
  have h2 : (stateMod 7 (n % 16)).1 = lucas (n % 16) % 7 := by
    rw [stateMod_eq]
  rw [h1, ← h2]
  exact (lut7_ok ⟨n % 16, Nat.mod_lt n hp0⟩).symm
lemma lut19_eval (n : ℕ) :
    lucas n % 19 = listNth lut19 (n % 18) := by
  have hp0 : 0 < 18 := by decide +kernel
  have hper : stateMod 19 18 = (2 % 19, 1 % 19) := lut19_period
  have h1 := lucas_mod_period hper hp0 n
  have h2 : (stateMod 19 (n % 18)).1 = lucas (n % 18) % 19 := by
    rw [stateMod_eq]
  rw [h1, ← h2]
  exact (lut19_ok ⟨n % 18, Nat.mod_lt n hp0⟩).symm
lemma lut31_eval (n : ℕ) :
    lucas n % 31 = listNth lut31 (n % 30) := by
  have hp0 : 0 < 30 := by decide +kernel
  have hper : stateMod 31 30 = (2 % 31, 1 % 31) := lut31_period
  have h1 := lucas_mod_period hper hp0 n
  have h2 : (stateMod 31 (n % 30)).1 = lucas (n % 30) % 31 := by
    rw [stateMod_eq]
  rw [h1, ← h2]
  exact (lut31_ok ⟨n % 30, Nat.mod_lt n hp0⟩).symm
lemma lut61_eval (n : ℕ) :
    lucas n % 61 = listNth lut61 (n % 60) := by
  have hp0 : 0 < 60 := by decide +kernel
  have hper : stateMod 61 60 = (2 % 61, 1 % 61) := lut61_period
  have h1 := lucas_mod_period hper hp0 n
  have h2 : (stateMod 61 (n % 60)).1 = lucas (n % 60) % 61 := by
    rw [stateMod_eq]
  rw [h1, ← h2]
  exact (lut61_ok ⟨n % 60, Nat.mod_lt n hp0⟩).symm
lemma lut181_eval (n : ℕ) :
    lucas n % 181 = listNth lut181 (n % 90) := by
  have hp0 : 0 < 90 := by decide +kernel
  have hper : stateMod 181 90 = (2 % 181, 1 % 181) := lut181_period
  have h1 := lucas_mod_period hper hp0 n
  have h2 : (stateMod 181 (n % 90)).1 = lucas (n % 90) % 181 := by
    rw [stateMod_eq]
  rw [h1, ← h2]
  exact (lut181_ok ⟨n % 90, Nat.mod_lt n hp0⟩).symm
lemma lut241_eval (n : ℕ) :
    lucas n % 241 = listNth lut241 (n % 240) := by
  have hp0 : 0 < 240 := by decide +kernel
  have hper : stateMod 241 240 = (2 % 241, 1 % 241) := lut241_period
  have h1 := lucas_mod_period hper hp0 n
  have h2 : (stateMod 241 (n % 240)).1 = lucas (n % 240) % 241 := by
    rw [stateMod_eq]
  rw [h1, ← h2]
  exact (lut241_ok ⟨n % 240, Nat.mod_lt n hp0⟩).symm
lemma lut2521_eval (n : ℕ) :
    lucas n % 2521 = listNth lut2521 (n % 120) := by
  have hp0 : 0 < 120 := by decide +kernel
  have hper : stateMod 2521 120 = (2 % 2521, 1 % 2521) := lut2521_period
  have h1 := lucas_mod_period hper hp0 n
  have h2 : (stateMod 2521 (n % 120)).1 = lucas (n % 120) % 2521 := by
    rw [stateMod_eq]
  rw [h1, ← h2]
  exact (lut2521_ok ⟨n % 120, Nat.mod_lt n hp0⟩).symm
lemma lut541_eval (n : ℕ) :
    lucas n % 541 = listNth lut541 (n % 90) := by
  have hp0 : 0 < 90 := by decide +kernel
  have hper : stateMod 541 90 = (2 % 541, 1 % 541) := lut541_period
  have h1 := lucas_mod_period hper hp0 n
  have h2 : (stateMod 541 (n % 90)).1 = lucas (n % 90) % 541 := by
    rw [stateMod_eq]
  rw [h1, ← h2]
  exact (lut541_ok ⟨n % 90, Nat.mod_lt n hp0⟩).symm
lemma lut2161_eval (n : ℕ) :
    lucas n % 2161 = listNth lut2161 (n % 80) := by
  have hp0 : 0 < 80 := by decide +kernel
  have hper : stateMod 2161 80 = (2 % 2161, 1 % 2161) := lut2161_period
  have h1 := lucas_mod_period hper hp0 n
  have h2 : (stateMod 2161 (n % 80)).1 = lucas (n % 80) % 2161 := by
    rw [stateMod_eq]
  rw [h1, ← h2]
  exact (lut2161_ok ⟨n % 80, Nat.mod_lt n hp0⟩).symm
lemma lut8641_eval (n : ℕ) :
    lucas n % 8641 = listNth lut8641 (n % 720) := by
  have hp0 : 0 < 720 := by decide +kernel
  have hper : stateMod 8641 720 = (2 % 8641, 1 % 8641) := lut8641_period
  have h1 := lucas_mod_period hper hp0 n
  have h2 : (stateMod 8641 (n % 720)).1 = lucas (n % 720) % 8641 := by
    rw [stateMod_eq]
  rw [h1, ← h2]
  exact (lut8641_ok ⟨n % 720, Nat.mod_lt n hp0⟩).symm
lemma lut109441_eval (n : ℕ) :
    lucas n % 109441 = listNth lut109441 (n % 180) := by
  have hp0 : 0 < 180 := by decide +kernel
  have hper : stateMod 109441 180 = (2 % 109441, 1 % 109441) := lut109441_period
  have h1 := lucas_mod_period hper hp0 n
  have h2 : (stateMod 109441 (n % 180)).1 = lucas (n % 180) % 109441 := by
    rw [stateMod_eq]
  rw [h1, ← h2]
  exact (lut109441_ok ⟨n % 180, Nat.mod_lt n hp0⟩).symm

def tableEval (q p : ℕ) (tbl : List ℕ)
    (hper : stateMod q p = (2 % q, 1 % q)) (hp0 : 0 < p)
    (htab : ∀ i : Fin p, listNth tbl i.val = (stateMod q i.val).1) (x : ℕ) :
    lucas x % q = listNth tbl (x % p) := by
  have h1 := lucas_mod_period hper hp0 x
  have h2 : (stateMod q (x % p)).1 = lucas (x % p) % q := by
    rw [stateMod_eq]
  rw [h1, ← h2]
  exact (htab ⟨x % p, Nat.mod_lt x hp0⟩).symm

def diffMod (q p : ℕ) (tbl : List ℕ) (n r : ℕ) : ℕ :=
  (listNth tbl (r % p) + q - listNth tbl (n % p)) % q

def elimAt (q p : ℕ) (tbl : List ℕ) (n r : ℕ) : Bool :=
  !isCubeTest q (diffMod q p tbl n r)

def bad8 (n r : ℕ) : Bool :=
  let d := diffMod 8 12 lut8 n r
  d == 2 || d == 4 || d == 6

def pairOK (n r : ℕ) : Bool :=
  ((r + n) % 2 == 0) || bad8 n r ||
  elimAt 7 16 lut7 n r ||
  elimAt 19 18 lut19 n r ||
  elimAt 31 30 lut31 n r ||
  elimAt 61 60 lut61 n r ||
  elimAt 181 90 lut181 n r ||
  elimAt 241 240 lut241 n r ||
  elimAt 2521 120 lut2521 n r ||
  elimAt 541 90 lut541 n r ||
  elimAt 2161 80 lut2161 n r ||
  elimAt 8641 720 lut8641 n r ||
  elimAt 109441 180 lut109441 n r

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma checkChunk0 :
    ((List.range' 76 15).all fun n => (List.range' 0 720).all fun r => pairOK n r) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma checkChunk1 :
    ((List.range' 91 15).all fun n => (List.range' 0 720).all fun r => pairOK n r) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma checkChunk2 :
    ((List.range' 106 15).all fun n => (List.range' 0 720).all fun r => pairOK n r) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma checkChunk3 :
    ((List.range' 121 15).all fun n => (List.range' 0 720).all fun r => pairOK n r) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma checkChunk4 :
    ((List.range' 136 15).all fun n => (List.range' 0 720).all fun r => pairOK n r) = true := by
  decide +kernel

lemma elim_contra {q p : ℕ} {tbl : List ℕ}
    (hq : q.Prime) (hq3 : q % 3 = 1) (hp0 : 0 < p) (hp720 : p ∣ 720)
    (hper : stateMod q p = (2 % q, 1 % q))
    (htab : ∀ i : Fin p, listNth tbl i.val = (stateMod q i.val).1)
    {n m a r : ℕ} (hmr : r = m % 720) (heq : lucas m = lucas n + a ^ 3)
    (helim : elimAt q p tbl n r = true) : False := by
  have hqpos : 0 < q := hq.pos
  have hx : lucas m % q = listNth tbl (r % p) := by
    rw [tableEval q p tbl hper hp0 htab m]
    congr 1
    rw [hmr]
    exact (Nat.mod_mod_of_dvd m hp720).symm
  have hy : lucas n % q = listNth tbl (n % p) :=
    tableEval q p tbl hper hp0 htab n
  have hsub : lucas m - lucas n = a ^ 3 := by omega
  have hmodEq : diffMod q p tbl n r = (lucas m - lucas n) % q := by
    unfold diffMod
    rw [← hx, ← hy]
    exact mod_sub_eq hqpos (Nat.mod_lt _ hqpos) (Nat.mod_lt _ hqpos) (by omega) rfl rfl
  have hD : (diffMod q p tbl n r : ZMod q) = (a : ZMod q) ^ 3 := by
    rw [hmodEq, hsub, ZMod.natCast_mod, Nat.cast_pow]
  have htest : isCubeTest q (diffMod q p tbl n r) = false := by
    unfold elimAt at helim
    simpa using helim
  exact noncube_of_test_false hq hq3 htest hD

end Aux

open Aux

theorem OMA.solution :
    OMA.R_oeis_a113191_R1_H4_R3_H1_R1_H1_R1_H1_R1.H2 := by
  intro n k a p hlo hhi hp hp3 hns h27 hkpos hmgt h2 h4 h6 heq
  subst p
  let m := n + (2 * k + 3)
  let r := m % 720
  have hmr : r = m % 720 := rfl
  have heq' : lucas m = lucas n + a ^ 3 := heq
  have hrm : r ∈ List.range' 0 720 := by
    rw [List.mem_range']
    exact ⟨r, Nat.mod_lt m (by decide), by omega⟩
  have houter : ((List.range' 0 720).all fun r' => Aux.pairOK n r') = true := by
    have hchunk : ∀ (start : ℕ), ((List.range' start 15).all
        fun n' => (List.range' 0 720).all fun r' => Aux.pairOK n' r') = true →
        start ≤ n → n < start + 15 → ((List.range' 0 720).all fun r' => Aux.pairOK n r') = true := by
      intro start hst h1 h2
      have hm : n ∈ List.range' start 15 := by
        rw [List.mem_range']
        exact ⟨n - start, by omega, by omega⟩
      exact List.all_eq_true.mpr (List.all_eq_true.mp (List.all_eq_true.mp hst n hm))
    by_cases h1 : n < 91
    · exact hchunk 76 Aux.checkChunk0 (by omega) (by omega)
    · by_cases h2 : n < 106
      · exact hchunk 91 Aux.checkChunk1 (by omega) (by omega)
      · by_cases h3 : n < 121
        · exact hchunk 106 Aux.checkChunk2 (by omega) (by omega)
        · by_cases h4 : n < 136
          · exact hchunk 121 Aux.checkChunk3 (by omega) (by omega)
          · exact hchunk 136 Aux.checkChunk4 (by omega) (by omega)
  have hpair : Aux.pairOK n r = true := List.all_eq_true.mp houter r hrm
  have hr2 : r % 2 = (n + 1) % 2 := by
    have h1 : r % 2 = m % 2 := by
      rw [hmr]
      exact Nat.mod_mod_of_dvd m (by norm_num : 2 ∣ 720)
    have h2' : m % 2 = (n + 1) % 2 := by omega
    omega
  have hparne : (r + n) % 2 ≠ 0 := by
    have hadd := Nat.add_mod r n 2
    rw [hadd, hr2]
    have hn2 : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
    rcases hn2 with h | h <;> omega
  have hmr12 : r % 12 = m % 12 := by
    rw [hmr]
    exact Nat.mod_mod_of_dvd m (by norm_num : 12 ∣ 720)
  have hx8 : lucas m % 8 = Aux.listNth Aux.lut8 (r % 12) := by
    rw [Aux.lut8_eval m, hmr12]
  have hy8 : lucas n % 8 = Aux.listNth Aux.lut8 (n % 12) := Aux.lut8_eval n
  have hsub8 : lucas m - lucas n = a ^ 3 := by omega
  have hd8 : Aux.diffMod 8 12 Aux.lut8 n r = (lucas m - lucas n) % 8 := by
    unfold Aux.diffMod
    rw [← hx8, ← hy8]
    exact Aux.mod_sub_eq (by decide) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (by omega) rfl rfl
  have hsub8' : lucas (n + (2 * k + 3)) - lucas n = a ^ 3 := by simpa [m] using hsub8
  have hbad8 : Aux.bad8 n r = false := by
    unfold Aux.bad8
    rw [hd8, hsub8]
    have h2' : a ^ 3 % 8 ≠ 2 := by simpa [hsub8'] using h2
    have h4' : a ^ 3 % 8 ≠ 4 := by simpa [hsub8'] using h4
    have h6' : a ^ 3 % 8 ≠ 6 := by simpa [hsub8'] using h6
    simp [h2', h4', h6']
  have hskip1 : ((r + n) % 2 == 0) = false := by simp [hparne]
  simp only [Aux.pairOK, hskip1, hbad8, Bool.false_or, Bool.or_eq_true] at hpair
  rcases hpair with ((((((((((hel0 | hel1) | hel2) | hel3) | hel4) | hel5) | hel6) | hel7) | hel8) | hel9) | hel10)
  · exact elim_contra (q := 7) (p := 16) (tbl := lut7)
      (n := n) (m := m) (a := a) (r := r)
      (by norm_num) (by norm_num) (by decide) (by norm_num)
      lut7_period lut7_ok hmr heq' hel0
  · exact elim_contra (q := 19) (p := 18) (tbl := lut19)
      (n := n) (m := m) (a := a) (r := r)
      (by norm_num) (by norm_num) (by decide) (by norm_num)
      lut19_period lut19_ok hmr heq' hel1
  · exact elim_contra (q := 31) (p := 30) (tbl := lut31)
      (n := n) (m := m) (a := a) (r := r)
      (by norm_num) (by norm_num) (by decide) (by norm_num)
      lut31_period lut31_ok hmr heq' hel2
  · exact elim_contra (q := 61) (p := 60) (tbl := lut61)
      (n := n) (m := m) (a := a) (r := r)
      (by norm_num) (by norm_num) (by decide) (by norm_num)
      lut61_period lut61_ok hmr heq' hel3
  · exact elim_contra (q := 181) (p := 90) (tbl := lut181)
      (n := n) (m := m) (a := a) (r := r)
      (by norm_num) (by norm_num) (by decide) (by norm_num)
      lut181_period lut181_ok hmr heq' hel4
  · exact elim_contra (q := 241) (p := 240) (tbl := lut241)
      (n := n) (m := m) (a := a) (r := r)
      (by norm_num) (by norm_num) (by decide) (by norm_num)
      lut241_period lut241_ok hmr heq' hel5
  · exact elim_contra (q := 2521) (p := 120) (tbl := lut2521)
      (n := n) (m := m) (a := a) (r := r)
      (by norm_num) (by norm_num) (by decide) (by norm_num)
      lut2521_period lut2521_ok hmr heq' hel6
  · exact elim_contra (q := 541) (p := 90) (tbl := lut541)
      (n := n) (m := m) (a := a) (r := r)
      (by norm_num) (by norm_num) (by decide) (by norm_num)
      lut541_period lut541_ok hmr heq' hel7
  · exact elim_contra (q := 2161) (p := 80) (tbl := lut2161)
      (n := n) (m := m) (a := a) (r := r)
      (by norm_num) (by norm_num) (by decide) (by norm_num)
      lut2161_period lut2161_ok hmr heq' hel8
  · exact elim_contra (q := 8641) (p := 720) (tbl := lut8641)
      (n := n) (m := m) (a := a) (r := r)
      (by norm_num) (by norm_num) (by decide) (by norm_num)
      lut8641_period lut8641_ok hmr heq' hel9
  · exact elim_contra (q := 109441) (p := 180) (tbl := lut109441)
      (n := n) (m := m) (a := a) (r := r)
      (by norm_num) (by norm_num) (by decide) (by norm_num)
      lut109441_period lut109441_ok hmr heq' hel10
