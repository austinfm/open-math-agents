import OMAReductions.R_oeis_a247834_R2_H1_R1_H2_R1_H2_R1_H2_R1

/-!
Idea: for each prime p in (1200, 2400] the table gives the next prime q_p and a prime r_p with
p^3 < r_p^2 <= p^2 * q_p. The hypothesis forces q = q_p (q is a prime above p and nothing between p and
q_p is prime); then sqrt(p^3) < r_p <= sqrt(p^2 q), so primeCounting strictly increases. All facts on the
161 table rows are checked by the kernel with a trial-division boolean for primality, not by Nat.Prime.
-/

namespace Aux

def table : List (ℕ × ℕ × ℕ) := [
  (1201, 1213, 41627),
  (1213, 1217, 42257),
  (1217, 1223, 42457),
  (1223, 1229, 42773),
  (1229, 1231, 43093),
  (1231, 1237, 43201),
  (1237, 1249, 43517),
  (1249, 1259, 44159),
  (1259, 1277, 44683),
  (1277, 1279, 45641),
  (1279, 1283, 45751),
  (1283, 1289, 45959),
  (1289, 1291, 46279),
  (1291, 1297, 46399),
  (1297, 1301, 46723),
  (1301, 1303, 46933),
  (1303, 1307, 47041),
  (1307, 1319, 47269),
  (1319, 1321, 47911),
  (1321, 1327, 48017),
  (1327, 1361, 48341),
  (1361, 1367, 50221),
  (1367, 1373, 50543),
  (1373, 1381, 50891),
  (1381, 1399, 51329),
  (1399, 1409, 52361),
  (1409, 1423, 52901),
  (1423, 1427, 53681),
  (1427, 1429, 53917),
  (1429, 1433, 54037),
  (1433, 1439, 54251),
  (1439, 1447, 54601),
  (1447, 1451, 55049),
  (1451, 1453, 55291),
  (1453, 1459, 55399),
  (1459, 1471, 55733),
  (1471, 1481, 56431),
  (1481, 1483, 56999),
  (1483, 1487, 57119),
  (1487, 1489, 57347),
  (1489, 1493, 57457),
  (1493, 1499, 57689),
  (1499, 1511, 58043),
  (1511, 1523, 58741),
  (1523, 1531, 59441),
  (1531, 1543, 59921),
  (1543, 1549, 60611),
  (1549, 1553, 61001),
  (1553, 1559, 61211),
  (1559, 1567, 61559),
  (1567, 1571, 62039),
  (1571, 1579, 62273),
  (1579, 1583, 62753),
  (1583, 1597, 62983),
  (1597, 1601, 63823),
  (1601, 1607, 64063),
  (1607, 1609, 64433),
  (1609, 1613, 64553),
  (1613, 1619, 64783),
  (1619, 1621, 65147),
  (1621, 1627, 65267),
  (1627, 1637, 65629),
  (1637, 1657, 66239),
  (1657, 1663, 67453),
  (1663, 1667, 67819),
  (1667, 1669, 68071),
  (1669, 1693, 68207),
  (1693, 1697, 69661),
  (1697, 1699, 69911),
  (1699, 1709, 70039),
  (1709, 1721, 70657),
  (1721, 1723, 71399),
  (1723, 1733, 71527),
  (1733, 1741, 72161),
  (1741, 1747, 72647),
  (1747, 1753, 73037),
  (1753, 1759, 73417),
  (1759, 1777, 73783),
  (1777, 1783, 74923),
  (1783, 1787, 75289),
  (1787, 1789, 75553),
  (1789, 1801, 75679),
  (1801, 1811, 76441),
  (1811, 1823, 77069),
  (1823, 1831, 77839),
  (1831, 1847, 78367),
  (1847, 1861, 79379),
  (1861, 1867, 80287),
  (1867, 1871, 80671),
  (1871, 1873, 80933),
  (1873, 1877, 81071),
  (1877, 1879, 81331),
  (1879, 1889, 81457),
  (1889, 1901, 82129),
  (1901, 1907, 82889),
  (1907, 1913, 83299),
  (1913, 1931, 83689),
  (1931, 1933, 84857),
  (1933, 1949, 84991),
  (1949, 1951, 86069),
  (1951, 1973, 86179),
  (1973, 1979, 87641),
  (1979, 1987, 88069),
  (1987, 1993, 88589),
  (1993, 1997, 88993),
  (1997, 1999, 89261),
  (1999, 2003, 89381),
  (2003, 2011, 89653),
  (2011, 2017, 90187),
  (2017, 2027, 90599),
  (2027, 2029, 91283),
  (2029, 2039, 91397),
  (2039, 2053, 92077),
  (2053, 2063, 93047),
  (2063, 2069, 93703),
  (2069, 2081, 94117),
  (2081, 2083, 94933),
  (2083, 2087, 95071),
  (2087, 2089, 95369),
  (2089, 2099, 95479),
  (2099, 2111, 96167),
  (2111, 2113, 96997),
  (2113, 2129, 97151),
  (2129, 2131, 98251),
  (2131, 2137, 98377),
  (2137, 2141, 98801),
  (2141, 2143, 99079),
  (2143, 2153, 99223),
  (2153, 2161, 99901),
  (2161, 2179, 100459),
  (2179, 2203, 101719),
  (2203, 2207, 103409),
  (2207, 2213, 103687),
  (2213, 2221, 104107),
  (2221, 2237, 104677),
  (2237, 2239, 105817),
  (2239, 2243, 105953),
  (2243, 2251, 106243),
  (2251, 2267, 106801),
  (2267, 2269, 107941),
  (2269, 2273, 108089),
  (2273, 2281, 108377),
  (2281, 2287, 108943),
  (2287, 2293, 109379),
  (2293, 2297, 109807),
  (2297, 2309, 110119),
  (2309, 2311, 110969),
  (2311, 2333, 111103),
  (2333, 2339, 112687),
  (2339, 2341, 113123),
  (2341, 2347, 113279),
  (2347, 2351, 113717),
  (2351, 2357, 114001),
  (2357, 2371, 114451),
  (2371, 2377, 115459),
  (2377, 2381, 115891),
  (2381, 2383, 116189),
  (2383, 2389, 116329),
  (2389, 2393, 116789),
  (2393, 2399, 117071),
  (2399, 2411, 117503)]

def pList : List ℕ := table.map (fun t => t.1)

def allDiv (n : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => Nat.blt 0 (n % (k + 2)) && allDiv n k

def hasDiv (n : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 => Nat.beq (n % (k + 2)) 0 || hasDiv n k

lemma allDiv_eq_true_iff (n : ℕ) : ∀ B : ℕ,
    allDiv n B = true ↔ ∀ d, 2 ≤ d → d ≤ B + 1 → n % d ≠ 0
  | 0 => by
      simp only [allDiv]
      exact ⟨fun _ d hd2 hdB => by omega, fun _ => trivial⟩
  | k + 1 => by
      rw [allDiv]
      simp only [Bool.and_eq_true, Nat.blt_eq]
      constructor
      · rintro ⟨h1, h2⟩ d hd2 hdB
        rw [allDiv_eq_true_iff n k] at h2
        rcases Nat.lt_or_ge d (k + 2) with hlt | hge
        · exact h2 d hd2 (by omega)
        · have hdk : d = k + 2 := by omega
          subst hdk
          omega
      · intro h
        refine ⟨?_, ?_⟩
        · have := h (k + 2) (by omega) (by omega)
          omega
        · rw [allDiv_eq_true_iff n k]
          intro d hd2 hdB
          exact h d hd2 (by omega)

lemma hasDiv_spec {n : ℕ} : ∀ {B : ℕ}, hasDiv n B = true → ∃ d, 2 ≤ d ∧ d ≤ B + 1 ∧ d ∣ n
  | 0, h => by simp [hasDiv] at h
  | k + 1, h => by
      cases hb : Nat.beq (n % (k + 2)) 0 with
      | true =>
          refine ⟨k + 2, by omega, by omega, ?_⟩
          exact Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp hb)
      | false =>
          have h2 : hasDiv n k = true := by
            simp only [hasDiv, hb, Bool.false_or] at h
            exact h
          obtain ⟨d, hd1, hd2, hd3⟩ := hasDiv_spec h2
          exact ⟨d, hd1, by omega, hd3⟩

def primeB (B n : ℕ) : Bool := Nat.ble 2 n && allDiv n B

lemma exists_small_factor {n : ℕ} (h2 : 2 ≤ n) (hp : ¬ n.Prime) :
    ∃ d, 2 ≤ d ∧ d * d ≤ n ∧ d ∣ n := by
  have hpos : 0 < n := by omega
  have hn1 : n ≠ 1 := by omega
  have hdvd : Nat.minFac n ∣ n := Nat.minFac_dvd n
  have hpr : (Nat.minFac n).Prime := Nat.minFac_prime hn1
  have h2d : 2 ≤ Nat.minFac n := hpr.two_le
  refine ⟨Nat.minFac n, h2d, ?_, hdvd⟩
  have hle : Nat.minFac n ≤ n / Nat.minFac n := Nat.minFac_le_div hpos hp
  have hmul : Nat.minFac n * (n / Nat.minFac n) = n := Nat.mul_div_cancel' hdvd
  calc Nat.minFac n * Nat.minFac n ≤ Nat.minFac n * (n / Nat.minFac n) :=
        Nat.mul_le_mul_left _ hle
    _ = n := hmul

lemma primeB_spec {B n : ℕ} (h : primeB B n = true) (hlt : n < (B + 2) ^ 2) : n.Prime := by
  simp only [primeB, Bool.and_eq_true, Nat.ble_eq] at h
  by_contra hnp
  obtain ⟨d, hd2, hdsq, hdvd⟩ := exists_small_factor h.1 hnp
  have hdle : d ≤ B + 1 := by
    have hdlt : d < B + 2 := by nlinarith
    omega
  rw [allDiv_eq_true_iff] at h
  exact h.2 d hd2 hdle (Nat.mod_eq_zero_of_dvd hdvd)

lemma primeB_of_prime {B n : ℕ} (hp : n.Prime) (hgt : B + 1 < n) : primeB B n = true := by
  rw [primeB]
  simp only [Bool.and_eq_true, Nat.ble_eq, allDiv_eq_true_iff]
  refine ⟨hp.two_le, fun d hd2 hdB hmod => ?_⟩
  have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
  rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h1
  · omega
  · omega

lemma not_prime_of_hasDiv {n B : ℕ} (h : hasDiv n B = true) (hn : B + 1 < n) : ¬ n.Prime := by
  obtain ⟨d, hd2, hdB, hdvd⟩ := hasDiv_spec h
  exact Nat.not_prime_of_dvd_of_lt hdvd hd2 (by omega)

lemma table_ok : table.all (fun t =>
    primeB 50 t.2.1 && primeB 349 t.2.2 &&
    decide (t.1 < t.2.1) &&
    decide (t.2.1 < 2704) && decide (t.2.2 < 123201) &&
    (List.range (t.2.1 - t.1 - 1)).all (fun i => hasDiv (t.1 + 1 + i) 50) &&
    decide (t.1 ^ 3 < t.2.2 ^ 2) &&
    decide (t.2.2 ^ 2 ≤ t.1 ^ 2 * t.2.1)) = true := by
  decide +kernel

lemma covers : ((List.range 1201).map (fun i => 1200 + i)).all (fun p =>
    !primeB 50 p || decide (p ∈ pList)) = true := by
  decide +kernel

lemma pc_lt_of_prime (A B r : ℕ) (hp : r.Prime) (hAr : A < r) (hrB : r ≤ B) :
    A.primeCounting < B.primeCounting := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro x hx
    rw [Nat.mem_primesLE] at hx ⊢
    exact ⟨le_trans hx.1 (le_trans hAr.le hrB), hx.2⟩
  · intro heq
    have hmemB : r ∈ Nat.primesLE B := by
      rw [Nat.mem_primesLE]; exact ⟨hrB, hp⟩
    rw [← heq, Nat.mem_primesLE] at hmemB
    omega

end Aux

theorem OMA.solution :
    OMA.R_oeis_a247834_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p q hp1 hp2 hp hq_prime h5 hpq hleast
  have hpm : p ∈ (List.range 1201).map (fun i => 1200 + i) := by
    rw [List.mem_map]
    exact ⟨p - 1200, by simp only [List.mem_range]; omega, by omega⟩
  have hc := List.all_eq_true.mp Aux.covers p hpm
  have hpb := Aux.primeB_of_prime (B := 50) hp (by omega)
  rw [hpb] at hc
  simp only [Bool.not_true, Bool.false_or] at hc
  have hpl : p ∈ Aux.pList := of_decide_eq_true hc
  rw [Aux.pList, List.mem_map] at hpl
  obtain ⟨t, htmem, ht1⟩ := hpl
  have htok := List.all_eq_true.mp Aux.table_ok t htmem
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at htok
  obtain ⟨⟨⟨⟨⟨⟨⟨hqB, hrB⟩, htlt⟩, hltq⟩, hltr⟩, hno⟩, htA⟩, htB⟩ := htok
  have hp_t : p = t.1 := ht1.symm
  have hq_p : t.2.1.Prime := Aux.primeB_spec hqB (by omega)
  have hp_lt_t21 : p < t.2.1 := by omega
  have hq_le : q ≤ t.2.1 := hleast t.2.1 hq_p hp_lt_t21
  have hq_ge : t.2.1 ≤ q := by
    by_contra h
    have hq_lt : q < t.2.1 := by omega
    have hi : q - t.1 - 1 ∈ List.range (t.2.1 - t.1 - 1) := by
      simp only [List.mem_range]; omega
    have hn := hno (q - t.1 - 1) hi
    have e : t.1 + 1 + (q - t.1 - 1) = q := by omega
    rw [e] at hn
    exact Aux.not_prime_of_hasDiv hn (by omega) hq_prime
  have hqeq : q = t.2.1 := by omega
  have htr' : t.2.2.Prime := Aux.primeB_spec hrB (by omega)
  have hAr : (p ^ 3).sqrt < t.2.2 := by
    rw [Nat.sqrt_lt']
    rw [hp_t]
    exact htA
  have hrB' : t.2.2 ≤ (p ^ 2 * q).sqrt := by
    rw [Nat.le_sqrt']
    rw [hp_t, hqeq]
    exact htB
  exact Aux.pc_lt_of_prime _ _ t.2.2 htr' hAr hrB'
