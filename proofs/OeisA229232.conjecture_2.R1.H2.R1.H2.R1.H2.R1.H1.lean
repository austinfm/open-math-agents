import OMAReductions.R_OeisA229232_conjecture_2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Nat.Factorial.Basic

-- Parts of this file are adapted from proofs/OeisA229232.conjecture_2.R1.H2.R1.H2.R1.H1.lean
-- by @justinehler: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA229232.conjecture_2.R1.H2.R1.H2.R1.H1.lean

/-!
Proves `H1` for `OeisA229232.conjecture_2.R1.H2.R1.H2.R1.H2.R1`: every odd `n` with
`300 < n ≤ 600` has a cyclic permutation of `{1, ..., n}` with all `2 * u * v - 1` prime.
Cycles for all `3 ≤ n ≤ 599` are built from `[0, 1, 2]` by inserting vertex `n` into an
existing edge `(a, b)` of a fixed table; primality is checked by `Nat.gcd` with `850 !`,
valid since every candidate prime is below `850 * 850 = 722500`.
-/

private def noDiv6 (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if Nat.blt n (d * d) then true
    else if (n % d == 0) || (n % (d + 2) == 0) then false
    else noDiv6 n (d + 6) fuel

private lemma noDiv6_sound (n : ℕ) :
    ∀ (fuel d : ℕ),
      d % 6 = 5 →
      (∀ k, 2 ≤ k → k < d → ¬ k ∣ n) →
      n < (d + 6 * fuel) * (d + 6 * fuel) →
      noDiv6 n d fuel = true →
      ∀ k, 2 ≤ k → k * k ≤ n → ¬ k ∣ n
  | 0, d, _, hlow, hbound, _ => by
    intro k hk2 hksq
    apply hlow k hk2
    by_contra hge
    push Not at hge
    have hmul : d * d ≤ k * k := Nat.mul_le_mul hge hge
    simp at hbound
    omega
  | fuel + 1, d, hd6, hlow, hbound, hok => by
    unfold noDiv6 at hok
    by_cases hlt : n < d * d
    · intro k hk2 hksq
      apply hlow k hk2
      by_contra hge
      push Not at hge
      have hmul : d * d ≤ k * k := Nat.mul_le_mul hge hge
      omega
    · have hblt : Nat.blt n (d * d) = false :=
        Bool.eq_false_iff.mpr (by simpa [Nat.blt_eq] using hlt)
      rw [hblt] at hok
      simp only [Bool.false_eq_true, ↓reduceIte] at hok
      have hmod_ne : ¬ ((n % d == 0) || (n % (d + 2) == 0)) = true := by
        intro hdiv
        rw [hdiv] at hok
        simp at hok
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hmod_ne
      have hd_ndvd : ¬ d ∣ n := fun hdvd => hmod_ne.1 (Nat.mod_eq_zero_of_dvd hdvd)
      have hd2_ndvd : ¬ (d + 2) ∣ n := fun hdvd => hmod_ne.2 (Nat.mod_eq_zero_of_dvd hdvd)
      have h2_ndvd : ¬ 2 ∣ n := hlow 2 (by omega) (by omega)
      have h3_ndvd : ¬ 3 ∣ n := hlow 3 (by omega) (by omega)
      have hok' : noDiv6 n (d + 6) fuel = true := by
        rw [if_neg (by simp [hmod_ne])] at hok
        exact hok
      apply noDiv6_sound n fuel (d + 6) (by omega) _ (by
        have heq : d + 6 + 6 * fuel = d + 6 * (fuel + 1) := by ring
        rwa [heq]) hok'
      intro k hk2 hkd
      by_cases hlt' : k < d
      · exact hlow k hk2 hlt'
      · have hcase : k = d ∨ k = d + 1 ∨ k = d + 2 ∨ k = d + 3 ∨ k = d + 4 ∨ k = d + 5 := by omega
        rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hd_ndvd
        · intro hdvd; exact h2_ndvd (dvd_trans ⟨(d + 1) / 2, by omega⟩ hdvd)
        · exact hd2_ndvd
        · intro hdvd; exact h2_ndvd (dvd_trans ⟨(d + 3) / 2, by omega⟩ hdvd)
        · intro hdvd; exact h3_ndvd (dvd_trans ⟨(d + 4) / 3, by omega⟩ hdvd)
        · intro hdvd; exact h2_ndvd (dvd_trans ⟨(d + 5) / 2, by omega⟩ hdvd)

private def bigL : ℕ :=
  52434751522060149269696758009111366494594006149283971551118518704361064639661011262327769680210270052405196789850366740433480742081853431690138814839247096312393098508601663171386622962201449494651694232294447165511801941404582111464552094033017415943152746288180465697972482714766701591182776216378597637016012582764527433363037287892386862534832329869493630145056976279925089778568129223896723943726208653032142324034536572789642526321806670350536480306386368965235792938094052619043062279200034461909662659644715276464208734165308376421949092803856758485655002021778099766423867710367686546929824758686012182151711995787180451629947989146012205816113744470064708414219977196164631499964008000951850939258339564511891910398060268276013762043871926479512145831371595571110917409056832667807316192358533958394070679772271820021868191654916620301175626835768814020539849377076187957445596808496816129504158502747535865973794881108960340739390678450182138952905327009033144549204182944190726448908375315616103345436087995653045435599224049528612567535795030792844982897054580506057039993829915685767927629332533940347487616012667168803197548947801977835216402520738480065118183279127637818623686905610586664383329897386939013110789743070517678651885587725304904508610402304772153223711105259316121049496321865144282157818047120879216941256603813678497183544129044509039398293708587786560053731032875058158164051063451298070124761815230958358012143425773359913132522992524394805233859331492384358089563079776173145551412763094214205775261013470862322014291092347097789939426389853465446167342852384678371012511930619486647496230261195953669456479102957165888556952780345846999479870949287871472990737616334055901217768749339532363920138424388739881666970285291169557663861002810994628287424621939375705886304878648618320794176940303471192571537789575275611190961555723873917220621504066742556810645542400915375390720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

set_option maxRecDepth 100000 in
private lemma bigL_eq : bigL = Nat.factorial 850 := by decide +kernel

private def tabCode : ℕ :=
  1137942104574047737682999634319815163448786475255399170291368304366784176410857450465130483871426516425132276206193436026132678199686242620582016674345204577201969561478451033276916381648139539758541938018512966152613736926252827141183661750955296578019138396496739401321204885714273612680541154589144717273899667872398335625595686465745316413182531422478533052990461877205323661910033842102148157002247333205990935675181615760911644423972761289493306029368223151136318195368299786361425144290651766196291247977605300711388699899718890217410511174533724226794087083134786970772602268685018390031547985109081420385533823430831311854453514372128932796497730470454631500211748851901662801171040830880777455570958201624228627916256466846799097144393125498259038986638330037442353449456729023688775347575310135220476261288525287392766349007759353010782670344764944893388567447371713362963765569996713817430102558763783279207849174157148485675409595191749418145002905718350232392362999459433081170555043612216227111913431156281209478673285356756882942848123725269002021560342759535125215057508326923179700040523523274908199203080070442828636813293817542848974448486084161288519169300127546422016161667146608570942109059343722369038199890090024279628918668336411015326124496360664110684295046636355741730938018233274092699187313501523401625953153083234540679741740790580089436556815062391797130671537888625904441905137474212472269659540898721380461727214084132795480584376038347761853749778558164888601455477403221008005328012129248902915736137212999692523267173623805600092911299271244699625116254046661854008174724422285247076383329452691578755620860264242419322920047024502519408654600653583340337655302904901877458818218934577358418046303173030795925737012436938965238266061387566347305754263357072329330214113800335199591051887523612904338193881664998983153317458999921921015301476036005396756024387021095767464381680691520979979612591683456175681059588279172504316727204573915766656526880834050151835331275214340290141704528855759335493798485693914307566270837195924582955656281468451366014685859023274038620451389106178217399397328413323745280828605140442222790182493102839352013740486845950238634031254901578402959912342300103491240034232147330683794328767378645621932911076638518703826028014071870117170665334775048797200093941397356431715128074107358792330186987829986582624844981880162787643763825161339445769527790266054467370642552384796680816067115668427419411183714155140789188591026503358875443347588525120350361824180139644398573220578630760496738966210625307964280518992338559931828317572793502211306508165323411089094084489286861555147735722164738672608154367046967830780589361533506781093279565791719950353906924435213003906353469538675113846058675035063544479549892273530709424987809164932477626065066635186958534102103452542200169816105555860212146035271147066241778146068347083583519066169885806837252391340372722969071092897322001861075623925086231015828357225119328734360434653284180052235880178046868032910502874041637433856034216167220953973491025497183264064131299293362661604140565108300787868395273718212345693883469060001424410922197120901813083170015123808738447534821456629597435304160448863331448814790190777714651385602094054141948080482801339367468663853700495663812539668388657799143202741235204051789286503959833733660398671189508655803634877595536700396910939680404913958880954130382480693203576988859660468119720939908719072973319902924849372764223675082563018363728418045693022703218804121256928585549280794708327302256623033606723741166074005996687988332591485968629891072

private def tabEntry (t : ℕ) : ℕ := (tabCode / 2 ^ (20 * t)) % 1048576

private def splitEdge (n : ℕ) : ℕ × ℕ := (tabEntry n % 1024, tabEntry n / 1024)

private def isPrimeFast (n : ℕ) : Bool :=
  if Nat.blt n 841 then
    (if Nat.blt n 2 then false
     else if (n == 2) || (n == 3) then true
     else if (n % 2 == 0) || (n % 3 == 0) then false
     else noDiv6 n 5 4)
  else Nat.blt n 722500 && (Nat.gcd n bigL == 1)

private lemma prime_of_noDiv6 {n : ℕ} (h2 : 2 ≤ n) (hlt : n < 841)
    (hn2 : ¬ 2 ∣ n) (hn3 : ¬ 3 ∣ n) (hok : noDiv6 n 5 4 = true) : n.Prime := by
  have hndvd := noDiv6_sound n 4 5 (by omega)
    (fun k hk2 hk5 => by
      have hk : k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases hk with rfl | rfl | rfl
      · exact fun hd => hn2 hd
      · exact fun hd => hn3 hd
      · exact fun hd => hn2 (dvd_trans ⟨2, by omega⟩ hd))
    (by omega) hok
  by_contra hnp
  have hmin_ge : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  have hmin_sq : n.minFac * n.minFac ≤ n := by
    simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hnp
  exact hndvd n.minFac hmin_ge hmin_sq (Nat.minFac_dvd n)

private lemma prime_of_gcd {n : ℕ} (h2 : 841 ≤ n) (hle : n < 722500)
    (hg : Nat.gcd n bigL = 1) : n.Prime := by
  by_contra hnp
  have hmin_ge : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  have hmin_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hsq : n.minFac * n.minFac ≤ n := by
    simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hnp
  have hle850 : n.minFac ≤ 850 := by
    by_contra hgt
    push Not at hgt
    have : 850 * 850 < n.minFac * n.minFac := Nat.mul_lt_mul'' hgt hgt
    omega
  have hfac : n.minFac ∣ Nat.factorial 850 := Nat.dvd_factorial (by omega) hle850
  have hdvd : n.minFac ∣ Nat.gcd n bigL := by
    rw [bigL_eq]
    exact Nat.dvd_gcd hmin_dvd hfac
  rw [hg] at hdvd
  have := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma prime_of_isPrimeFast {n : ℕ} (h : isPrimeFast n = true) : n.Prime := by
  unfold isPrimeFast at h
  by_cases h841 : n < 841
  · rw [if_pos (by simpa [Nat.blt_eq] using h841)] at h
    by_cases hlt2 : n < 2
    · rw [if_pos (by simpa [Nat.blt_eq] using hlt2)] at h
      simp at h
    · rw [if_neg (by simpa [Nat.blt_eq] using hlt2)] at h
      by_cases h23 : n = 2 ∨ n = 3
      · rcases h23 with rfl | rfl
        · exact Nat.prime_two
        · exact Nat.prime_three
      · have h23b : ((n == 2) || (n == 3)) = false := by
          cases ha : (n == 2) <;> cases hb : (n == 3) <;> simp_all
        rw [h23b] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        by_cases hd23 : n % 2 = 0 ∨ n % 3 = 0
        · have hdb : ((n % 2 == 0) || (n % 3 == 0)) = true := by
            rcases hd23 with ha | hb <;> simp [*]
          rw [hdb] at h
          simp at h
        · push Not at hd23
          have hdb : ((n % 2 == 0) || (n % 3 == 0)) = false := by simp [hd23.1, hd23.2]
          rw [hdb] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          exact prime_of_noDiv6 (by omega) h841
            (fun hd => hd23.1 (Nat.mod_eq_zero_of_dvd hd))
            (fun hd => hd23.2 (Nat.mod_eq_zero_of_dvd hd)) h
  · rw [if_neg (by simpa [Nat.blt_eq] using h841)] at h
    simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
    exact prime_of_gcd (by omega) h.1 h.2

private def edgePrime (a b : ℕ) : Prop := (2 * (a + 1) * (b + 1) - 1).Prime

private lemma edgePrime_symm {a b : ℕ} (h : edgePrime a b) : edgePrime b a := by
  unfold edgePrime at h ⊢
  have heq : 2 * (b + 1) * (a + 1) - 1 = 2 * (a + 1) * (b + 1) - 1 := by ring_nf
  rwa [heq]

private def edgeOK (a b : ℕ) : Bool := isPrimeFast (2 * (a + 1) * (b + 1) - 1)

private lemma edgePrime_of_edgeOK {a b : ℕ} (h : edgeOK a b = true) : edgePrime a b :=
  prime_of_isPrimeFast h

private def GoodCycle (n : ℕ) (L : List ℕ) : Prop :=
  L.length = n ∧
  L.Nodup ∧
  (∀ x ∈ L, x < n) ∧
  ∀ i (hi : i < L.length),
    edgePrime (L[i]'hi) (L[(i + 1) % L.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)))

private def hasEdge (L : List ℕ) (a b : ℕ) : Prop :=
  ∃ i : ℕ, ∃ hi : i < L.length,
    let x := L[i]'hi
    let y := L[(i + 1) % L.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi))
    (x = a ∧ y = b) ∨ (x = b ∧ y = a)

private lemma GoodCycle_rotate {n : ℕ} {L : List ℕ} (h : GoodCycle n L) (r : ℕ) :
    GoodCycle n (L.rotate r) := by
  rcases h with ⟨hlen, hnd, hlt, hedge⟩
  refine ⟨by simp [hlen], List.nodup_rotate.mpr hnd, ?_, ?_⟩
  · intro x hx
    exact hlt x (List.mem_rotate.mp hx)
  · intro i hi
    have hiL : i < L.length := by simpa using hi
    have hpos : 0 < L.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hiL
    have hj : (i + r) % L.length < L.length := Nat.mod_lt _ hpos
    have he := hedge ((i + r) % L.length) hj
    have heq1 : (L.rotate r)[i]'hi = L[(i + r) % L.length]'hj := by
      simp [List.getElem_rotate]
    have hmod_idx : ((i + 1) % L.length + r) % L.length = ((i + r) % L.length + 1) % L.length := by
      rw [Nat.mod_add_mod, Nat.mod_add_mod]
      congr 1
      omega
    have heq2 : (L.rotate r)[(i + 1) % (L.rotate r).length]'(Nat.mod_lt _ (by simpa using hpos)) =
        L[((i + r) % L.length + 1) % L.length]'(Nat.mod_lt _ hpos) := by
      have hlenr : (L.rotate r).length = L.length := List.length_rotate L r
      simp only [List.getElem_rotate, hlenr]
      congr 1
    rw [heq1, heq2]
    exact he

private lemma GoodCycle_cons {n : ℕ} {L : List ℕ} (h : GoodCycle n L) (hn : 0 < n)
    (h1 : edgePrime n (L.headD 0)) (h2 : edgePrime (L.getLastD 0) n) :
    GoodCycle (n + 1) (n :: L) := by
  rcases h with ⟨hlen, hnd, hlt, hedge⟩
  have hLpos : 0 < L.length := by omega
  have hne : L ≠ [] := List.ne_nil_of_length_pos hLpos
  have hhead : L.headD 0 = L[0]'hLpos := by
    cases L with
    | nil => contradiction
    | cons a t => rfl
  have hlast : L.getLastD 0 = L[L.length - 1]'(by omega) := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil hne, Option.getD_some,
        List.getLast_eq_getElem]
  have hnotmem : n ∉ L := fun hm => Nat.lt_irrefl n (hlt n hm)
  refine ⟨by simp [hlen], List.nodup_cons.mpr ⟨hnotmem, hnd⟩, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · omega
    · exact Nat.lt_trans (hlt x hmem) (Nat.lt_succ_self n)
  · intro i hi
    have hi_le : i ≤ L.length := by simpa using Nat.lt_succ_iff.mp hi
    by_cases h0 : i = 0
    · subst h0
      simp only [List.getElem_cons_zero]
      have hmod1 : (0 + 1) % (n :: L).length = 1 := Nat.mod_eq_of_lt (by simp; omega)
      have hval : (n :: L)[(0 + 1) % (n :: L).length]'(Nat.mod_lt _ (by simp)) = L[0]'hLpos := by
        simp only [hmod1, List.getElem_cons_succ]
      rw [hval, ← hhead]
      exact h1
    · by_cases hlast_i : i = L.length
      · subst hlast_i
        have hmod0 : (L.length + 1) % (n :: L).length = 0 := by simp
        have hval1 : (n :: L)[L.length]'hi = L[L.length - 1]'(by omega) := by
          cases L with
          | nil => simp at hLpos
          | cons hd tl =>
            simp only [List.length_cons, Nat.add_sub_cancel]
            exact List.getElem_cons_succ n (hd :: tl) tl.length (by simp)
        have hval2 : (n :: L)[(L.length + 1) % (n :: L).length]'(Nat.mod_lt _ (by simp)) = n := by
          simp only [hmod0, List.getElem_cons_zero]
        rw [hval1, hval2, ← hlast]
        exact h2
      · have hlt_i : i < L.length := Nat.lt_of_le_of_ne hi_le hlast_i
        have hsub : i - 1 < L.length := by omega
        have hmod_s : (i + 1) % (n :: L).length = i + 1 := Nat.mod_eq_of_lt (by simp; omega)
        have hval1 : (n :: L)[i]'hi = L[i - 1]'hsub := by
          cases i with
          | zero => contradiction
          | succ k =>
            exact List.getElem_cons_succ n L k (by omega)
        have hval2 : (n :: L)[(i + 1) % (n :: L).length]'(Nat.mod_lt _ (by simp)) = L[i]'hlt_i := by
          simp only [hmod_s, List.getElem_cons_succ]
        have hmod_sub : (i - 1 + 1) % L.length = i := by
          have : i - 1 + 1 = i := by omega
          rw [this, Nat.mod_eq_of_lt hlt_i]
        rw [hval1, hval2]
        have he := hedge (i - 1) hsub
        simpa [hmod_sub] using he

private def noRepeatFrom (enc : ℕ) (j : ℕ) : ℕ → Bool
  | 0 => true
  | count + 1 =>
    if (tabEntry j == enc) then false
    else noRepeatFrom enc (j + 1) count

private lemma noRepeatFrom_sound (enc : ℕ) :
    ∀ (count j : ℕ), noRepeatFrom enc j count = true →
      ∀ k, j ≤ k → k < j + count → tabEntry k ≠ enc
  | 0, j, _ => by intro k h1 h2; omega
  | count + 1, j, h => by
    unfold noRepeatFrom at h
    by_cases heq : (tabEntry j == enc) = true
    · rw [if_pos heq] at h
      simp at h
    · rw [if_neg heq] at h
      intro k hk1 hk2
      by_cases hkj : k = j
      · subst hkj
        intro hh
        exact heq (by simp [hh])
      · exact noRepeatFrom_sound enc count (j + 1) h k (by omega) (by omega)

private def noRepeat (a b lo hi : ℕ) : Bool :=
  noRepeatFrom (a + 1024 * b) lo (hi - lo)

private lemma noRepeat_sound {a b lo hi : ℕ} (h : noRepeat a b lo hi = true) :
    ∀ k, lo ≤ k → k < hi → splitEdge k ≠ (a, b) := by
  intro k hk1 hk2 hcontra
  have hnr := noRepeatFrom_sound (a + 1024 * b) (hi - lo) lo h k hk1 (by omega)
  apply hnr
  simp only [splitEdge, Prod.mk.injEq] at hcontra
  rcases hcontra with ⟨h1, h2⟩
  have hdecomp := Nat.div_add_mod (tabEntry k) 1024
  rw [h1, h2] at hdecomp
  omega

private def stepOK (n : ℕ) : Bool :=
  let (a, b) := splitEdge n
  let (pa, pb) := splitEdge b
  Nat.blt a b &&
  Nat.blt b n &&
  (Nat.ble b 2 || (a == pa) || (a == pb)) &&
  noRepeat a b (max 3 (b + 1)) n &&
  edgeOK a n &&
  edgeOK b n

private lemma stepOK_sound (n : ℕ) (h : stepOK n = true) :
    let (a, b) := splitEdge n
    a < b ∧ b < n ∧
    (b ≤ 2 ∨ a = (splitEdge b).1 ∨ a = (splitEdge b).2) ∧
    (∀ k, max 3 (b + 1) ≤ k → k < n → splitEdge k ≠ (a, b)) ∧
    edgePrime a n ∧ edgePrime b n := by
  unfold stepOK at h
  dsimp only at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hab, hbn⟩, hpar⟩, hnr⟩, hea⟩, heb⟩
  refine ⟨hab, hbn, ?_, noRepeat_sound hnr, edgePrime_of_edgeOK hea, edgePrime_of_edgeOK heb⟩
  rcases hpar with (hb2 | ha1) | ha2
  · exact Or.inl hb2
  · exact Or.inr (Or.inl ha1)
  · exact Or.inr (Or.inr ha2)

private def checkRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | count + 1 => stepOK lo && checkRange (lo + 1) count

private lemma checkRange_sound :
    ∀ (count lo : ℕ), checkRange lo count = true →
      ∀ n, lo ≤ n → n < lo + count → stepOK n = true
  | 0, _, _ => by intro n h1 h2; omega
  | count + 1, lo, h => by
    unfold checkRange at h
    simp only [Bool.and_eq_true] at h
    intro n h1 h2
    by_cases hnl : n = lo
    · subst hnl; exact h.1
    · exact checkRange_sound count (lo + 1) h.2 n (by omega) (by omega)

private lemma chk_0 : checkRange 3 50 = true := by decide +kernel
private lemma chk_1 : checkRange 53 50 = true := by decide +kernel
private lemma chk_2 : checkRange 103 50 = true := by decide +kernel
private lemma chk_3 : checkRange 153 50 = true := by decide +kernel
private lemma chk_4 : checkRange 203 50 = true := by decide +kernel
private lemma chk_5 : checkRange 253 50 = true := by decide +kernel
private lemma chk_6 : checkRange 303 50 = true := by decide +kernel
private lemma chk_7 : checkRange 353 50 = true := by decide +kernel
private lemma chk_8 : checkRange 403 50 = true := by decide +kernel
private lemma chk_9 : checkRange 453 50 = true := by decide +kernel
private lemma chk_10 : checkRange 503 50 = true := by decide +kernel
private lemma chk_11 : checkRange 553 46 = true := by decide +kernel

private lemma all_steps_ok (n : ℕ) (h1 : 3 ≤ n) (h2 : n < 599) : stepOK n = true := by
  by_cases c0 : n < 53
  · exact checkRange_sound 50 3 chk_0 n (by omega) c0
  by_cases c1 : n < 103
  · exact checkRange_sound 50 53 chk_1 n (by omega) c1
  by_cases c2 : n < 153
  · exact checkRange_sound 50 103 chk_2 n (by omega) c2
  by_cases c3 : n < 203
  · exact checkRange_sound 50 153 chk_3 n (by omega) c3
  by_cases c4 : n < 253
  · exact checkRange_sound 50 203 chk_4 n (by omega) c4
  by_cases c5 : n < 303
  · exact checkRange_sound 50 253 chk_5 n (by omega) c5
  by_cases c6 : n < 353
  · exact checkRange_sound 50 303 chk_6 n (by omega) c6
  by_cases c7 : n < 403
  · exact checkRange_sound 50 353 chk_7 n (by omega) c7
  by_cases c8 : n < 453
  · exact checkRange_sound 50 403 chk_8 n (by omega) c8
  by_cases c9 : n < 503
  · exact checkRange_sound 50 453 chk_9 n (by omega) c9
  by_cases c10 : n < 553
  · exact checkRange_sound 50 503 chk_10 n (by omega) c10
  by_cases c11 : n < 599
  · exact checkRange_sound 46 553 chk_11 n (by omega) c11
  omega

private def State (n : ℕ) : Prop :=
  ∃ L : List ℕ,
    GoodCycle n L ∧
    ∀ a b, a < b → b < n →
      (b ≤ 2 ∨ a = (splitEdge b).1 ∨ a = (splitEdge b).2) →
      (∀ j, max 3 (b + 1) ≤ j → j < n → splitEdge j ≠ (a, b)) →
      hasEdge L a b

private lemma base_state : State 3 := by
  refine ⟨[0, 1, 2], ?_, ?_⟩
  · refine ⟨rfl, by decide, by decide, ?_⟩
    intro i hi
    have hlen : [0, 1, 2].length = 3 := rfl
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact edgePrime_of_edgeOK (by change isPrimeFast 3 = true; decide)
    · exact edgePrime_of_edgeOK (by change isPrimeFast 11 = true; decide)
    · exact edgePrime_of_edgeOK (by change isPrimeFast 5 = true; decide)
  · intro a b hab hbn _ _
    have hcases : (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, by decide, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨2, by decide, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨1, by decide, Or.inl ⟨rfl, rfl⟩⟩

private lemma step_state (n : ℕ) (h3 : 3 ≤ n) (hlt : n < 599) (hs : State n) : State (n + 1) := by
  rcases hs with ⟨L, hG, hE⟩
  have hok := stepOK_sound n (all_steps_ok n h3 hlt)
  dsimp only at hok
  set a := (splitEdge n).1
  set b := (splitEdge n).2
  rcases hok with ⟨hab, hbn, hpar, hnr, hea, heb⟩
  have hlen : L.length = n := hG.1
  have hLpos : 0 < L.length := by omega
  have hedge_ab : hasEdge L a b := hE a b hab hbn hpar hnr
  rcases hedge_ab with ⟨i, hi, hab_case⟩
  let s := (i + 1) % L.length
  let L' := L.rotate s
  have hL'len : L'.length = n := by simp [L', List.length_rotate, hlen]
  have hL'G : GoodCycle n L' := GoodCycle_rotate hG s
  have hhead_L' : ∀ {M : List ℕ} (hM : 0 < M.length), M.headD 0 = M[0]'hM := by
    intro M hM
    cases M with
    | nil => simp at hM
    | cons hd tl => rfl
  have hlast_L' : ∀ {M : List ℕ} (hM : 0 < M.length), M.getLastD 0 = M[M.length - 1]'(by omega) := by
    intro M hM
    have hne : M ≠ [] := List.ne_nil_of_length_pos hM
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil hne, Option.getD_some,
        List.getLast_eq_getElem]
  have hhead_eq : L'.headD 0 = L[(i + 1) % L.length]'(Nat.mod_lt _ hLpos) := by
    rw [hhead_L' (by omega)]
    simp [L', s, List.getElem_rotate]
  have hlast_eq : L'.getLastD 0 = L[i]'hi := by
    rw [hlast_L' (by omega)]
    simp only [L', List.getElem_rotate, List.length_rotate, s]
    congr 1
    rw [Nat.add_mod_mod]
    have heq_idx : L.length - 1 + (i + 1) = L.length + i := by omega
    rw [heq_idx, Nat.add_mod_left, Nat.mod_eq_of_lt hi]
  have hG_new : GoodCycle (n + 1) (n :: L') := by
    apply GoodCycle_cons hL'G (by omega)
    · rw [hhead_eq]
      rcases hab_case with ⟨_, hy⟩ | ⟨_, hy⟩
      · rw [hy]; exact edgePrime_symm heb
      · rw [hy]; exact edgePrime_symm hea
    · rw [hlast_eq]
      rcases hab_case with ⟨hx, _⟩ | ⟨hx, _⟩
      · rw [hx]; exact hea
      · rw [hx]; exact heb
  have hget_last_new : (n :: L')[L'.length]'(by simp) = L'.getLastD 0 := by
    rw [hlast_L' (by omega)]
    have haux : ∀ (M : List ℕ) (hM : 0 < M.length),
        (n :: M)[M.length]'(by simp) = M[M.length - 1]'(by omega) := by
      intro M hM
      cases M with
      | nil => simp at hM
      | cons hd tl =>
        simp only [List.length_cons, Nat.add_sub_cancel]
        exact List.getElem_cons_succ n (hd :: tl) tl.length (by simp)
    exact haux L' (by omega)
  have hget_next0_new : (n :: L')[(0 + 1) % (n :: L').length]'(Nat.mod_lt _ (by simp)) = L'.headD 0 := by
    have hmod1 : (0 + 1) % (n :: L').length = 1 := Nat.mod_eq_of_lt (by simp; omega)
    simp only [hmod1, List.getElem_cons_succ]
    rw [← hhead_L' (by omega)]
  have hget_nextlast_new : (n :: L')[(L'.length + 1) % (n :: L').length]'(Nat.mod_lt _ (by simp)) = n := by
    have hmod0 : (L'.length + 1) % (n :: L').length = 0 := by simp
    simp only [hmod0, List.getElem_cons_zero]
  refine ⟨n :: L', hG_new, ?_⟩
  intro p q hpq hqn hppar hpnr
  by_cases hq_eq : q = n
  · subst hq_eq
    have hp_ab : p = a ∨ p = b := by
      rcases hppar with hb2 | hp1 | hp2
      · omega
      · exact Or.inl hp1
      · exact Or.inr hp2
    rcases hab_case with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rcases hp_ab with rfl | rfl
      · refine ⟨L'.length, by simp, Or.inl ⟨?_, ?_⟩⟩
        · rw [hget_last_new, hlast_eq, hx]
        · rw [hget_nextlast_new]
      · refine ⟨0, by simp, Or.inr ⟨?_, ?_⟩⟩
        · simp
        · rw [hget_next0_new, hhead_eq, hy]
    · rcases hp_ab with rfl | rfl
      · refine ⟨0, by simp, Or.inr ⟨?_, ?_⟩⟩
        · simp
        · rw [hget_next0_new, hhead_eq, hy]
      · refine ⟨L'.length, by simp, Or.inl ⟨?_, ?_⟩⟩
        · rw [hget_last_new, hlast_eq, hx]
        · rw [hget_nextlast_new]
  · have hq_lt : q < n := by omega
    have hpnr_old : ∀ j, max 3 (q + 1) ≤ j → j < n → splitEdge j ≠ (p, q) :=
      fun j hj1 hj2 => hpnr j hj1 (by omega)
    have hpq_ne_ab : splitEdge n ≠ (p, q) := hpnr n (by omega) (by omega)
    rcases hE p q hpq hq_lt hppar hpnr_old with ⟨k, hk, hpq_case⟩
    have hki : k ≠ i := by
      intro heq
      subst heq
      apply hpq_ne_ab
      apply Prod.ext
      · rcases hab_case with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ <;> rcases hpq_case with ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩ <;>
          omega
      · rcases hab_case with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ <;> rcases hpq_case with ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩ <;>
          omega
    let m := (k + L.length - s) % L.length
    have hm_lt : m < L.length := Nat.mod_lt _ hLpos
    have hm_add_s : (m + s) % L.length = k := by
      simp only [m]
      rw [Nat.mod_add_mod]
      have hs_lt : s < L.length := Nat.mod_lt _ hLpos
      have heq_m : k + L.length - s + s = k + L.length := by omega
      rw [heq_m, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    have hm_ne_last : m ≠ L.length - 1 := by
      intro hlast_m
      apply hki
      rw [← hm_add_s, hlast_m]
      simp only [s]
      rw [Nat.add_mod_mod]
      have heq_idx : L.length - 1 + (i + 1) = L.length + i := by omega
      rw [heq_idx, Nat.add_mod_left, Nat.mod_eq_of_lt hi]
    have hm1_lt : m + 1 < L'.length := by omega
    have hval_m : L'[m]'(by omega) = L[k]'hk := by
      simp only [L', List.getElem_rotate]
      congr 1
    have hval_m1 : L'[m + 1]'hm1_lt = L[(k + 1) % L.length]'(Nat.mod_lt _ hLpos) := by
      simp only [L', List.getElem_rotate]
      congr 1
      have : m + 1 + s = (m + s) + 1 := by omega
      rw [this, ← Nat.mod_add_mod, hm_add_s]
    refine ⟨m + 1, by simp; omega, ?_⟩
    have hmod_m : (m + 1 + 1) % (n :: L').length = m + 2 :=
      Nat.mod_eq_of_lt (by rw [List.length_cons]; omega)
    have hget1 : (n :: L')[m + 1]'(by simp; omega) = L'[m]'(by omega) :=
      List.getElem_cons_succ n L' m (by simp; omega)
    have hget2 : (n :: L')[(m + 1 + 1) % (n :: L').length]'(Nat.mod_lt _ (by simp)) = L'[m + 1]'hm1_lt := by
      simp only [hmod_m, List.getElem_cons_succ]
    dsimp only
    rw [hget1, hget2, hval_m, hval_m1]
    exact hpq_case

private lemma state_all (n : ℕ) (h3 : 3 ≤ n) (hle : n ≤ 599) : State n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 2
    · subst hk; exact base_state
    · exact step_state k (by omega) (by omega) (ih (by omega) (by omega))

private lemma exists_perm_of_goodCycle {n : ℕ} {L : List ℕ} (h : GoodCycle n L) (hn : 0 < n) :
    ∃ π : Equiv.Perm (Fin n), ∀ i : Fin n,
      (2 * ((π i).val + 1) * ((π ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩).val + 1) - 1).Prime := by
  rcases h with ⟨hlen, hnd, hlt, hedge⟩
  let f : Fin n → Fin n := fun i =>
    ⟨L[i.val]'(by omega), hlt _ (List.getElem_mem _)⟩
  have hfinj : Function.Injective f := by
    intro i j hij
    have hv : L[i.val]'(by omega) = L[j.val]'(by omega) := congrArg Fin.val hij
    have := (List.Nodup.getElem_inj_iff hnd).mp hv
    exact Fin.ext this
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp hfinj
  refine ⟨Equiv.ofBijective f hbij, fun i => ?_⟩
  have he := hedge i.val (by omega)
  simpa [edgePrime, f, Equiv.ofBijective_apply, hlen] using he

theorem OMA.solution : OMA.R_OeisA229232_conjecture_2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hle _ hgt hodd
  have hn_le : n ≤ 599 := by rcases hodd with ⟨k, rfl⟩; omega
  obtain ⟨L, hG, _⟩ := state_all n (by omega) hn_le
  exact exists_perm_of_goodCycle hG (by omega)
