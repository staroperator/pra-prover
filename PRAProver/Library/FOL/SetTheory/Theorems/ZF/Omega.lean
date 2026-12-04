module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Cardinal
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Nat.Pairing

/-!
# The countable cardinal ω and countable products in ZF

This module proves in ZF that the ordinal `ω` of finite ordinals is an infinite cardinal, uses
Cantor pairing on finite ordinals to embed `ω × ω` into `ω`, and shifts finite ordinals upward
to absorb one extra element into any ordinal containing `ω`.
-/

pra

namespace FOL

/-!
## Finite bounds below an ordinal and the cardinality of ω
- `ZF.exists_mem_subset_subset` and `ZF.bounded_of_finiteOrdinal` bound finitely many classes of
  ordinals below an inhabited ordinal by a single member.
- `ZF.cardinal_omega` and `ZF.infinite_omega` show that `ω` is an infinite cardinal.
- `ZF.unorderedPair_injectsInto_omega` injects every unordered pair into `ω`.
-/

namespace ZF

open SetTheory

/-- Of two ordinals in w, one contains both as subsets. -/
fol_theorem exists_mem_subset_subset : ZF ⊢ ∀ w a b, (ordinal w) → a ∈ w → b ∈ w →
    ∃ c, c ∈ w ∧ (subset a c) ∧ (subset b c) := by
  pintro w a b ow ha hb
  phave oa : (ordinal a)
  · papply ordinal_of_mem[w, a]
    · pexact ow
    · pexact ha
  phave ob : (ordinal b)
  · papply ordinal_of_mem[w, b]
    · pexact ow
    · pexact hb
  phave cmp : a ∈ b ∨ a = b ∨ b ∈ a
  · papply ordinal_trichotomy[a, b]
    · pexact oa
    · pexact ob
  pcases cmp with lt | eq | gt
  · pexists b
    pconstructor
    · pexact hb
    · pconstructor
      · pintro y hy
        papply mem_of_mem_of_ordinal[b, a, y]
        · pexact ob
        · pexact lt
        · pexact hy
      · pintro y hy
        pexact hy
  · psubst eq
    pexists b
    pconstructor
    · pexact hb
    · pconstructor
      · pintro y hy
        pexact hy
      · pintro y hy
        pexact hy
  · pexists a
    pconstructor
    · pexact ha
    · pconstructor
      · pintro y hy
        pexact hy
      · pintro y hy
        papply mem_of_mem_of_ordinal[a, b, y]
        · pexact oa
        · pexact gt
        · pexact hy

/-- If each of finitely many classes has a bound below a nonzero ordinal w, a single
bound below w works for all of them. -/
fol_theorem bounded_of_finiteOrdinal (P : formula of 2) : ZF ⊢ ∀ w, (ordinal w) →
    (∃ b, b ∈ w) → ∀ n, (finiteOrdinal n) →
    (∀ i, i ∈ n → ∃ b, b ∈ w ∧ ∀ y, P(i, y) → y ∈ b) →
    ∃ b, b ∈ w ∧ ∀ i y, i ∈ n → P(i, y) → y ∈ b := by
  pintro w ow inhabited
  papply (finiteOrdinal_induction (fun n =>
    (∀ i, i ∈ n → ∃ b, b ∈ w ∧ ∀ y, P(i, y) → y ∈ b) →
      ∃ b, b ∈ w ∧ ∀ i y, i ∈ n → P(i, y) → y ∈ b))
  · pintro e empty bounds
    pcases inhabited with ⟨b, hb⟩
    pexists b
    pconstructor
    · pexact hb
    · pintro i y hi hy
      pexfalso
      papply empty[i]
      pexact hi
  · pintro j k finite step earlier bounds
    phave old : ∃ a, a ∈ w ∧ ∀ i y, i ∈ j → P(i, y) → y ∈ a
    · papply earlier
      pintro i hi
      papply bounds[i]
      papply step[i]
      pleft
      pexact hi
    phave last : ∃ b, b ∈ w ∧ ∀ y, P(j, y) → y ∈ b
    · papply bounds[j]
      papply successor_mem_self[j, k]
      pexact step
    pcases old with ⟨a, ha, below⟩
    pcases last with ⟨b, hb, atLast⟩
    phave both : ∃ c, c ∈ w ∧ (subset a c) ∧ (subset b c)
    · papply exists_mem_subset_subset[w, a, b]
      · pexact ow
      · pexact ha
      · pexact hb
    pcases both with ⟨c, hc, ac, bc⟩
    pexists c
    pconstructor
    · pexact hc
    · pintro i y hi hy
      phave cases : i ∈ j ∨ i = j
      · papply step[i]
        pexact hi
      pcases cases with prev | eq
      · papply ac[y]
        papply below[i, y]
        · pexact prev
        · pexact hy
      · papply bc[y]
        papply atLast[y]
        phave back : j = i
        · psymm
          pexact eq
        psubst back
        pexact hy

/-- The ordinal ω is a cardinal because a function from a finite ordinal to ω has bounded range. -/
fol_theorem cardinal_omega : ZF ⊢ ∀ w, omega(w) → cardinal(w) := by
  pintro w finite
  phave limit : (limitOrdinal w)
  · papply limitOrdinal_omega[w]
    pexact finite
  pcases limit with ⟨ow, inhabited, _⟩
  pconstructor
  · pexact ow
  · pintro n hn bij
    pcases bij with ⟨f, graph, into, onto⟩
    pcases graph with ⟨_, total⟩
    phave bounds : ∀ m, (finiteOrdinal m) →
        (∀ i, i ∈ m → ∃ b, b ∈ w ∧ ∀ y, (valueAt f i y) → y ∈ b) →
        ∃ b, b ∈ w ∧ ∀ i y, i ∈ m → (valueAt f i y) → y ∈ b
    · papply (bounded_of_finiteOrdinal (fun i y => (valueAt f i y)))[w]
      · pexact ow
      · pexact inhabited
    phave bound : ∃ b, b ∈ w ∧ ∀ i y, i ∈ n → (valueAt f i y) → y ∈ b
    · papply bounds[n]
      · papply finite[n]
        pexact hn
      · pintro i hi
        phave entry : ∃ v, (valueAt f i v) ∧ ∀ y, (valueAt f i y) → y = v
        · papply total[i]
          pexact hi
        pcases entry with ⟨v, hv, unique⟩
        pcases successor_exists[v] with ⟨s, step⟩
        pexists s
        pconstructor
        · papply finite[s]
          papply finiteOrdinal_successor[v, s]
          · papply finite[v]
            papply into[i, v]
            · pexact hi
            · pexact hv
          · pexact step
        · pintro y hy
          phave eq : y = v
          · papply unique[y]
            pexact hy
          psubst eq
          papply successor_mem_self[v, s]
          pexact step
    pcases bound with ⟨b, hb, below⟩
    phave preimage : ∃ x, x ∈ n ∧ (valueAt f x b) ∧ ∀ z, z ∈ n → (valueAt f z b) → z = x
    · papply onto[b]
      pexact hb
    pcases preimage with ⟨x, hx, value, _⟩
    papply not_mem_self[b]
    papply below[x, b]
    · pexact hx
    · pexact value

fol_theorem infinite_omega : ZF ⊢ ∀ w, omega(w) → infinite(w) := by
  pintro w hw finite
  pcases finite with ⟨n, fn, bij⟩
  phave card : cardinal(w)
  · papply cardinal_omega[w]
    pexact hw
  pcases card with ⟨_, least⟩
  papply least[n]
  · papply hw[n]
    pexact fn
  · pexact bij

/-- Assign the first element of an unordered pair the tag zero and any other element tag one. -/
fol_theorem unorderedPair_injectsInto_omega : ZF ⊢ ∀ a b p w,
    (unorderedPair a b p) → omega(w) → injectsInto(p, w) := by
  pintro a b p w pair numbers
  pcases ZF.emptySet with ⟨e, he⟩
  phave tags : ∃ one, (successor e one) ∧ e ∈ one ∧ (finiteOrdinal one)
  · papply finiteOrdinal_empty_successor_exists[e]
    pexact he
  pcases tags with ⟨one, _, eOne, finiteOne⟩
  phave eNeOne : ¬ e = one
  · pintro same
    phave member : e ∈ e
    · prw [← same] at eOne
      pexact eOne
    papply he[e]
    pexact member
  phave ew : e ∈ w
  · papply numbers[e]
    papply finiteOrdinal_empty[e]
    pexact he
  phave oneW : one ∈ w
  · papply numbers[one]
    pexact finiteOne
  papply (injectsInto_of_relation (fun x y =>
    (x = a ∧ y = e) ∨ (¬ (x = a) ∧ y = one)))[p, w]
  · pintro x hx
    phave cases : x = a ∨ ¬ x = a
    · pcontradiction
      pintro none
      papply none
      pright
      pintro eq
      papply none
      pleft
      pexact eq
    pcases cases with eq | ne
    · pexists e
      pconstructor
      · pexact ew
      · pconstructor
        · pleft
          pconstructor
          · pexact eq
          · prefl
        · pintro t related
          pcases related with first | second
          · pcases first with ⟨_, ht⟩
            pexact ht
          · pcases second with ⟨bad, _⟩
            pexfalso
            papply bad
            pexact eq
    · pexists one
      pconstructor
      · pexact oneW
      · pconstructor
        · pright
          pconstructor
          · pexact ne
          · prefl
        · pintro t related
          pcases related with first | second
          · pcases first with ⟨bad, _⟩
            pexfalso
            papply ne
            pexact bad
          · pcases second with ⟨_, ht⟩
            pexact ht
  · pintro x z y hx hz first second
    pcases first with atA | offA
    · pcases atA with ⟨xa, ye⟩
      pcases second with atA | offA
      · pcases atA with ⟨za, _⟩
        psubst xa
        psymm
        pexact za
      · pcases offA with ⟨_, yo⟩
        pexfalso
        papply eNeOne
        ptrans y
        · psymm
          pexact ye
        · pexact yo
    · pcases offA with ⟨nxa, yo⟩
      pcases second with atA | offA
      · pcases atA with ⟨_, ye⟩
        pexfalso
        papply eNeOne
        ptrans y
        · psymm
          pexact ye
        · pexact yo
      · pcases offA with ⟨nza, _⟩
        phave xCases : x = a ∨ x = b
        · papply unorderedPair_mem_cases[a, b, p, x]
          · pexact pair
          · pexact hx
        phave zCases : z = a ∨ z = b
        · papply unorderedPair_mem_cases[a, b, p, z]
          · pexact pair
          · pexact hz
        pcases xCases with xa | xb
        · pexfalso
          papply nxa
          pexact xa
        · pcases zCases with za | zb
          · pexfalso
            papply nza
            pexact za
          · psubst xb
            psymm
            pexact zb

fol_theorem omega_subset_powerset : ZF ⊢ ∀ w a p, omega(w) → (subset w a) →
    (powerset a p) → (subset w p) := by
  pintro w a p hw sub power n hn
  papply power[n]
  pintro i hi
  papply sub[i]
  papply mem_of_mem_of_ordinal[w, n, i]
  · papply ordinal_omega[w]
    pexact hw
  · pexact hn
  · pexact hi

fol_theorem infinite_of_omega_subset : ZF ⊢ ∀ w a, omega(w) → (subset w a) → infinite(a) := by
  pintro w a hw sub finite
  pcases finite with ⟨n, hn, eq⟩
  papply not_injectsInto_of_mem_cardinal[n, w]
  · papply cardinal_omega[w]
    pexact hw
  · papply hw[n]
    pexact hn
  · papply injectsInto_trans[w, a, n]
    · papply injectsInto_of_subset[w, a]
      pexact sub
    · papply injectsInto_of_equinumerous[a, n]
      papply equinumerous_symm[n, a]
      pexact eq

end ZF

/-!
## Countable squares and shifting finite ordinals
- `ZF.cartesianProduct_omega_injectsInto` embeds `ω × ω` into `ω` via Cantor pairing.
- `ZF.successor_injectsInto_of_omega_subset` embeds the ordinal successor of `d` back into `d`
  whenever `ω ⊆ d`.
- `ZF.omega_subset_of_infinite_ordinal` and `ZF.limitOrdinal_of_infinite_cardinal` show that
  every infinite ordinal contains `ω` and every infinite cardinal is a limit ordinal.
-/

namespace SetTheory

/-- On the finite ordinals, shift to the successor. Leave all other ordinals in place. -/
fol_def shiftFiniteOrdinal over SetTheory : formula of 2 := fun x y =>
  (finiteOrdinal x) ∧ (successor x y) ∨ ¬ (finiteOrdinal x) ∧ y = x

end SetTheory

namespace ZF

open SetTheory

/-- The Cantor pairing function sends each ordered pair of finite ordinals to a finite ordinal. -/
fol_theorem cartesianProduct_omega_injectsInto : ZF ⊢ ∀ w c,
    omega(w) → cartesianProduct(w, w, c) → injectsInto(c, w) := by
  pintro w c hw product
  papply (injectsInto_of_relation (fun p n => ∃ i j, (orderedPair i j p) ∧ (natPair i j n)))[c, w]
  · pintro p hp
    phave coords : ∃ i j, i ∈ w ∧ j ∈ w ∧ (orderedPair i j p)
    · papply product[p]
      pexact hp
    pcases coords with ⟨i, j, hi, hj, pair⟩
    phave num : ∃ n, (finiteOrdinal n) ∧ (natPair i j n)
    · papply exists_natPair[i, j]
      · papply hw[i]
        pexact hi
      · papply hw[j]
        pexact hj
    pcases num with ⟨n, hn, code⟩
    pexists n
    pconstructor
    · papply hw[n]
      pexact hn
    pconstructor
    · pexists i
      pexists j
      pconstructor
      · pexact pair
      · pexact code
    · pintro m hm
      pcases hm with ⟨k, l, other, codeM⟩
      phave coords : k = i ∧ l = j
      · papply orderedPair_inj[k, l, i, j, p]
        · pexact other
        · pexact pair
      pcases coords with ⟨first, second⟩
      prw [first, second] at codeM
      papply natPair_unique[i, j, m, n]
      · pexact codeM
      · pexact code
  · pintro p q n hp hq codeP codeQ
    pcases codeP with ⟨i, j, pairP, numP⟩
    pcases codeQ with ⟨k, l, pairQ, numQ⟩
    phave coords : k = i ∧ l = j
    · papply natPair_injective[k, l, i, j, n]
      · pexact numQ
      · pexact numP
    pcases coords with ⟨first, second⟩
    prw [first, second] at pairQ
    papply orderedPair_unique[i, j, p, q]
    · pexact pairP
    · pexact pairQ

fol_theorem shiftFiniteOrdinal_unique : ZF ⊢ ∀ x y z,
    shiftFiniteOrdinal(x, y) → shiftFiniteOrdinal(x, z) → y = z := by
  pintro x y z first second
  pcases first with ⟨finite, step⟩ | ⟨infinite, same⟩
  · pcases second with ⟨_, stepZ⟩ | ⟨denied, _⟩
    · papply successor_unique[x, y, z]
      · pexact step
      · pexact stepZ
    · pexfalso
      papply denied
      pexact finite
  · pcases second with ⟨finite, _⟩ | ⟨_, eq⟩
    · pexfalso
      papply infinite
      pexact finite
    · prw [same, eq]

fol_theorem shiftFiniteOrdinal_injective : ZF ⊢ ∀ x z y,
    shiftFiniteOrdinal(x, y) → shiftFiniteOrdinal(z, y) → x = z := by
  pintro x z y first second
  pcases first with ⟨fx, sx⟩ | ⟨nx, ex⟩
  · pcases second with ⟨_, sz⟩ | ⟨nz, ez⟩
    · papply successor_inj[x, z, y]
      · pexact sx
      · pexact sz
    · pexfalso
      papply nz
      prw [← ez]
      papply finiteOrdinal_successor[x, y]
      · pexact fx
      · pexact sx
  · pcases second with ⟨fz, sz⟩ | ⟨_, ez⟩
    · pexfalso
      papply nx
      prw [← ex]
      papply finiteOrdinal_successor[z, y]
      · pexact fz
      · pexact sz
    · prw [← ex, ← ez]

fol_theorem not_shiftFiniteOrdinal_empty : ZF ⊢ ∀ e x, (empty e) → ¬ shiftFiniteOrdinal(x, e) := by
  pintro e x empty shifted
  pcases shifted with ⟨_, step⟩ | ⟨infinite, eq⟩
  · papply empty[x]
    papply successor_mem_self[x, e]
    pexact step
  · papply infinite
    prw [← eq]
    papply finiteOrdinal_empty[e]
    pexact empty

/-- Shifting the finite ordinals leaves room for one more element in any ordinal containing ω
as a subset. -/
fol_theorem successor_injectsInto_of_omega_subset : ZF ⊢ ∀ w d s,
    omega(w) → (subset w d) → (successor d s) → injectsInto(s, d) := by
  pintro w d s hw sub step
  pcases ZF.emptySet with ⟨e, empty⟩
  phave ed : e ∈ d
  · papply sub[e]
    papply hw[e]
    papply finiteOrdinal_empty[e]
    pexact empty
  papply (injectsInto_of_relation (fun x y =>
    x ∈ d ∧ shiftFiniteOrdinal(x, y) ∨ x = d ∧ y = e))[s, d]
  · pintro x hx
    phave cases : x ∈ d ∨ x = d
    · papply step[x]
      pexact hx
    pcases cases with member | eq
    · phave existsShift : ∃ y, y ∈ d ∧ shiftFiniteOrdinal(x, y)
      · pcontradiction
        pintro denied
        phave finite : (finiteOrdinal x)
        · pcontradiction
          pintro infinite
          papply denied
          pexists x
          pconstructor
          · pexact member
          · pright
            pconstructor
            · pexact infinite
            · prefl
        pcases successor_exists[x] with ⟨y, succ⟩
        papply denied
        pexists y
        pconstructor
        · papply sub[y]
          papply hw[y]
          papply finiteOrdinal_successor[x, y]
          · pexact finite
          · pexact succ
        · pleft
          pconstructor
          · pexact finite
          · pexact succ
      pcases existsShift with ⟨y, yd, shift⟩
      pexists y
      pconstructor
      · pexact yd
      pconstructor
      · pleft
        pconstructor
        · pexact member
        · pexact shift
      · pintro t ht
        pcases ht with ⟨_, other⟩ | ⟨eq, _⟩
        · papply shiftFiniteOrdinal_unique[x, t, y]
          · pexact other
          · pexact shift
        · pexfalso
          papply not_mem_self[d]
          prw [eq] at member
          pexact member
    · psubst eq
      pexists e
      pconstructor
      · pexact ed
      pconstructor
      · pright
        pconstructor
        · prefl
        · prefl
      · pintro t ht
        pcases ht with ⟨impossible, _⟩ | ⟨_, same⟩
        · pexfalso
          papply not_mem_self[d]
          pexact impossible
        · pexact same
  · pintro x z y hx hz xs zs
    pcases xs with ⟨_, shiftX⟩ | ⟨xd, ye⟩
    · pcases zs with ⟨_, shiftZ⟩ | ⟨_, ye⟩
      · papply shiftFiniteOrdinal_injective[x, z, y]
        · pexact shiftX
        · pexact shiftZ
      · pexfalso
        papply not_shiftFiniteOrdinal_empty[e, x]
        · pexact empty
        · prw [← ye]
          pexact shiftX
    · pcases zs with ⟨_, shiftZ⟩ | ⟨zd, _⟩
      · pexfalso
        papply not_shiftFiniteOrdinal_empty[e, z]
        · pexact empty
        · prw [← ye]
          pexact shiftZ
      · prw [xd, zd]

fol_theorem omega_subset_of_not_finiteOrdinal : ZF ⊢ ∀ w d, omega(w) → (ordinal d) →
    ¬ (finiteOrdinal d) → (subset w d) := by
  pintro w d hw od large
  phave cmp : w ∈ d ∨ w = d ∨ d ∈ w
  · papply ordinal_trichotomy[w, d]
    · papply ordinal_omega[w]
      pexact hw
    · pexact od
  pcases cmp with lt | eq | gt
  · pintro x hx
    papply mem_of_mem_of_ordinal[d, w, x]
    · pexact od
    · pexact lt
    · pexact hx
  · psubst eq
    pintro x hx
    pexact hx
  · pexfalso
    papply large
    papply hw[d]
    pexact gt

/-- An infinite initial ordinal is a limit. Removing its last point, if it had one, would
preserve its size by shifting the finite ordinals. -/
fol_theorem limitOrdinal_of_infinite_cardinal : ZF ⊢ ∀ k, cardinal(k) → infinite(k) →
    (limitOrdinal k) := by
  pintro k card inf
  pcases card with ⟨ok, least⟩
  pcases exists_omega with ⟨w, hw⟩
  phave nk : ¬ (finiteOrdinal k)
  · papply not_finiteOrdinal_of_infinite[k]
    pexact inf
  phave wk : (subset w k)
  · papply omega_subset_of_not_finiteOrdinal[w, k]
    · pexact hw
    · pexact ok
    · pexact nk
  pconstructor
  · pexact ok
  pconstructor
  · pcases ZF.emptySet with ⟨e, he⟩
    pexists e
    papply wk[e]
    papply hw[e]
    papply finiteOrdinal_empty[e]
    pexact he
  · pintro predecessor
    pcases predecessor with ⟨d, step⟩
    phave dk : d ∈ k
    · papply successor_mem_self[d, k]
      pexact step
    papply least[d]
    · pexact dk
    · papply equinumerous_of_injectsInto[d, k]
      · papply injectsInto_of_subset[d, k]
        pintro x hx
        papply step[x]
        pleft
        pexact hx
      · papply successor_injectsInto_of_omega_subset[w, d, k]
        · pexact hw
        · papply omega_subset_of_not_finiteOrdinal[w, d]
          · pexact hw
          · papply ordinal_of_mem[k, d]
            · pexact ok
            · pexact dk
          · pintro fd
            papply nk
            papply finiteOrdinal_successor[d, k]
            · pexact fd
            · pexact step
        · pexact step

/-- ω is an initial segment of every infinite ordinal. -/
fol_theorem omega_subset_of_infinite_ordinal : ZF ⊢ ∀ w k,
    omega(w) → (ordinal k) → infinite(k) → (subset w k) := by
  pintro w k numbers ok infinite
  papply omega_subset_of_not_finiteOrdinal[w, k]
  · pexact numbers
  · pexact ok
  · papply not_finiteOrdinal_of_infinite[k]
    pexact infinite

end ZF

end FOL

end
