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
fol_theorem exists_mem_subset_subset : ZF ⊢ ∀ w a b, ordinal w → a ∈ w → b ∈ w →
    ∃ c, c ∈ w ∧ subset a c ∧ subset b c := by
  pintro w a b ow ha hb
  phave oa := ordinal_of_mem(w, a)[ow, ha]
  phave ob := ordinal_of_mem(w, b)[ow, hb]
  pcases ordinal_trichotomy(a, b)[oa, ob] with lt | eq | gt
  · pexists b
    pconstructor
    · pexact hb
    pconstructor
    · pintro y hy
      pexact mem_of_mem_of_ordinal(b, a, y)[ob, lt, hy]
    · pintro y hy
      pexact hy
  · psubst eq
    pexists b
    pconstructor
    · pexact hb
    pconstructor
    all_goals pintro y hy
    all_goals pexact hy
  · pexists a
    pconstructor
    · pexact ha
    pconstructor
    · pintro y hy
      pexact hy
    · pintro y hy
      pexact mem_of_mem_of_ordinal(a, b, y)[oa, gt, hy]

/-- If each of finitely many classes has a bound below a nonzero ordinal w, a single
bound below w works for all of them. -/
fol_theorem bounded_of_finiteOrdinal (P : formula of 2) : ZF ⊢ ∀ w, ordinal w →
    (∃ b, b ∈ w) → ∀ n, finiteOrdinal n →
    (∀ i, i ∈ n → ∃ b, b ∈ w ∧ ∀ y, P(i, y) → y ∈ b) →
    ∃ b, b ∈ w ∧ ∀ i y, i ∈ n → P(i, y) → y ∈ b := by
  pintro w ow inhabited n fn
  pinduction n using finiteOrdinal_induction
  · pintro e empty bounds
    pcases inhabited with ⟨b, hb⟩
    pexists b
    pconstructor
    · pexact hb
    · pintro i y hi hy
      pexact false_elim[empty(i)[hi]]
  · pintro j k finite step earlier bounds
    phave old : ∃ a, a ∈ w ∧ ∀ i y, i ∈ j → P(i, y) → y ∈ a
    · papply earlier
      pintro i hi
      pexact bounds(i)[and_right[step(i), or_left[hi]]]
    pcases old with ⟨a, ha, below⟩
    pcases bounds(j)[successor_mem_self(j, k)[step]] with ⟨b, hb, atLast⟩
    pcases exists_mem_subset_subset(w, a, b)[ow, ha, hb] with ⟨c, hc, ac, bc⟩
    pexists c
    pconstructor
    · pexact hc
    · pintro i y hi hy
      pcases and_left[step(i), hi] with prev | eq
      · pexact ac(y)[below(i, y)[prev, hy]]
      · prw [eq] at hy
        pexact bc(y)[atLast(y)[hy]]
  · pexact fn

/-- The ordinal ω is a cardinal because a function from a finite ordinal to ω has bounded range. -/
fol_theorem cardinal_omega : ZF ⊢ ∀ w, omega(w) → cardinal(w) := by
  pintro w finite
  pcases limitOrdinal_omega(w)[finite] with ⟨ow, inhabited, _⟩
  pconstructor
  · pexact ow
  · pintro n hn ⟨f, ⟨_, total⟩, into, onto⟩
    phave bounds := (bounded_of_finiteOrdinal (fun i y => (valueAt f i y)))(w)[ow, inhabited]
    phave bound : ∃ b, b ∈ w ∧ ∀ i y, i ∈ n → valueAt f i y → y ∈ b
    · papply bounds(n)[and_left[finite(n), hn]]
      pintro i hi
      pcases total(i)[hi] with ⟨v, hv, unique⟩
      pcases successor_exists(v) with ⟨s, step⟩
      phave fv := and_left[finite(v), into(i, v)[hi, hv]]
      pexists s
      pconstructor
      · pexact and_right[finite(s), finiteOrdinal_successor(v, s)[fv, step]]
      · pintro y hy
        psubst unique(y)[hy]
        pexact successor_mem_self(v, s)[step]
    pcases bound with ⟨b, hb, below⟩
    pcases onto(b)[hb] with ⟨x, hx, value, _⟩
    pexact not_mem_self(b)[below(x, b)[hx, value]]

fol_theorem infinite_omega : ZF ⊢ ∀ w, omega(w) → infinite(w) := by
  pintro w hw ⟨n, fn, bij⟩
  pcases cardinal_omega(w)[hw] with ⟨_, least⟩
  pexact least(n)[and_right[hw(n), fn], bij]

/-- Assign the first element of an unordered pair the tag zero and any other element tag one. -/
fol_theorem unorderedPair_injectsInto_omega : ZF ⊢ ∀ a b p w,
    unorderedPair a b p → omega(w) → injectsInto(p, w) := by
  pintro a b p w pair numbers
  pcases ZF.emptySet with ⟨e, he⟩
  pcases finiteOrdinal_empty_successor_exists(e)[he] with ⟨one, _, eOne, finiteOne⟩
  phave eNeOne : ¬ e = one
  · pintro same
    prw [← same] at eOne
    pexact he(e)[eOne]
  phave ew : e ∈ w := and_right[numbers(e), finiteOrdinal_empty(e)[he]]
  phave oneW : one ∈ w := and_right[numbers(one), finiteOne]
  papply (injectsInto_of_relation (fun x y =>
    (x = a ∧ y = e) ∨ (¬ (x = a) ∧ y = one)))(p, w)
  · pintro x hx
    phave cases : x = a ∨ ¬ x = a
    · pcontradiction
      pintro none
      pexact and_left[none, and_right[none]]
    pcases cases with eq | ne
    · pexists e
      pconstructor
      · pexact ew
      pconstructor
      · pexact or_left[⟨eq, rfl⟩]
      · pintro t (⟨_, ht⟩ | ⟨bad, _⟩)
        · pexact ht
        · pexact false_elim[bad[eq]]
    · pexists one
      pconstructor
      · pexact oneW
      pconstructor
      · pexact or_right[⟨ne, rfl⟩]
      · pintro t (⟨bad, _⟩ | ⟨_, ht⟩)
        · pexact false_elim[ne[bad]]
        · pexact ht
  · pintro x z y hx hz (⟨xa, xe⟩ | ⟨nxa, xo⟩) (⟨za, ze⟩ | ⟨nza, zo⟩)
    · psubst xa
      pexact eq_symm[za]
    · prw [xe] at zo
      pexact false_elim[eNeOne[zo]]
    · prw [ze] at xo
      pexact false_elim[eNeOne[xo]]
    · pcases unorderedPair_mem_cases(a, b, p, x)[pair, hx] with xa | xb
      · pexact false_elim[nxa[xa]]
      pcases unorderedPair_mem_cases(a, b, p, z)[pair, hz] with za | zb
      · pexact false_elim[nza[za]]
      psubst xb
      pexact eq_symm[zb]

fol_theorem omega_subset_powerset : ZF ⊢ ∀ w a p, omega(w) → subset w a →
    powerset a p → subset w p := by
  pintro w a p hw sub power n hn
  papply power(n)
  pintro i hi
  pexact sub(i)[mem_of_mem_of_ordinal(w, n, i)[ordinal_omega(w)[hw], hn, hi]]

fol_theorem infinite_of_omega_subset : ZF ⊢ ∀ w a, omega(w) → subset w a → infinite(a) := by
  pintro w a hw sub ⟨n, hn, eq⟩
  papply not_injectsInto_of_mem_cardinal(n, w)[cardinal_omega(w)[hw], and_right[hw(n), hn]]
  pexact injectsInto_trans(w, a, n)[injectsInto_of_subset(w, a)[sub],
      injectsInto_of_equinumerous(a, n)[equinumerous_symm(n, a)[eq]]]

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
  finiteOrdinal x ∧ successor x y ∨ ¬ finiteOrdinal x ∧ y = x

end SetTheory

namespace ZF

open SetTheory

/-- The Cantor pairing function sends each ordered pair of finite ordinals to a finite ordinal. -/
fol_theorem cartesianProduct_omega_injectsInto : ZF ⊢ ∀ w c,
    omega(w) → cartesianProduct(w, w, c) → injectsInto(c, w) := by
  pintro w c hw product
  papply (injectsInto_of_relation (fun p n => ∃ i j, (orderedPair i j p) ∧ (natPair i j n)))(c, w)
  · pintro p hp
    pcases and_left[product(p), hp] with ⟨i, j, hi, hj, pair⟩
    pcases exists_natPair(i, j)[and_left[hw(i), hi], and_left[hw(j), hj]] with ⟨n, hn, code⟩
    pexists n
    pconstructor
    · pexact and_right[hw(n), hn]
    pconstructor
    · pexact ⟨i, j, pair, code⟩
    · pintro m ⟨k, l, other, codeM⟩
      pcases orderedPair_inj(k, l, i, j, p)[other, pair] with ⟨first, second⟩
      prw [first, second] at codeM
      pexact natPair_unique(i, j, m, n)[codeM, code]
  · pintro p q n hp hq ⟨i, j, pairP, numP⟩ ⟨k, l, pairQ, numQ⟩
    pcases natPair_injective(k, l, i, j, n)[numQ, numP] with ⟨first, second⟩
    prw [first, second] at pairQ
    pexact orderedPair_unique(i, j, p, q)[pairP, pairQ]

fol_theorem shiftFiniteOrdinal_unique : ZF ⊢ ∀ x y z,
    shiftFiniteOrdinal(x, y) → shiftFiniteOrdinal(x, z) → y = z := by
  pintro x y z (⟨finite, step⟩ | ⟨infinite, same⟩) second
  · pcases second with ⟨_, stepZ⟩ | ⟨denied, _⟩
    · pexact successor_unique(x, y, z)[step, stepZ]
    · pexact false_elim[denied[finite]]
  · pcases second with ⟨finite, _⟩ | ⟨_, eq⟩
    · pexact false_elim[infinite[finite]]
    · prw [same, eq]

fol_theorem shiftFiniteOrdinal_injective : ZF ⊢ ∀ x z y,
    shiftFiniteOrdinal(x, y) → shiftFiniteOrdinal(z, y) → x = z := by
  pintro x z y (⟨fx, sx⟩ | ⟨nx, ex⟩) second
  · pcases second with ⟨_, sz⟩ | ⟨nz, ez⟩
    · pexact successor_inj(x, z, y)[sx, sz]
    · prw [← ez] at nz
      pexact false_elim[nz[finiteOrdinal_successor(x, y)[fx, sx]]]
  · pcases second with ⟨fz, sz⟩ | ⟨_, ez⟩
    · prw [← ex] at nx
      pexact false_elim[nx[finiteOrdinal_successor(z, y)[fz, sz]]]
    · prw [← ex, ← ez]

fol_theorem not_shiftFiniteOrdinal_empty : ZF ⊢ ∀ e x, empty e → ¬ shiftFiniteOrdinal(x, e) := by
  pintro e x empty (⟨_, step⟩ | ⟨infinite, eq⟩)
  · pexact empty(x)[successor_mem_self(x, e)[step]]
  · prw [← eq] at infinite
    pexact infinite[finiteOrdinal_empty(e)[empty]]

/-- Shifting the finite ordinals leaves room for one more element in any ordinal containing ω
as a subset. -/
fol_theorem successor_injectsInto_of_omega_subset : ZF ⊢ ∀ w d s,
    omega(w) → subset w d → successor d s → injectsInto(s, d) := by
  pintro w d s hw sub step
  pcases ZF.emptySet with ⟨e, empty⟩
  phave ed : e ∈ d := sub(e)[and_right[hw(e), finiteOrdinal_empty(e)[empty]]]
  papply (injectsInto_of_relation (fun x y =>
    x ∈ d ∧ shiftFiniteOrdinal(x, y) ∨ x = d ∧ y = e))(s, d)
  · pintro x hx
    pcases and_left[step(x), hx] with member | eq
    · phave existsShift : ∃ y, y ∈ d ∧ shiftFiniteOrdinal(x, y)
      · pcontradiction
        pintro denied
        phave finite : finiteOrdinal x
        · pcontradiction
          pintro infinite
          pexact denied[⟨x, member, or_right[⟨infinite, rfl⟩]⟩]
        pcases successor_exists(x) with ⟨y, succ⟩
        phave yd := sub(y)[and_right[hw(y), finiteOrdinal_successor(x, y)[finite, succ]]]
        pexact denied[⟨y, yd, or_left[⟨finite, succ⟩]⟩]
      pcases existsShift with ⟨y, yd, shift⟩
      pexists y
      pconstructor
      · pexact yd
      pconstructor
      · pexact or_left[⟨member, shift⟩]
      · pintro t (⟨_, other⟩ | ⟨eq, _⟩)
        · pexact shiftFiniteOrdinal_unique(x, t, y)[other, shift]
        · prw [eq] at member
          pexact false_elim[not_mem_self(d)[member]]
    · psubst eq
      pexists e
      pconstructor
      · pexact ed
      pconstructor
      · pexact or_right[⟨rfl, rfl⟩]
      · pintro t (⟨impossible, _⟩ | ⟨_, same⟩)
        · pexact false_elim[not_mem_self(d)[impossible]]
        · pexact same
  · pintro x z y hx hz (⟨_, shiftX⟩ | ⟨xd, ye⟩) zs
    · pcases zs with ⟨_, shiftZ⟩ | ⟨_, ye⟩
      · pexact shiftFiniteOrdinal_injective(x, z, y)[shiftX, shiftZ]
      · prw [ye] at shiftX
        pexact false_elim[not_shiftFiniteOrdinal_empty(e, x)[empty, shiftX]]
    · pcases zs with ⟨_, shiftZ⟩ | ⟨zd, _⟩
      · prw [ye] at shiftZ
        pexact false_elim[not_shiftFiniteOrdinal_empty(e, z)[empty, shiftZ]]
      · prw [xd, zd]

fol_theorem omega_subset_of_not_finiteOrdinal : ZF ⊢ ∀ w d, omega(w) → ordinal d →
    ¬ finiteOrdinal d → subset w d := by
  pintro w d hw od large
  pcases ordinal_trichotomy(w, d)[ordinal_omega(w)[hw], od] with lt | eq | gt
  · pintro x hx
    pexact mem_of_mem_of_ordinal(d, w, x)[od, lt, hx]
  · psubst eq
    pintro x hx
    pexact hx
  · pexact false_elim[large[and_left[hw(d), gt]]]

/-- An infinite initial ordinal is a limit. Removing its last point, if it had one, would
preserve its size by shifting the finite ordinals. -/
fol_theorem limitOrdinal_of_infinite_cardinal : ZF ⊢ ∀ k, cardinal(k) → infinite(k) →
    limitOrdinal k := by
  pintro k ⟨ok, least⟩ inf
  pcases exists_omega with ⟨w, hw⟩
  phave nk : ¬ finiteOrdinal k := not_finiteOrdinal_of_infinite(k)[inf]
  phave wk : subset w k := omega_subset_of_not_finiteOrdinal(w, k)[hw, ok, nk]
  pconstructor
  · pexact ok
  pconstructor
  · pcases ZF.emptySet with ⟨e, he⟩
    pexact ⟨e, wk(e)[and_right[hw(e), finiteOrdinal_empty(e)[he]]]⟩
  · pintro ⟨d, step⟩
    phave dk : d ∈ k := successor_mem_self(d, k)[step]
    papply least(d)[dk]
    papply equinumerous_of_injectsInto(d, k)
    · papply injectsInto_of_subset(d, k)
      pintro x hx
      pexact and_right[step(x), or_left[hx]]
    · papply successor_injectsInto_of_omega_subset(w, d, k)[hw]
      · papply omega_subset_of_not_finiteOrdinal(w, d)[hw, ordinal_of_mem(k, d)[ok, dk]]
        pintro fd
        pexact nk[finiteOrdinal_successor(d, k)[fd, step]]
      · pexact step

/-- ω is an initial segment of every infinite ordinal. -/
fol_theorem omega_subset_of_infinite_ordinal : ZF ⊢ ∀ w k,
    omega(w) → ordinal k → infinite(k) → subset w k := by
  pintro w k numbers ok infinite
  pexact omega_subset_of_not_finiteOrdinal(w, k)[numbers, ok,
      not_finiteOrdinal_of_infinite(k)[infinite]]

end ZF

end FOL

end
