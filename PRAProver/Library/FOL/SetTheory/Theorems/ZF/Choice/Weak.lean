module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Cardinal.Countable
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Choice.Function
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Choice.Zorn

/-!
# Weak choice principles: dependent choice, countable choice, and the partition principle

`ZF` proves that the axiom of choice gives the principle of dependent choice `DC`, that
dependent choice gives the axiom of countable choice `CC`, and that the axiom of choice gives
the partition principle `PP`. The consequences of countable choice are proved in `ZF` with `CC`
as a hypothesis, placed after the universal quantifiers of the statement.

The implications:
- `DC_of_AC` iterates a choice graph of the relation along the finite ordinals.
- `exists_choiceExtension` extends a partial choice function on a countable family by one step.
- `choiceExtension_defined_below_successor` shows that such a step reaches the next index.
- `choiceFunction_of_partialChoice_sequence` reads a choice function off a sequence of partial
  choice functions.
- `CC_of_DC` applies dependent choice to the partial choice functions on a countable family.
- `CC_of_AC` restricts the axiom of choice to countable families.
- `PP_of_AC` turns a right inverse of a surjection into an injection.

Consequences of countable choice:
- `exists_choice_graph_of_countable` selects a value of a total relation at every member of a
  countable set.
- `countable_sUnion` shows that the union of a countable family of countable sets is countable.
- `omega_injectsInto_of_infinite` injects the set of finite ordinals into every infinite set.
- `infinite_iff_omega_injectsInto` states that a set is infinite exactly when the set of finite
  ordinals injects into it.
-/

pra

namespace FOL

namespace SetTheory

/-- The graph `k` is the next step after the partial choice function `g` on the family `a`,
whose members are indexed by the injection `e`. If `g` has no value at some member of `a`, let
`x` be the one with the least index `j` among them; then `k` adds one pair `(x, v)` with
`v ∈ x` to `g`. If `g` has a value at every member of `a`, then `k` is `g`. -/
fol_def choiceExtension over SetTheory : formula of 4 := fun a e g k =>
  (∃ x v q j, x ∈ a ∧ valueAt e x j ∧ (¬ ∃ y, valueAt g x y) ∧
      (∀ z i, z ∈ a → valueAt e z i → i ∈ j → ∃ y, valueAt g z y) ∧
      v ∈ x ∧ orderedPair x v q ∧ insert(g, q, k)) ∨
    (∀ x, x ∈ a → ∃ y, valueAt g x y) ∧ k = g

end SetTheory

namespace ZF

open SetTheory

/-! ## Dependent choice from the axiom of choice -/

/-- The axiom of choice gives dependent choice. A choice graph `g` selects for each member of
`a` a member related to it, and iterating `g` from any member of `a` gives the sequence. -/
fol_theorem DC_of_AC : ZF ⊢ AC → DC := by
  pintro choice a r w hw inhabited entire
  pcases inhabited with ⟨start, startA⟩
  phave selection : ∃ g, functionOn g a ∧
      ∀ x y, x ∈ a → valueAt g x y → y ∈ a ∧ valueAt r x y
  · papply (exists_choice_graph (fun x y => valueAt r x y))[a, a]
    · pexact choice
    · pexact entire
  pcases selection with ⟨g, graph, values⟩
  phave iterations : ∀ b naturals, (∀ n, n ∈ naturals ↔ finiteOrdinal n) →
      ∃ f, functionOn f naturals ∧ (∀ z, empty z → valueAt f z b) ∧
        ∀ n m u v, n ∈ naturals → successor n m →
          valueAt f n u → valueAt f m v → (valueAt g u v ∨ u ∉ a ∧ v = u)
  · papply (exists_omega_iteration (fun u v => valueAt g u v ∨ u ∉ a ∧ v = u))
    pintro u
    phave cases : u ∈ a ∨ u ∉ a
    · pcontradiction
      pintro neither
      papply neither
      pright
      pintro ua
      papply neither
      pleft
      pexact ua
    pcases cases with ua | outside
    · phave entry : ∃ v, valueAt g u v ∧ ∀ z, valueAt g u z → z = v
      · pcases graph with ⟨_, total⟩
        papply total[u]
        pexact ua
      pcases entry with ⟨v, gv, unique⟩
      pexists v
      pconstructor
      · pleft
        pexact gv
      · pintro z other
        pcases other with gz | ⟨outside, _⟩
        · papply unique[z]
          pexact gz
        · pexfalso
          papply outside
          pexact ua
    · pexists u
      pconstructor
      · pright
        pconstructor
        · pexact outside
        · prefl
      · pintro z other
        pcases other with gz | ⟨_, zu⟩
        · pexfalso
          papply outside
          papply mem_of_valueAt[g, a, u, z]
          · pexact graph
          · pexact gz
        · pexact zu
  phave iteration : ∃ f, functionOn f w ∧ (∀ z, empty z → valueAt f z start) ∧
      ∀ n m u v, n ∈ w → successor n m →
        valueAt f n u → valueAt f m v → (valueAt g u v ∨ u ∉ a ∧ v = u)
  · papply iterations[start, w]
    pexact hw
  pcases iteration with ⟨f, fGraph, initial, steps⟩
  phave inA : ∀ n, finiteOrdinal n → ∀ x, valueAt f n x → x ∈ a
  · papply (finiteOrdinal_induction (fun n => ∀ x, valueAt f n x → x ∈ a))
    · pintro z hz x value
      phave same : x = start
      · papply valueAt_unique[f, w, z, x, start]
        · pexact fGraph
        · papply hw[z]
          papply finiteOrdinal_empty[z]
          pexact hz
        · pexact value
        · papply initial[z]
          pexact hz
      prw [same]
      pexact startA
    · pintro j k fj step ih x value
      phave jw : j ∈ w
      · papply hw[j]
        pexact fj
      phave entry : ∃ u, valueAt f j u ∧ ∀ z, valueAt f j z → z = u
      · pcases fGraph with ⟨_, total⟩
        papply total[j]
        pexact jw
      pcases entry with ⟨u, fu, _⟩
      phave ua : u ∈ a
      · papply ih[u]
        pexact fu
      phave link : valueAt g u x ∨ u ∉ a ∧ x = u
      · papply steps[j, k, u, x]
        · pexact jw
        · pexact step
        · pexact fu
        · pexact value
      pcases link with gx | ⟨outside, _⟩
      · phave parts : x ∈ a ∧ valueAt r u x
        · papply values[u, x]
          · pexact ua
          · pexact gx
        pcases parts with ⟨xa, _⟩
        pexact xa
      · pexfalso
        papply outside
        pexact ua
  phave valuesInA : ∀ n x, valueAt f n x → x ∈ a
  · pintro n x value
    phave atN : ∀ y, valueAt f n y → y ∈ a
    · papply inA[n]
      papply hw[n]
      papply mem_of_valueAt[f, w, n, x]
      · pexact fGraph
      · pexact value
    papply atN[x]
    pexact value
  pexists f
  pconstructor
  · pexact fGraph
  · pconstructor
    · pexact valuesInA
    · pintro n m x y step fx fy
      phave xa : x ∈ a
      · papply valuesInA[n, x]
        pexact fx
      phave link : valueAt g x y ∨ x ∉ a ∧ y = x
      · papply steps[n, m, x, y]
        · papply mem_of_valueAt[f, w, n, x]
          · pexact fGraph
          · pexact fx
        · pexact step
        · pexact fx
        · pexact fy
      pcases link with gy | ⟨outside, _⟩
      · phave parts : y ∈ a ∧ valueAt r x y
        · papply values[x, y]
          · pexact xa
          · pexact gy
        pcases parts with ⟨_, related⟩
        pexact related
      · pexfalso
        papply outside
        pexact xa

/-! ## Countable choice from dependent choice

Let `e` inject the family `a` of nonempty sets into the finite ordinals. Dependent choice is
applied to the partial choice functions on `a`, with the relation `choiceExtension`: each step
adds a value at the member of least index that has none. Along the resulting sequence, the
members of index below `n` all have values after finitely many steps. The choice function takes
at each member `x` the value given by the first graph of the sequence that has a value at `x`.
-/

/-- Every partial choice function `g` on a family `a` of nonempty sets that injects into an
ordinal has a next step `k`, which is again a partial choice function contained in the product
`c` of `a` and its union. -/
fol_theorem exists_choiceExtension : ZF ⊢ ∀ a e w u c g, ordinal w →
    injectiveGraph(e, a, w) → (∀ x, x ∈ a → ∃ v, v ∈ x) → sUnion a u →
    cartesianProduct(a, u, c) → partialChoice(g) → subset g c →
    ∃ k, choiceExtension(a, e, g, k) ∧ partialChoice(k) ∧ subset k c := by
  pintro a e w u c g ow injection inhabited un product choice gc
  phave cases : (∀ x, x ∈ a → ∃ y, valueAt g x y) ∨ ¬ ∀ x, x ∈ a → ∃ y, valueAt g x y
  · pcontradiction
    pintro neither
    papply neither
    pright
    pintro everywhere
    papply neither
    pleft
    pexact everywhere
  pcases cases with everywhere | missing
  · pexists g
    pconstructor
    · pright
      pconstructor
      · pexact everywhere
      · prefl
    · pconstructor
      · pexact choice
      · pexact gc
  · pcases injection with ⟨eGraph, into, _⟩
    phave least : ∃ j, ordinal j ∧ (∃ x, x ∈ a ∧ valueAt e x j ∧ ¬ ∃ y, valueAt g x y) ∧
        ∀ i, i ∈ j → ¬ ∃ x, x ∈ a ∧ valueAt e x i ∧ ¬ ∃ y, valueAt g x y
    · papply (exists_least_ordinal
        (fun j => ∃ x, x ∈ a ∧ valueAt e x j ∧ ¬ ∃ y, valueAt g x y))
      pcontradiction
      pintro absent
      papply missing
      pintro x xa
      pcontradiction
      pintro undefined
      papply absent
      phave entry : ∃ j, valueAt e x j ∧ ∀ z, valueAt e x z → z = j
      · pcases eGraph with ⟨_, total⟩
        papply total[x]
        pexact xa
      pcases entry with ⟨j, ej, _⟩
      pexists j
      pconstructor
      · papply ordinal_of_mem[w, j]
        · pexact ow
        · papply into[x, j]
          · pexact xa
          · pexact ej
      · pexists x
        pconstructor
        · pexact xa
        · pconstructor
          · pexact ej
          · pexact undefined
    pcases least with ⟨j, _, ⟨x, xa, ej, undefined⟩, minimal⟩
    phave member : ∃ v, v ∈ x
    · papply inhabited[x]
      pexact xa
    pcases member with ⟨v, vx⟩
    pcases orderedPair_exists[x, v] with ⟨q, pair⟩
    pcases insert_exists[g, q] with ⟨k, ins⟩
    pexists k
    pconstructor
    · pleft
      pexists x
      pexists v
      pexists q
      pexists j
      pconstructor
      · pexact xa
      · pconstructor
        · pexact ej
        · pconstructor
          · pexact undefined
          · pconstructor
            · pintro z i za ei ij
              pcontradiction
              pintro absent
              papply minimal[i]
              · pexact ij
              · pexists z
                pconstructor
                · pexact za
                · pconstructor
                  · pexact ei
                  · pexact absent
            · pconstructor
              · pexact vx
              · pconstructor
                · pexact pair
                · pexact ins
    · pconstructor
      · papply partialChoice_insert[g, x, v, q, k]
        · pexact choice
        · pexact undefined
        · pexact vx
        · pexact pair
        · pexact ins
      · pintro t tk
        phave side : t ∈ g ∨ t = q
        · papply ins[t]
          pexact tk
        pcases side with tg | tq
        · papply gc[t]
          pexact tg
        · prw [tq]
          papply product[q]
          pexists x
          pexists v
          pconstructor
          · pexact xa
          · pconstructor
            · papply un[v]
              pexists x
              pconstructor
              · pexact xa
              · pexact vx
            · pexact pair

/-- One step of `choiceExtension` reaches the next index. If `g` has a value at every member of
`a` with index below `n`, then its next step `h` has a value at every member with index below
the successor `m` of `n`. -/
fol_theorem choiceExtension_defined_below_successor : ZF ⊢ ∀ a e w g h n m, ordinal w →
    injectiveGraph(e, a, w) → choiceExtension(a, e, g, h) → ordinal n → successor n m →
    (∀ x j, x ∈ a → valueAt e x j → j ∈ n → ∃ y, valueAt g x y) →
    ∀ x j, x ∈ a → valueAt e x j → j ∈ m → ∃ y, valueAt h x y := by
  pintro a e w g h n m ow injection extension on step below x j xa ej jm
  pcases injection with ⟨_, into, injective⟩
  pcases extension with
    ⟨first, v, t, i, firstA, ei, undefined, minimal, _, pair, ins⟩ | ⟨everywhere, same⟩
  · phave old : ∀ y, valueAt g x y → ∃ y, valueAt h x y
    · pintro y value
      pexists y
      papply valueAt_of_subset[g, h, x, y]
      · pintro d dg
        papply ins[d]
        pleft
        pexact dg
      · pexact value
    phave side : j ∈ n ∨ j = n
    · papply step[j]
      pexact jm
    pcases side with jn | jeq
    · phave value : ∃ y, valueAt g x y
      · papply below[x, j]
        · pexact xa
        · pexact ej
        · pexact jn
      pcases value with ⟨y, gy⟩
      papply old[y]
      pexact gy
    · phave cases : (∃ y, valueAt g x y) ∨ ¬ ∃ y, valueAt g x y
      · pcontradiction
        pintro neither
        papply neither
        pright
        pintro defined
        papply neither
        pleft
        pexact defined
      pcases cases with defined | absent
      · pcases defined with ⟨y, gy⟩
        papply old[y]
        pexact gy
      · phave compare : i ∈ n ∨ i = n ∨ n ∈ i
        · papply ordinal_trichotomy[i, n]
          · papply ordinal_of_mem[w, i]
            · pexact ow
            · papply into[first, i]
              · pexact firstA
              · pexact ei
          · pexact on
        pcases compare with lt | eq | gt
        · pexfalso
          papply undefined
          papply below[first, i]
          · pexact firstA
          · pexact ei
          · pexact lt
        · phave sameMember : first = x
          · papply injective[first, x, i]
            · pexact firstA
            · pexact xa
            · pexact ei
            · prw [eq, ← jeq]
              pexact ej
          pexists v
          papply valueAt_of_orderedPair[h, x, v, t]
          · papply ins[t]
            pright
            prefl
          · prw [← sameMember]
            pexact pair
        · pexfalso
          papply absent
          papply minimal[x, j]
          · pexact xa
          · pexact ej
          · prw [jeq]
            pexact gt
  · prw [same]
    papply everywhere[x]
    pexact xa

/-- A sequence `f` of partial choice functions, indexed by an ordinal `w`, gives a choice
function on a family `a` when each member of `a` has a value in some graph of the sequence. The
value at `x` is the one given by the first graph that has a value at `x`. -/
fol_theorem choiceFunction_of_partialChoice_sequence : ZF ⊢ ∀ a f w, ordinal w →
    functionOn f w → (∀ k g, valueAt f k g → partialChoice(g)) →
    (∀ x, x ∈ a → ∃ k g, valueAt f k g ∧ ∃ y, valueAt g x y) →
    ∃ s, choiceFunction(a, s) := by
  pintro a f w ow fGraph choices covered
  papply (choice_function_of_unique_selection (fun x y => ∃ k g, valueAt f k g ∧
    valueAt g x y ∧ ∀ i h, i ∈ k → valueAt f i h → ¬ ∃ z, valueAt h x z))[a]
  pintro x xa
  phave stage : ∃ k g, valueAt f k g ∧ ∃ y, valueAt g x y
  · papply covered[x]
    pexact xa
  pcases stage with ⟨start, first, atStart, defined⟩
  phave least : ∃ k, ordinal k ∧ (∃ g, valueAt f k g ∧ ∃ y, valueAt g x y) ∧
      ∀ i, i ∈ k → ¬ ∃ g, valueAt f i g ∧ ∃ y, valueAt g x y
  · papply (exists_least_ordinal (fun k => ∃ g, valueAt f k g ∧ ∃ y, valueAt g x y))
    pexists start
    pconstructor
    · papply ordinal_of_mem[w, start]
      · pexact ow
      · papply mem_of_valueAt[f, w, start, first]
        · pexact fGraph
        · pexact atStart
    · pexists first
      pconstructor
      · pexact atStart
      · pexact defined
  pcases least with ⟨k, ok, ⟨g, fg, y, gy⟩, minimal⟩
  phave kw : k ∈ w
  · papply mem_of_valueAt[f, w, k, g]
    · pexact fGraph
    · pexact fg
  phave choice : partialChoice(g)
  · papply choices[k, g]
    pexact fg
  pcases choice with ⟨members, single⟩
  pexists y
  pconstructor
  · pexists k
    pexists g
    pconstructor
    · pexact fg
    · pconstructor
      · pexact gy
      · pintro i h ik fh value
        papply minimal[i]
        · pexact ik
        · pexists h
          pconstructor
          · pexact fh
          · pexact value
  · pconstructor
    · papply members[x, y]
      pexact gy
    · pintro z selected
      pcases selected with ⟨l, h, fh, hz, minimalL⟩
      phave compare : k ∈ l ∨ k = l ∨ l ∈ k
      · papply ordinal_trichotomy[k, l]
        · pexact ok
        · papply ordinal_of_mem[w, l]
          · pexact ow
          · papply mem_of_valueAt[f, w, l, h]
            · pexact fGraph
            · pexact fh
      pcases compare with lt | eq | gt
      · pexfalso
        papply minimalL[k, g]
        · pexact lt
        · pexact fg
        · pexists y
          pexact gy
      · phave same : h = g
        · papply valueAt_unique[f, w, k, h, g]
          · pexact fGraph
          · pexact kw
          · prw [eq]
            pexact fh
          · pexact fg
        papply single[x, z, y]
        · prw [← same]
          pexact hz
        · pexact gy
      · pexfalso
        papply minimal[l]
        · pexact gt
        · pexists h
          pconstructor
          · pexact fh
          · pexists z
            pexact hz

/-- Dependent choice gives countable choice. -/
fol_theorem CC_of_DC : ZF ⊢ DC → CC := by
  pintro dc a count inhabited
  pcases count with ⟨w, hw, e, injection⟩
  phave ow : ordinal w
  · papply ordinal_omega[w]
    pexact hw
  pcases ZF.unionSet[a] with ⟨u, un⟩
  pcases exists_cartesianProduct[a, u] with ⟨c, product⟩
  pcases ZF.powerSet[c] with ⟨p, power⟩
  pcases (separate (fun b g => partialChoice(g)))[p] with ⟨s, hs⟩
  pcases exists_cartesianProduct[s, s] with ⟨q, square⟩
  phave extensions : ∃ r, subset r q ∧
      ∀ g k, valueAt r g k ↔ g ∈ s ∧ k ∈ s ∧ choiceExtension(a, e, g, k)
  · papply (exists_subrelation (fun g k => choiceExtension(a, e, g, k)))[s, s, q]
    pexact square
  pcases extensions with ⟨r, _, rel⟩
  phave sequence : ∃ f, functionOn f w ∧ (∀ n g, valueAt f n g → g ∈ s) ∧
      ∀ n m g k, successor n m → valueAt f n g → valueAt f m k → valueAt r g k
  · papply dc[s, r, w]
    · pexact hw
    · pcases ZF.emptySet with ⟨z, hz⟩
      pexists z
      papply hs[z]
      pconstructor
      · papply power[z]
        pintro t tz
        pexfalso
        papply hz[t]
        pexact tz
      · pconstructor
        · pintro x y value
          pcases value with ⟨t, tz, _⟩
          pexfalso
          papply hz[t]
          pexact tz
        · pintro x y l first second
          pcases first with ⟨t, tz, _⟩
          pexfalso
          papply hz[t]
          pexact tz
    · pintro g gs
      phave parts : g ∈ p ∧ partialChoice(g)
      · papply hs[g]
        pexact gs
      pcases parts with ⟨gp, choice⟩
      phave extension : ∃ k, choiceExtension(a, e, g, k) ∧ partialChoice(k) ∧ subset k c
      · papply exists_choiceExtension[a, e, w, u, c, g]
        · pexact ow
        · pexact injection
        · pexact inhabited
        · pexact un
        · pexact product
        · pexact choice
        · papply power[g]
          pexact gp
      pcases extension with ⟨k, step, choiceK, kc⟩
      phave ks : k ∈ s
      · papply hs[k]
        pconstructor
        · papply power[k]
          pexact kc
        · pexact choiceK
      pexists k
      pconstructor
      · pexact ks
      · papply rel[g, k]
        pconstructor
        · pexact gs
        · pconstructor
          · pexact ks
          · pexact step
  pcases sequence with ⟨f, fGraph, inS, steps⟩
  phave fTotal : ∀ n, n ∈ w → ∃ g, valueAt f n g ∧ ∀ t, valueAt f n t → t = g
  · pcases fGraph with ⟨_, total⟩
    pexact total
  phave covered : ∀ n, finiteOrdinal n → ∃ k g, valueAt f k g ∧
      ∀ x j, x ∈ a → valueAt e x j → j ∈ n → ∃ y, valueAt g x y
  · papply (finiteOrdinal_induction (fun n => ∃ k g, valueAt f k g ∧
      ∀ x j, x ∈ a → valueAt e x j → j ∈ n → ∃ y, valueAt g x y))
    · pintro z hz
      phave entry : ∃ g, valueAt f z g ∧ ∀ t, valueAt f z t → t = g
      · papply fTotal[z]
        papply hw[z]
        papply finiteOrdinal_empty[z]
        pexact hz
      pcases entry with ⟨g, fg, _⟩
      pexists z
      pexists g
      pconstructor
      · pexact fg
      · pintro x j xa ej jz
        pexfalso
        papply hz[j]
        pexact jz
    · pintro n m fn step ih
      pcases ih with ⟨k, g, fg, below⟩
      pcases successor_exists[k] with ⟨l, next⟩
      phave entry : ∃ h, valueAt f l h ∧ ∀ t, valueAt f l t → t = h
      · papply fTotal[l]
        papply hw[l]
        papply finiteOrdinal_successor[k, l]
        · papply hw[k]
          papply mem_of_valueAt[f, w, k, g]
          · pexact fGraph
          · pexact fg
        · pexact next
      pcases entry with ⟨h, fh, _⟩
      phave parts : g ∈ s ∧ h ∈ s ∧ choiceExtension(a, e, g, h)
      · papply rel[g, h]
        papply steps[k, l, g, h]
        · pexact next
        · pexact fg
        · pexact fh
      pcases parts with ⟨_, _, extension⟩
      pexists l
      pexists h
      pconstructor
      · pexact fh
      · papply choiceExtension_defined_below_successor[a, e, w, g, h, n, m]
        · pexact ow
        · pexact injection
        · pexact extension
        · pcases fn with ⟨on, _⟩
          pexact on
        · pexact step
        · pexact below
  papply choiceFunction_of_partialChoice_sequence[a, f, w]
  · pexact ow
  · pexact fGraph
  · pintro k g fg
    phave parts : g ∈ p ∧ partialChoice(g)
    · papply hs[g]
      papply inS[k, g]
      pexact fg
    pcases parts with ⟨_, choice⟩
    pexact choice
  · pintro x xa
    pcases injection with ⟨eGraph, into, _⟩
    phave entry : ∃ j, valueAt e x j ∧ ∀ z, valueAt e x z → z = j
    · pcases eGraph with ⟨_, total⟩
      papply total[x]
      pexact xa
    pcases entry with ⟨j, ej, _⟩
    pcases successor_exists[j] with ⟨n, step⟩
    phave stage : ∃ k g, valueAt f k g ∧
        ∀ x j, x ∈ a → valueAt e x j → j ∈ n → ∃ y, valueAt g x y
    · papply covered[n]
      papply finiteOrdinal_successor[j, n]
      · papply hw[j]
        papply into[x, j]
        · pexact xa
        · pexact ej
      · pexact step
    pcases stage with ⟨k, g, fg, below⟩
    pexists k
    pexists g
    pconstructor
    · pexact fg
    · papply below[x, j]
      · pexact xa
      · pexact ej
      · papply successor_mem_self[j, n]
        pexact step

/-- The axiom of choice gives countable choice, since a countable family is a family. -/
fol_theorem CC_of_AC : ZF ⊢ AC → CC := by
  pintro choice a count inhabited
  papply choice[a]
  pexact inhabited

/-! ## The partition principle from the axiom of choice -/

/-- The axiom of choice gives the partition principle. Under choice, a surjection from `a` onto
`b` has a right inverse, and a right inverse is an injection from `b` into `a`. -/
fol_theorem PP_of_AC : ZF ⊢ AC → PP := by
  pintro choice f a b surjection
  phave inverse : ∃ g, functionOn g b ∧ rightInverse(g, f)
  · phave principle : surjectionRightInverse
    · papply AC_iff_surjectionRightInverse
      pexact choice
    papply principle[f, a, b]
    pexact surjection
  pcases inverse with ⟨g, gGraph, rightInv⟩
  pcases surjection with ⟨graph, _, _⟩
  pexists g
  papply injectiveGraph_of_rightInverse[f, g, a, b]
  · pexact graph
  · pexact gGraph
  · pexact rightInv

/-! ## Consequences of countable choice -/

/-- Countable choice gives a function on a countable set `d` that selects, for every member
`b`, a value `v` in `c` with `P(b, v)`. The sets of admissible values form a countable family,
and a choice function on this family is composed with the map from `b` to its set of
values. -/
fol_theorem exists_choice_graph_of_countable (P : formula of 2) : ZF ⊢ ∀ d c, CC →
    countable(d) → (∀ b, b ∈ d → ∃ v, v ∈ c ∧ P(b, v)) →
    ∃ f, functionOn f d ∧ ∀ b v, b ∈ d → valueAt f b v → v ∈ c ∧ P(b, v) := by
  pintro d c choice count total
  pcases ZF.powerSet[c] with ⟨p, power⟩
  pcases (ZF.separate
    (fun q s => ∃ b, b ∈ d ∧ ∀ u, u ∈ s ↔ u ∈ c ∧ P(b, u)))[p] with ⟨a, ha⟩
  phave fibers : ∀ s, s ∈ a → ∃ b, b ∈ d ∧ ∀ u, u ∈ s ↔ u ∈ c ∧ P(b, u)
  · pintro s sa
    phave parts : s ∈ p ∧ ∃ b, b ∈ d ∧ ∀ u, u ∈ s ↔ u ∈ c ∧ P(b, u)
    · papply ha[s]
      pexact sa
    pcases parts with ⟨_, described⟩
    pexact described
  phave sameFiber : ∀ b s t, (∀ u, u ∈ s ↔ u ∈ c ∧ P(b, u)) →
      (∀ u, u ∈ t ↔ u ∈ c ∧ P(b, u)) → s = t
  · pintro b s t first second
    papply ZF.extensionality[s, t]
    pintro q
    pcases first[q] with ⟨fromS, intoS⟩
    pcases second[q] with ⟨fromT, intoT⟩
    pconstructor
    · pintro hq
      papply intoT
      papply fromS
      pexact hq
    · pintro hq
      papply intoS
      papply fromT
      pexact hq
  phave selector : ∃ g, choiceFunction(a, g)
  · papply choice[a]
    · papply (countable_of_partial_surjection
        (fun b s => ∀ u, u ∈ s ↔ u ∈ c ∧ P(b, u)))[d, a]
      · pexact count
      · pexact fibers
      · pexact sameFiber
    · pintro s sa
      phave described : ∃ b, b ∈ d ∧ ∀ u, u ∈ s ↔ u ∈ c ∧ P(b, u)
      · papply fibers[s]
        pexact sa
      pcases described with ⟨b, bd, hs⟩
      phave value : ∃ v, v ∈ c ∧ P(b, v)
      · papply total[b]
        pexact bd
      pcases value with ⟨v, hv⟩
      pexists v
      papply hs[v]
      pexact hv
  pcases selector with ⟨g, gGraph, chosen⟩
  phave collection : ∃ f, functionOn f d ∧ ∀ b v,
      valueAt f b v ↔ (∃ s,
        (∀ u, u ∈ s ↔ u ∈ c ∧ P(b, u)) ∧
        valueAt g s v ∧ v ∈ s) ∧ b ∈ d
  · papply (functionGraph_exists (fun b v => ∃ s,
      (∀ u, u ∈ s ↔ u ∈ c ∧ P(b, u)) ∧
      valueAt g s v ∧ v ∈ s))[d]
    pintro b bd
    phave fiber : ∃ s, ∀ u, u ∈ s ↔ u ∈ c ∧ P(b, u)
    · papply (ZF.separate (fun z u => P(b, u)))[c]
    pcases fiber with ⟨s, hs⟩
    phave sa : s ∈ a
    · papply ha[s]
      pconstructor
      · papply power[s]
        pintro v vs
        phave info : v ∈ c ∧ P(b, v)
        · papply hs[v]
          pexact vs
        pcases info with ⟨vc, _⟩
        pexact vc
      · pexists b
        pconstructor
        · pexact bd
        · pexact hs
    phave selected : ∃ v, valueAt g s v ∧ v ∈ s
    · papply chosen[s]
      pexact sa
    pcases selected with ⟨v, value, member⟩
    pexists v
    pconstructor
    · pexists s
      pconstructor
      · pexact hs
      · pconstructor
        · pexact value
        · pexact member
    · pintro t other
      pcases other with ⟨r, hr, read, _⟩
      phave same : r = s
      · papply sameFiber[b, r, s]
        · pexact hr
        · pexact hs
      prw [same] at read
      papply valueAt_unique[g, a, s, t, v]
      · pexact gGraph
      · pexact sa
      · pexact read
      · pexact value
  pcases collection with ⟨f, hf, graph⟩
  pexists f
  pconstructor
  · pexact hf
  · pintro b v bd value
    phave witnessed : (∃ s,
        (∀ u, u ∈ s ↔ u ∈ c ∧ P(b, u)) ∧
        valueAt g s v ∧ v ∈ s) ∧ b ∈ d
    · papply graph[b, v]
      pexact value
    pcases witnessed with ⟨⟨s, hs, _, member⟩, _⟩
    papply hs[v]
    pexact member

/-- Under countable choice, the union `u` of a countable family `a` of countable sets is
countable. Countable choice selects an injection of each member of `a` into the finite
ordinals. A point `y` of the union is then indexed by the pairs `(n, i)` where `n` is the index
of a member `x` of `a` containing `y` and `i` is the image of `y` under the injection selected
for `x`. -/
fol_theorem countable_sUnion : ZF ⊢ ∀ a u, CC → countable(a) →
    (∀ x, x ∈ a → countable(x)) → sUnion a u → countable(u) := by
  pintro a u choice count members un
  pcases exists_omega with ⟨w, hw⟩
  pcases exists_cartesianProduct[u, w] with ⟨c, product⟩
  pcases ZF.powerSet[c] with ⟨p, power⟩
  phave selection : ∃ g, functionOn g a ∧
      ∀ x f, x ∈ a → valueAt g x f → f ∈ p ∧ injectiveGraph(f, x, w)
  · papply (exists_choice_graph_of_countable (fun x f => injectiveGraph(f, x, w)))[a, p]
    · pexact choice
    · pexact count
    · pintro x xa
      phave small : countable(x)
      · papply members[x]
        pexact xa
      pcases small with ⟨v, hv, f, injection⟩
      phave same : v = w
      · papply omega_unique[v, w]
        · pexact hv
        · pexact hw
      prw [same] at injection
      pexists f
      pconstructor
      · papply power[f]
        pintro t tf
        pcases injection with ⟨fGraph, into, _⟩
        pcases fGraph with ⟨pairs, _⟩
        phave coords : ∃ y i, y ∈ x ∧ orderedPair y i t
        · papply pairs[t]
          pexact tf
        pcases coords with ⟨y, i, yx, pair⟩
        papply product[t]
        pexists y
        pexists i
        pconstructor
        · papply un[y]
          pexists x
          pconstructor
          · pexact xa
          · pexact yx
        · pconstructor
          · papply into[y, i]
            · pexact yx
            · papply valueAt_of_orderedPair[f, y, i, t]
              · pexact tf
              · pexact pair
          · pexact pair
      · pexact injection
  pcases selection with ⟨g, gGraph, valid⟩
  pcases count with ⟨v, hv, e, indexing⟩
  phave same : v = w
  · papply omega_unique[v, w]
    · pexact hv
    · pexact hw
  prw [same] at indexing
  pcases indexing with ⟨eGraph, eInto, eInjective⟩
  papply (countable_of_pair_partial_surjection (fun n i y => ∃ x f,
    x ∈ a ∧ valueAt e x n ∧ valueAt g x f ∧ valueAt f y i))[u, w]
  · pexact hw
  · pintro y yu
    phave source : ∃ x, x ∈ a ∧ y ∈ x
    · papply un[y]
      pexact yu
    pcases source with ⟨x, xa, yx⟩
    phave index : ∃ n, valueAt e x n ∧ ∀ t, valueAt e x t → t = n
    · pcases eGraph with ⟨_, total⟩
      papply total[x]
      pexact xa
    pcases index with ⟨n, en, _⟩
    phave entry : ∃ f, valueAt g x f ∧ ∀ t, valueAt g x t → t = f
    · pcases gGraph with ⟨_, total⟩
      papply total[x]
      pexact xa
    pcases entry with ⟨f, gf, _⟩
    phave parts : f ∈ p ∧ injectiveGraph(f, x, w)
    · papply valid[x, f]
      · pexact xa
      · pexact gf
    pcases parts with ⟨_, fGraph, into, _⟩
    phave image : ∃ i, valueAt f y i ∧ ∀ t, valueAt f y t → t = i
    · pcases fGraph with ⟨_, total⟩
      papply total[y]
      pexact yx
    pcases image with ⟨i, fi, _⟩
    pexists n
    pexists i
    pconstructor
    · papply eInto[x, n]
      · pexact xa
      · pexact en
    · pconstructor
      · papply into[y, i]
        · pexact yx
        · pexact fi
      · pexists x
        pexists f
        pconstructor
        · pexact xa
        · pconstructor
          · pexact en
          · pconstructor
            · pexact gf
            · pexact fi
  · pintro n i y z first second
    pcases first with ⟨x, f, xa, ex, gx, fy⟩
    pcases second with ⟨t, h, ta, et, atT, hz⟩
    phave sameMember : t = x
    · papply eInjective[t, x, n]
      · pexact ta
      · pexact xa
      · pexact et
      · pexact ex
    prw [sameMember] at atT
    phave sameGraph : h = f
    · papply valueAt_unique[g, a, x, h, f]
      · pexact gGraph
      · pexact xa
      · pexact atT
      · pexact gx
    prw [sameGraph] at hz
    phave parts : f ∈ p ∧ injectiveGraph(f, x, w)
    · papply valid[x, f]
      · pexact xa
      · pexact gx
    pcases parts with ⟨_, fGraph, _, injective⟩
    papply injective[y, z, i]
    · papply mem_of_valueAt[f, x, y, i]
      · pexact fGraph
      · pexact fy
    · papply mem_of_valueAt[f, x, z, i]
      · pexact fGraph
      · pexact hz
    · pexact fy
    · pexact hz

/-- Under countable choice, the set `w` of finite ordinals injects into every infinite set `a`.
Countable choice selects an injection of each finite ordinal into `a`. The points reached by
these injections form a countable subset `u` of `a`. This subset is infinite, since each finite
ordinal injects into it, so `w` injects into `u`. -/
fol_theorem omega_injectsInto_of_infinite : ZF ⊢ ∀ a w, CC → omega(w) → infinite(a) →
    injectsInto(w, a) := by
  pintro a w choice hw unbounded
  pcases exists_cartesianProduct[w, a] with ⟨c, product⟩
  pcases ZF.powerSet[c] with ⟨p, power⟩
  phave ow : ordinal w
  · papply ordinal_omega[w]
    pexact hw
  phave injections : ∀ n, finiteOrdinal n → injectsInto(n, a)
  · papply finiteOrdinal_injectsInto_of_infinite[a]
    pexact unbounded
  phave selection : ∃ g, functionOn g w ∧
      ∀ n f, n ∈ w → valueAt g n f → f ∈ p ∧ injectiveGraph(f, n, a)
  · papply (exists_choice_graph_of_countable (fun n f => injectiveGraph(f, n, a)))[w, p]
    · pexact choice
    · pexists w
      pconstructor
      · pexact hw
      · papply injectsInto_of_subset[w, w]
        pintro t ht
        pexact ht
    · pintro n nw
      phave injection : injectsInto(n, a)
      · papply injections[n]
        papply hw[n]
        pexact nw
      pcases injection with ⟨f, injection⟩
      pexists f
      pconstructor
      · papply power[f]
        pintro t tf
        pcases injection with ⟨fGraph, into, _⟩
        pcases fGraph with ⟨pairs, _⟩
        phave coords : ∃ i y, i ∈ n ∧ orderedPair i y t
        · papply pairs[t]
          pexact tf
        pcases coords with ⟨i, y, hi, pair⟩
        papply product[t]
        pexists i
        pexists y
        pconstructor
        · papply mem_of_mem_of_ordinal[w, n, i]
          · pexact ow
          · pexact nw
          · pexact hi
        · pconstructor
          · papply into[i, y]
            · pexact hi
            · papply valueAt_of_orderedPair[f, i, y, t]
              · pexact tf
              · pexact pair
          · pexact pair
      · pexact injection
  pcases selection with ⟨g, gGraph, valid⟩
  pcases (ZF.separate (fun b y => ∃ n i f, valueAt g n f ∧ valueAt f i y))[a] with ⟨u, hu⟩
  phave small : countable(u)
  · papply (countable_of_pair_partial_surjection
      (fun n i y => ∃ f, valueAt g n f ∧ valueAt f i y))[u, w]
    · pexact hw
    · pintro y yu
      phave parts : y ∈ a ∧ ∃ n i f, valueAt g n f ∧ valueAt f i y
      · papply hu[y]
        pexact yu
      pcases parts with ⟨_, n, i, f, gn, fi⟩
      phave nw : n ∈ w
      · papply mem_of_valueAt[g, w, n, f]
        · pexact gGraph
        · pexact gn
      phave checked : f ∈ p ∧ injectiveGraph(f, n, a)
      · papply valid[n, f]
        · pexact nw
        · pexact gn
      pcases checked with ⟨_, fGraph, _, _⟩
      pexists n
      pexists i
      pconstructor
      · pexact nw
      · pconstructor
        · papply mem_of_mem_of_ordinal[w, n, i]
          · pexact ow
          · pexact nw
          · papply mem_of_valueAt[f, n, i, y]
            · pexact fGraph
            · pexact fi
        · pexists f
          pconstructor
          · pexact gn
          · pexact fi
    · pintro n i y z first second
      pcases first with ⟨f, gn, fy⟩
      pcases second with ⟨h, hn, hz⟩
      phave nw : n ∈ w
      · papply mem_of_valueAt[g, w, n, f]
        · pexact gGraph
        · pexact gn
      phave sameGraph : h = f
      · papply valueAt_unique[g, w, n, h, f]
        · pexact gGraph
        · pexact nw
        · pexact hn
        · pexact gn
      prw [sameGraph] at hz
      phave checked : f ∈ p ∧ injectiveGraph(f, n, a)
      · papply valid[n, f]
        · pexact nw
        · pexact gn
      pcases checked with ⟨_, fGraph, _, _⟩
      papply valueAt_unique[f, n, i, y, z]
      · pexact fGraph
      · papply mem_of_valueAt[f, n, i, y]
        · pexact fGraph
        · pexact fy
      · pexact fy
      · pexact hz
  pcases small with ⟨v, hv, uv⟩
  phave same : v = w
  · papply omega_unique[v, w]
    · pexact hv
    · pexact hw
  prw [same] at uv
  phave unboundedU : infinite(u)
  · pintro bounded
    pcases bounded with ⟨k, fk, bij⟩
    pcases successor_exists[k] with ⟨m, step⟩
    phave pigeonhole : ∀ m, successor k m → ¬ injectsInto(m, k)
    · papply not_successor_injectsInto_of_finiteOrdinal[k]
      pexact fk
    papply pigeonhole[m]
    · pexact step
    · papply injectsInto_trans[m, u, k]
      · phave mw : m ∈ w
        · papply hw[m]
          papply finiteOrdinal_successor[k, m]
          · pexact fk
          · pexact step
        phave entry : ∃ f, valueAt g m f ∧ ∀ t, valueAt g m t → t = f
        · pcases gGraph with ⟨_, total⟩
          papply total[m]
          pexact mw
        pcases entry with ⟨f, gm, _⟩
        phave checked : f ∈ p ∧ injectiveGraph(f, m, a)
        · papply valid[m, f]
          · pexact mw
          · pexact gm
        pcases checked with ⟨_, injection⟩
        pexists f
        papply injectiveGraph_of_values_mem[f, m, a, u]
        · pexact injection
        · pintro i y im fi
          papply hu[y]
          pconstructor
          · pcases injection with ⟨_, into, _⟩
            papply into[i, y]
            · pexact im
            · pexact fi
          · pexists m
            pexists i
            pexists f
            pconstructor
            · pexact gm
            · pexact fi
      · papply injectsInto_of_equinumerous[u, k]
        papply equinumerous_symm[k, u]
        pexact bij
  papply injectsInto_trans[w, u, a]
  · papply omega_injectsInto_of_infinite_countable[w, u]
    · pexact hw
    · pexact uv
    · pexact unboundedU
  · papply injectsInto_of_subset[u, a]
    pintro y yu
    phave parts : y ∈ a ∧ ∃ n i f, valueAt g n f ∧ valueAt f i y
    · papply hu[y]
      pexact yu
    pcases parts with ⟨ya, _⟩
    pexact ya

/-- Under countable choice, a set is infinite exactly when the set of finite ordinals injects
into it. The direction from the injection to infinity does not use choice. -/
fol_theorem infinite_iff_omega_injectsInto : ZF ⊢ ∀ a w, CC → omega(w) →
    (infinite(a) ↔ injectsInto(w, a)) := by
  pintro a w choice hw
  pconstructor
  · pintro unbounded
    papply omega_injectsInto_of_infinite[a, w]
    · pexact choice
    · pexact hw
    · pexact unbounded
  · pintro injection
    papply infinite_of_omega_injectsInto[w, a]
    · pexact hw
    · pexact injection

end ZF

end FOL

end
