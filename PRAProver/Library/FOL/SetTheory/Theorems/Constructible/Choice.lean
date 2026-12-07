module

public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.ZF.Axioms
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Choice
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.TransfiniteRecursion

/-!
# The Axiom of Choice from V = L

This module proves Gödel's theorem `ZF ⊢ V = L → AC` and `ZFL ⊢ AC` by transfinite recursion
along the constructible hierarchy. At each ordinal `α`, it builds a canonical selector
choosing one element from every nonempty subset of `L_α`:

- At `L_0 = ∅`, the empty graph selects from all nonempty subsets.
- At a successor stage `L_{α+1}`, a definable element is chosen by minimizing the defining
  formula code, then the parameter tuple's arity, and then each parameter coordinate one by
  one using the selector already constructed on `L_α`.
- At a limit stage `L_λ`, a nonempty subset `b ⊆ L_λ` is intersected with the first earlier
  level `L_β` (`β < λ`) that meets `b`, and `L_β`'s selector chooses the element.

The recursion proves `ZF.exists_constructible_level_selector`: every constructible level has a
selector on all of its nonempty subsets. `ZF.AC_of_vEqualsL` and `ZFL.AC` are the two forms of
Gödel's theorem stated above, and `ZFC.subtheory_ZFL` concludes that every ZFC theorem is
provable in ZFL.
-/

pra

/-!
## Selectors on the nonempty subsets of a set
- `subsetChoiceFunction(a, f)` requires a unique value in b for each nonempty subset b of a.
- `ZF.selectorGraph_exists_unique` constructs the graph on all nonempty subsets of a when
  a formula specifies the element to choose. This graph can serve as a value in a recursion.
-/

namespace FOL

namespace SetTheory

fol_def selectorGraph over SetTheory (P : formula of 2) : formula of 2 := fun a f =>
  ∀ t, t ∈ f ↔ ∃ b x, (nonempty(b) ∧ subset b a) ∧ P(b, x) ∧ orderedPair b x t

end SetTheory

namespace ZF

open SetTheory

fol_theorem selectorGraph_unique (P : formula of 2) : ZF ⊢ ∀ a f g,
    (selectorGraph P)(a, f) → (selectorGraph P)(a, g) → f = g := by
  pintro a f g first second
  papply ZF.extensionality(f, g)
  pintro t
  pconstructor
  · pintro h
    pexact and_right[second(t), and_left[first(t), h]]
  · pintro h
    pexact and_right[first(t), and_left[second(t), h]]

fol_theorem selectorGraph_exists_unique (P : formula of 2) : ZF ⊢ ∀ a,
    (∀ b, nonempty(b) ∧ subset b a → ∃ x, P(b, x) ∧ x ∈ b ∧ ∀ y, P(b, y) → y = x) →
    ∃ f, (selectorGraph P)(a, f) ∧ subsetChoiceFunction(a, f) ∧
      ∀ g, (selectorGraph P)(a, g) → g = f := by
  pintro a choose
  pcases ZF.powerSet(a) with ⟨power, subsets⟩
  pcases (ZF.separate (fun u b => ∃ x, x ∈ b))(power) with ⟨d, domain⟩
  phave mem : ∀ b, b ∈ d ↔ nonempty(b) ∧ subset b a
  · pintro b
    pconstructor
    · pintro hb
      pcases and_left[domain(b), hb] with ⟨inc, nonempty⟩
      pexact ⟨nonempty, and_left[subsets(b), inc]⟩
    · pintro ⟨nonempty, inc⟩
      pexact and_right[domain(b), ⟨and_right[subsets(b), inc], nonempty⟩]
  phave collected : ∃ f, functionOn f d ∧
      ∀ b x, valueAt f b x ↔ P(b, x) ∧ b ∈ d
  · papply (functionGraph_exists (fun b x => P(b, x)))(d)
    pintro b hb
    pcases choose(b)[and_left[mem(b), hb]] with ⟨x, hx, _, unique⟩
    pexact ⟨x, hx, unique⟩
  pcases collected with ⟨f, graph, values⟩
  phave specified : (selectorGraph P)(a, f)
  · pintro t
    pconstructor
    · pintro ht
      pcases and_left[graph](t)[ht] with ⟨b, x, hb, pair⟩
      pexact ⟨b, x, and_left[mem(b), hb], and_left[and_left[values(b, x), ⟨t, ht, pair⟩]], pair⟩
    · pintro ⟨b, x, hb, hx, pair⟩
      pexact mem_graph_of_valueAt(f, b, x, t)[and_right[values(b, x), ⟨hx, and_right[mem(b), hb]⟩],
          pair]
  pexists f
  pconstructor
  · pexact specified
  pconstructor
  · pintro b hb
    pcases choose(b)[hb] with ⟨x, hx, member, unique⟩
    pexists x
    pconstructor
    · pexact and_right[values(b, x), ⟨hx, and_right[mem(b), hb]⟩]
    pconstructor
    · pexact member
    · pintro y hy
      pexact unique(y)[and_left[and_left[values(b, y), hy]]]
  · pintro g hg
    pexact (selectorGraph_unique (fun b x => P(b, x)))(a, g, f)[hg, specified]

end ZF

end FOL

/-! ## Canonical parameter tuples from a level selector -/

namespace FOL

namespace SetTheory

fol_def tupleAgreeBelow over SetTheory : formula of 3 := fun p q n =>
  ∀ j x, j ∈ n → (valueAt p j x ↔ valueAt q j x)

fol_def tupleCoordinates over SetTheory : formula of 5 := fun a s p i b =>
  ∀ x, x ∈ b ↔ x ∈ a ∧ ∃ q, q ∈ s ∧ tupleAgreeBelow(q, p, i) ∧ valueAt q i x

fol_def chosenPrefix over SetTheory : formula of 5 := fun a f s p n =>
  ∀ i b x, i ∈ n → tupleCoordinates(a, s, p, i, b) → valueAt p i x → valueAt f b x

end SetTheory

namespace ZF

open SetTheory

fol_theorem tupleAgreeBelow_refl : ZF ⊢ ∀ p n, tupleAgreeBelow(p, p, n) := by
  pintro p n j x hj
  pconstructor
  all_goals pintro h
  all_goals pexact h

fol_theorem tupleAgreeBelow_symm_trans : ZF ⊢ ∀ p q t n,
    tupleAgreeBelow(p, q, n) → tupleAgreeBelow(p, t, n) → tupleAgreeBelow(q, t, n) := by
  pintro p q t n pq pt j x hj
  pconstructor
  · pintro h
    pexact and_left[pt(j, x)[hj], and_right[pq(j, x)[hj], h]]
  · pintro h
    pexact and_left[pq(j, x)[hj], and_right[pt(j, x)[hj], h]]

fol_theorem tupleCoordinates_congr : ZF ⊢ ∀ a s p q i b,
    tupleAgreeBelow(p, q, i) → tupleCoordinates(a, s, p, i, b) → tupleCoordinates(a, s, q, i, b)
    := by
  pintro a s p q i b agree coords x
  pcases coords(x) with ⟨read, write⟩
  phave convert : ∀ t, tupleAgreeBelow(t, p, i) ↔ tupleAgreeBelow(t, q, i)
  · pintro t
    phave eq : ∀ u v, tupleAgreeBelow(u, v, i) → tupleAgreeBelow(v, u, i)
    · pintro u v uv
      pexact tupleAgreeBelow_symm_trans(u, v, u, i)[uv, tupleAgreeBelow_refl(u, i)]
    pconstructor
    · pintro tp
      pexact tupleAgreeBelow_symm_trans(p, t, q, i)[eq(t, p)[tp], agree]
    · pintro tq
      pexact tupleAgreeBelow_symm_trans(q, t, p, i)[eq(t, q)[tq], eq(p, q)[agree]]
  pconstructor
  · pintro hx
    pcases read[hx] with ⟨ha, t, ht, same, val⟩
    pexact ⟨ha, t, ht, and_left[convert(t), same], val⟩
  · pintro ⟨ha, t, ht, same, val⟩
    pexact write[⟨ha, t, ht, and_right[convert(t), same], val⟩]

fol_theorem tupleCoordinates_exists : ZF ⊢ ∀ a s p i, ∃ b, tupleCoordinates(a, s, p, i, b) := by
  pintro a s p i
  papply (ZF.separate (fun d x =>
    ∃ q, q ∈ s ∧ tupleAgreeBelow(q, p, i) ∧ valueAt q i x))(a)

fol_theorem tupleCoordinates_nonempty_and_subset : ZF ⊢ ∀ a s p d i b,
    tupleCoordinates(a, s, p, i, b) → p ∈ s → assignment a d p → i ∈ d →
    nonempty(b) ∧ subset b a := by
  pintro a s p d i b coords hp row hi
  pcases row with ⟨⟨_, total⟩, range⟩
  pcases total(i)[hi] with ⟨x, hx, _⟩
  pconstructor
  · pexists x
    pexact and_right[coords(x), ⟨range(i, x)[hx], p, hp, tupleAgreeBelow_refl(p, i), hx⟩]
  · pintro y hy
    pexact and_left[and_left[coords(y), hy]]

fol_theorem exists_chosen_prefix_successor : ZF ⊢ ∀ a f s d n k p,
    subsetChoiceFunction(a, f) → transitive n → successor n k → n ∈ d →
    (∀ t, t ∈ s → assignment a d t) → p ∈ s → chosenPrefix(a, f, s, p, n) →
    ∃ q, q ∈ s ∧ chosenPrefix(a, f, s, q, k) := by
  pintro a f s d n k p choose trans succ index rows hp earlier
  pcases tupleCoordinates_exists(a, s, p, n) with ⟨b, coords⟩
  phave nonemptyB := tupleCoordinates_nonempty_and_subset(..)[coords, hp, rows(p)[hp], index]
  pcases choose(b)[nonemptyB] with ⟨x, selectedX, hx, _⟩
  pcases and_left[coords(x), hx] with ⟨_, q, hq, same, val⟩
  pexists q
  pconstructor
  · pexact hq
  pintro i c y hi hc hy
  pcases and_left[succ(i), hi] with lt | eq
  · phave agree : tupleAgreeBelow(q, p, i)
    · pintro j u hj
      pexact same(j, u)[trans(i, j)[lt, hj]]
    pexact earlier(i, c, y)[lt, tupleCoordinates_congr(..)[agree, hc], and_left[same(i, y)[lt], hy]]
  · prw [eq] at hc
    prw [eq] at hy
    phave atN := tupleCoordinates_congr(a, s, q, p, n, c)[same, hc]
    phave sets : c = b
    · papply ZF.extensionality(c, b)
      pintro z
      pconstructor
      · pintro h
        pexact and_right[coords(z), and_left[atN(z), h]]
      · pintro h
        pexact and_right[atN(z), and_left[coords(z), h]]
    phave sameY : y = x := valueAt_unique(q, d, n, y, x)[and_left[rows(q)[hq]], index, hy, val]
    psubst sets
    psubst sameY
    pexact selectedX

fol_theorem exists_chosen_tuple : ZF ⊢ ∀ n, finiteOrdinal n → ∀ a f s,
    subsetChoiceFunction(a, f) → (∀ t, t ∈ s → assignment a n t) → (∃ t, t ∈ s) →
    ∃ p, p ∈ s ∧ chosenPrefix(a, f, s, p, n) := by
  pintro d finite a f s choose rows inhabited
  phave prefixes : ∀ n, finiteOrdinal n → (∀ j, j ∈ n → j ∈ d) →
      ∃ p, p ∈ s ∧ chosenPrefix(a, f, s, p, n)
  · pintro n fn
    pinduction n using finiteOrdinal_induction
    · pintro n empty subset
      pcases inhabited with ⟨p, hp⟩
      pexists p
      pconstructor
      · pexact hp
      pintro i c y hi
      pexact false_elim[empty(i)[hi]]
    · pintro n k fn succ previous subset
      phave witness : ∃ p, p ∈ s ∧ chosenPrefix(a, f, s, p, n)
      · papply previous
        pintro j hj
        pexact subset(j)[and_right[succ(j), or_left[hj]]]
      pcases witness with ⟨p, hp, least⟩
      phave indexN := subset(n)[successor_mem_self(n, k)[succ]]
      pexact exists_chosen_prefix_successor(a, f, s, d, n, k, p)[choose, and_left[and_left[fn]],
          succ, indexN,
          rows, hp, least]
    · pexact fn
  papply prefixes(d)[finite]
  pintro j hj
  pexact hj

/-- Rows that follow the same selector agree at each successive coordinate. -/
fol_theorem chosen_tuple_unique : ZF ⊢ ∀ a f s d p q,
    ordinal d → subsetChoiceFunction(a, f) → p ∈ s → assignment a d p → assignment a d q →
    chosenPrefix(a, f, s, p, d) → chosenPrefix(a, f, s, q, d) → p = q := by
  pintro a f s d p q ord choose hp rowP rowQ first second
  phave allCoords : ∀ i, i ∈ d → ∀ v, valueAt p i v ↔ valueAt q i v
  · pintro i hi
    pinduction i using ordinal_induction(d)
    · pexact ord
    · pintro i hi prev
      pcases tupleCoordinates_exists(a, s, p, i) with ⟨b, coords⟩
      phave agree : tupleAgreeBelow(p, q, i)
      · pintro j u hj
        pexact prev(j)[hj](u)
      phave atQ := tupleCoordinates_congr(a, s, p, q, i, b)[agree, coords]
      phave nonemptyB := tupleCoordinates_nonempty_and_subset(..)[coords, hp, rowP, hi]
      pcases choose(b)[nonemptyB] with ⟨x, _, _, unique⟩
      phave sameP : ∀ y, valueAt p i y → y = x
      · pintro y hy
        pexact unique(y)[first(i, b, y)[hi, coords, hy]]
      phave sameQ : ∀ y, valueAt q i y → y = x
      · pintro y hy
        pexact unique(y)[second(i, b, y)[hi, atQ, hy]]
      phave getX : ∀ h, functionOn h d → (∀ y, valueAt h i y → y = x) → valueAt h i x
      · pintro h graph single
        pcases and_right[graph](i)[hi] with ⟨y, hy, _⟩
        phave eq : x = y := eq_symm[single(y)[hy]]
        psubst eq
        pexact hy
      pintro v
      pconstructor
      · pintro hv
        psubst sameP(v)[hv]
        pexact getX(q)[and_left[rowQ], sameQ]
      · pintro hv
        psubst sameQ(v)[hv]
        pexact getX(p)[and_left[rowP], sameP]
    · pexact hi
  papply graph_eq_of_agree(p, q, d)[and_left[rowP], and_left[rowQ]]
  pintro i v hi
  pexact allCoords(i)[hi](v)

end ZF

end FOL

/-!
## Choosing descriptions at a successor level
A description of a subset of a consists of a formula code and a tuple of parameters from a.
Among descriptions of members of b, `successorChoice` takes the shortest length, the least
formula code at that length, and finally the tuple selected using the selector on a.
-/

namespace FOL

namespace SetTheory

fol_def definedSection over SetTheory : formula of 5 := fun a m p e x =>
  ∃ n r, successor m n ∧ formulaExtension a n e r ∧
    ∀ z, z ∈ x ↔ z ∈ a ∧ ∃ t, prependAssignment p z t ∧ t ∈ r

fol_def definesMember over SetTheory : formula of 5 := fun a b m e p =>
  assignment a m p ∧ ∃ x, x ∈ b ∧ definedSection(a, m, p, e, x)

fol_def definitionCode over SetTheory : formula of 4 := fun a b m e =>
  finiteOrdinal e ∧ ∃ p, definesMember(a, b, m, e, p)

fol_def definitionLength over SetTheory : formula of 3 := fun a b m =>
  finiteOrdinal m ∧ ∃ e, definitionCode(a, b, m, e)

fol_def definingTuples over SetTheory : formula of 5 := fun a b m e s =>
  ∀ p, p ∈ s ↔ definesMember(a, b, m, e, p)

/-- The two ordinal minima and the choices of coordinates specify a description of x. -/
fol_def chosenDescription over SetTheory : formula of 8 := fun a f b m e s p x =>
  (leastOrdinal (fun k => definitionLength(a, b, k)))(m) ∧
    (leastOrdinal (fun k => definitionCode(a, b, m, k)))(e) ∧
    definingTuples(a, b, m, e, s) ∧ p ∈ s ∧ chosenPrefix(a, f, s, p, m) ∧
    x ∈ b ∧ definedSection(a, m, p, e, x)

fol_def successorChoice over SetTheory : formula of 4 := fun a f b x =>
  ∃ m e s p, chosenDescription(a, f, b, m, e, s, p, x)

end SetTheory

namespace ZF

open SetTheory

fol_theorem definingTuples_exists : ZF ⊢ ∀ a b m e, ∃ s, definingTuples(a, b, m, e, s) := by
  pintro a b m e
  pcases assignmentSet_exists(a, m) with ⟨rows, allRows⟩
  pcases (ZF.separate (fun d p => ∃ x, x ∈ b ∧ definedSection(a, m, p, e, x)))(rows)
      with ⟨s, hs⟩
  pexists s
  pintro p
  pconstructor
  · pintro hp
    pcases and_left[hs(p), hp] with ⟨hr, defines⟩
    pexact ⟨and_left[allRows(p), hr], defines⟩
  · pintro ⟨hr, defines⟩
    pexact and_right[hs(p), ⟨and_right[allRows(p), hr], defines⟩]

fol_theorem definingTuples_unique : ZF ⊢ ∀ a b m e s t,
    definingTuples(a, b, m, e, s) → definingTuples(a, b, m, e, t) → s = t := by
  pintro a b m e s t first second
  papply ZF.extensionality(s, t)
  pintro p
  pconstructor
  · pintro h
    pexact and_right[second(p), and_left[first(p), h]]
  · pintro h
    pexact and_right[first(p), and_left[second(p), h]]

fol_theorem least_definition_length_exists : ZF ⊢ ∀ a d b,
    definablePowerset a d → nonempty(b) ∧ subset b d →
    ∃ m, (leastOrdinal (fun k => definitionLength(a, b, k)))(m) := by
  pintro a d b powers ⟨⟨first, member⟩, subset⟩
  phave defined : definableSubset a first := and_left[powers(first), subset(first)[member]]
  papply (exists_least_ordinal (fun k => definitionLength(a, b, k)))
  pcases defined with ⟨m, p, n, e, r, fm, row, succ, fe, truth, equation⟩
  pexact ⟨m, and_left[fm], fm, e, fe, p, row, first, member, n, r, succ, truth, equation⟩

fol_theorem least_definition_code_exists : ZF ⊢ ∀ a b m, definitionLength(a, b, m) →
    ∃ e, (leastOrdinal (fun k => definitionCode(a, b, m, k)))(e) := by
  pintro a b m ⟨_, e, he⟩
  papply (exists_least_ordinal (fun k => definitionCode(a, b, m, k)))
  pexact ⟨e, and_left[and_left[he]], he⟩

fol_theorem chosen_defining_tuple_exists : ZF ⊢ ∀ a f b m e s, finiteOrdinal m →
    subsetChoiceFunction(a, f) → definitionCode(a, b, m, e) → definingTuples(a, b, m, e, s) →
    ∃ p, p ∈ s ∧ chosenPrefix(a, f, s, p, m) := by
  pintro a f b m e s fm choose ⟨_, p, hp⟩ hs
  papply exists_chosen_tuple(m)[fm](a, f, s)[choose]
  · pintro q hq
    pexact and_left[and_left[hs(q), hq]]
  · pexact ⟨p, and_right[hs(p), hp]⟩

fol_theorem successorChoice_intro : ZF ⊢ ∀ a f b m e s p x,
    (leastOrdinal (fun k => definitionLength(a, b, k)))(m) →
    (leastOrdinal (fun k => definitionCode(a, b, m, k)))(e) →
    definingTuples(a, b, m, e, s) → p ∈ s → chosenPrefix(a, f, s, p, m) →
    x ∈ b → definedSection(a, m, p, e, x) → successorChoice(a, f, b, x) := by
  pintro a f b m e s p x leastM leastE hs hp chosen hx equation
  pexact ⟨m, e, s, p, leastM, leastE, hs, hp, chosen, hx, equation⟩

fol_theorem successorChoice_of_chosen_tuple : ZF ⊢ ∀ a f b m e s p,
    (leastOrdinal (fun k => definitionLength(a, b, k)))(m) →
    (leastOrdinal (fun k => definitionCode(a, b, m, k)))(e) →
    definingTuples(a, b, m, e, s) → p ∈ s → chosenPrefix(a, f, s, p, m) →
    ∃ x, successorChoice(a, f, b, x) ∧ x ∈ b := by
  pintro a f b m e s p leastM leastE hs hp chosen
  pcases and_left[hs(p), hp] with ⟨_, x, hx, equation⟩
  pexact ⟨x, successorChoice_intro(..)[leastM, leastE, hs, hp, chosen, hx, equation], hx⟩

fol_theorem successorChoice_of_least_code : ZF ⊢ ∀ a f b m e,
    subsetChoiceFunction(a, f) → (leastOrdinal (fun k => definitionLength(a, b, k)))(m) →
    (leastOrdinal (fun k => definitionCode(a, b, m, k)))(e) →
    ∃ x, successorChoice(a, f, b, x) ∧ x ∈ b := by
  pintro a f b m e choose leastM leastE
  pcases definingTuples_exists(a, b, m, e) with ⟨s, hs⟩
  pcases chosen_defining_tuple_exists(a, f, b, m, e, s)[and_left[and_left[and_right[leastM]]],
      choose, and_left[and_right[leastE]], hs]
      with ⟨p, hp, chosen⟩
  pexact successorChoice_of_chosen_tuple(a, f, b, m, e, s, p)[leastM, leastE, hs, hp, chosen]

fol_theorem successorChoice_exists : ZF ⊢ ∀ a f d b,
    subsetChoiceFunction(a, f) → definablePowerset a d → nonempty(b) ∧ subset b d →
    ∃ x, successorChoice(a, f, b, x) ∧ x ∈ b := by
  pintro a f d b choose powers inhabited
  pcases least_definition_length_exists(a, d, b)[powers, inhabited] with ⟨m, leastM⟩
  pcases least_definition_code_exists(a, b, m)[and_left[and_right[leastM]]] with ⟨e, leastE⟩
  pexact successorChoice_of_least_code(a, f, b, m, e)[choose, leastM, leastE]

end ZF

end FOL

/-!
## A selector for the definable powerset
The least length and code determine the set of possible parameter tuples. The selector on
the preceding level determines a unique tuple in that set, and the truth-set equations
determine the subset described by the code and tuple.
-/

namespace FOL.ZF

open SetTheory

fol_theorem successorChoice_unique : ZF ⊢ ∀ a f b x y,
    subsetChoiceFunction(a, f) → successorChoice(a, f, b, x) → successorChoice(a, f, b, y) →
    x = y := by
  pintro a f b x y choose first second
  pcases first with ⟨m, e, s, p, leastM, leastE, tuplesS, hp, chosenP, _, definedX⟩
  pcases second with ⟨k, j, t, q, leastK, leastJ, tuplesT, hq, chosenQ, _, definedY⟩
  phave lengths : m = k
  · pexact (leastOrdinal_unique (fun n => definitionLength(a, b, n)))(m, k)[leastM, leastK]
  phave codes : e = j
  · papply (leastOrdinal_unique (fun n => definitionCode(a, b, m, n)))(e, j)[leastE]
    psubst lengths
    pexact leastJ
  phave sets : s = t
  · papply definingTuples_unique(a, b, m, e, s, t)[tuplesS]
    psubst lengths
    psubst codes
    pexact tuplesT
  phave rowP : assignment a m p := and_left[and_left[tuplesS(p), hp]]
  phave rowQ : assignment a k q := and_left[and_left[tuplesT(q), hq]]
  phave rows : p = q
  · papply chosen_tuple_unique(a, f, s, m, p, q)[and_left[leastM], choose, hp, rowP]
    · psubst lengths
      pexact rowQ
    · pexact chosenP
    · psubst lengths
      psubst sets
      pexact chosenQ
  papply definableSection_unique(a, m, p, e, x, y)[definedX]
  psubst lengths
  psubst codes
  psubst rows
  pexact definedY

fol_theorem exists_unique_successor_selector : ZF ⊢ ∀ a f d,
    subsetChoiceFunction(a, f) → definablePowerset a d →
    ∃ g, (selectorGraph (fun b x => successorChoice(a, f, b, x)))(d, g) ∧
      subsetChoiceFunction(d, g) ∧
      ∀ k, (selectorGraph (fun b x => successorChoice(a, f, b, x)))(d, k) → k = g := by
  pintro a f d choose powers
  papply (selectorGraph_exists_unique (fun b x => successorChoice(a, f, b, x)))(d)
  pintro b inhabited
  pcases successorChoice_exists(a, f, d, b)[choose, powers, inhabited] with ⟨x, chosen, member⟩
  phave unique : ∀ y, successorChoice(a, f, b, y) → y = x
  · pintro y hy
    pexact successorChoice_unique(a, f, b, y, x)[choose, hy, chosen]
  pexact ⟨x, chosen, member, unique⟩

end FOL.ZF

/-! ## Selectors at empty and limit levels -/

namespace FOL

namespace SetTheory

fol_def levelMeets over SetTheory : formula of 2 := fun b j =>
  ∃ c x, constructibleLevel j c ∧ x ∈ b ∧ x ∈ c

fol_def firstLevelMeeting over SetTheory : formula of 3 := fun i b j =>
  j ∈ i ∧ levelMeets(b, j) ∧ ∀ k, k ∈ j → ¬ levelMeets(b, k)

/-- The earlier selector chooses from the intersection with the first level meeting b. -/
fol_def limitChoice over SetTheory : formula of 4 := fun i h b x =>
  ∃ j c s f, firstLevelMeeting(i, b, j) ∧ constructibleLevel j c ∧
    inter(b, c, s) ∧ valueAt h j f ∧ valueAt f s x

end SetTheory

namespace ZF

open SetTheory

fol_theorem first_level_meeting_exists : ZF ⊢ ∀ i a b, limitOrdinal i →
    constructibleLevel i a → nonempty(b) ∧ subset b a → ∃ j, firstLevelMeeting(i, b, j) := by
  pintro i a b lim ha ⟨⟨x, hx⟩, subset⟩
  phave oi : ordinal i := and_left[lim]
  pcases and_left[mem_limit_level_iff(i, a)[lim, ha](x), subset(x)[hx]] with ⟨j, c, hj, hc, hxc⟩
  phave least : ∃ k, ordinal k ∧ (k ∈ i ∧ levelMeets(b, k)) ∧
      ∀ l, l ∈ k → ¬ (l ∈ i ∧ levelMeets(b, l))
  · papply (exists_least_ordinal (fun k => k ∈ i ∧ levelMeets(b, k)))
    pexact ⟨j, ordinal_of_mem(i, j)[oi, hj], hj, c, x, hc, hx, hxc⟩
  pcases least with ⟨k, _, ⟨hk, meets⟩, before⟩
  phave noEarlier : ∀ l, l ∈ k → ¬ levelMeets(b, l)
  · pintro l hl hm
    pexact before(l)[hl, ⟨mem_of_mem_of_ordinal(i, k, l)[oi, hk, hl], hm⟩]
  pexact ⟨k, hk, meets, noEarlier⟩

fol_theorem first_level_meeting_unique : ZF ⊢ ∀ i b j k, ordinal i →
    firstLevelMeeting(i, b, j) → firstLevelMeeting(i, b, k) → j = k := by
  pintro i b j k oi ⟨hj, jMeets, beforeJ⟩ ⟨hk, kMeets, beforeK⟩
  pcases ordinal_trichotomy(j, k)[ordinal_of_mem(i, j)[oi, hj], ordinal_of_mem(i, k)[oi, hk]]
      with before | equal | after
  · pexact false_elim[beforeK(j)[before, jMeets]]
  · pexact equal
  · pexact false_elim[beforeJ(k)[after, kMeets]]

fol_theorem inter_unique : ZF ⊢ ∀ b c s t, inter(b, c, s) →
    inter(b, c, t) → s = t := by
  pintro b c s t hs ht
  papply ZF.extensionality(s, t)
  pintro x
  pconstructor
  · pintro hx
    pexact and_right[ht(x), and_left[hs(x), hx]]
  · pintro hx
    pexact and_right[hs(x), and_left[ht(x), hx]]

fol_theorem exists_unique_limit_choice : ZF ⊢ ∀ i a h b,
    limitOrdinal i → constructibleLevel i a → functionOn h i →
    (∀ j c f, j ∈ i → constructibleLevel j c → valueAt h j f →
      subsetChoiceFunction(c, f)) →
    nonempty(b) ∧ subset b a →
    ∃ x, limitChoice(i, h, b, x) ∧ x ∈ b ∧
      ∀ y, limitChoice(i, h, b, y) → y = x := by
  pintro i a h b lim ha graph selectors hb
  pcases first_level_meeting_exists(i, a, b)[lim, ha, hb] with ⟨j, first⟩
  phave hj : j ∈ i := and_left[first]
  pcases and_left[and_right[first]] with ⟨c, z, hc, hzb, hzc⟩
  phave cut : ∃ s, inter(b, c, s) := (separate (fun d x => x ∈ c))(b)
  pcases cut with ⟨s, hs⟩
  phave inhabited : nonempty(s) ∧ subset s c
  · pconstructor
    · pexact ⟨z, and_right[hs(z), ⟨hzb, hzc⟩]⟩
    · pintro x hx
      pexact and_right[and_left[hs(x), hx]]
  pcases and_right[graph](j)[hj] with ⟨f, hf, sameSelector⟩
  pcases selectors(j, c, f)[hj, hc, hf](s)[inhabited] with ⟨x, hx, hxs, sameChoice⟩
  pexists x
  pconstructor
  · pexact ⟨j, c, s, f, first, hc, hs, hf, hx⟩
  pconstructor
  · pexact and_left[and_left[hs(x), hxs]]
  · pintro y ⟨k, d, t, g, otherFirst, hd, ht, hg, hy⟩
    phave sameIndex : k = j := first_level_meeting_unique(i, b, k, j)[and_left[lim], otherFirst,
        first]
    prw [sameIndex] at hd
    prw [sameIndex] at hg
    phave sameLevel : d = c := constructibleLevel_unique(j, d, c)[hd, hc]
    prw [sameLevel] at ht
    phave sameCut : t = s := inter_unique(b, c, t, s)[ht, hs]
    phave sameGraph : g = f := sameSelector(g)[hg]
    prw [sameGraph, sameCut] at hy
    pexact sameChoice(y)[hy]

/-- The selectors at the earlier levels determine the selector at their limit. -/
fol_theorem exists_unique_limit_selector : ZF ⊢ ∀ i a h,
    limitOrdinal i → constructibleLevel i a → functionOn h i →
    (∀ j c f, j ∈ i → constructibleLevel j c → valueAt h j f →
      subsetChoiceFunction(c, f)) →
    ∃ f, (selectorGraph (fun b x => limitChoice(i, h, b, x)))(a, f) ∧
      subsetChoiceFunction(a, f) ∧
      ∀ g, (selectorGraph (fun b x => limitChoice(i, h, b, x)))(a, g) → g = f := by
  pintro i a h lim ha graph selectors
  papply (selectorGraph_exists_unique (fun b x => limitChoice(i, h, b, x)))(a)
  pintro b hb
  pexact exists_unique_limit_choice(i, a, h, b)[lim, ha, graph, selectors, hb]

/-- The empty set has no inhabited subsets, so the empty graph suffices. -/
fol_theorem exists_unique_empty_selector : ZF ⊢ ∀ a, empty a →
    ∃ f, empty f ∧ subsetChoiceFunction(a, f) ∧ ∀ g, empty g → g = f := by
  pintro a ha
  pcases exists_unique_empty with ⟨f, hf, unique⟩
  phave select : subsetChoiceFunction(a, f)
  · pintro b ⟨⟨x, hx⟩, subset⟩
    pexact false_elim[ha(x)[subset(x)[hx]]]
  pexact ⟨f, hf, select, unique⟩

end ZF

end FOL

/-!
## Selectors throughout the constructible hierarchy
- `selectorStep` specifies the selector at an empty, successor, or limit level.
- `selectorHistory` describes the graph of earlier selectors.
- `ZF.exists_constructible_level_selector` proves that every level has a selector for
  its nonempty subsets.
-/

namespace FOL

namespace SetTheory

/-- Each stage supplies a selector. The other clauses fix its graph using the earlier stages. -/
fol_def selectorStep over SetTheory : formula of 3 := fun i h f =>
  ∃ a, constructibleLevel i a ∧ subsetChoiceFunction(a, f) ∧
    (empty i → empty f) ∧
    (∀ j c g, successor j i → constructibleLevel j c → valueAt h j g →
      (selectorGraph (fun b x => successorChoice(c, g, b, x)))(a, f)) ∧
    (limitOrdinal i → (selectorGraph (fun b x => limitChoice(i, h, b, x)))(a, f))

/-- The function on d giving the selectors at all earlier indices. -/
fol_def selectorHistory over SetTheory : formula of 2 := fun d h =>
  (recursiveHistory (fun i k f => selectorStep(i, k, f)))(d, h)

end SetTheory

namespace ZF

open SetTheory

fol_theorem subsetChoiceFunction_of_selector_history : ZF ⊢ ∀ d h i a f,
    ordinal d → selectorHistory(d, h) → i ∈ d →
      constructibleLevel i a → valueAt h i f → subsetChoiceFunction(a, f) := by
  pintro d h i a f od history hi level hf
  phave earlier : ∃ k, selectorHistory(i, k) ∧ selectorStep(i, k, f)
  · pexact (recursive_value_of_history (fun i k f => selectorStep(i, k, f)))(d, h, i, f)[od,
        history, hi, hf]
  pcases earlier with ⟨k, _, b, other, select, _, _, _⟩
  psubst constructibleLevel_unique(i, a, b)[level, other]
  pexact select

fol_theorem selector_step_empty : ZF ⊢ ∀ i h, empty i →
    ∃ f, selectorStep(i, h, f) ∧ ∀ g, selectorStep(i, h, g) → g = f := by
  pintro i h empty
  pcases exists_unique_empty_selector(i)[empty] with ⟨f, hf, select, unique⟩
  pexists f
  pconstructor
  · pexists i
    pconstructor
    · pexact constructibleLevel_empty(i)[empty]
    pconstructor
    · pexact select
    pconstructor
    · pintro unused
      pexact hf
    pconstructor
    · pintro j c g predecessor level value
      pexact false_elim[empty_not_successor(i, j)[empty, predecessor]]
    · pintro limit
      pexact false_elim[empty_not_limitOrdinal(i)[empty, limit]]
  · pintro g ⟨a, _, _, emptyGraph, _, _⟩
    pexact unique(g)[emptyGraph[empty]]

fol_theorem selector_step_limit : ZF ⊢ ∀ i h, limitOrdinal i → selectorHistory(i, h) →
    ∃ f, selectorStep(i, h, f) ∧ ∀ g, selectorStep(i, h, g) → g = f := by
  pintro i h limit history
  phave oi : ordinal i := and_left[limit]
  pcases exists_level(i)[oi] with ⟨a, ha⟩
  phave earlier : ∀ j c g, j ∈ i → constructibleLevel j c → valueAt h j g →
      subsetChoiceFunction(c, g)
  · pintro j c g hj hc hg
    pexact subsetChoiceFunction_of_selector_history(i, h, j, c, g)[oi, history, hj, hc, hg]
  pcases exists_unique_limit_selector(i, a, h)[limit, ha, and_left[history], earlier]
      with ⟨f, hf, select, unique⟩
  pexists f
  pconstructor
  · pexists a
    pconstructor
    · pexact ha
    pconstructor
    · pexact select
    pconstructor
    · pintro empty
      pexact false_elim[empty_not_limitOrdinal(i)[empty, limit]]
    pconstructor
    · pintro j c g successor level value
      pexact false_elim[successor_not_limitOrdinal(j, i)[successor, limit]]
    · pintro unused
      pexact hf
  · pintro g ⟨b, hb, _, _, _, limitGraph⟩
    papply unique(g)
    psubst constructibleLevel_unique(i, a, b)[ha, hb]
    pexact limitGraph[limit]

fol_theorem selector_step_successor : ZF ⊢ ∀ j i h, ordinal j → successor j i →
    selectorHistory(i, h) →
    ∃ f, selectorStep(i, h, f) ∧ ∀ g, selectorStep(i, h, g) → g = f := by
  pintro j i h oj successor history
  phave oi : ordinal i := ordinal_successor(j, i)[oj, successor]
  phave hj : j ∈ i := successor_mem_self(j, i)[successor]
  pcases exists_level(j)[oj] with ⟨c, hc⟩
  pcases exists_level_successor(j, i, c)[successor, hc] with ⟨a, ha, powerset⟩
  pcases and_right[and_left[history]](j)[hj] with ⟨g, hg, uniqueEarlier⟩
  phave earlierSelector := subsetChoiceFunction_of_selector_history(..)[oi, history, hj, hc, hg]
  pcases exists_unique_successor_selector(c, g, a)[earlierSelector, powerset]
      with ⟨f, hf, select, unique⟩
  pexists f
  pconstructor
  · pexists a
    pconstructor
    · pexact ha
    pconstructor
    · pexact select
    pconstructor
    · pintro empty
      pexact false_elim[empty_not_successor(i, j)[empty, successor]]
    pconstructor
    · pintro k b v predecessor level value
      phave sameIndex : k = j := successor_inj(k, j, i)[predecessor, successor]
      prw [sameIndex] at level
      prw [sameIndex] at value
      psubst constructibleLevel_unique(j, b, c)[level, hc]
      psubst uniqueEarlier(v)[value]
      pexact hf
    · pintro limit
      pexact false_elim[successor_not_limitOrdinal(j, i)[successor, limit]]
  · pintro k ⟨b, hb, _, _, successorGraph, _⟩
    papply unique(k)
    psubst constructibleLevel_unique(i, a, b)[ha, hb]
    pexact successorGraph(j, c, g)[successor, hc, hg]

fol_theorem selector_step_exists_unique : ZF ⊢
    ∀ i, ordinal i → ∀ h, selectorHistory(i, h) →
    ∃ f, selectorStep(i, h, f) ∧ ∀ g, selectorStep(i, h, g) → g = f := by
  pintro i oi
  pinduction i using ordinal_induction_cases
  · pintro i empty h unused
    pexact selector_step_empty(i, h)[empty]
  · pintro j i oj successor previous h history
    pexact selector_step_successor(j, i, h)[oj, successor, history]
  · pintro i limit previous h history
    pexact selector_step_limit(i, h)[limit, history]
  · pexact oi

/-- Every constructible level has a graph choosing from each of its nonempty subsets. -/
fol_theorem exists_constructible_level_selector : ZF ⊢ ∀ i a,
    constructibleLevel i a → ∃ f, subsetChoiceFunction(a, f) := by
  pintro i a level
  phave oi : ordinal i := and_left[level]
  phave stepTotal : ∀ j k, ordinal j → selectorHistory(j, k) →
      ∃ f, selectorStep(j, k, f) ∧ ∀ g, selectorStep(j, k, g) → g = f
  · pintro j k oj history
    pexact selector_step_exists_unique(j)[oj](k)[history]
  pcases (recursive_history_exists_unique (fun i h f => selectorStep(i, h, f)))[stepTotal](i)[oi]
      with ⟨h, history, _⟩
  pcases stepTotal(i, h)[oi, history] with ⟨f, ⟨b, hb, select, _, _, _⟩, _⟩
  pexists f
  psubst constructibleLevel_unique(i, a, b)[level, hb]
  pexact select

end ZF

end FOL

/-!
## Choice from constructibility
`ZF.AC_of_vEqualsL` uses a level containing the family to choose one element from
each of its members. `ZFL.AC` applies this implication to the axiom of constructibility.
`ZFC.subtheory_ZFL` uses this proof of choice to show that every ZFC theorem is provable in
ZFL.
-/

namespace FOL

open SetTheory

/-- If all sets are constructible, the selector for a level containing the family defines
a choice function on that family. -/
fol_theorem ZF.AC_of_vEqualsL : ZF ⊢ vEqualsL → SetTheory.AC := by
  pintro allConstructible a nonempty
  pcases allConstructible(a) with ⟨i, d, level, had⟩
  phave trans : transitive d := and_left[ZF.level_transitive_and_contains_earlier(i, d)[level]]
  pcases ZF.exists_constructible_level_selector(i, d)[level] with ⟨s, hs⟩
  papply (ZF.choice_function_of_unique_selection (fun x y => (valueAt s x y)))(a)
  pintro x hx
  phave inLevel : subset x d
  · pintro y hy
    pexact trans(x, y)[trans(a, x)[had, hx], hy]
  pexact hs(x)[⟨nonempty(x)[hx], inLevel⟩]

/-- ZF with the axiom of constructibility proves the choice-function sentence. -/
fol_theorem ZFL.AC : ZFL ⊢ SetTheory.AC := by
  pexact ZF.AC_of_vEqualsL[ZFL.all_constructible]

namespace ZFC

/-- A ZF axiom gives a hypothesis leaf in ZFL. For choice, use the supplied proof tree. -/
theorem isProofOf_axiom_ZFL : ∀ p, IsProofOf SetTheory.language ZFL.isAxiomOf SetTheory.AC p →
    ∀ A w, isAxiomOf A w = 1 → IsProofOf SetTheory.language ZFL.isAxiomOf A
      (ite (ZF.isAxiomOf A w) (Proof.hypothesis A w) p) := by
  intro p hp A w h
  by_cases parent : ZF.isAxiomOf A w = 0
  · rw [parent, ite_zero]
    have hz : IsBool 0 := by left; rfl
    rw [isAxiomOf, parent, bor_eq_one_of_bool _ _ hz (bor_bool _ _),
      bor_eq_one_of_bool _ _ (band_bool _ _) hz] at h
    rcases h with h | h | h
    · exact false_elim (zero_ne_succ 0 h)
    · have both := and_left (band_eq_one_of_bool _ _ (eqb_bool _ _) (eqb_bool _ _)) h
      rw [and_left (eqb_eq_one _ _) (and_right both)]
      exact hp
    · exact false_elim (zero_ne_succ 0 h)
  · rw [ite_of_ne_zero _ _ _ parent]
    have accepted := ZFL.isAxiomOf_of_parent A w
      (and_right (bool_eq_one _ (bor_bool _ _)) parent)
    exact ⟨isProof_hypothesis SetTheory.language ZFL.isAxiomOf A w accepted,
      Proof.conclusion_hypothesis A w⟩

/-- Every ZFC theorem is provable in ZF + V = L. -/
theorem subtheory_ZFL : Subtheory SetTheory.language isAxiomOf ZFL.isAxiomOf := by
  rcases ZFL.AC with ⟨p, hp⟩
  exact subtheory_of_isProofOf SetTheory.language isAxiomOf ZFL.isAxiomOf
    (fun A w => ite (ZF.isAxiomOf A w) (Proof.hypothesis A w) p) (isProofOf_axiom_ZFL p hp)

register_fol_subtheory subtheory_ZFL

end ZFC

end FOL

end
