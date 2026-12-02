module

public import PRAProver.Library.FOL.SetTheory.Defs.Choice
public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.ZF.Axioms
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

Culminating theorems:
- `ZF.exists_constructible_level_selector` proves that every constructible level `L_i` admits
  a selector function on all of its nonempty subsets.
- `ZF.choice_of_vEqualsL` proves `ZF ⊢ vEqualsL → choice` by covering the union of any
  family of nonempty sets with a constructible level.
- `ZFL.choice` concludes `ZFL ⊢ choice`.
- `ZFC.subtheory_ZFL` carries ZFC proofs into ZFL using this derivation of choice.
-/

pra

/-!
## Selectors on the nonempty subsets of a set
- `selectsSubsets(a, f)` requires a unique value in b for each nonempty subset b of a.
- `ZF.choice_function_of_unique_selection` collects uniquely specified choices into a function.
- `ZF.selectorGraph_exists_unique` constructs the graph on all nonempty subsets of a when
  a formula specifies the element to choose. This graph can serve as a value in a recursion.
-/

namespace FOL

namespace SetTheory

fol_def inhabitedSubset over SetTheory : formula of 2 := fun b a =>
  (∃ x, x ∈ b) ∧ ∀ x, x ∈ b → x ∈ a

fol_def selectsSubsets over SetTheory : formula of 2 := fun a f =>
  ∀ b, inhabitedSubset(b, a) → ∃ x,
    valueAt(f, b, x) ∧ x ∈ b ∧ ∀ y, valueAt(f, b, y) → y = x

fol_def selectorGraph over SetTheory (P : formula of 2) : formula of 2 := fun a f =>
  ∀ t, t ∈ f ↔ ∃ b x, inhabitedSubset(b, a) ∧ P(b, x) ∧ orderedPair(b, x, t)

end SetTheory

namespace ZF

open SetTheory

/-- Replacement collects the graph of the choices specified by the formula `P`. -/
fol_theorem choice_function_of_unique_selection (P : formula of 2) : ZF ⊢
    ∀ a, (∀ x, x ∈ a → ∃ y, P(x, y) ∧ y ∈ x ∧ (∀ z, P(x, z) → z = y)) →
      ∃ f, choiceFunction(a, f) := by
  pintro a select
  phave graph :
      ∃ f, functionOn(f, a) ∧ ∀ x y, valueAt(f, x, y) ↔ (P(x, y) ∧ x ∈ a)
  · papply (functionGraph_exists (fun x y => P(x, y)))[a]
    pintro x hx
    phave selected : ∃ y, P(x, y) ∧ y ∈ x ∧ (∀ z, P(x, z) → z = y)
    · papply select[x]
      pexact hx
    pcases selected with ⟨y, hy, member, unique⟩
    pexists y
    pconstructor
    · pexact hy
    · pexact unique
  pcases graph with ⟨f, domain, values⟩
  pexists f
  pconstructor
  · pexact domain
  · pintro x hx
    phave selected : ∃ y, P(x, y) ∧ y ∈ x ∧ (∀ z, P(x, z) → z = y)
    · papply select[x]
      pexact hx
    pcases selected with ⟨y, hy, member, unique⟩
    pexists y
    pconstructor
    · papply values[x, y]
      pconstructor
      · pexact hy
      · pexact hx
    · pexact member

fol_theorem selectorGraph_unique (P : formula of 2) : ZF ⊢ ∀ a f g,
    (selectorGraph P)(a, f) → (selectorGraph P)(a, g) → f = g := by
  pintro a f g first second
  papply ZF.extensionality[f, g]
  pintro t
  pcases first[t] with ⟨readF, writeF⟩
  pcases second[t] with ⟨readG, writeG⟩
  pconstructor
  · pintro h
    papply writeG
    papply readF
    pexact h
  · pintro h
    papply writeF
    papply readG
    pexact h

fol_theorem selectorGraph_exists_unique (P : formula of 2) : ZF ⊢ ∀ a,
    (∀ b, inhabitedSubset(b, a) → ∃ x, P(b, x) ∧ x ∈ b ∧ ∀ y, P(b, y) → y = x) →
    ∃ f, (selectorGraph P)(a, f) ∧ selectsSubsets(a, f) ∧
      ∀ g, (selectorGraph P)(a, g) → g = f := by
  pintro a choose
  pcases ZF.powerSet[a] with ⟨power, subsets⟩
  phave domainSet : ∃ d, ∀ b, b ∈ d ↔ (b ∈ power ∧ ∃ x, x ∈ b)
  · papply (ZF.separate (fun u b => ∃ x, x ∈ b))[power]
  pcases domainSet with ⟨d, domain⟩
  phave mem : ∀ b, b ∈ d ↔ inhabitedSubset(b, a)
  · pintro b
    pcases domain[b] with ⟨read, write⟩
    pcases subsets[b] with ⟨subset, member⟩
    pconstructor
    · pintro hb
      phave both : b ∈ power ∧ ∃ x, x ∈ b
      · papply read
        pexact hb
      pcases both with ⟨inc, nonempty⟩
      pconstructor
      · pexact nonempty
      · papply subset
        pexact inc
    · pintro hb
      pcases hb with ⟨nonempty, inc⟩
      papply write
      pconstructor
      · papply member
        pexact inc
      · pexact nonempty
  phave collected : ∃ f, functionOn(f, d) ∧
      ∀ b x, valueAt(f, b, x) ↔ (P(b, x) ∧ b ∈ d)
  · papply (functionGraph_exists (fun b x => P(b, x)))[d]
    pintro b hb
    phave chosen : ∃ x, P(b, x) ∧ x ∈ b ∧ ∀ y, P(b, y) → y = x
    · papply choose[b]
      papply mem[b]
      pexact hb
    pcases chosen with ⟨x, hx, _, unique⟩
    pexists x
    pconstructor
    · pexact hx
    · pexact unique
  pcases collected with ⟨f, graph, values⟩
  phave specified : (selectorGraph P)(a, f)
  · pintro t
    pconstructor
    · pintro ht
      pcases graph with ⟨pairs, _⟩
      phave coords : ∃ b x, b ∈ d ∧ orderedPair(b, x, t)
      · papply pairs[t]
        pexact ht
      pcases coords with ⟨b, x, hb, pair⟩
      pexists b
      pexists x
      pconstructor
      · papply mem[b]
        pexact hb
      pconstructor
      · phave both : P(b, x) ∧ b ∈ d
        · papply values[b, x]
          pexists t
          pconstructor
          · pexact ht
          · pexact pair
        pcases both with ⟨hx, _⟩
        pexact hx
      · pexact pair
    · pintro coords
      pcases coords with ⟨b, x, hb, hx, pair⟩
      papply mem_graph_of_valueAt[f, b, x, t]
      · papply values[b, x]
        pconstructor
        · pexact hx
        · papply mem[b]
          pexact hb
      · pexact pair
  pexists f
  pconstructor
  · pexact specified
  pconstructor
  · pintro b hb
    phave chosen : ∃ x, P(b, x) ∧ x ∈ b ∧ ∀ y, P(b, y) → y = x
    · papply choose[b]
      pexact hb
    pcases chosen with ⟨x, hx, member, unique⟩
    pexists x
    pconstructor
    · papply values[b, x]
      pconstructor
      · pexact hx
      · papply mem[b]
        pexact hb
    pconstructor
    · pexact member
    · pintro y hy
      phave both : P(b, y) ∧ b ∈ d
      · papply values[b, y]
        pexact hy
      pcases both with ⟨py, _⟩
      papply unique[y]
      pexact py
  · pintro g hg
    papply (selectorGraph_unique (fun b x => P(b, x)))[a, g, f]
    · pexact hg
    · pexact specified

end ZF

end FOL

/-! ## Canonical parameter tuples from a level selector -/

namespace FOL

namespace SetTheory

fol_def tupleAgreeBelow over SetTheory : formula of 3 := fun p q n =>
  ∀ j x, j ∈ n → (valueAt(p, j, x) ↔ valueAt(q, j, x))

fol_def tupleCoordinates over SetTheory : formula of 5 := fun a s p i b =>
  ∀ x, x ∈ b ↔ (x ∈ a ∧ ∃ q, q ∈ s ∧ tupleAgreeBelow(q, p, i) ∧ valueAt(q, i, x))

fol_def chosenPrefix over SetTheory : formula of 5 := fun a f s p n =>
  ∀ i b x, i ∈ n → tupleCoordinates(a, s, p, i, b) → valueAt(p, i, x) → valueAt(f, b, x)

end SetTheory

namespace ZF

open SetTheory

fol_theorem tupleAgreeBelow_refl : ZF ⊢ ∀ p n, tupleAgreeBelow(p, p, n) := by
  pintro p n j x hj
  pconstructor
  · pintro h
    pexact h
  · pintro h
    pexact h

fol_theorem tupleAgreeBelow_symm_trans : ZF ⊢ ∀ p q t n,
    tupleAgreeBelow(p, q, n) → tupleAgreeBelow(p, t, n) → tupleAgreeBelow(q, t, n) := by
  pintro p q t n pq pt j x hj
  phave hq : valueAt(p, j, x) ↔ valueAt(q, j, x)
  · papply pq[j, x]
    pexact hj
  pcases hq with ⟨pqf, pqb⟩
  phave ht : valueAt(p, j, x) ↔ valueAt(t, j, x)
  · papply pt[j, x]
    pexact hj
  pcases ht with ⟨ptf, ptb⟩
  pconstructor
  · pintro h
    papply ptf
    papply pqb
    pexact h
  · pintro h
    papply pqf
    papply ptb
    pexact h

fol_theorem tupleCoordinates_congr : ZF ⊢ ∀ a s p q i b,
    tupleAgreeBelow(p, q, i) → tupleCoordinates(a, s, p, i, b) → tupleCoordinates(a, s, q, i, b)
    := by
  pintro a s p q i b agree coords x
  pcases coords[x] with ⟨read, write⟩
  phave convert : ∀ t, tupleAgreeBelow(t, p, i) ↔ tupleAgreeBelow(t, q, i)
  · pintro t
    phave eq : ∀ u v, tupleAgreeBelow(u, v, i) → tupleAgreeBelow(v, u, i)
    · pintro u v uv
      papply tupleAgreeBelow_symm_trans[u, v, u, i]
      · pexact uv
      · pexact tupleAgreeBelow_refl[u, i]
    pconstructor
    · pintro tp
      papply tupleAgreeBelow_symm_trans[p, t, q, i]
      · papply eq[t, p]
        pexact tp
      · pexact agree
    · pintro tq
      papply tupleAgreeBelow_symm_trans[q, t, p, i]
      · papply eq[t, q]
        pexact tq
      · papply eq[p, q]
        pexact agree
  pconstructor
  · pintro hx
    phave old : x ∈ a ∧ ∃ t, t ∈ s ∧ tupleAgreeBelow(t, p, i) ∧ valueAt(t, i, x)
    · papply read
      pexact hx
    pcases old with ⟨ha, t, ht, same, val⟩
    pconstructor
    · pexact ha
    pexists t
    pconstructor
    · pexact ht
    pconstructor
    · papply convert[t]
      pexact same
    · pexact val
  · pintro newRow
    pcases newRow with ⟨ha, t, ht, same, val⟩
    papply write
    pconstructor
    · pexact ha
    pexists t
    pconstructor
    · pexact ht
    pconstructor
    · papply convert[t]
      pexact same
    · pexact val

fol_theorem tupleCoordinates_exists : ZF ⊢ ∀ a s p i, ∃ b, tupleCoordinates(a, s, p, i, b) := by
  pintro a s p i
  papply (ZF.separate (fun d x =>
    ∃ q, q ∈ s ∧ tupleAgreeBelow(q, p, i) ∧ valueAt(q, i, x)))[a]

fol_theorem tupleCoordinates_inhabitedSubset : ZF ⊢ ∀ a s p d i b,
    tupleCoordinates(a, s, p, i, b) → p ∈ s → assignment(a, d, p) → i ∈ d →
    inhabitedSubset(b, a) := by
  pintro a s p d i b coords hp row hi
  pcases row with ⟨⟨_, total⟩, range⟩
  phave entry : ∃ x, valueAt(p, i, x) ∧ ∀ y, valueAt(p, i, y) → y = x
  · papply total[i]
    pexact hi
  pcases entry with ⟨x, hx, _⟩
  pconstructor
  · pexists x
    papply coords[x]
    pconstructor
    · papply range[i, x]
      pexact hx
    pexists p
    pconstructor
    · pexact hp
    pconstructor
    · pexact tupleAgreeBelow_refl[p, i]
    · pexact hx
  · pintro y hy
    phave both : y ∈ a ∧ ∃ q, q ∈ s ∧ tupleAgreeBelow(q, p, i) ∧ valueAt(q, i, y)
    · papply coords[y]
      pexact hy
    pcases both with ⟨ha, _⟩
    pexact ha

fol_theorem exists_chosen_prefix_successor : ZF ⊢ ∀ a f s d n k p,
    selectsSubsets(a, f) → transitive(n) → successor(n, k) → n ∈ d →
    (∀ t, t ∈ s → assignment(a, d, t)) → p ∈ s → chosenPrefix(a, f, s, p, n) →
    ∃ q, q ∈ s ∧ chosenPrefix(a, f, s, q, k) := by
  pintro a f s d n k p choose trans succ index rows hp earlier
  pcases tupleCoordinates_exists[a, s, p, n] with ⟨b, coords⟩
  phave selected : ∃ x, valueAt(f, b, x) ∧ x ∈ b ∧ ∀ y, valueAt(f, b, y) → y = x
  · papply choose[b]
    papply tupleCoordinates_inhabitedSubset[a, s, p, d, n, b]
    · pexact coords
    · pexact hp
    · papply rows[p]
      pexact hp
    · pexact index
  pcases selected with ⟨x, selectedX, hx, _⟩
  phave witness : x ∈ a ∧ ∃ q, q ∈ s ∧ tupleAgreeBelow(q, p, n) ∧ valueAt(q, n, x)
  · papply coords[x]
    pexact hx
  pcases witness with ⟨_, q, hq, same, val⟩
  pexists q
  pconstructor
  · pexact hq
  pintro i c y hi hc hy
  phave cases : i ∈ n ∨ i = n
  · papply succ[i]
    pexact hi
  pcases cases with lt | eq
  · papply earlier[i, c, y]
    · pexact lt
    · papply tupleCoordinates_congr[a, s, q, p, i, c]
      · pintro j u hj
        papply same[j, u]
        papply trans[i, j]
        · pexact lt
        · pexact hj
      · pexact hc
    · papply same[i, y]
      · pexact lt
      · pexact hy
  · phave reverse : n = i
    · psymm
      pexact eq
    phave atN : tupleCoordinates(a, s, p, n, c)
    · papply tupleCoordinates_congr[a, s, q, p, n, c]
      · pexact same
      · psubst reverse
        pexact hc
    phave sets : c = b
    · papply ZF.extensionality[c, b]
      pintro z
      pcases atN[z] with ⟨readC, writeC⟩
      pcases coords[z] with ⟨readB, writeB⟩
      pconstructor
      · pintro h
        papply writeB
        papply readC
        pexact h
      · pintro h
        papply writeC
        papply readB
        pexact h
    phave row : assignment(a, d, q)
    · papply rows[q]
      pexact hq
    pcases row with ⟨graph, _⟩
    phave sameY : y = x
    · papply valueAt_unique[q, d, n, y, x]
      · pexact graph
      · pexact index
      · psubst reverse
        pexact hy
      · pexact val
    psubst sets
    psubst sameY
    pexact selectedX

fol_theorem exists_chosen_tuple : ZF ⊢ ∀ n, finiteOrdinal(n) → ∀ a f s,
    selectsSubsets(a, f) → (∀ t, t ∈ s → assignment(a, n, t)) → (∃ t, t ∈ s) →
    ∃ p, p ∈ s ∧ chosenPrefix(a, f, s, p, n) := by
  pintro d finite a f s choose rows inhabited
  phave prefixes : ∀ n, finiteOrdinal(n) → (∀ j, j ∈ n → j ∈ d) →
      ∃ p, p ∈ s ∧ chosenPrefix(a, f, s, p, n)
  · papply (finiteOrdinal_induction (fun n => (∀ j, j ∈ n → j ∈ d) →
      ∃ p, p ∈ s ∧ chosenPrefix(a, f, s, p, n)))
    · pintro n empty subset
      pcases inhabited with ⟨p, hp⟩
      pexists p
      pconstructor
      · pexact hp
      pintro i c y hi
      pexfalso
      papply empty[i]
      pexact hi
    · pintro n k fn succ previous subset
      phave witness : ∃ p, p ∈ s ∧ chosenPrefix(a, f, s, p, n)
      · papply previous
        pintro j hj
        papply subset[j]
        papply succ[j]
        pleft
        pexact hj
      pcases witness with ⟨p, hp, least⟩
      papply exists_chosen_prefix_successor[a, f, s, d, n, k, p]
      · pexact choose
      · pcases fn with ⟨⟨trans, _⟩, _⟩
        pexact trans
      · pexact succ
      · papply subset[n]
        papply successor_mem_self[n, k]
        pexact succ
      · pexact rows
      · pexact hp
      · pexact least
  papply prefixes[d]
  · pexact finite
  · pintro j hj
    pexact hj

/-- Rows that follow the same selector agree at each successive coordinate. -/
fol_theorem chosen_tuple_unique : ZF ⊢ ∀ a f s d p q,
    ordinal(d) → selectsSubsets(a, f) → p ∈ s → assignment(a, d, p) → assignment(a, d, q) →
    chosenPrefix(a, f, s, p, d) → chosenPrefix(a, f, s, q, d) → p = q := by
  pintro a f s d p q ord choose hp rowP rowQ first second
  phave allCoords : ∀ i, i ∈ d → ∀ v, valueAt(p, i, v) ↔ valueAt(q, i, v)
  · papply (ordinal_induction (fun i => ∀ v, valueAt(p, i, v) ↔ valueAt(q, i, v)))[d]
    · pexact ord
    · pintro i hi prev
      pcases tupleCoordinates_exists[a, s, p, i] with ⟨b, coords⟩
      phave atQ : tupleCoordinates(a, s, q, i, b)
      · papply tupleCoordinates_congr[a, s, p, q, i, b]
        · pintro j u hj
          phave vals : ∀ v, valueAt(p, j, v) ↔ valueAt(q, j, v)
          · papply prev[j]
            pexact hj
          pexact vals[u]
        · pexact coords
      phave selected : ∃ x, valueAt(f, b, x) ∧ x ∈ b ∧ ∀ y, valueAt(f, b, y) → y = x
      · papply choose[b]
        papply tupleCoordinates_inhabitedSubset[a, s, p, d, i, b]
        · pexact coords
        · pexact hp
        · pexact rowP
        · pexact hi
      pcases selected with ⟨x, _, _, unique⟩
      phave sameP : ∀ y, valueAt(p, i, y) → y = x
      · pintro y hy
        papply unique[y]
        papply first[i, b, y]
        · pexact hi
        · pexact coords
        · pexact hy
      phave sameQ : ∀ y, valueAt(q, i, y) → y = x
      · pintro y hy
        papply unique[y]
        papply second[i, b, y]
        · pexact hi
        · pexact atQ
        · pexact hy
      phave getX : ∀ h, functionOn(h, d) → (∀ y, valueAt(h, i, y) → y = x) → valueAt(h, i, x)
      · pintro h graph single
        pcases graph with ⟨_, total⟩
        phave entry : ∃ y, valueAt(h, i, y) ∧ ∀ z, valueAt(h, i, z) → z = y
        · papply total[i]
          pexact hi
        pcases entry with ⟨y, hy, _⟩
        phave eq : x = y
        · psymm
          papply single[y]
          pexact hy
        psubst eq
        pexact hy
      pintro v
      pconstructor
      · pintro hv
        phave eq : v = x
        · papply sameP[v]
          pexact hv
        psubst eq
        papply getX[q]
        · pcases rowQ with ⟨graph, _⟩
          pexact graph
        · pexact sameQ
      · pintro hv
        phave eq : v = x
        · papply sameQ[v]
          pexact hv
        psubst eq
        papply getX[p]
        · pcases rowP with ⟨graph, _⟩
          pexact graph
        · pexact sameP
  papply graph_eq_of_agree[p, q, d]
  · pcases rowP with ⟨graph, _⟩
    pexact graph
  · pcases rowQ with ⟨graph, _⟩
    pexact graph
  · pintro i v hi
    phave vals : ∀ w, valueAt(p, i, w) ↔ valueAt(q, i, w)
    · papply allCoords[i]
      pexact hi
    pexact vals[v]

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
  ∃ n r, successor(m, n) ∧ formulaExtension(a, n, e, r) ∧
    ∀ z, z ∈ x ↔ (z ∈ a ∧ ∃ t, prependAssignment(p, z, t) ∧ t ∈ r)

fol_def definesMember over SetTheory : formula of 5 := fun a b m e p =>
  assignment(a, m, p) ∧ ∃ x, x ∈ b ∧ definedSection(a, m, p, e, x)

fol_def definitionCode over SetTheory : formula of 4 := fun a b m e =>
  finiteOrdinal(e) ∧ ∃ p, definesMember(a, b, m, e, p)

fol_def definitionLength over SetTheory : formula of 3 := fun a b m =>
  finiteOrdinal(m) ∧ ∃ e, definitionCode(a, b, m, e)

fol_def leastOrdinal over SetTheory (P : formula of 1) : formula of 1 := fun i =>
  ordinal(i) ∧ P(i) ∧ ∀ j, j ∈ i → ¬ P(j)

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

fol_theorem leastOrdinal_unique (P : formula of 1) : ZF ⊢ ∀ i j,
    (leastOrdinal P)(i) → (leastOrdinal P)(j) → i = j := by
  pintro i j leftMin rightMin
  pcases leftMin with ⟨oi, pi, beforeI⟩
  pcases rightMin with ⟨oj, pj, beforeJ⟩
  phave compare : i ∈ j ∨ i = j ∨ j ∈ i
  · papply ordinal_trichotomy[i, j]
    · pexact oi
    · pexact oj
  pcases compare with lt | eq | gt
  · pexfalso
    papply beforeJ[i]
    · pexact lt
    · pexact pi
  · pexact eq
  · pexfalso
    papply beforeI[j]
    · pexact gt
    · pexact pj

fol_theorem definingTuples_exists : ZF ⊢ ∀ a b m e, ∃ s, definingTuples(a, b, m, e, s) := by
  pintro a b m e
  pcases assignmentSet_exists[a, m] with ⟨rows, allRows⟩
  phave separated : ∃ s, ∀ p, p ∈ s ↔
      (p ∈ rows ∧ ∃ x, x ∈ b ∧ definedSection(a, m, p, e, x))
  · papply (ZF.separate (fun d p => ∃ x, x ∈ b ∧ definedSection(a, m, p, e, x)))[rows]
  pcases separated with ⟨s, hs⟩
  pexists s
  pintro p
  pcases hs[p] with ⟨read, write⟩
  pcases allRows[p] with ⟨row, member⟩
  pconstructor
  · pintro hp
    phave both : p ∈ rows ∧ ∃ x, x ∈ b ∧ definedSection(a, m, p, e, x)
    · papply read
      pexact hp
    pcases both with ⟨hr, defines⟩
    pconstructor
    · papply row
      pexact hr
    · pexact defines
  · pintro both
    pcases both with ⟨hr, defines⟩
    papply write
    pconstructor
    · papply member
      pexact hr
    · pexact defines

fol_theorem definingTuples_unique : ZF ⊢ ∀ a b m e s t,
    definingTuples(a, b, m, e, s) → definingTuples(a, b, m, e, t) → s = t := by
  pintro a b m e s t first second
  papply ZF.extensionality[s, t]
  pintro p
  pcases first[p] with ⟨readS, writeS⟩
  pcases second[p] with ⟨readT, writeT⟩
  pconstructor
  · pintro h
    papply writeT
    papply readS
    pexact h
  · pintro h
    papply writeS
    papply readT
    pexact h

fol_theorem least_definition_length_exists : ZF ⊢ ∀ a d b,
    definablePowerset(a, d) → inhabitedSubset(b, d) →
    ∃ m, (leastOrdinal (fun k => definitionLength(a, b, k)))(m) := by
  pintro a d b powers inhabited
  pcases inhabited with ⟨⟨first, member⟩, subset⟩
  phave defined : definableSubset(a, first)
  · papply powers[first]
    papply subset[first]
    pexact member
  papply (exists_least_ordinal (fun k => definitionLength(a, b, k)))
  pcases defined with ⟨m, p, n, e, r, fm, row, succ, fe, truth, equation⟩
  pexists m
  pconstructor
  · pcases fm with ⟨ord, _⟩
    pexact ord
  pconstructor
  · pexact fm
  pexists e
  pconstructor
  · pexact fe
  pexists p
  pconstructor
  · pexact row
  pexists first
  pconstructor
  · pexact member
  pexists n
  pexists r
  pconstructor
  · pexact succ
  pconstructor
  · pexact truth
  · pexact equation

fol_theorem least_definition_code_exists : ZF ⊢ ∀ a b m, definitionLength(a, b, m) →
    ∃ e, (leastOrdinal (fun k => definitionCode(a, b, m, k)))(e) := by
  pintro a b m length
  pcases length with ⟨_, someCode⟩
  papply (exists_least_ordinal (fun k => definitionCode(a, b, m, k)))
  pcases someCode with ⟨e, he⟩
  pexists e
  pconstructor
  · pcases he with ⟨⟨ord, _⟩, _⟩
    pexact ord
  · pexact he

fol_theorem chosen_defining_tuple_exists : ZF ⊢ ∀ a f b m e s, finiteOrdinal(m) →
    selectsSubsets(a, f) → definitionCode(a, b, m, e) → definingTuples(a, b, m, e, s) →
    ∃ p, p ∈ s ∧ chosenPrefix(a, f, s, p, m) := by
  pintro a f b m e s fm choose code hs
  pcases code with ⟨_, someRow⟩
  phave selectRows : ∀ u g t, selectsSubsets(u, g) →
      (∀ p, p ∈ t → assignment(u, m, p)) →
      (∃ p, p ∈ t) → ∃ p, p ∈ t ∧ chosenPrefix(u, g, t, p, m)
  · papply exists_chosen_tuple[m]
    pexact fm
  papply selectRows[a, f, s]
  · pexact choose
  · pintro p hp
    pcases hs[p] with ⟨read, _⟩
    phave entry : definesMember(a, b, m, e, p)
    · papply read
      pexact hp
    pcases entry with ⟨row, _⟩
    pexact row
  · pcases someRow with ⟨p, hp⟩
    pexists p
    pcases hs[p] with ⟨_, write⟩
    papply write
    pexact hp

fol_theorem successorChoice_intro : ZF ⊢ ∀ a f b m e s p x,
    (leastOrdinal (fun k => definitionLength(a, b, k)))(m) →
    (leastOrdinal (fun k => definitionCode(a, b, m, k)))(e) →
    definingTuples(a, b, m, e, s) → p ∈ s → chosenPrefix(a, f, s, p, m) →
    x ∈ b → definedSection(a, m, p, e, x) → successorChoice(a, f, b, x) := by
  pintro a f b m e s p x leastM leastE hs hp chosen hx equation
  pexists m
  pexists e
  pexists s
  pexists p
  pconstructor
  · pexact leastM
  pconstructor
  · pexact leastE
  pconstructor
  · pexact hs
  pconstructor
  · pexact hp
  pconstructor
  · pexact chosen
  pconstructor
  · pexact hx
  · pexact equation

fol_theorem successorChoice_of_chosen_tuple : ZF ⊢ ∀ a f b m e s p,
    (leastOrdinal (fun k => definitionLength(a, b, k)))(m) →
    (leastOrdinal (fun k => definitionCode(a, b, m, k)))(e) →
    definingTuples(a, b, m, e, s) → p ∈ s → chosenPrefix(a, f, s, p, m) →
    ∃ x, successorChoice(a, f, b, x) ∧ x ∈ b := by
  pintro a f b m e s p leastM leastE hs hp chosen
  phave entry : definesMember(a, b, m, e, p)
  · pcases hs[p] with ⟨read, _⟩
    papply read
    pexact hp
  pcases entry with ⟨_, x, hx, equation⟩
  pexists x
  pconstructor
  · papply successorChoice_intro[a, f, b, m, e, s, p, x]
    · pexact leastM
    · pexact leastE
    · pexact hs
    · pexact hp
    · pexact chosen
    · pexact hx
    · pexact equation
  · pexact hx

fol_theorem successorChoice_of_least_code : ZF ⊢ ∀ a f b m e,
    selectsSubsets(a, f) → (leastOrdinal (fun k => definitionLength(a, b, k)))(m) →
    (leastOrdinal (fun k => definitionCode(a, b, m, k)))(e) →
    ∃ x, successorChoice(a, f, b, x) ∧ x ∈ b := by
  pintro a f b m e choose leastM leastE
  pcases definingTuples_exists[a, b, m, e] with ⟨s, hs⟩
  phave selected : ∃ p, p ∈ s ∧ chosenPrefix(a, f, s, p, m)
  · papply chosen_defining_tuple_exists[a, f, b, m, e, s]
    · pcases leastM with ⟨_, ⟨fm, _⟩, _⟩
      pexact fm
    · pexact choose
    · pcases leastE with ⟨_, code, _⟩
      pexact code
    · pexact hs
  pcases selected with ⟨p, hp, chosen⟩
  papply successorChoice_of_chosen_tuple[a, f, b, m, e, s, p]
  · pexact leastM
  · pexact leastE
  · pexact hs
  · pexact hp
  · pexact chosen

fol_theorem successorChoice_exists : ZF ⊢ ∀ a f d b,
    selectsSubsets(a, f) → definablePowerset(a, d) → inhabitedSubset(b, d) →
    ∃ x, successorChoice(a, f, b, x) ∧ x ∈ b := by
  pintro a f d b choose powers inhabited
  phave length : ∃ m, (leastOrdinal (fun k => definitionLength(a, b, k)))(m)
  · papply least_definition_length_exists[a, d, b]
    · pexact powers
    · pexact inhabited
  pcases length with ⟨m, leastM⟩
  phave code : ∃ e, (leastOrdinal (fun k => definitionCode(a, b, m, k)))(e)
  · papply least_definition_code_exists[a, b, m]
    pcases leastM with ⟨_, lengthM, _⟩
    pexact lengthM
  pcases code with ⟨e, leastE⟩
  papply successorChoice_of_least_code[a, f, b, m, e]
  · pexact choose
  · pexact leastM
  · pexact leastE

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
    selectsSubsets(a, f) → successorChoice(a, f, b, x) → successorChoice(a, f, b, y) → x = y := by
  pintro a f b x y choose first second
  pcases first with ⟨m, e, s, p, leastM, leastE, tuplesS, hp, chosenP, _, definedX⟩
  pcases second with ⟨k, j, t, q, leastK, leastJ, tuplesT, hq, chosenQ, _, definedY⟩
  phave lengths : m = k
  · papply (leastOrdinal_unique (fun n => definitionLength(a, b, n)))[m, k]
    · pexact leastM
    · pexact leastK
  phave codes : e = j
  · papply (leastOrdinal_unique (fun n => definitionCode(a, b, m, n)))[e, j]
    · pexact leastE
    · psubst lengths
      pexact leastJ
  phave sets : s = t
  · papply definingTuples_unique[a, b, m, e, s, t]
    · pexact tuplesS
    · psubst lengths
      psubst codes
      pexact tuplesT
  phave rowP : assignment(a, m, p)
  · phave entry : definesMember(a, b, m, e, p)
    · pcases tuplesS[p] with ⟨read, _⟩
      papply read
      pexact hp
    pcases entry with ⟨row, _⟩
    pexact row
  phave rowQ : assignment(a, k, q)
  · phave entry : definesMember(a, b, k, j, q)
    · pcases tuplesT[q] with ⟨read, _⟩
      papply read
      pexact hq
    pcases entry with ⟨row, _⟩
    pexact row
  phave rows : p = q
  · papply chosen_tuple_unique[a, f, s, m, p, q]
    · pcases leastM with ⟨ord, _⟩
      pexact ord
    · pexact choose
    · pexact hp
    · pexact rowP
    · psubst lengths
      pexact rowQ
    · pexact chosenP
    · psubst lengths
      psubst sets
      pexact chosenQ
  papply definableSection_unique[a, m, p, e, x, y]
  · pexact definedX
  · psubst lengths
    psubst codes
    psubst rows
    pexact definedY

fol_theorem exists_unique_successor_selector : ZF ⊢ ∀ a f d,
    selectsSubsets(a, f) → definablePowerset(a, d) →
    ∃ g, (selectorGraph (fun b x => successorChoice(a, f, b, x)))(d, g) ∧
      selectsSubsets(d, g) ∧ ∀ k, (selectorGraph (fun b x => successorChoice(a, f, b, x)))(d, k) →
        k = g := by
  pintro a f d choose powers
  papply (selectorGraph_exists_unique (fun b x => successorChoice(a, f, b, x)))[d]
  pintro b inhabited
  phave existsX : ∃ x, successorChoice(a, f, b, x) ∧ x ∈ b
  · papply successorChoice_exists[a, f, d, b]
    · pexact choose
    · pexact powers
    · pexact inhabited
  pcases existsX with ⟨x, chosen, member⟩
  pexists x
  pconstructor
  · pexact chosen
  pconstructor
  · pexact member
  · pintro y hy
    papply successorChoice_unique[a, f, b, y, x]
    · pexact choose
    · pexact hy
    · pexact chosen

end FOL.ZF

/-! ## Selectors at empty and limit levels -/

namespace FOL

namespace SetTheory

fol_def levelMeets over SetTheory : formula of 2 := fun b j =>
  ∃ c x, constructibleLevel(j, c) ∧ x ∈ b ∧ x ∈ c

fol_def firstLevelMeeting over SetTheory : formula of 3 := fun i b j =>
  j ∈ i ∧ levelMeets(b, j) ∧ ∀ k, k ∈ j → ¬ levelMeets(b, k)

fol_def intersectionOf over SetTheory : formula of 3 := fun b c s =>
  ∀ x, x ∈ s ↔ (x ∈ b ∧ x ∈ c)

/-- The earlier selector chooses from the intersection with the first level meeting b. -/
fol_def limitChoice over SetTheory : formula of 4 := fun i h b x =>
  ∃ j c s f, firstLevelMeeting(i, b, j) ∧ constructibleLevel(j, c) ∧
    intersectionOf(b, c, s) ∧ valueAt(h, j, f) ∧ valueAt(f, s, x)

end SetTheory

namespace ZF

open SetTheory

fol_theorem first_level_meeting_exists : ZF ⊢ ∀ i a b, limitOrdinal(i) →
    constructibleLevel(i, a) → inhabitedSubset(b, a) → ∃ j, firstLevelMeeting(i, b, j) := by
  pintro i a b lim ha hb
  phave oi : ordinal(i)
  · pcases lim with ⟨oi, _⟩
    pexact oi
  pcases hb with ⟨⟨x, hx⟩, subset⟩
  phave earlier : ∃ j c, j ∈ i ∧ constructibleLevel(j, c) ∧ x ∈ c
  · phave levels : ∀ x, x ∈ a ↔ ∃ j c, j ∈ i ∧ constructibleLevel(j, c) ∧ x ∈ c
    · papply mem_limit_level_iff[i, a]
      · pexact lim
      · pexact ha
    papply levels[x]
    papply subset[x]
    pexact hx
  pcases earlier with ⟨j, c, hj, hc, hxc⟩
  phave least : ∃ k, ordinal(k) ∧ (k ∈ i ∧ levelMeets(b, k)) ∧
      ∀ l, l ∈ k → ¬ (l ∈ i ∧ levelMeets(b, l))
  · papply (exists_least_ordinal (fun k => k ∈ i ∧ levelMeets(b, k)))
    pexists j
    pconstructor
    · papply ordinal_of_mem[i, j]
      · pexact oi
      · pexact hj
    · pconstructor
      · pexact hj
      · pexists c
        pexists x
        pconstructor
        · pexact hc
        · pconstructor
          · pexact hx
          · pexact hxc
  pcases least with ⟨k, _, ⟨hk, meets⟩, before⟩
  pexists k
  pconstructor
  · pexact hk
  · pconstructor
    · pexact meets
    · pintro l hl hm
      papply before[l]
      · pexact hl
      · pconstructor
        · papply mem_of_mem_of_ordinal[i, k, l]
          · pexact oi
          · pexact hk
          · pexact hl
        · pexact hm

fol_theorem first_level_meeting_unique : ZF ⊢ ∀ i b j k, ordinal(i) →
    firstLevelMeeting(i, b, j) → firstLevelMeeting(i, b, k) → j = k := by
  pintro i b j k oi firstJ firstK
  pcases firstJ with ⟨hj, jMeets, beforeJ⟩
  pcases firstK with ⟨hk, kMeets, beforeK⟩
  phave compare : j ∈ k ∨ j = k ∨ k ∈ j
  · papply ordinal_trichotomy[j, k]
    · papply ordinal_of_mem[i, j]
      · pexact oi
      · pexact hj
    · papply ordinal_of_mem[i, k]
      · pexact oi
      · pexact hk
  pcases compare with before | equal | after
  · pexfalso
    papply beforeK[j]
    · pexact before
    · pexact jMeets
  · pexact equal
  · pexfalso
    papply beforeJ[k]
    · pexact after
    · pexact kMeets

fol_theorem intersectionOf_unique : ZF ⊢ ∀ b c s t, intersectionOf(b, c, s) →
    intersectionOf(b, c, t) → s = t := by
  pintro b c s t hs ht
  papply ZF.extensionality[s, t]
  pintro x
  pconstructor
  · pintro hx
    papply ht[x]
    papply hs[x]
    pexact hx
  · pintro hx
    papply hs[x]
    papply ht[x]
    pexact hx

fol_theorem exists_unique_limit_choice : ZF ⊢ ∀ i a h b,
    limitOrdinal(i) → constructibleLevel(i, a) → functionOn(h, i) →
    (∀ j c f, j ∈ i → constructibleLevel(j, c) → valueAt(h, j, f) →
      selectsSubsets(c, f)) →
    inhabitedSubset(b, a) →
    ∃ x, limitChoice(i, h, b, x) ∧ x ∈ b ∧
      (∀ y, limitChoice(i, h, b, y) → y = x) := by
  pintro i a h b lim ha graph selectors hb
  phave first : ∃ j, firstLevelMeeting(i, b, j)
  · papply first_level_meeting_exists[i, a, b]
    · pexact lim
    · pexact ha
    · pexact hb
  pcases first with ⟨j, first⟩
  phave meeting : j ∈ i ∧ levelMeets(b, j)
  · pcases first with ⟨hj, meets, _⟩
    pconstructor
    · pexact hj
    · pexact meets
  pcases meeting with ⟨hj, c, z, hc, hzb, hzc⟩
  phave cut : ∃ s, intersectionOf(b, c, s)
  · pexact (separate (fun d x => x ∈ c))[b]
  pcases cut with ⟨s, hs⟩
  phave inhabited : inhabitedSubset(s, c)
  · pconstructor
    · pexists z
      papply hs[z]
      pconstructor
      · pexact hzb
      · pexact hzc
    · pintro x hx
      phave member : x ∈ b ∧ x ∈ c
      · papply hs[x]
        pexact hx
      pcases member with ⟨_, inLevel⟩
      pexact inLevel
  phave earlier : ∃ f, valueAt(h, j, f) ∧ ∀ g, valueAt(h, j, g) → g = f
  · pcases graph with ⟨_, total⟩
    papply total[j]
    pexact hj
  pcases earlier with ⟨f, hf, sameSelector⟩
  phave selected : ∃ x, valueAt(f, s, x) ∧ x ∈ s ∧ ∀ y, valueAt(f, s, y) → y = x
  · phave selector : selectsSubsets(c, f)
    · papply selectors[j, c, f]
      · pexact hj
      · pexact hc
      · pexact hf
    papply selector[s]
    pexact inhabited
  pcases selected with ⟨x, hx, hxs, sameChoice⟩
  pexists x
  pconstructor
  · pexists j
    pexists c
    pexists s
    pexists f
    pconstructor
    · pexact first
    · pconstructor
      · pexact hc
      · pconstructor
        · pexact hs
        · pconstructor
          · pexact hf
          · pexact hx
  · pconstructor
    · phave member : x ∈ b ∧ x ∈ c
      · papply hs[x]
        pexact hxs
      pcases member with ⟨hxb, _⟩
      pexact hxb
    · pintro y hy
      pcases hy with ⟨k, d, t, g, otherFirst, hd, ht, hg, hy⟩
      phave sameIndex : k = j
      · papply first_level_meeting_unique[i, b, k, j]
        · pcases lim with ⟨oi, _⟩
          pexact oi
        · pexact otherFirst
        · pexact first
      prw [sameIndex] at hd
      prw [sameIndex] at hg
      phave sameLevel : d = c
      · papply constructibleLevel_unique[j, d, c]
        · pexact hd
        · pexact hc
      prw [sameLevel] at ht
      phave sameCut : t = s
      · papply intersectionOf_unique[b, c, t, s]
        · pexact ht
        · pexact hs
      phave sameGraph : g = f
      · papply sameSelector[g]
        pexact hg
      prw [sameGraph, sameCut] at hy
      papply sameChoice[y]
      pexact hy

/-- The selectors at the earlier levels determine the selector at their limit. -/
fol_theorem exists_unique_limit_selector : ZF ⊢ ∀ i a h,
    limitOrdinal(i) → constructibleLevel(i, a) → functionOn(h, i) →
    (∀ j c f, j ∈ i → constructibleLevel(j, c) → valueAt(h, j, f) →
      selectsSubsets(c, f)) →
    ∃ f, (selectorGraph (fun b x => limitChoice(i, h, b, x)))(a, f) ∧
      selectsSubsets(a, f) ∧
      ∀ g, (selectorGraph (fun b x => limitChoice(i, h, b, x)))(a, g) → g = f := by
  pintro i a h lim ha graph selectors
  papply (selectorGraph_exists_unique (fun b x => limitChoice(i, h, b, x)))[a]
  pintro b hb
  papply exists_unique_limit_choice[i, a, h, b]
  · pexact lim
  · pexact ha
  · pexact graph
  · pexact selectors
  · pexact hb

/-- The empty set has no inhabited subsets, so the empty graph suffices. -/
fol_theorem exists_unique_empty_selector : ZF ⊢ ∀ a, isEmpty(a) →
    ∃ f, isEmpty(f) ∧ selectsSubsets(a, f) ∧ ∀ g, isEmpty(g) → g = f := by
  pintro a ha
  pcases exists_unique_empty with ⟨f, hf, unique⟩
  pexists f
  pconstructor
  · pexact hf
  · pconstructor
    · pintro b hb
      pcases hb with ⟨⟨x, hx⟩, subset⟩
      pexfalso
      papply ha[x]
      papply subset[x]
      pexact hx
    · pexact unique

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
  ∃ a, constructibleLevel(i, a) ∧ selectsSubsets(a, f) ∧
    (isEmpty(i) → isEmpty(f)) ∧
    (∀ j c g, successor(j, i) → constructibleLevel(j, c) → valueAt(h, j, g) →
      (selectorGraph (fun b x => successorChoice(c, g, b, x)))(a, f)) ∧
    (limitOrdinal(i) → (selectorGraph (fun b x => limitChoice(i, h, b, x)))(a, f))

/-- The function on d giving the selectors at all earlier indices. -/
fol_def selectorHistory over SetTheory : formula of 2 := fun d h =>
  (recursiveHistory (fun i k f => selectorStep(i, k, f)))(d, h)

end SetTheory

namespace ZF

open SetTheory

fol_theorem selectsSubsets_of_selector_history : ZF ⊢ ∀ d h i a f,
    ordinal(d) → selectorHistory(d, h) → i ∈ d →
      constructibleLevel(i, a) → valueAt(h, i, f) → selectsSubsets(a, f) := by
  pintro d h i a f od history hi level hf
  phave earlier : ∃ k, selectorHistory(i, k) ∧ selectorStep(i, k, f)
  · papply (recursive_value_of_history (fun i k f => selectorStep(i, k, f)))[d, h, i, f]
    · pexact od
    · pexact history
    · pexact hi
    · pexact hf
  pcases earlier with ⟨k, _, step⟩
  pcases step with ⟨b, other, select, _, _, _⟩
  phave same : a = b
  · papply constructibleLevel_unique[i, a, b]
    · pexact level
    · pexact other
  psubst same
  pexact select

fol_theorem selector_step_empty : ZF ⊢ ∀ i h, isEmpty(i) →
    ∃ f, selectorStep(i, h, f) ∧ ∀ g, selectorStep(i, h, g) → g = f := by
  pintro i h empty
  phave level : constructibleLevel(i, i)
  · papply constructibleLevel_empty[i]
    pexact empty
  phave existsGraph :
      ∃ f, isEmpty(f) ∧ selectsSubsets(i, f) ∧ ∀ g, isEmpty(g) → g = f
  · papply exists_unique_empty_selector[i]
    pexact empty
  pcases existsGraph with ⟨f, hf, select, unique⟩
  pexists f
  pconstructor
  · pexists i
    pconstructor
    · pexact level
    · pconstructor
      · pexact select
      · pconstructor
        · pintro unused
          pexact hf
        · pconstructor
          · pintro j c g predecessor level value
            pexfalso
            papply empty_not_successor[i, j]
            · pexact empty
            · pexact predecessor
          · pintro limit
            pexfalso
            papply empty_not_limitOrdinal[i]
            · pexact empty
            · pexact limit
  · pintro g hg
    pcases hg with ⟨a, _, _, emptyGraph, _, _⟩
    papply unique[g]
    papply emptyGraph
    pexact empty

fol_theorem selector_step_limit : ZF ⊢ ∀ i h, limitOrdinal(i) → selectorHistory(i, h) →
    ∃ f, selectorStep(i, h, f) ∧ ∀ g, selectorStep(i, h, g) → g = f := by
  pintro i h limit history
  phave oi : ordinal(i)
  · pcases limit with ⟨oi, _⟩
    pexact oi
  phave graph : functionOn(h, i)
  · pcases history with ⟨graph, _⟩
    pexact graph
  phave level : ∃ a, constructibleLevel(i, a)
  · papply exists_level[i]
    pexact oi
  pcases level with ⟨a, ha⟩
  phave existsGraph :
      ∃ f, (selectorGraph (fun b x => limitChoice(i, h, b, x)))(a, f) ∧ selectsSubsets(a, f) ∧
        ∀ g, (selectorGraph (fun b x => limitChoice(i, h, b, x)))(a, g) → g = f
  · papply exists_unique_limit_selector[i, a, h]
    · pexact limit
    · pexact ha
    · pexact graph
    · pintro j c g hj hc hg
      papply selectsSubsets_of_selector_history[i, h, j, c, g]
      · pexact oi
      · pexact history
      · pexact hj
      · pexact hc
      · pexact hg
  pcases existsGraph with ⟨f, hf, select, unique⟩
  pexists f
  pconstructor
  · pexists a
    pconstructor
    · pexact ha
    · pconstructor
      · pexact select
      · pconstructor
        · pintro empty
          pexfalso
          papply empty_not_limitOrdinal[i]
          · pexact empty
          · pexact limit
        · pconstructor
          · pintro j c g successor level value
            pexfalso
            papply successor_not_limitOrdinal[j, i]
            · pexact successor
            · pexact limit
          · pintro unused
            pexact hf
  · pintro g hg
    pcases hg with ⟨b, hb, _, _, _, limitGraph⟩
    phave same : a = b
    · papply constructibleLevel_unique[i, a, b]
      · pexact ha
      · pexact hb
    papply unique[g]
    psubst same
    papply limitGraph
    pexact limit

fol_theorem selector_step_successor : ZF ⊢ ∀ j i h, ordinal(j) → successor(j, i) →
    selectorHistory(i, h) →
    ∃ f, selectorStep(i, h, f) ∧ ∀ g, selectorStep(i, h, g) → g = f := by
  pintro j i h oj successor history
  phave oi : ordinal(i)
  · papply ordinal_successor[j, i]
    · pexact oj
    · pexact successor
  phave hj : j ∈ i
  · papply successor_mem_self[j, i]
    pexact successor
  phave level : ∃ c, constructibleLevel(j, c)
  · papply exists_level[j]
    pexact oj
  pcases level with ⟨c, hc⟩
  phave later : ∃ a, constructibleLevel(i, a) ∧ definablePowerset(c, a)
  · papply exists_level_successor[j, i, c]
    · pexact successor
    · pexact hc
  pcases later with ⟨a, ha, powerset⟩
  phave earlierGraph :
      ∃ g, valueAt(h, j, g) ∧ ∀ k, valueAt(h, j, k) → k = g
  · pcases history with ⟨⟨_, total⟩, _⟩
    papply total[j]
    pexact hj
  pcases earlierGraph with ⟨g, hg, uniqueEarlier⟩
  phave earlierSelector : selectsSubsets(c, g)
  · papply selectsSubsets_of_selector_history[i, h, j, c, g]
    · pexact oi
    · pexact history
    · pexact hj
    · pexact hc
    · pexact hg
  phave existsGraph :
      ∃ f, (selectorGraph (fun b x => successorChoice(c, g, b, x)))(a, f) ∧
        selectsSubsets(a, f) ∧
        ∀ k, (selectorGraph (fun b x => successorChoice(c, g, b, x)))(a, k) → k = f
  · papply exists_unique_successor_selector[c, g, a]
    · pexact earlierSelector
    · pexact powerset
  pcases existsGraph with ⟨f, hf, select, unique⟩
  pexists f
  pconstructor
  · pexists a
    pconstructor
    · pexact ha
    · pconstructor
      · pexact select
      · pconstructor
        · pintro empty
          pexfalso
          papply empty_not_successor[i, j]
          · pexact empty
          · pexact successor
        · pconstructor
          · pintro k b v predecessor level value
            phave sameIndex : k = j
            · papply successor_inj[k, j, i]
              · pexact predecessor
              · pexact successor
            prw [sameIndex] at level
            prw [sameIndex] at value
            phave sameLevel : b = c
            · papply constructibleLevel_unique[j, b, c]
              · pexact level
              · pexact hc
            phave sameGraph : v = g
            · papply uniqueEarlier[v]
              pexact value
            psubst sameLevel
            psubst sameGraph
            pexact hf
          · pintro limit
            pexfalso
            papply successor_not_limitOrdinal[j, i]
            · pexact successor
            · pexact limit
  · pintro k hk
    pcases hk with ⟨b, hb, _, _, successorGraph, _⟩
    phave same : a = b
    · papply constructibleLevel_unique[i, a, b]
      · pexact ha
      · pexact hb
    papply unique[k]
    psubst same
    papply successorGraph[j, c, g]
    · pexact successor
    · pexact hc
    · pexact hg

fol_theorem selector_step_exists_unique : ZF ⊢
    ∀ i, ordinal(i) → ∀ h, selectorHistory(i, h) →
    ∃ f, selectorStep(i, h, f) ∧ ∀ g, selectorStep(i, h, g) → g = f := by
  papply (ordinal_induction_cases (fun i => ∀ h, selectorHistory(i, h) →
    ∃ f, selectorStep(i, h, f) ∧ ∀ g, selectorStep(i, h, g) → g = f))
  · pintro i empty h unused
    papply selector_step_empty[i, h]
    pexact empty
  · pintro j i oj successor previous h history
    papply selector_step_successor[j, i, h]
    · pexact oj
    · pexact successor
    · pexact history
  · pintro i limit previous h history
    papply selector_step_limit[i, h]
    · pexact limit
    · pexact history

/-- Every constructible level has a graph choosing from each of its nonempty subsets. -/
fol_theorem exists_constructible_level_selector : ZF ⊢ ∀ i a,
    constructibleLevel(i, a) → ∃ f, selectsSubsets(a, f) := by
  pintro i a level
  phave oi : ordinal(i)
  · pcases level with ⟨oi, _⟩
    pexact oi
  phave stepTotal : ∀ j k, ordinal(j) → selectorHistory(j, k) →
      ∃ f, selectorStep(j, k, f) ∧ ∀ g, selectorStep(j, k, g) → g = f
  · pintro j k oj history
    phave atIndex : ∀ h, selectorHistory(j, h) →
        ∃ f, selectorStep(j, h, f) ∧ ∀ g, selectorStep(j, h, g) → g = f
    · papply selector_step_exists_unique[j]
      pexact oj
    papply atIndex[k]
    pexact history
  phave existsHistory : ∃ h, selectorHistory(i, h) ∧ ∀ k, selectorHistory(i, k) → k = h
  · phave recursion : ∀ d, ordinal(d) →
        ∃ h, selectorHistory(d, h) ∧ ∀ k, selectorHistory(d, k) → k = h
    · papply (recursive_history_exists_unique (fun i h f => selectorStep(i, h, f)))
      pexact stepTotal
    papply recursion[i]
    pexact oi
  pcases existsHistory with ⟨h, history, _⟩
  phave existsStep : ∃ f, selectorStep(i, h, f) ∧ ∀ g, selectorStep(i, h, g) → g = f
  · papply stepTotal[i, h]
    · pexact oi
    · pexact history
  pcases existsStep with ⟨f, step, _⟩
  pcases step with ⟨b, hb, select, _, _, _⟩
  pexists f
  phave same : a = b
  · papply constructibleLevel_unique[i, a, b]
    · pexact level
    · pexact hb
  psubst same
  pexact select

end ZF

end FOL

/-!
## Choice from constructibility
`ZF.choice_of_vEqualsL` uses a level containing the family to choose one element from
each of its members. `ZFL.choice` applies this implication to the axiom of constructibility.
-/

namespace FOL

open SetTheory

/-- If all sets are constructible, the selector for a level containing the family defines
a choice function on that family. -/
fol_theorem ZF.choice_of_vEqualsL : ZF ⊢ vEqualsL → SetTheory.choice := by
  pintro allConstructible a nonempty
  phave witness : L(a)
  · pexact allConstructible[a]
  pcases witness with ⟨i, d, level, had⟩
  phave trans : transitive(d)
  · phave properties : transitive(d) ∧
        ∀ j c, j ∈ i → constructibleLevel(j, c) → ∀ x, x ∈ c → x ∈ d
    · papply ZF.level_transitive_and_contains_earlier[i, d]
      pexact level
    pcases properties with ⟨trans, _⟩
    pexact trans
  phave selector : ∃ s, selectsSubsets(d, s)
  · papply ZF.exists_constructible_level_selector[i, d]
    pexact level
  pcases selector with ⟨s, hs⟩
  papply (ZF.choice_function_of_unique_selection (fun x y => valueAt(s, x, y)))[a]
  pintro x hx
  papply hs[x]
  pconstructor
  · papply nonempty[x]
    pexact hx
  · pintro y hy
    papply trans[x, y]
    · papply trans[a, x]
      · pexact had
      · pexact hx
    · pexact hy

/-- ZF with the axiom of constructibility proves the choice-function sentence. -/
fol_theorem ZFL.choice : ZFL ⊢ SetTheory.choice := by
  papply ZF.choice_of_vEqualsL
  pexact ZFL.all_constructible

namespace ZFC

/-- A ZF axiom gives a hypothesis leaf in ZFL. For choice, use the supplied proof tree. -/
theorem isProofOf_axiom_ZFL : ∀ p, IsProofOf SetTheory.language ZFL.isAxiom SetTheory.choice p →
    ∀ A, isAxiom A = 1 → IsProofOf SetTheory.language ZFL.isAxiom A
      (ite (ZF.isAxiom A) (Proof.hypothesis A) p) := by
  intro p hp A h
  by_cases parent : ZF.isAxiom A = 0
  · rw [parent, ite_zero]
    have recognition : isAxiom A =
        bor (ZF.isAxiom A) (bor (eqb A SetTheory.choice) 0) := rfl
    have recognizesChoice : ¬ eqb A SetTheory.choice = 0 := by
      intro noChoice
      rw [recognition, parent, noChoice] at h
      exact zero_ne_succ 0 h
    have equal := and_left (eqb_ne_zero A SetTheory.choice) recognizesChoice
    exact eq_subst (fun B => IsProofOf SetTheory.language ZFL.isAxiom B p)
      (eq_symm equal) hp
  · rw [ite_of_ne_zero _ _ _ parent]
    have accepted : ZFL.isAxiom A = 1 :=
      bor_of_ne_zero (ZF.isAxiom A) (bor (ZFL.constructibility.isAxiom A) 0) parent
    exact (isProof_hypothesis SetTheory.language ZFL.isAxiom A accepted,
      Proof.conclusion_hypothesis A)

/-- Every ZFC theorem is provable in ZF + V = L. -/
theorem subtheory_ZFL : Subtheory SetTheory.language isAxiom ZFL.isAxiom := by
  rcases ZFL.choice with (p, hp)
  exact subtheory_of_isProofOf SetTheory.language isAxiom ZFL.isAxiom
    (fun A => ite (ZF.isAxiom A) (Proof.hypothesis A) p) (isProofOf_axiom_ZFL p hp)

register_fol_subtheory subtheory_ZFL

end ZFC

end FOL

end
