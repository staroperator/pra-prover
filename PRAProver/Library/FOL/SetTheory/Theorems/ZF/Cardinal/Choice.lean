module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Enumeration
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Omega

/-!
# Cardinals under the axiom of choice in ZF

The theorems of this module are proved in `ZF`. Those that need the axiom of choice take the
sentence `AC` as a hypothesis, placed after the universal quantifiers of the statement.
-/

pra

namespace FOL

namespace ZF

open SetTheory

/-!
## Selectors, choice graphs, and ordinal enumerations
- `exists_subsetChoiceFunction` constructs a selector on the nonempty subsets of any set.
- `exists_choice_graph` selects a value in a target set for every input of a total relation.
- `exists_ordinal_equinumerous` places every set in bijection with an ordinal.
- `exists_cardinal_equinumerous` places every set in bijection with an initial ordinal.
-/

/-- Choice on the family of nonempty subsets of a supplies a selector on a. -/
fol_theorem exists_subsetChoiceFunction : ZF ⊢ ∀ a, AC → ∃ f, subsetChoiceFunction(a, f) := by
  pintro a choice
  pcases ZF.powerSet[a] with ⟨p, power⟩
  pcases (ZF.separate (fun d r => ∃ x, x ∈ r))[p] with ⟨s, hs⟩
  phave choices : ∃ f, choiceFunction(s, f)
  · papply choice[s]
    pintro r hr
    phave parts : r ∈ p ∧ ∃ x, x ∈ r
    · papply hs[r]
      pexact hr
    pcases parts with ⟨_, inhabited⟩
    pexact inhabited
  pcases choices with ⟨f, graph, choices⟩
  pexists f
  pintro r subset
  pcases subset with ⟨inhabited, included⟩
  phave hr : r ∈ s
  · papply hs[r]
    pconstructor
    · papply power[r]
      pexact included
    · pexact inhabited
  phave chosen : ∃ x, valueAt f r x ∧ x ∈ r
  · papply choices[r]
    pexact hr
  pcases chosen with ⟨x, value, member⟩
  pexists x
  pconstructor
  · pexact value
  pconstructor
  · pexact member
  · pintro y hy
    papply valueAt_unique[f, s, r, y, x]
    · pexact graph
    · pexact hr
    · pexact hy
    · pexact value

/-- Choice gives a function that selects a value of a total relation with values in a set. -/
fol_theorem exists_choice_graph (P : formula of 2) : ZF ⊢ ∀ d c, AC →
    (∀ b, b ∈ d → ∃ v, v ∈ c ∧ P(b, v)) →
    ∃ f, functionOn f d ∧ ∀ b v, b ∈ d → valueAt f b v → v ∈ c ∧ P(b, v) := by
  pintro d c choice total
  phave selector : ∃ g, subsetChoiceFunction(c, g)
  · papply exists_subsetChoiceFunction[c]
    pexact choice
  pcases selector with ⟨g, hg⟩
  phave collection : ∃ f, functionOn f d ∧ ∀ b v,
      valueAt f b v ↔ (∃ s,
        (∀ u, u ∈ s ↔ u ∈ c ∧ P(b, u)) ∧
        valueAt g s v ∧ v ∈ s) ∧ b ∈ d
  · papply (functionGraph_exists (fun b v => ∃ s,
      (∀ u, u ∈ s ↔ u ∈ c ∧ P(b, u)) ∧
      valueAt g s v ∧ v ∈ s))[d]
    pintro b hb
    phave fiber : ∃ s, ∀ u, u ∈ s ↔ u ∈ c ∧ P(b, u)
    · papply (ZF.separate (fun z u => P(b, u)))[c]
    pcases fiber with ⟨s, hs⟩
    phave inhabited : nonempty(s) ∧ subset s c
    · pconstructor
      · phave description : ∃ v, v ∈ c ∧ P(b, v)
        · papply total[b]
          pexact hb
        pcases description with ⟨v, hv⟩
        pexists v
        papply hs[v]
        pexact hv
      · pintro v hv
        phave info : v ∈ c ∧ P(b, v)
        · papply hs[v]
          pexact hv
        pcases info with ⟨inCodes, _⟩
        pexact inCodes
    phave selected : ∃ v, valueAt g s v ∧ v ∈ s ∧ ∀ u, valueAt g s u → u = v
    · papply hg[s]
      pexact inhabited
    pcases selected with ⟨v, value, member, unique⟩
    pexists v
    pconstructor
    · pexists s
      pconstructor
      · pexact hs
      · pconstructor
        · pexact value
        · pexact member
    · pintro u other
      pcases other with ⟨r, hr, read, _⟩
      phave same : s = r
      · papply ZF.extensionality[s, r]
        pintro q
        pcases hr[q] with ⟨fromR, intoR⟩
        pcases hs[q] with ⟨fromS, intoS⟩
        pconstructor
        · pintro hq
          papply intoR
          papply fromS
          pexact hq
        · pintro hq
          papply intoS
          papply fromR
          pexact hq
      papply unique[u]
      psubst same
      pexact read
  pcases collection with ⟨f, hf, graph⟩
  phave valid : ∀ b v, b ∈ d → valueAt f b v → v ∈ c ∧ P(b, v)
  · pintro b v hb value
    phave witnessed : (∃ s,
        (∀ u, u ∈ s ↔ u ∈ c ∧ P(b, u)) ∧
        valueAt g s v ∧ v ∈ s) ∧ b ∈ d
    · papply graph[b, v]
      pexact value
    pcases witnessed with ⟨selected, _⟩
    pcases selected with ⟨s, hs, _, member⟩
    papply hs[v]
    pexact member
  pexists f
  pconstructor
  · pexact hf
  · pexact valid

/-- Under choice, every set is in bijection with an ordinal. -/
fol_theorem exists_ordinal_equinumerous : ZF ⊢ ∀ a, AC →
    ∃ d, ordinal d ∧ equinumerous(d, a) := by
  pintro a choice
  phave selector : ∃ f, subsetChoiceFunction(a, f)
  · papply exists_subsetChoiceFunction[a]
    pexact choice
  pcases selector with ⟨f, select⟩
  papply exists_ordinal_equinumerous_of_subsetChoiceFunction[a, f]
  pexact select

/-- Under choice, every set is in bijection with an initial ordinal. -/
fol_theorem exists_cardinal_equinumerous : ZF ⊢ ∀ a, AC →
    ∃ k, cardinal(k) ∧ equinumerous(k, a) := by
  pintro a choice
  papply exists_cardinal_equinumerous_of_ordinal[a]
  papply exists_ordinal_equinumerous[a]
  pexact choice

/-!
## Products
- `cartesianProduct_injectsInto` combines injections on both factors of a Cartesian product.
  It does not use choice.
-/

/-- Two injections give an injection between the corresponding Cartesian products. -/
fol_theorem cartesianProduct_injectsInto : ZF ⊢ ∀ a b c d p q,
    cartesianProduct(a, b, p) → cartesianProduct(c, d, q) →
    injectsInto(a, c) → injectsInto(b, d) → injectsInto(p, q) := by
  pintro a b c d p q product target left right
  pcases left with ⟨f, hf, fInto, fDistinct⟩
  pcases right with ⟨g, hg, gInto, gDistinct⟩
  pcases hf with ⟨_, fTotal⟩
  pcases hg with ⟨_, gTotal⟩
  papply (injectsInto_of_relation (fun u v =>
    ∃ x y z w, x ∈ a ∧ y ∈ b ∧ orderedPair x y u ∧
      valueAt f x z ∧ valueAt g y w ∧ orderedPair z w v))[p, q]
  · pintro u hu
    phave coords : ∃ x y, x ∈ a ∧ y ∈ b ∧ orderedPair x y u
    · papply product[u]
      pexact hu
    pcases coords with ⟨x, y, hx, hy, pair⟩
    phave first : ∃ z, valueAt f x z ∧ ∀ s, valueAt f x s → s = z
    · papply fTotal[x]
      pexact hx
    pcases first with ⟨z, hz, onlyZ⟩
    phave second : ∃ w, valueAt g y w ∧ ∀ s, valueAt g y s → s = w
    · papply gTotal[y]
      pexact hy
    pcases second with ⟨w, hw, onlyW⟩
    pcases orderedPair_exists[z, w] with ⟨v, encoded⟩
    pexists v
    pconstructor
    · papply target[v]
      pexists z
      pexists w
      pconstructor
      · papply fInto[x, z]
        · pexact hx
        · pexact hz
      · pconstructor
        · papply gInto[y, w]
          · pexact hy
          · pexact hw
        · pexact encoded
    · pconstructor
      · pexists x
        pexists y
        pexists z
        pexists w
        pconstructor
        · pexact hx
        · pconstructor
          · pexact hy
          · pconstructor
            · pexact pair
            · pconstructor
              · pexact hz
              · pconstructor
                · pexact hw
                · pexact encoded
      · pintro t ht
        pcases ht with ⟨s, r, l, m, _, _, pairT, fs, gr, encodedT⟩
        phave same : x = s ∧ y = r
        · papply orderedPair_inj[x, y, s, r, u]
          · pexact pair
          · pexact pairT
        pcases same with ⟨xs, yr⟩
        phave lz : l = z
        · papply onlyZ[l]
          prw [xs]
          pexact fs
        phave mw : m = w
        · papply onlyW[m]
          prw [yr]
          pexact gr
        papply orderedPair_unique[z, w, t, v]
        · prw [← lz, ← mw]
          pexact encodedT
        · pexact encoded
  · pintro u t v hu ht ru rt
    pcases ru with ⟨x, y, z, w, hx, hy, pairU, fx, gy, pairV⟩
    pcases rt with ⟨s, r, l, m, hs, hr, pairT, fs, gr, pairV'⟩
    phave coords : z = l ∧ w = m
    · papply orderedPair_inj[z, w, l, m, v]
      · pexact pairV
      · pexact pairV'
    pcases coords with ⟨sameLeft, sameRight⟩
    phave sameX : x = s
    · papply fDistinct[x, s, z]
      · pexact hx
      · pexact hs
      · pexact fx
      · psubst sameLeft
        pexact fs
    phave sameY : y = r
    · papply gDistinct[y, r, w]
      · pexact hy
      · pexact hr
      · pexact gy
      · psubst sameRight
        pexact gr
    papply orderedPair_unique[x, y, u, t]
    · pexact pairU
    · psubst sameX
      psubst sameY
      pexact pairT

/-!
## Ordinal covers and the square of an infinite cardinal
- `exists_firstStage_selector` chooses from the earliest ordinal stage meeting each nonempty
  subset.
- `injectsInto_of_ordinal_cover` bounds an increasing union along an ordinal `k` by `k × k`
  when each stage injects into `k`.
- `infinite_cardinal_square_injectsInto` proves by transfinite induction on initial ordinals
  that `k × k` injects into `k` for every infinite cardinal `k`.
-/

/-- Choice supplies one selector for all nonempty subsets, with each choice in the first
stage meeting that subset. -/
fol_theorem exists_firstStage_selector (B : formula of 2) : ZF ⊢ ∀ k a, AC → ordinal k →
    (∀ x, x ∈ a → ∃ i, i ∈ k ∧ B(i, x)) →
    (∀ i j x, i ∈ j → j ∈ k → B(i, x) → B(j, x)) →
    ∃ f, subsetChoiceFunction(a, f) ∧ ∀ r y, nonempty(r) ∧ subset r a → valueAt f r y →
      (firstStageChoice B)(k, r, y) := by
  pintro k a choice ok covers increasing
  pcases ZF.powerSet[a] with ⟨p, power⟩
  pcases (ZF.separate (fun d r => ∃ x, x ∈ r))[p] with ⟨d, domain⟩
  phave inDomain : ∀ r, r ∈ d ↔ nonempty(r) ∧ subset r a
  · pintro r
    pconstructor
    · pintro hr
      phave parts : r ∈ p ∧ ∃ x, x ∈ r
      · papply domain[r]
        pexact hr
      pcases parts with ⟨sub, inhabited⟩
      pconstructor
      · pexact inhabited
      · papply power[r]
        pexact sub
    · pintro hr
      pcases hr with ⟨inhabited, sub⟩
      papply domain[r]
      pconstructor
      · papply power[r]
        pexact sub
      · pexact inhabited
  phave choices : ∃ f, functionOn f d ∧ ∀ r y, r ∈ d → valueAt f r y →
      y ∈ a ∧ (firstStageChoice B)(k, r, y)
  · papply (exists_choice_graph (fun r y => (firstStageChoice B)(k, r, y)))[d, a]
    · pexact choice
    · pintro r hr
      phave valid : nonempty(r) ∧ subset r a
      · papply inDomain[r]
        pexact hr
      pcases valid with ⟨inhabited, sub⟩
      phave chosen : ∃ y, (firstStageChoice B)(k, r, y)
      · papply (exists_firstStageChoice B)[k, r]
        · pexact ok
        · pexact increasing
        · pintro x hx
          papply covers[x]
          papply sub[x]
          pexact hx
        · pexact inhabited
      pcases chosen with ⟨y, chosen⟩
      pexists y
      pconstructor
      · papply sub[y]
        pcases chosen with ⟨hy, _⟩
        pexact hy
      · pexact chosen
  pcases choices with ⟨f, graph, selected⟩
  phave earliest : ∀ r y, nonempty(r) ∧ subset r a → valueAt f r y →
      (firstStageChoice B)(k, r, y)
  · pintro r y hr value
    phave both : y ∈ a ∧ (firstStageChoice B)(k, r, y)
    · papply selected[r, y]
      · papply inDomain[r]
        pexact hr
      · pexact value
    pcases both with ⟨_, chosen⟩
    pexact chosen
  pexists f
  pconstructor
  · pintro r hr
    phave hd : r ∈ d
    · papply inDomain[r]
      pexact hr
    pcases graph with ⟨_, total⟩
    phave entry : ∃ y, valueAt f r y ∧ ∀ z, valueAt f r z → z = y
    · papply total[r]
      pexact hd
    pcases entry with ⟨y, value, unique⟩
    pexists y
    pconstructor
    · pexact value
    pconstructor
    · phave chosen : (firstStageChoice B)(k, r, y)
      · papply earliest[r, y]
        · pexact hr
        · pexact value
      pcases chosen with ⟨member, _⟩
      pexact member
    · pexact unique
  · pexact earliest

/-- A selector enumeration covering a by stage k gives an injection back into k. -/
fol_theorem injectsInto_of_enumerationCovers : ZF ⊢ ∀ a f k, AC →
    subsetChoiceFunction(a, f) → ordinal k → enumerationCovers(a, f, k) → injectsInto(a, k) := by
  pintro a f k choice select ok covered
  phave choices : ∃ g, functionOn g a ∧ ∀ x j, x ∈ a → valueAt g x j →
      j ∈ k ∧ enumerationValue(a, f, j, x)
  · papply (exists_choice_graph (fun x j => enumerationValue(a, f, j, x)))[a, k]
    · pexact choice
    · pexact covered
  pcases choices with ⟨g, graph, entry⟩
  pexists g
  pconstructor
  · pexact graph
  pconstructor
  · pintro x j hx hv
    papply entry[x, j]
    · pexact hx
    · pexact hv
  · pintro x y j hx hy vx vy
    phave first : j ∈ k ∧ enumerationValue(a, f, j, x)
    · papply entry[x, j]
      · pexact hx
      · pexact vx
    phave second : j ∈ k ∧ enumerationValue(a, f, j, y)
    · papply entry[y, j]
      · pexact hy
      · pexact vy
    pcases first with ⟨hj, ex⟩
    pcases second with ⟨_, ey⟩
    phave one : ∃ z, enumerationValue(a, f, j, z) ∧ ∀ t, enumerationValue(a, f, j, t) → t = z
    · papply enumerationValue_exists_unique[a, f, j]
      · pexact select
      · papply ordinal_of_mem[k, j]
        · pexact ok
        · pexact hj
    pcases one with ⟨z, _, unique⟩
    phave sameX : x = z
    · papply unique[x]
      pexact ex
    phave sameY : y = z
    · papply unique[y]
      pexact ey
    prw [sameX, sameY]

/-- An increasing union indexed by k injects into k if no stage admits an injection from k. -/
fol_theorem injectsInto_of_ordinal_cover (B : formula of 2) : ZF ⊢ ∀ k a, AC → ordinal k →
    (∀ x, x ∈ a → ∃ i, i ∈ k ∧ B(i, x)) →
    (∀ i j x, i ∈ j → j ∈ k → B(i, x) → B(j, x)) →
    (∀ i, i ∈ k → ∃ s, (∀ x, x ∈ a → B(i, x) → x ∈ s) ∧ ¬ injectsInto(k, s)) →
    injectsInto(a, k) := by
  pintro k a choice ok covers increasing small
  phave selectors : ∃ f, subsetChoiceFunction(a, f) ∧ ∀ r y,
      nonempty(r) ∧ subset r a → valueAt f r y → (firstStageChoice B)(k, r, y)
  · papply (exists_firstStage_selector B)[k, a]
    · pexact choice
    · pexact ok
    · pexact covers
    · pexact increasing
  pcases selectors with ⟨f, select, earliest⟩
  papply injectsInto_of_enumerationCovers[a, f, k]
  · pexact choice
  · pexact select
  · pexact ok
  · pcontradiction
    pintro missing
    phave last : ∃ z, enumerationValue(a, f, k, z) ∧
        ∀ y, enumerationValue(a, f, k, y) → y = z
    · papply enumerationValue_exists_unique[a, f, k]
      · pexact select
      · pexact ok
    pcases last with ⟨z, last, _⟩
    phave omitted : z ∈ a ∧ ∀ t, t ∈ k → ¬ enumerationValue(a, f, t, z)
    · papply enumerationValue_of_not_covered[a, f, k, z]
      · pexact select
      · pexact ok
      · pexact last
      · pexact missing
    pcases omitted with ⟨za, fresh⟩
    phave stage : ∃ i, i ∈ k ∧ B(i, z)
    · papply covers[z]
      pexact za
    pcases stage with ⟨i, hi, zi⟩
    phave bounded : ∃ s, (∀ x, x ∈ a → B(i, x) → x ∈ s) ∧ ¬ injectsInto(k, s)
    · papply small[i]
      pexact hi
    pcases bounded with ⟨s, bound, narrow⟩
    phave previous : ∀ t y, t ∈ k → enumerationValue(a, f, t, y) →
        y ∈ a ∧ ∀ j, j ∈ t → ¬ enumerationValue(a, f, j, y)
    · pintro t y ht vy
      papply enumerationValue_of_not_covered[a, f, t, y]
      · pexact select
      · papply ordinal_of_mem[k, t]
        · pexact ok
        · pexact ht
      · pexact vy
      · pintro covered
        phave occurs : ∃ j, j ∈ t ∧ enumerationValue(a, f, j, z)
        · papply covered[z]
          pexact za
        pcases occurs with ⟨j, hj, vj⟩
        papply fresh[j]
        · papply mem_of_mem_of_ordinal[k, t, j]
          · pexact ok
          · pexact ht
          · pexact hj
        · pexact vj
    papply narrow
    papply (injectsInto_of_relation (fun t y => enumerationValue(a, f, t, y)))[k, s]
    · pintro t ht
      phave ot : ordinal t
      · papply ordinal_of_mem[k, t]
        · pexact ok
        · pexact ht
      phave value : ∃ y, enumerationValue(a, f, t, y) ∧ ∀ v, enumerationValue(a, f, t, v) → v = y
      · papply enumerationValue_exists_unique[a, f, t]
        · pexact select
        · pexact ot
      pcases value with ⟨y, vy, only⟩
      pexists y
      pconstructor
      · papply bound[y]
        · papply previous[t, y]
          · pexact ht
          · pexact vy
        · papply (enumerationValue_stage_of_available B)[k, a, f, i, z, t, y]
          · pexact select
          · pexact earliest
          · pexact hi
          · pexact zi
          · pexact za
          · pexact ot
          · pintro j hj
            papply fresh[j]
            papply mem_of_mem_of_ordinal[k, t, j]
            · pexact ok
            · pexact ht
            · pexact hj
          · pexact vy
      pconstructor
      · pexact vy
      · pexact only
    · pintro t u y ht hu vt vu
      phave cmp : t ∈ u ∨ t = u ∨ u ∈ t
      · papply ordinal_trichotomy[t, u]
        · papply ordinal_of_mem[k, t]
          · pexact ok
          · pexact ht
        · papply ordinal_of_mem[k, u]
          · pexact ok
          · pexact hu
      pcases cmp with lt | eq | gt
      · pexfalso
        phave parts : y ∈ a ∧ ∀ j, j ∈ u → ¬ enumerationValue(a, f, j, y)
        · papply previous[u, y]
          · pexact hu
          · pexact vu
        pcases parts with ⟨_, earlier⟩
        papply earlier[t]
        · pexact lt
        · pexact vt
      · pexact eq
      · pexfalso
        phave parts : y ∈ a ∧ ∀ j, j ∈ t → ¬ enumerationValue(a, f, j, y)
        · papply previous[t, y]
          · pexact ht
          · pexact vt
        pcases parts with ⟨_, earlier⟩
        papply earlier[u]
        · pexact gt
        · pexact vu

/-- A smaller ordinal's square injects into a single ordinal below k. -/
fol_theorem smaller_square_injectsInto_below : ZF ⊢ ∀ w i k p,
    omega(w) → cardinal(k) → w ∈ k → i ∈ k → cartesianProduct(i, i, p) →
    (∀ j, j ∈ k → cardinal(j) → infinite(j) →
      ∀ q, cartesianProduct(j, j, q) → injectsInto(q, j)) →
    ∃ j, j ∈ k ∧ injectsInto(p, j) := by
  pintro w i k p numbers ck hw hi product induction
  phave ok : ordinal k
  · pcases ck with ⟨ord, _⟩
    pexact ord
  phave sizes : finiteOrdinal i ∨ ¬ finiteOrdinal i
  · pcontradiction
    pintro neither
    papply neither
    pright
    pintro finite
    papply neither
    pleft
    pexact finite
  pcases sizes with finite | notFinite
  · phave iw : i ∈ w
    · papply numbers[i]
      pexact finite
    phave iInto : injectsInto(i, w)
    · papply injectsInto_of_subset[i, w]
      pintro x hx
      papply mem_of_mem_of_ordinal[w, i, x]
      · papply ordinal_omega[w]
        pexact numbers
      · pexact iw
      · pexact hx
    pcases exists_cartesianProduct[w, w] with ⟨q, square⟩
    pexists w
    pconstructor
    · pexact hw
    · papply injectsInto_trans[p, q, w]
      · papply cartesianProduct_injectsInto[i, i, w, w, p, q]
        · pexact product
        · pexact square
        · pexact iInto
        · pexact iInto
      · papply cartesianProduct_omega_injectsInto[w, q]
        · pexact numbers
        · pexact square
  · phave oi : ordinal i
    · papply ordinal_of_mem[k, i]
      · pexact ok
      · pexact hi
    phave infinite : infinite(i)
    · pintro contrary
      pcases contrary with ⟨n, hn, ni⟩
      phave wn : injectsInto(w, n)
      · papply injectsInto_trans[w, i, n]
        · papply injectsInto_of_subset[w, i]
          papply omega_subset_of_not_finiteOrdinal[w, i]
          · pexact numbers
          · pexact oi
          · pexact notFinite
        · papply injectsInto_of_equinumerous[i, n]
          papply equinumerous_symm[n, i]
          pexact ni
      papply not_injectsInto_of_mem_cardinal[n, w]
      · papply cardinal_omega[w]
        pexact numbers
      · papply numbers[n]
        pexact hn
      · pexact wn
    phave representative : ∃ j, cardinal(j) ∧ equinumerous(j, i)
    · papply exists_cardinal_equinumerous_of_ordinal[i]
      pexists i
      pconstructor
      · pexact oi
      · pexact equinumerous_refl[i]
    pcases representative with ⟨j, cj, ji⟩
    phave ij : injectsInto(i, j)
    · papply injectsInto_of_equinumerous[i, j]
      papply equinumerous_symm[j, i]
      pexact ji
    phave jBelow : j ∈ k
    · phave jk : injectsInto(j, k)
      · papply injectsInto_trans[j, i, k]
        · papply injectsInto_of_equinumerous[j, i]
          pexact ji
        · papply injectsInto_of_subset[i, k]
          pintro x hx
          papply mem_of_mem_of_ordinal[k, i, x]
          · pexact ok
          · pexact hi
          · pexact hx
      phave compared : j ∈ k ∨ j = k
      · papply mem_or_eq_of_cardinal_injectsInto[j, k]
        · pexact cj
        · pexact ck
        · pexact jk
      pcases compared with below | eq
      · pexact below
      · pexfalso
        papply not_injectsInto_of_mem_cardinal[i, k]
        · pexact ck
        · pexact hi
        · prw [← eq]
          papply injectsInto_of_equinumerous[j, i]
          pexact ji
    phave infiniteJ : infinite(j)
    · papply infinite_of_equinumerous[i, j]
      · pexact infinite
      · papply equinumerous_symm[j, i]
        pexact ji
    pcases exists_cartesianProduct[j, j] with ⟨q, square⟩
    pexists j
    pconstructor
    · pexact jBelow
    · papply injectsInto_trans[p, q, j]
      · papply cartesianProduct_injectsInto[i, i, j, j, p, q]
        · pexact product
        · pexact square
        · pexact ij
        · pexact ij
      · phave before : cardinal(j) → infinite(j) →
            ∀ r, cartesianProduct(j, j, r) → injectsInto(r, j)
        · papply induction[j]
          pexact jBelow
        phave bounds : ∀ r, cartesianProduct(j, j, r) → injectsInto(r, j)
        · papply before
          · pexact cj
          · pexact infiniteJ
        papply bounds[q]
        pexact square

/-- The square of an infinite initial ordinal injects into the ordinal itself. -/
fol_theorem infinite_cardinal_square_injectsInto : ZF ⊢ ∀ k q, AC →
    cardinal(k) → infinite(k) → cartesianProduct(k, k, q) → injectsInto(q, k) := by
  pintro k q choice cardinalK infiniteK productK
  phave ordinalK : ordinal k
  · pcases cardinalK with ⟨ord, _⟩
    pexact ord
  pcases successor_exists[k] with ⟨d, succ⟩
  pcases exists_omega with ⟨w, numbers⟩
  phave ordinalW : ordinal w
  · papply ordinal_omega[w]
    pexact numbers
  phave through : ∀ a, a ∈ d → cardinal(a) → infinite(a) →
      ∀ b, cartesianProduct(a, a, b) → injectsInto(b, a)
  · papply (ordinal_induction (fun a => cardinal(a) → infinite(a) →
        ∀ b, cartesianProduct(a, a, b) → injectsInto(b, a)))[d]
    · papply ordinal_successor[k, d]
      · pexact ordinalK
      · pexact succ
    · pintro a ha previous ca inf b product
      phave oa : ordinal a
      · pcases ca with ⟨ord, _⟩
        pexact ord
      phave limit : limitOrdinal a
      · papply limitOrdinal_of_infinite_cardinal[a]
        · pexact ca
        · pexact inf
      phave cmp : w ∈ a ∨ w = a ∨ a ∈ w
      · papply ordinal_trichotomy[w, a]
        · pexact ordinalW
        · pexact oa
      pcases cmp with less | equal | greater
      · papply (injectsInto_of_ordinal_cover (fun i x => ∃ u v,
            u ∈ i ∧ v ∈ i ∧ orderedPair u v x))[a, b]
        · pexact choice
        · pexact oa
        · pintro x hx
          phave coords : ∃ u v, u ∈ a ∧ v ∈ a ∧ orderedPair u v x
          · papply product[x]
            pexact hx
          pcases coords with ⟨u, v, hu, hv, pair⟩
          phave existsTop : ∃ t, t ∈ a ∧ (u ∈ t ∨ u = t) ∧ (v ∈ t ∨ v = t)
          · phave comparison : u ∈ v ∨ u = v ∨ v ∈ u
            · papply ordinal_trichotomy[u, v]
              · papply ordinal_of_mem[a, u]
                · pexact oa
                · pexact hu
              · papply ordinal_of_mem[a, v]
                · pexact oa
                · pexact hv
            pcases comparison with lt | eq | gt
            · pexists v
              pconstructor
              · pexact hv
              · pconstructor
                · pleft
                  pexact lt
                · pright
                  prefl
            · pexists v
              pconstructor
              · pexact hv
              · pconstructor
                · pright
                  pexact eq
                · pright
                  prefl
            · pexists u
              pconstructor
              · pexact hu
              · pconstructor
                · pright
                  prefl
                · pleft
                  pexact gt
          pcases existsTop with ⟨t, ht, ut, vt⟩
          pcases successor_exists[t] with ⟨i, hi⟩
          pexists i
          pconstructor
          · papply successor_mem_of_mem_limitOrdinal[a, t, i]
            · pexact limit
            · pexact ht
            · pexact hi
          · pexists u
            pexists v
            pconstructor
            · papply hi[u]
              pexact ut
            · pconstructor
              · papply hi[v]
                pexact vt
              · pexact pair
        · pintro i j x ij ja included
          pcases included with ⟨u, v, ui, vi, pair⟩
          phave oj : ordinal j
          · papply ordinal_of_mem[a, j]
            · pexact oa
            · pexact ja
          pexists u
          pexists v
          pconstructor
          · papply mem_of_mem_of_ordinal[j, i, u]
            · pexact oj
            · pexact ij
            · pexact ui
          · pconstructor
            · papply mem_of_mem_of_ordinal[j, i, v]
              · pexact oj
              · pexact ij
              · pexact vi
            · pexact pair
        · pintro i ia
          pcases exists_cartesianProduct[i, i] with ⟨s, slice⟩
          pexists s
          pconstructor
          · pintro x hx inSlice
            papply slice[x]
            pexact inSlice
          · pintro contrary
            phave bound : ∃ j, j ∈ a ∧ injectsInto(s, j)
            · papply smaller_square_injectsInto_below[w, i, a, s]
              · pexact numbers
              · pexact ca
              · pexact less
              · pexact ia
              · pexact slice
              · pexact previous
            pcases bound with ⟨j, ja, sj⟩
            papply not_injectsInto_of_mem_cardinal[j, a]
            · pexact ca
            · pexact ja
            · papply injectsInto_trans[a, s, j]
              · pexact contrary
              · pexact sj
      · prw [← equal]
        papply cartesianProduct_omega_injectsInto[w, b]
        · pexact numbers
        · prw [equal]
          pexact product
      · pexfalso
        papply not_finiteOrdinal_of_infinite[a]
        · pexact inf
        · papply numbers[a]
          pexact greater
  phave within : k ∈ d
  · papply successor_mem_self[k, d]
    pexact succ
  phave atK : cardinal(k) → infinite(k) →
      ∀ b, cartesianProduct(k, k, b) → injectsInto(b, k)
  · papply through[k]
    pexact within
  phave bounds : ∀ b, cartesianProduct(k, k, b) → injectsInto(b, k)
  · papply atK
    · pexact cardinalK
    · pexact infiniteK
  papply bounds[q]
  pexact productK

end ZF

end FOL

end
