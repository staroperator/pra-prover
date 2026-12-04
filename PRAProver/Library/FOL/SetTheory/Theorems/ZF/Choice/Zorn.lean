module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Cardinal.Choice
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Relation
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Union

/-!
# Zorn's lemma and Hausdorff's maximal principle in ZF

- `exists_maximal_of_equinumerous_ordinal` proves the conclusion of Zorn's lemma for a
  partially ordered set that is in bijection with an ordinal.
- `AC_iff_zornLemma` proves in `ZF` that the axiom of choice is equivalent to Zorn's lemma.
- `hausdorffMaximalPrinciple_of_zornLemma` applies Zorn's lemma to the chains of a partially
  ordered set, ordered by inclusion.
- `zornLemma_of_hausdorffMaximalPrinciple` shows that an upper bound of a maximal chain is a
  maximal member.
- `AC_iff_hausdorffMaximalPrinciple` proves in `ZF` that the axiom of choice holds exactly when
  every partially ordered set has a maximal chain.
-/

pra

namespace FOL

namespace SetTheory

/-! ## Recursion along an ordinal enumeration -/

/-- The member `x` has index `i` in the enumeration `e`, lies above `z`, and lies above every
value of `k` at an index before `i`. -/
fol_def chainExtension over SetTheory : formula of 6 := fun r e z i k x =>
  valueAt e i x ∧ valueAt r z x ∧ ∀ j s, j ∈ i → valueAt k j s → valueAt r s x

/-- The value `t` at index `i` is the member with that index when that member lies above `z`
and above all earlier values of `k`. Otherwise `t` is `z`. -/
fol_def chainStep over SetTheory : formula of 6 := fun r e z i k t =>
  chainExtension(r, e, z, i, k, t) ∨ (¬ ∃ x, chainExtension(r, e, z, i, k, x)) ∧ t = z

/-- The graph `h` on `d` follows `chainStep` at every index. -/
fol_def chainHistory over SetTheory : formula of 5 := fun r e z d h =>
  (recursiveHistory (fun i k t => chainStep(r, e, z, i, k, t)))(d, h)

/-! ## Partial choice functions -/

/-- Every pair in `g` joins a set with one of its members, and `g` has at most one value at
each set. -/
fol_def partialChoice over SetTheory : formula of 1 := fun g =>
  (∀ x y, valueAt g x y → y ∈ x) ∧ ∀ x y z, valueAt g x y → valueAt g x z → y = z

end SetTheory

namespace ZF

open SetTheory

/-! ## A maximal member of an enumerated partial order

Let `e` enumerate the partially ordered set `a` along the ordinal `d`, and let `z` be a member
of `a`. Recursion on the index `i` keeps the member `e(i)` when it lies above `z` and above all
earlier values, and takes `z` otherwise. The values form a chain. An upper bound `u` of this
chain is maximal: any member above `u` lies above every earlier value at its own index, so the
recursion keeps it, which places it in the chain and hence below `u`.
-/

fol_theorem chainStep_exists_unique : ZF ⊢ ∀ r e z i k d, functionOn e d →
    ∃ t, chainStep(r, e, z, i, k, t) ∧ ∀ u, chainStep(r, e, z, i, k, u) → u = t := by
  pintro r e z i k d graph
  phave cases : (∃ x, chainExtension(r, e, z, i, k, x)) ∨
      ¬ ∃ x, chainExtension(r, e, z, i, k, x)
  · pcontradiction
    pintro denied
    papply denied
    pright
    pintro found
    papply denied
    pleft
    pexact found
  pcases cases with ⟨x, hx⟩ | missing
  · pexists x
    pconstructor
    · pleft
      pexact hx
    · pintro u hu
      pcases hu with other | ⟨absent, _⟩
      · phave ei : valueAt e i x
        · pcases hx with ⟨value, _⟩
          pexact value
        pcases other with ⟨eu, _⟩
        papply valueAt_unique[e, d, i, u, x]
        · pexact graph
        · papply mem_of_valueAt[e, d, i, x]
          · pexact graph
          · pexact ei
        · pexact eu
        · pexact ei
      · pexfalso
        papply absent
        pexists x
        pexact hx
  · pexists z
    pconstructor
    · pright
      pconstructor
      · pexact missing
      · prefl
    · pintro u hu
      pcases hu with other | ⟨_, eq⟩
      · pexfalso
        papply missing
        pexists u
        pexact other
      · pexact eq

fol_theorem chainStep_of_graphRestriction : ZF ⊢ ∀ r e z i h k t, graphRestriction(h, i, k) →
    chainStep(r, e, z, i, k, t) → chainStep(r, e, z, i, h, t) := by
  pintro r e z i h k t restrict st
  pcases restrict with ⟨_, agree⟩
  pcases st with extension | ⟨absent, eq⟩
  · pcases extension with ⟨ei, zt, before⟩
    pleft
    pconstructor
    · pexact ei
    · pconstructor
      · pexact zt
      · pintro j s ji hs
        papply before[j, s]
        · pexact ji
        · papply agree[j, s]
          · pexact ji
          · pexact hs
  · pright
    pconstructor
    · pintro found
      papply absent
      pcases found with ⟨x, extension⟩
      pcases extension with ⟨ei, zx, before⟩
      pexists x
      pconstructor
      · pexact ei
      · pconstructor
        · pexact zx
        · pintro j s ji ks
          papply before[j, s]
          · pexact ji
          · papply agree[j, s]
            · pexact ji
            · pexact ks
    · pexact eq

/-- A partially ordered set in bijection with an ordinal has a maximal member when each of its
chains has an upper bound. -/
fol_theorem exists_maximal_of_equinumerous_ordinal : ZF ⊢ ∀ a d r, ordinal d →
    equinumerous(d, a) → partialOrder(r, a) →
    (∀ c, subset c a → chain(r, c) → ∃ u, u ∈ a ∧ ∀ x, x ∈ c → valueAt r x u) →
    ∃ m, m ∈ a ∧ ∀ x, x ∈ a → valueAt r m x → x = m := by
  pintro a d r od bijection order bounded
  pcases bijection with ⟨e, graph, into, onto⟩
  pcases order with ⟨orderRefl, orderAntisymm, orderTrans⟩
  pcases ZF.emptySet with ⟨o, ho⟩
  phave start : ∃ z, z ∈ a ∧ ∀ x, x ∈ o → valueAt r x z
  · papply bounded[o]
    · pintro t ht
      pexfalso
      papply ho[t]
      pexact ht
    · pintro x y hx hy
      pexfalso
      papply ho[x]
      pexact hx
  pcases start with ⟨z, za, _⟩
  phave histories : ∀ b, ordinal b → ∃ h, chainHistory(r, e, z, b, h) ∧
      ∀ k, chainHistory(r, e, z, b, k) → k = h
  · papply (recursive_history_exists_unique (fun i k t => chainStep(r, e, z, i, k, t)))
    pintro i k oi hk
    papply chainStep_exists_unique[r, e, z, i, k, d]
    pexact graph
  phave history : ∃ h, chainHistory(r, e, z, d, h) ∧
      ∀ k, chainHistory(r, e, z, d, k) → k = h
  · papply histories[d]
    pexact od
  pcases history with ⟨h, hh, _⟩
  pcases hh with ⟨hgraph, stages⟩
  phave step : ∀ i t, i ∈ d → valueAt h i t → chainStep(r, e, z, i, h, t)
  · pintro i t hi ht
    phave previous : ∃ k, graphRestriction(h, i, k) ∧ chainStep(r, e, z, i, k, t)
    · papply stages[i, t]
      · pexact hi
      · pexact ht
    pcases previous with ⟨k, restrict, st⟩
    papply chainStep_of_graphRestriction[r, e, z, i, h, k, t]
    · pexact restrict
    · pexact st
  phave above : ∀ i t, i ∈ d → valueAt h i t → t ∈ a ∧ valueAt r z t
  · pintro i t hi ht
    phave cases : chainStep(r, e, z, i, h, t)
    · papply step[i, t]
      · pexact hi
      · pexact ht
    pcases cases with extension | ⟨_, eq⟩
    · pcases extension with ⟨ei, zt, _⟩
      pconstructor
      · papply into[i, t]
        · pexact hi
        · pexact ei
      · pexact zt
    · psubst eq
      pconstructor
      · pexact za
      · papply orderRefl[z]
        pexact za
  phave comparable : ∀ i j s t, i ∈ d → j ∈ i → valueAt h j s → valueAt h i t →
      valueAt r s t ∨ valueAt r t s
  · pintro i j s t hi ji hs ht
    phave cases : chainStep(r, e, z, i, h, t)
    · papply step[i, t]
      · pexact hi
      · pexact ht
    pcases cases with extension | ⟨_, eq⟩
    · pcases extension with ⟨_, _, before⟩
      pleft
      papply before[j, s]
      · pexact ji
      · pexact hs
    · pright
      psubst eq
      phave parts : s ∈ a ∧ valueAt r z s
      · papply above[j, s]
        · papply mem_of_mem_of_ordinal[d, i, j]
          · pexact od
          · pexact hi
          · pexact ji
        · pexact hs
      pcases parts with ⟨_, zs⟩
      pexact zs
  pcases (separate (fun b t => ∃ i, i ∈ d ∧ valueAt h i t))[a] with ⟨c, hc⟩
  phave member : ∀ i t, i ∈ d → valueAt h i t → t ∈ c
  · pintro i t hi ht
    papply hc[t]
    pconstructor
    · phave parts : t ∈ a ∧ valueAt r z t
      · papply above[i, t]
        · pexact hi
        · pexact ht
      pcases parts with ⟨ta, _⟩
      pexact ta
    · pexists i
      pconstructor
      · pexact hi
      · pexact ht
  phave sub : subset c a
  · pintro t ht
    phave parts : t ∈ a ∧ ∃ i, i ∈ d ∧ valueAt h i t
    · papply hc[t]
      pexact ht
    pcases parts with ⟨ta, _⟩
    pexact ta
  phave bound : ∃ u, u ∈ a ∧ ∀ x, x ∈ c → valueAt r x u
  · papply bounded[c]
    · pexact sub
    · pintro x y hx hy
      phave px : x ∈ a ∧ ∃ i, i ∈ d ∧ valueAt h i x
      · papply hc[x]
        pexact hx
      pcases px with ⟨xa, i, hi, xi⟩
      phave py : y ∈ a ∧ ∃ j, j ∈ d ∧ valueAt h j y
      · papply hc[y]
        pexact hy
      pcases py with ⟨_, j, hj, yj⟩
      phave compare : i ∈ j ∨ i = j ∨ j ∈ i
      · papply ordinal_trichotomy[i, j]
        · papply ordinal_of_mem[d, i]
          · pexact od
          · pexact hi
        · papply ordinal_of_mem[d, j]
          · pexact od
          · pexact hj
      pcases compare with lt | eq | gt
      · papply comparable[j, i, x, y]
        · pexact hj
        · pexact lt
        · pexact xi
        · pexact yj
      · pleft
        prw [eq] at xi
        phave xy : x = y
        · papply valueAt_unique[h, d, j, x, y]
          · pexact hgraph
          · pexact hj
          · pexact xi
          · pexact yj
        prw [← xy]
        papply orderRefl[x]
        pexact xa
      · phave swapped : valueAt r y x ∨ valueAt r x y
        · papply comparable[i, j, y, x]
          · pexact hi
          · pexact gt
          · pexact yj
          · pexact xi
        pcases swapped with yx | xy
        · pright
          pexact yx
        · pleft
          pexact xy
  pcases bound with ⟨u, ua, upper⟩
  pexists u
  pconstructor
  · pexact ua
  · pintro v va uv
    phave below : ∀ s, s ∈ c → valueAt r s v
    · pintro s sc
      papply orderTrans[s, u, v]
      · papply sub[s]
        pexact sc
      · pexact ua
      · pexact va
      · papply upper[s]
        pexact sc
      · pexact uv
    phave index : ∃ m, m ∈ d ∧ valueAt e m v ∧ ∀ w, w ∈ d → valueAt e w v → w = m
    · papply onto[v]
      pexact va
    pcases index with ⟨m, md, em, _⟩
    phave value : ∃ t, valueAt h m t ∧ ∀ w, valueAt h m w → w = t
    · pcases hgraph with ⟨_, total⟩
      papply total[m]
      pexact md
    pcases value with ⟨t, ht, _⟩
    phave tc : t ∈ c
    · papply member[m, t]
      · pexact md
      · pexact ht
    phave cases : chainStep(r, e, z, m, h, t)
    · papply step[m, t]
      · pexact md
      · pexact ht
    pcases cases with extension | ⟨absent, _⟩
    · pcases extension with ⟨et, _, _⟩
      phave tv : t = v
      · papply valueAt_unique[e, d, m, t, v]
        · pexact graph
        · pexact md
        · pexact et
        · pexact em
      papply orderAntisymm[v, u]
      · pexact va
      · pexact ua
      · papply upper[v]
        prw [← tv]
        pexact tc
      · pexact uv
    · pexfalso
      papply absent
      pexists v
      pconstructor
      · pexact em
      · pconstructor
        · phave parts : t ∈ a ∧ valueAt r z t
          · papply above[m, t]
            · pexact md
            · pexact ht
          pcases parts with ⟨ta, zt⟩
          papply orderTrans[z, t, v]
          · pexact za
          · pexact ta
          · pexact va
          · pexact zt
          · papply below[t]
            pexact tc
        · pintro j s jm hs
          papply below[s]
          papply member[j, s]
          · papply mem_of_mem_of_ordinal[d, m, j]
            · pexact od
            · pexact md
            · pexact jm
          · pexact hs

/-! ## The equivalence

Choice puts a partially ordered set in bijection with an ordinal, so the first section gives
its maximal member. For the converse, the partial choice functions on a family, ordered by
inclusion, satisfy the hypotheses of Zorn's lemma: the union of a chain of them is again one. A
maximal partial choice function is defined at every set of the family, because adding one pair
at a missing set would give a strictly larger one.
-/

fol_theorem valueAt_of_subset : ZF ⊢ ∀ g k x y, subset g k → valueAt g x y →
    valueAt k x y := by
  pintro g k x y sub value
  pcases value with ⟨p, pg, pair⟩
  pexists p
  pconstructor
  · papply sub[p]
    pexact pg
  · pexact pair

fol_theorem partialChoice_sUnion_of_chain : ZF ⊢ ∀ c t, (∀ g, g ∈ c → partialChoice(g)) →
    (∀ g k, g ∈ c → k ∈ c → subset g k ∨ subset k g) → sUnion c t →
    partialChoice(t) := by
  pintro c t choices nested un
  phave lift : ∀ x y, valueAt t x y → ∃ g, g ∈ c ∧ valueAt g x y
  · pintro x y value
    pcases value with ⟨p, pt, pair⟩
    phave source : ∃ g, g ∈ c ∧ p ∈ g
    · papply un[p]
      pexact pt
    pcases source with ⟨g, gc, pg⟩
    pexists g
    pconstructor
    · pexact gc
    · papply valueAt_of_orderedPair[g, x, y, p]
      · pexact pg
      · pexact pair
  pconstructor
  · pintro x y value
    phave source : ∃ g, g ∈ c ∧ valueAt g x y
    · papply lift[x, y]
      pexact value
    pcases source with ⟨g, gc, gv⟩
    phave choice : partialChoice(g)
    · papply choices[g]
      pexact gc
    pcases choice with ⟨members, _⟩
    papply members[x, y]
    pexact gv
  · pintro x y z first second
    phave source : ∃ g, g ∈ c ∧ valueAt g x y
    · papply lift[x, y]
      pexact first
    pcases source with ⟨g, gc, gv⟩
    phave other : ∃ k, k ∈ c ∧ valueAt k x z
    · papply lift[x, z]
      pexact second
    pcases other with ⟨k, kc, kv⟩
    phave compare : subset g k ∨ subset k g
    · papply nested[g, k]
      · pexact gc
      · pexact kc
    pcases compare with gk | kg
    · phave choice : partialChoice(k)
      · papply choices[k]
        pexact kc
      pcases choice with ⟨_, single⟩
      papply single[x, y, z]
      · papply valueAt_of_subset[g, k, x, y]
        · pexact gk
        · pexact gv
      · pexact kv
    · phave choice : partialChoice(g)
      · papply choices[g]
        pexact gc
      pcases choice with ⟨_, single⟩
      papply single[x, y, z]
      · pexact gv
      · papply valueAt_of_subset[k, g, x, z]
        · pexact kg
        · pexact kv

fol_theorem partialChoice_insert : ZF ⊢ ∀ m x v p k, partialChoice(m) →
    (¬ ∃ y, valueAt m x y) → v ∈ x → orderedPair x v p → insert(m, p, k) →
    partialChoice(k) := by
  pintro m x v p k choice undefined vx pair ins
  pcases choice with ⟨members, single⟩
  phave split : ∀ i j, valueAt k i j → valueAt m i j ∨ i = x ∧ j = v
  · pintro i j value
    pcases value with ⟨w, wk, wpair⟩
    phave side : w ∈ m ∨ w = p
    · papply ins[w]
      pexact wk
    pcases side with wm | wp
    · pleft
      papply valueAt_of_orderedPair[m, i, j, w]
      · pexact wm
      · pexact wpair
    · pright
      prw [wp] at wpair
      papply orderedPair_inj[i, j, x, v, p]
      · pexact wpair
      · pexact pair
  pconstructor
  · pintro i j value
    phave side : valueAt m i j ∨ i = x ∧ j = v
    · papply split[i, j]
      pexact value
    pcases side with old | ⟨ix, jv⟩
    · papply members[i, j]
      pexact old
    · psubst ix
      psubst jv
      pexact vx
  · pintro i j l first second
    phave firstSide : valueAt m i j ∨ i = x ∧ j = v
    · papply split[i, j]
      pexact first
    phave secondSide : valueAt m i l ∨ i = x ∧ l = v
    · papply split[i, l]
      pexact second
    pcases firstSide with oldJ | ⟨ix, jv⟩
    · pcases secondSide with oldL | ⟨ix, _⟩
      · papply single[i, j, l]
        · pexact oldJ
        · pexact oldL
      · pexfalso
        papply undefined
        pexists j
        prw [ix] at oldJ
        pexact oldJ
    · pcases secondSide with oldL | ⟨_, lv⟩
      · pexfalso
        papply undefined
        pexists l
        prw [ix] at oldL
        pexact oldL
      · prw [jv, lv]

/-- The axiom of choice is equivalent to Zorn's lemma. Under choice, recursion along a
bijection between the partially ordered set and an ordinal builds a chain whose upper bound is
maximal. Conversely, a maximal partial choice function on a family of nonempty sets is a choice
function. -/
fol_theorem AC_iff_zornLemma : ZF ⊢ AC ↔ zornLemma := by
  pconstructor
  · pintro choice a r order bounded
    phave enumeration : ∃ d, ordinal d ∧ equinumerous(d, a)
    · papply exists_ordinal_equinumerous[a]
      pexact choice
    pcases enumeration with ⟨d, od, da⟩
    papply exists_maximal_of_equinumerous_ordinal[a, d, r]
    · pexact od
    · pexact da
    · pexact order
    · pexact bounded
  · pintro zorn a inhabited
    pcases ZF.unionSet[a] with ⟨u, un⟩
    pcases exists_cartesianProduct[a, u] with ⟨c, product⟩
    pcases ZF.powerSet[c] with ⟨p, power⟩
    pcases (separate (fun b g => partialChoice(g)))[p] with ⟨s, hs⟩
    pcases exists_cartesianProduct[s, s] with ⟨q, square⟩
    phave inclusion : ∃ r, subset r q ∧
        ∀ g k, valueAt r g k ↔ g ∈ s ∧ k ∈ s ∧ subset g k
    · papply (exists_subrelation (fun g k => (subset g k)))[s, s, q]
      pexact square
    pcases inclusion with ⟨r, _, rel⟩
    phave maximal : ∃ m, m ∈ s ∧ ∀ k, k ∈ s → valueAt r m k → k = m
    · papply zorn[s, r]
      · pconstructor
        · pintro g gs
          papply rel[g, g]
          pconstructor
          · pexact gs
          · pconstructor
            · pexact gs
            · pintro t ht
              pexact ht
        · pconstructor
          · pintro g k gs ks gk kg
            phave forward : g ∈ s ∧ k ∈ s ∧ subset g k
            · papply rel[g, k]
              pexact gk
            pcases forward with ⟨_, _, sub⟩
            phave backward : k ∈ s ∧ g ∈ s ∧ subset k g
            · papply rel[k, g]
              pexact kg
            pcases backward with ⟨_, _, back⟩
            papply ZF.extensionality[g, k]
            pintro t
            pconstructor
            · pintro ht
              papply sub[t]
              pexact ht
            · pintro ht
              papply back[t]
              pexact ht
          · pintro g k l gs ks ls gk kl
            phave forward : g ∈ s ∧ k ∈ s ∧ subset g k
            · papply rel[g, k]
              pexact gk
            pcases forward with ⟨_, _, first⟩
            phave onward : k ∈ s ∧ l ∈ s ∧ subset k l
            · papply rel[k, l]
              pexact kl
            pcases onward with ⟨_, _, second⟩
            papply rel[g, l]
            pconstructor
            · pexact gs
            · pconstructor
              · pexact ls
              · pintro t ht
                papply second[t]
                papply first[t]
                pexact ht
      · pintro b sub linear
        pcases ZF.unionSet[b] with ⟨t, ht⟩
        phave ts : t ∈ s
        · papply hs[t]
          pconstructor
          · papply power[t]
            pintro w wt
            phave source : ∃ g, g ∈ b ∧ w ∈ g
            · papply ht[w]
              pexact wt
            pcases source with ⟨g, gb, wg⟩
            phave parts : g ∈ p ∧ partialChoice(g)
            · papply hs[g]
              papply sub[g]
              pexact gb
            pcases parts with ⟨gp, _⟩
            phave included : subset g c
            · papply power[g]
              pexact gp
            papply included[w]
            pexact wg
          · papply partialChoice_sUnion_of_chain[b, t]
            · pintro g gb
              phave parts : g ∈ p ∧ partialChoice(g)
              · papply hs[g]
                papply sub[g]
                pexact gb
              pcases parts with ⟨_, choice⟩
              pexact choice
            · pintro g k gb kb
              phave compare : valueAt r g k ∨ valueAt r k g
              · papply linear[g, k]
                · pexact gb
                · pexact kb
              pcases compare with gk | kg
              · pleft
                phave parts : g ∈ s ∧ k ∈ s ∧ subset g k
                · papply rel[g, k]
                  pexact gk
                pcases parts with ⟨_, _, included⟩
                pexact included
              · pright
                phave parts : k ∈ s ∧ g ∈ s ∧ subset k g
                · papply rel[k, g]
                  pexact kg
                pcases parts with ⟨_, _, included⟩
                pexact included
            · pexact ht
        pexists t
        pconstructor
        · pexact ts
        · pintro g gb
          papply rel[g, t]
          pconstructor
          · papply sub[g]
            pexact gb
          · pconstructor
            · pexact ts
            · pintro w wg
              papply ht[w]
              pexists g
              pconstructor
              · pexact gb
              · pexact wg
    pcases maximal with ⟨m, ms, top⟩
    phave parts : m ∈ p ∧ partialChoice(m)
    · papply hs[m]
      pexact ms
    pcases parts with ⟨mp, choice⟩
    phave mc : subset m c
    · papply power[m]
      pexact mp
    phave defined : ∀ x, x ∈ a → ∃ y, valueAt m x y
    · pintro x hx
      pcontradiction
      pintro undefined
      phave member : ∃ v, v ∈ x
      · papply inhabited[x]
        pexact hx
      pcases member with ⟨v, vx⟩
      pcases orderedPair_exists[x, v] with ⟨w, pair⟩
      pcases insert_exists[m, w] with ⟨k, ins⟩
      phave ks : k ∈ s
      · papply hs[k]
        pconstructor
        · papply power[k]
          pintro t tk
          phave side : t ∈ m ∨ t = w
          · papply ins[t]
            pexact tk
          pcases side with tm | tw
          · papply mc[t]
            pexact tm
          · prw [tw]
            papply product[w]
            pexists x
            pexists v
            pconstructor
            · pexact hx
            · pconstructor
              · papply un[v]
                pexists x
                pconstructor
                · pexact hx
                · pexact vx
              · pexact pair
        · papply partialChoice_insert[m, x, v, w, k]
          · pexact choice
          · pexact undefined
          · pexact vx
          · pexact pair
          · pexact ins
      phave km : k = m
      · papply top[k]
        · pexact ks
        · papply rel[m, k]
          pconstructor
          · pexact ms
          · pconstructor
            · pexact ks
            · pintro t tm
              papply ins[t]
              pleft
              pexact tm
      papply undefined
      pexists v
      papply valueAt_of_orderedPair[m, x, v, w]
      · prw [← km]
        papply ins[w]
        pright
        prefl
      · pexact pair
    pexists m
    pconstructor
    · pconstructor
      · pintro w wm
        phave coords : ∃ x y, x ∈ a ∧ y ∈ u ∧ orderedPair x y w
        · papply product[w]
          papply mc[w]
          pexact wm
        pcases coords with ⟨x, y, hx, _, pair⟩
        pexists x
        pexists y
        pconstructor
        · pexact hx
        · pexact pair
      · pintro x hx
        phave value : ∃ y, valueAt m x y
        · papply defined[x]
          pexact hx
        pcases value with ⟨y, my⟩
        pexists y
        pconstructor
        · pexact my
        · pintro z mz
          pcases choice with ⟨_, single⟩
          papply single[x, z, y]
          · pexact mz
          · pexact my
    · pintro x hx
      phave value : ∃ y, valueAt m x y
      · papply defined[x]
        pexact hx
      pcases value with ⟨y, my⟩
      pexists y
      pconstructor
      · pexact my
      · pcases choice with ⟨members, _⟩
        papply members[x, y]
        pexact my

/-! ## Hausdorff's maximal principle

Hausdorff's maximal principle and Zorn's lemma follow from each other in `ZF`, so the principle
is equivalent to the axiom of choice.
-/

/-- Zorn's lemma gives a maximal chain in every partially ordered set. The chains of the set,
ordered by inclusion, satisfy the hypotheses of Zorn's lemma, because the union of a family of
chains that is linearly ordered by inclusion is again a chain. -/
fol_theorem hausdorffMaximalPrinciple_of_zornLemma : ZF ⊢
    zornLemma → hausdorffMaximalPrinciple := by
  pintro zorn a r order
  pcases ZF.powerSet[a] with ⟨p, power⟩
  pcases (separate (fun b c => chain(r, c)))[p] with ⟨s, hs⟩
  pcases exists_cartesianProduct[s, s] with ⟨q, square⟩
  phave inclusion : ∃ t, subset t q ∧
      ∀ g k, valueAt t g k ↔ g ∈ s ∧ k ∈ s ∧ subset g k
  · papply (exists_subrelation (fun g k => (subset g k)))[s, s, q]
    pexact square
  pcases inclusion with ⟨t, _, rel⟩
  phave maximal : ∃ c, c ∈ s ∧ ∀ k, k ∈ s → valueAt t c k → k = c
  · papply zorn[s, t]
    · pconstructor
      · pintro g gs
        papply rel[g, g]
        pconstructor
        · pexact gs
        · pconstructor
          · pexact gs
          · pintro x hx
            pexact hx
      · pconstructor
        · pintro g k gs ks gk kg
          phave forward : g ∈ s ∧ k ∈ s ∧ subset g k
          · papply rel[g, k]
            pexact gk
          pcases forward with ⟨_, _, sub⟩
          phave backward : k ∈ s ∧ g ∈ s ∧ subset k g
          · papply rel[k, g]
            pexact kg
          pcases backward with ⟨_, _, back⟩
          papply ZF.extensionality[g, k]
          pintro x
          pconstructor
          · pintro hx
            papply sub[x]
            pexact hx
          · pintro hx
            papply back[x]
            pexact hx
        · pintro g k l gs ks ls gk kl
          phave forward : g ∈ s ∧ k ∈ s ∧ subset g k
          · papply rel[g, k]
            pexact gk
          pcases forward with ⟨_, _, first⟩
          phave onward : k ∈ s ∧ l ∈ s ∧ subset k l
          · papply rel[k, l]
            pexact kl
          pcases onward with ⟨_, _, second⟩
          papply rel[g, l]
          pconstructor
          · pexact gs
          · pconstructor
            · pexact ls
            · pintro x hx
              papply second[x]
              papply first[x]
              pexact hx
    · pintro b sub linear
      pcases ZF.unionSet[b] with ⟨m, hm⟩
      phave ms : m ∈ s
      · papply hs[m]
        pconstructor
        · papply power[m]
          pintro x xm
          phave source : ∃ g, g ∈ b ∧ x ∈ g
          · papply hm[x]
            pexact xm
          pcases source with ⟨g, gb, xg⟩
          phave parts : g ∈ p ∧ chain(r, g)
          · papply hs[g]
            papply sub[g]
            pexact gb
          pcases parts with ⟨gp, _⟩
          phave included : subset g a
          · papply power[g]
            pexact gp
          papply included[x]
          pexact xg
        · pintro x y xm ym
          phave sourceX : ∃ g, g ∈ b ∧ x ∈ g
          · papply hm[x]
            pexact xm
          pcases sourceX with ⟨g, gb, xg⟩
          phave sourceY : ∃ k, k ∈ b ∧ y ∈ k
          · papply hm[y]
            pexact ym
          pcases sourceY with ⟨k, kb, yk⟩
          phave compare : valueAt t g k ∨ valueAt t k g
          · papply linear[g, k]
            · pexact gb
            · pexact kb
          pcases compare with gk | kg
          · phave parts : g ∈ s ∧ k ∈ s ∧ subset g k
            · papply rel[g, k]
              pexact gk
            pcases parts with ⟨_, ks, included⟩
            phave larger : k ∈ p ∧ chain(r, k)
            · papply hs[k]
              pexact ks
            pcases larger with ⟨_, linearK⟩
            papply linearK[x, y]
            · papply included[x]
              pexact xg
            · pexact yk
          · phave parts : k ∈ s ∧ g ∈ s ∧ subset k g
            · papply rel[k, g]
              pexact kg
            pcases parts with ⟨_, gs, included⟩
            phave larger : g ∈ p ∧ chain(r, g)
            · papply hs[g]
              pexact gs
            pcases larger with ⟨_, linearG⟩
            papply linearG[x, y]
            · pexact xg
            · papply included[y]
              pexact yk
      pexists m
      pconstructor
      · pexact ms
      · pintro g gb
        papply rel[g, m]
        pconstructor
        · papply sub[g]
          pexact gb
        · pconstructor
          · pexact ms
          · pintro x xg
            papply hm[x]
            pexists g
            pconstructor
            · pexact gb
            · pexact xg
  pcases maximal with ⟨c, cs, top⟩
  phave parts : c ∈ p ∧ chain(r, c)
  · papply hs[c]
    pexact cs
  pcases parts with ⟨cp, linear⟩
  pexists c
  pconstructor
  · papply power[c]
    pexact cp
  · pconstructor
    · pexact linear
    · pintro k ka linearK ck
      phave ks : k ∈ s
      · papply hs[k]
        pconstructor
        · papply power[k]
          pexact ka
        · pexact linearK
      papply top[k]
      · pexact ks
      · papply rel[c, k]
        pconstructor
        · pexact cs
        · pconstructor
          · pexact ks
          · pexact ck

/-- Hausdorff's maximal principle gives Zorn's lemma. An upper bound `u` of a maximal chain `c`
is a maximal member: a member `x` above `u` can be added to `c`, so `x` already lies in `c` and
is below `u`. -/
fol_theorem zornLemma_of_hausdorffMaximalPrinciple : ZF ⊢
    hausdorffMaximalPrinciple → zornLemma := by
  pintro hausdorff a r order bounded
  phave maximalChain : ∃ c, subset c a ∧ chain(r, c) ∧
      ∀ k, subset k a → chain(r, k) → subset c k → k = c
  · papply hausdorff[a, r]
    pexact order
  pcases maximalChain with ⟨c, ca, linear, top⟩
  phave bound : ∃ u, u ∈ a ∧ ∀ x, x ∈ c → valueAt r x u
  · papply bounded[c]
    · pexact ca
    · pexact linear
  pcases bound with ⟨u, ua, above⟩
  pcases order with ⟨reflexive, antisymmetric, transitive⟩
  pexists u
  pconstructor
  · pexact ua
  · pintro x xa ux
    pcases insert_exists[c, x] with ⟨k, ins⟩
    phave kc : k = c
    · papply top[k]
      · pintro y yk
        phave side : y ∈ c ∨ y = x
        · papply ins[y]
          pexact yk
        pcases side with yc | yx
        · papply ca[y]
          pexact yc
        · prw [yx]
          pexact xa
      · pintro y z yk zk
        phave sideY : y ∈ c ∨ y = x
        · papply ins[y]
          pexact yk
        phave sideZ : z ∈ c ∨ z = x
        · papply ins[z]
          pexact zk
        pcases sideY with yc | yx
        · pcases sideZ with zc | zx
          · papply linear[y, z]
            · pexact yc
            · pexact zc
          · pleft
            prw [zx]
            papply transitive[y, u, x]
            · papply ca[y]
              pexact yc
            · pexact ua
            · pexact xa
            · papply above[y]
              pexact yc
            · pexact ux
        · pcases sideZ with zc | zx
          · pright
            prw [yx]
            papply transitive[z, u, x]
            · papply ca[z]
              pexact zc
            · pexact ua
            · pexact xa
            · papply above[z]
              pexact zc
            · pexact ux
          · pleft
            prw [yx, zx]
            papply reflexive[x]
            pexact xa
      · pintro y yc
        papply ins[y]
        pleft
        pexact yc
    phave xc : x ∈ c
    · prw [← kc]
      papply ins[x]
      pright
      prefl
    papply antisymmetric[x, u]
    · pexact xa
    · pexact ua
    · papply above[x]
      pexact xc
    · pexact ux

/-- The axiom of choice is equivalent to Hausdorff's maximal principle, through Zorn's lemma. -/
fol_theorem AC_iff_hausdorffMaximalPrinciple : ZF ⊢ AC ↔ hausdorffMaximalPrinciple := by
  pconstructor
  · pintro choice
    papply hausdorffMaximalPrinciple_of_zornLemma
    papply AC_iff_zornLemma
    pexact choice
  · pintro hausdorff
    papply AC_iff_zornLemma
    papply zornLemma_of_hausdorffMaximalPrinciple
    pexact hausdorff

end ZF

end FOL

end
