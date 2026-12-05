module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Cardinal.Choice
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Relation
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Union

/-!
# Zorn's lemma and Hausdorff's maximal principle in ZF

This module proves in `ZF` that the axiom of choice is equivalent to Zorn's lemma
(`AC_iff_zornLemma`) and to Hausdorff's maximal principle, which says that every partially
ordered set has a maximal chain (`AC_iff_hausdorffMaximalPrinciple`). The direction from choice
to Zorn's lemma first finds a maximal member, by recursion along an ordinal, in a partially
ordered set that is in bijection with that ordinal; choice supplies such a bijection for every
set.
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

`exists_maximal_of_equinumerous_ordinal` proves in this way the conclusion of Zorn's lemma for a
partially ordered set that is in bijection with an ordinal.
-/

fol_theorem chainStep_exists_unique : ZF ⊢ ∀ r e z i k d, functionOn e d →
    ∃ t, chainStep(r, e, z, i, k, t) ∧ ∀ u, chainStep(r, e, z, i, k, u) → u = t := by
  pintro r e z i k d graph
  phave cases : (∃ x, chainExtension(r, e, z, i, k, x)) ∨
      ¬ ∃ x, chainExtension(r, e, z, i, k, x)
  · pcontradiction
    pintro denied
    pexact and_left[denied, and_right[denied]]
  pcases cases with ⟨x, hx⟩ | missing
  · pexists x
    pconstructor
    · pexact or_left[hx]
    · pintro u (other | ⟨absent, _⟩)
      · phave ei : valueAt e i x := and_left[hx]
        pexact valueAt_unique(e, d, i, u, x)[graph, mem_of_valueAt(..)[graph, ei], and_left[other],
            ei]
      · pexact false_elim[absent[⟨x, hx⟩]]
  · pexists z
    pconstructor
    · pexact or_right[⟨missing, rfl⟩]
    · pintro u (other | ⟨_, eq⟩)
      · pexact false_elim[missing[⟨u, other⟩]]
      · pexact eq

fol_theorem chainStep_of_graphRestriction : ZF ⊢ ∀ r e z i h k t, graphRestriction(h, i, k) →
    chainStep(r, e, z, i, k, t) → chainStep(r, e, z, i, h, t) := by
  pintro r e z i h k t ⟨_, agree⟩ (⟨ei, zt, before⟩ | ⟨absent, eq⟩)
  · phave later : ∀ j s, j ∈ i → valueAt h j s → valueAt r s t
    · pintro j s ji hs
      pexact before(j, s)[ji, and_right[agree(j, s)[ji], hs]]
    pexact or_left[⟨ei, zt, later⟩]
  · pright
    pconstructor
    · pintro ⟨x, ei, zx, before⟩
      phave later : ∀ j s, j ∈ i → valueAt k j s → valueAt r s x
      · pintro j s ji ks
        pexact before(j, s)[ji, and_left[agree(j, s)[ji], ks]]
      pexact absent[⟨x, ei, zx, later⟩]
    · pexact eq

/-- A partially ordered set in bijection with an ordinal has a maximal member when each of its
chains has an upper bound. -/
fol_theorem exists_maximal_of_equinumerous_ordinal : ZF ⊢ ∀ a d r, ordinal d →
    equinumerous(d, a) → partialOrder(r, a) →
    (∀ c, subset c a → chain(r, c) → ∃ u, u ∈ a ∧ ∀ x, x ∈ c → valueAt r x u) →
    ∃ m, m ∈ a ∧ ∀ x, x ∈ a → valueAt r m x → x = m := by
  pintro a d r od ⟨e, graph, into, onto⟩ ⟨orderRefl, orderAntisymm, orderTrans⟩ bounded
  pcases ZF.emptySet with ⟨o, ho⟩
  phave start : ∃ z, z ∈ a ∧ ∀ x, x ∈ o → valueAt r x z
  · papply bounded(o)
    · pintro t ht
      pexact false_elim[ho(t)[ht]]
    · pintro x y hx hy
      pexact false_elim[ho(x)[hx]]
  pcases start with ⟨z, za, _⟩
  phave histories : ∀ b, ordinal b → ∃ h, chainHistory(r, e, z, b, h) ∧
      ∀ k, chainHistory(r, e, z, b, k) → k = h
  · papply (recursive_history_exists_unique (fun i k t => chainStep(r, e, z, i, k, t)))
    pintro i k oi hk
    pexact chainStep_exists_unique(r, e, z, i, k, d)[graph]
  pcases histories(d)[od] with ⟨h, ⟨hgraph, stages⟩, _⟩
  phave step : ∀ i t, i ∈ d → valueAt h i t → chainStep(r, e, z, i, h, t)
  · pintro i t hi ht
    pcases stages(i, t)[hi, ht] with ⟨k, restrict, st⟩
    pexact chainStep_of_graphRestriction(r, e, z, i, h, k, t)[restrict, st]
  phave above : ∀ i t, i ∈ d → valueAt h i t → t ∈ a ∧ valueAt r z t
  · pintro i t hi ht
    pcases step(i, t)[hi, ht] with ⟨ei, zt, _⟩ | ⟨_, eq⟩
    · pexact ⟨into(i, t)[hi, ei], zt⟩
    · psubst eq
      pexact ⟨za, orderRefl(z)[za]⟩
  phave comparable : ∀ i j s t, i ∈ d → j ∈ i → valueAt h j s → valueAt h i t →
      valueAt r s t ∨ valueAt r t s
  · pintro i j s t hi ji hs ht
    pcases step(i, t)[hi, ht] with ⟨_, _, before⟩ | ⟨_, eq⟩
    · pexact or_left[before(j, s)[ji, hs]]
    · psubst eq
      phave jd : j ∈ d := mem_of_mem_of_ordinal(d, i, j)[od, hi, ji]
      pexact or_right[and_right[above(j, s)[jd, hs]]]
  pcases (separate (fun b t => ∃ i, i ∈ d ∧ valueAt h i t))(a) with ⟨c, hc⟩
  phave member : ∀ i t, i ∈ d → valueAt h i t → t ∈ c
  · pintro i t hi ht
    pexact and_right[hc(t), ⟨and_left[above(i, t)[hi, ht]], i, hi, ht⟩]
  phave sub : subset c a
  · pintro t ht
    pexact and_left[and_left[hc(t), ht]]
  phave bound : ∃ u, u ∈ a ∧ ∀ x, x ∈ c → valueAt r x u
  · papply bounded(c)[sub]
    pintro x y hx hy
    pcases and_left[hc(x), hx] with ⟨xa, i, hi, xi⟩
    pcases and_left[hc(y), hy] with ⟨_, j, hj, yj⟩
    pcases ordinal_trichotomy(i, j)[ordinal_of_mem(d, i)[od, hi], ordinal_of_mem(d, j)[od, hj]]
        with lt | eq | gt
    · pexact comparable(j, i, x, y)[hj, lt, xi, yj]
    · prw [eq] at xi
      prw [← valueAt_unique(h, d, j, x, y)[hgraph, hj, xi, yj]]
      pexact or_left[orderRefl(x)[xa]]
    · pcases comparable(i, j, y, x)[hi, gt, yj, xi] with yx | xy
      · pexact or_right[yx]
      · pexact or_left[xy]
  pcases bound with ⟨u, ua, upper⟩
  pexists u
  pconstructor
  · pexact ua
  pintro v va uv
  phave below : ∀ s, s ∈ c → valueAt r s v
  · pintro s sc
    pexact orderTrans(s, u, v)[sub(s)[sc], ua, va, upper(s)[sc], uv]
  pcases onto(v)[va] with ⟨m, md, em, _⟩
  pcases and_right[hgraph](m)[md] with ⟨t, ht, _⟩
  phave tc : t ∈ c := member(m, t)[md, ht]
  pcases step(m, t)[md, ht] with ⟨et, _, _⟩ | ⟨absent, _⟩
  · phave tv : t = v := valueAt_unique(e, d, m, t, v)[graph, md, et, em]
    prw [tv] at tc
    pexact orderAntisymm(v, u)[va, ua, upper(v)[tc], uv]
  · pcases above(m, t)[md, ht] with ⟨ta, zt⟩
    phave zv : valueAt r z v := orderTrans(z, t, v)[za, ta, va, zt, below(t)[tc]]
    phave later : ∀ j s, j ∈ m → valueAt h j s → valueAt r s v
    · pintro j s jm hs
      pexact below(s)[member(j, s)[mem_of_mem_of_ordinal(d, m, j)[od, md, jm], hs]]
    pexact false_elim[absent[⟨v, em, zv, later⟩]]

/-! ## The equivalence

Choice puts a partially ordered set in bijection with an ordinal, so the first section gives
its maximal member. For the converse, the partial choice functions on a family, ordered by
inclusion, satisfy the hypotheses of Zorn's lemma: the union of a chain of them is again one. A
maximal partial choice function is defined at every set of the family, because adding one pair
at a missing set would give a strictly larger one.
-/

fol_theorem valueAt_of_subset : ZF ⊢ ∀ g k x y, subset g k → valueAt g x y →
    valueAt k x y := by
  pintro g k x y sub ⟨p, pg, pair⟩
  pexact ⟨p, sub(p)[pg], pair⟩

fol_theorem partialChoice_sUnion_of_chain : ZF ⊢ ∀ c t, (∀ g, g ∈ c → partialChoice(g)) →
    (∀ g k, g ∈ c → k ∈ c → subset g k ∨ subset k g) → sUnion c t →
    partialChoice(t) := by
  pintro c t choices nested un
  phave lift : ∀ x y, valueAt t x y → ∃ g, g ∈ c ∧ valueAt g x y
  · pintro x y ⟨p, pt, pair⟩
    pcases and_left[un(p), pt] with ⟨g, gc, pg⟩
    pexact ⟨g, gc, valueAt_of_orderedPair(g, x, y, p)[pg, pair]⟩
  pconstructor
  · pintro x y value
    pcases lift(x, y)[value] with ⟨g, gc, gv⟩
    pexact and_left[choices(g)[gc]](x, y)[gv]
  · pintro x y z first second
    pcases lift(x, y)[first] with ⟨g, gc, gv⟩
    pcases lift(x, z)[second] with ⟨k, kc, kv⟩
    pcases nested(g, k)[gc, kc] with gk | kg
    · pexact and_right[choices(k)[kc]](x, y, z)[valueAt_of_subset(g, k, x, y)[gk, gv], kv]
    · pexact and_right[choices(g)[gc]](x, y, z)[gv, valueAt_of_subset(k, g, x, z)[kg, kv]]

fol_theorem partialChoice_insert : ZF ⊢ ∀ m x v p k, partialChoice(m) →
    (¬ ∃ y, valueAt m x y) → v ∈ x → orderedPair x v p → insert(m, p, k) →
    partialChoice(k) := by
  pintro m x v p k ⟨members, single⟩ undefined vx pair ins
  phave split : ∀ i j, valueAt k i j → valueAt m i j ∨ i = x ∧ j = v
  · pintro i j ⟨w, wk, wpair⟩
    pcases and_left[ins(w), wk] with wm | wp
    · pexact or_left[valueAt_of_orderedPair(m, i, j, w)[wm, wpair]]
    · prw [wp] at wpair
      pexact or_right[orderedPair_inj(i, j, x, v, p)[wpair, pair]]
  pconstructor
  · pintro i j value
    pcases split(i, j)[value] with old | ⟨ix, jv⟩
    · pexact members(i, j)[old]
    · psubst ix
      psubst jv
      pexact vx
  · pintro i j l first second
    pcases split(i, j)[first] with oldJ | ⟨ix, jv⟩
    · pcases split(i, l)[second] with oldL | ⟨ix, _⟩
      · pexact single(i, j, l)[oldJ, oldL]
      · prw [ix] at oldJ
        pexact false_elim[undefined[⟨j, oldJ⟩]]
    · pcases split(i, l)[second] with oldL | ⟨_, lv⟩
      · prw [ix] at oldL
        pexact false_elim[undefined[⟨l, oldL⟩]]
      · prw [jv, lv]

/-- The axiom of choice is equivalent to Zorn's lemma. Under choice, recursion along a
bijection between the partially ordered set and an ordinal builds a chain whose upper bound is
maximal. Conversely, a maximal partial choice function on a family of nonempty sets is a choice
function. -/
fol_theorem AC_iff_zornLemma : ZF ⊢ AC ↔ zornLemma := by
  pconstructor
  · pintro choice a r order bounded
    pcases exists_ordinal_equinumerous(a)[choice] with ⟨d, od, da⟩
    pexact exists_maximal_of_equinumerous_ordinal(a, d, r)[od, da, order, bounded]
  · pintro zorn a inhabited
    pcases ZF.unionSet(a) with ⟨u, un⟩
    pcases exists_cartesianProduct(a, u) with ⟨c, product⟩
    pcases ZF.powerSet(c) with ⟨p, power⟩
    pcases (separate (fun b g => partialChoice(g)))(p) with ⟨s, hs⟩
    pcases exists_cartesianProduct(s, s) with ⟨q, square⟩
    pcases (exists_subrelation (fun g k => (subset g k)))(s, s, q)[square] with ⟨r, _, rel⟩
    phave maximal : ∃ m, m ∈ s ∧ ∀ k, k ∈ s → valueAt r m k → k = m
    · papply zorn(s, r)
      · pconstructor
        · pintro g gs
          phave gg : subset g g
          · pintro t ht
            pexact ht
          pexact and_right[rel(g, g), ⟨gs, gs, gg⟩]
        · pconstructor
          · pintro g k gs ks gk kg
            pcases and_left[rel(g, k), gk] with ⟨_, _, sub⟩
            pcases and_left[rel(k, g), kg] with ⟨_, _, back⟩
            papply ZF.extensionality(g, k)
            pintro t
            pconstructor
            · pexact sub(t)
            · pexact back(t)
          · pintro g k l gs ks ls gk kl
            pcases and_left[rel(g, k), gk] with ⟨_, _, first⟩
            pcases and_left[rel(k, l), kl] with ⟨_, _, second⟩
            phave gl : subset g l
            · pintro t ht
              pexact second(t)[first(t)[ht]]
            pexact and_right[rel(g, l), ⟨gs, ls, gl⟩]
      · pintro b sub linear
        pcases ZF.unionSet(b) with ⟨t, ht⟩
        phave ts : t ∈ s
        · papply hs(t)
          pconstructor
          · papply power(t)
            pintro w wt
            pcases and_left[ht(w), wt] with ⟨g, gb, wg⟩
            phave gp : g ∈ p := and_left[and_left[hs(g), sub(g)[gb]]]
            pexact and_left[power(g), gp](w)[wg]
          · papply partialChoice_sUnion_of_chain(b, t)
            · pintro g gb
              pexact and_right[and_left[hs(g), sub(g)[gb]]]
            · pintro g k gb kb
              pcases linear(g, k)[gb, kb] with gk | kg
              · pexact or_left[and_right[and_right[and_left[rel(g, k), gk]]]]
              · pexact or_right[and_right[and_right[and_left[rel(k, g), kg]]]]
            · pexact ht
        pexists t
        pconstructor
        · pexact ts
        · pintro g gb
          phave gt : subset g t
          · pintro w wg
            pexact and_right[ht(w), ⟨g, gb, wg⟩]
          pexact and_right[rel(g, t), ⟨sub(g)[gb], ts, gt⟩]
    pcases maximal with ⟨m, ms, top⟩
    pcases and_left[hs(m), ms] with ⟨mp, choice⟩
    phave mc : subset m c := and_left[power(m), mp]
    phave defined : ∀ x, x ∈ a → ∃ y, valueAt m x y
    · pintro x hx
      pcontradiction
      pintro undefined
      pcases inhabited(x)[hx] with ⟨v, vx⟩
      pcases orderedPair_exists(x, v) with ⟨w, pair⟩
      pcases insert_exists(m, w) with ⟨k, ins⟩
      phave ks : k ∈ s
      · papply hs(k)
        pconstructor
        · papply power(k)
          pintro t tk
          pcases and_left[ins(t), tk] with tm | tw
          · pexact mc(t)[tm]
          · prw [tw]
            pexact and_right[product(w), ⟨x, v, hx, and_right[un(v), ⟨x, hx, vx⟩], pair⟩]
        · pexact partialChoice_insert(m, x, v, w, k)[choice, undefined, vx, pair, ins]
      phave mk : subset m k
      · pintro t tm
        pexact and_right[ins(t), or_left[tm]]
      phave km : k = m := top(k)[ks, and_right[rel(m, k), ⟨ms, ks, mk⟩]]
      phave wk : w ∈ k := and_right[ins(w), or_right[rfl]]
      prw [km] at wk
      pexact undefined[⟨v, valueAt_of_orderedPair(m, x, v, w)[wk, pair]⟩]
    pexists m
    pconstructor
    · pconstructor
      · pintro w wm
        pcases and_left[product(w), mc(w)[wm]] with ⟨x, y, hx, _, pair⟩
        pexact ⟨x, y, hx, pair⟩
      · pintro x hx
        pcases defined(x)[hx] with ⟨y, my⟩
        pexists y
        pconstructor
        · pexact my
        · pintro z mz
          pexact and_right[choice](x, z, y)[mz, my]
    · pintro x hx
      pcases defined(x)[hx] with ⟨y, my⟩
      pexact ⟨y, my, and_left[choice](x, y)[my]⟩

/-! ## Hausdorff's maximal principle

Hausdorff's maximal principle and Zorn's lemma follow from each other in `ZF`, so the principle
is equivalent to the axiom of choice.

- `hausdorffMaximalPrinciple_of_zornLemma` applies Zorn's lemma to the chains of a partially
  ordered set, ordered by inclusion.
- `zornLemma_of_hausdorffMaximalPrinciple` shows that an upper bound of a maximal chain is a
  maximal member.
-/

/-- Zorn's lemma gives a maximal chain in every partially ordered set. The chains of the set,
ordered by inclusion, satisfy the hypotheses of Zorn's lemma, because the union of a family of
chains that is linearly ordered by inclusion is again a chain. -/
fol_theorem hausdorffMaximalPrinciple_of_zornLemma : ZF ⊢
    zornLemma → hausdorffMaximalPrinciple := by
  pintro zorn a r order
  pcases ZF.powerSet(a) with ⟨p, power⟩
  pcases (separate (fun b c => chain(r, c)))(p) with ⟨s, hs⟩
  pcases exists_cartesianProduct(s, s) with ⟨q, square⟩
  pcases (exists_subrelation (fun g k => (subset g k)))(s, s, q)[square] with ⟨t, _, rel⟩
  phave maximal : ∃ c, c ∈ s ∧ ∀ k, k ∈ s → valueAt t c k → k = c
  · papply zorn(s, t)
    · pconstructor
      · pintro g gs
        phave gg : subset g g
        · pintro x hx
          pexact hx
        pexact and_right[rel(g, g), ⟨gs, gs, gg⟩]
      · pconstructor
        · pintro g k gs ks gk kg
          pcases and_left[rel(g, k), gk] with ⟨_, _, sub⟩
          pcases and_left[rel(k, g), kg] with ⟨_, _, back⟩
          papply ZF.extensionality(g, k)
          pintro x
          pconstructor
          · pexact sub(x)
          · pexact back(x)
        · pintro g k l gs ks ls gk kl
          pcases and_left[rel(g, k), gk] with ⟨_, _, first⟩
          pcases and_left[rel(k, l), kl] with ⟨_, _, second⟩
          phave gl : subset g l
          · pintro x hx
            pexact second(x)[first(x)[hx]]
          pexact and_right[rel(g, l), ⟨gs, ls, gl⟩]
    · pintro b sub linear
      pcases ZF.unionSet(b) with ⟨m, hm⟩
      phave ms : m ∈ s
      · papply hs(m)
        pconstructor
        · papply power(m)
          pintro x xm
          pcases and_left[hm(x), xm] with ⟨g, gb, xg⟩
          phave gp : g ∈ p := and_left[and_left[hs(g), sub(g)[gb]]]
          pexact and_left[power(g), gp](x)[xg]
        · pintro x y xm ym
          pcases and_left[hm(x), xm] with ⟨g, gb, xg⟩
          pcases and_left[hm(y), ym] with ⟨k, kb, yk⟩
          pcases linear(g, k)[gb, kb] with gk | kg
          · pcases and_left[rel(g, k), gk] with ⟨_, ks, included⟩
            pexact and_right[and_left[hs(k), ks]](x, y)[included(x)[xg], yk]
          · pcases and_left[rel(k, g), kg] with ⟨_, gs, included⟩
            pexact and_right[and_left[hs(g), gs]](x, y)[xg, included(y)[yk]]
      pexists m
      pconstructor
      · pexact ms
      · pintro g gb
        phave gm : subset g m
        · pintro x xg
          pexact and_right[hm(x), ⟨g, gb, xg⟩]
        pexact and_right[rel(g, m), ⟨sub(g)[gb], ms, gm⟩]
  pcases maximal with ⟨c, cs, top⟩
  pcases and_left[hs(c), cs] with ⟨cp, linear⟩
  pexists c
  pconstructor
  · pexact and_left[power(c), cp]
  · pconstructor
    · pexact linear
    · pintro k ka linearK ck
      phave ks : k ∈ s := and_right[hs(k), ⟨and_right[power(k), ka], linearK⟩]
      pexact top(k)[ks, and_right[rel(c, k), ⟨cs, ks, ck⟩]]

/-- Hausdorff's maximal principle gives Zorn's lemma. An upper bound `u` of a maximal chain `c`
is a maximal member: a member `x` above `u` can be added to `c`, so `x` already lies in `c` and
is below `u`. -/
fol_theorem zornLemma_of_hausdorffMaximalPrinciple : ZF ⊢
    hausdorffMaximalPrinciple → zornLemma := by
  pintro hausdorff a r order bounded
  pcases hausdorff(a, r)[order] with ⟨c, ca, linear, top⟩
  pcases bounded(c)[ca, linear] with ⟨u, ua, above⟩
  pcases order with ⟨reflexive, antisymmetric, transitive⟩
  pexists u
  pconstructor
  · pexact ua
  · pintro x xa ux
    pcases insert_exists(c, x) with ⟨k, ins⟩
    phave kc : k = c
    · papply top(k)
      · pintro y yk
        pcases and_left[ins(y), yk] with yc | yx
        · pexact ca(y)[yc]
        · prw [yx]
          pexact xa
      · pintro y z yk zk
        pcases and_left[ins(y), yk] with yc | yx
        · pcases and_left[ins(z), zk] with zc | zx
          · pexact linear(y, z)[yc, zc]
          · prw [zx]
            pexact or_left[transitive(y, u, x)[ca(y)[yc], ua, xa, above(y)[yc], ux]]
        · pcases and_left[ins(z), zk] with zc | zx
          · prw [yx]
            pexact or_right[transitive(z, u, x)[ca(z)[zc], ua, xa, above(z)[zc], ux]]
          · prw [yx, zx]
            pexact or_left[reflexive(x)[xa]]
      · pintro y yc
        pexact and_right[ins(y), or_left[yc]]
    phave xc : x ∈ c
    · prw [← kc]
      pexact and_right[ins(x), or_right[rfl]]
    pexact antisymmetric(x, u)[xa, ua, above(x)[xc], ux]

/-- The axiom of choice is equivalent to Hausdorff's maximal principle, through Zorn's lemma. -/
fol_theorem AC_iff_hausdorffMaximalPrinciple : ZF ⊢ AC ↔ hausdorffMaximalPrinciple := by
  pconstructor
  · pintro choice
    pexact hausdorffMaximalPrinciple_of_zornLemma[and_left[AC_iff_zornLemma, choice]]
  · pintro hausdorff
    pexact and_right[AC_iff_zornLemma, zornLemma_of_hausdorffMaximalPrinciple[hausdorff]]

end ZF

end FOL

end
