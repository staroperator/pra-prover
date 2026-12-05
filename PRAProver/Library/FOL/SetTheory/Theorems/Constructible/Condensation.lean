module

public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.Absoluteness.Definability
public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.Condensation.Hierarchy
public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.Condensation.Successor

/-!
# Condensation for the constructible hierarchy

This module completes the condensation argument for `L`. It packs the definability and
counterexample queries needed at successor stages together with the ordinal and rank queries
needed along the hierarchy, constructs a small condensation-closed hull around `k ∪ {k, x}` in
ZFL, and proves that the Mostowski collapse of any condensation-closed hull is a constructible
level `L_d` whose height `d` lies below `k⁺` whenever the hull has size at most `k`.
-/

pra

namespace FOL

/-!
## Constructing a small condensation-closed hull in ZFL
- `SetTheory.condensationDefinitionQuery` and `SetTheory.condensationQuery` pack parameter,
  truth-set, section, and counterexample witnesses together with the stage witnesses.
- `ZF.condensationSuccessorClosed_of_query` proves successor-stage closure from
  `condensationDefinitionQuery`.
- `ZFL.exists_condensation_hull` constructs a hull `h` of size at most `k` containing `x` and
  all elements of `k` that satisfies both `condensationStageClosed` and
  `condensationSuccessorClosed`.
-/

namespace SetTheory

/-- The tuple p supplies parameters for a definition of y over a. -/
fol_def subsetParameter over SetTheory : formula of 3 := fun a y p =>
  ∃ m n e r, finiteOrdinal m ∧ assignment a m p ∧ successor m n ∧
    finiteOrdinal e ∧ formulaExtension a n e r ∧ truthSetSection(a, p, r, y)

/-- Three inputs are represented by a nested ordered pair. -/
fol_def tripleWitnessQuery over SetTheory (R : formula of 4) : formula of 2 :=
  fun p y => (packWitnessQuery (fun t w z => ∃ u v, orderedPair u v t ∧ R(u, v, w, z)))(p, y)

/-- Look up a tuple entry or choose the parameters of a definition. -/
fol_def definitionParameterQuery over SetTheory : formula of 2 := fun q y =>
  combineWitnessQueries (fun p z => (packWitnessQuery (fun t i x => (valueAt t i x)))(p, z))
    (fun p z => (packWitnessQuery (fun a b t => subsetParameter(a, b, t)))(p, z)) q y

/-- Evaluate a formula or form one of its sections. -/
fol_def definitionTruthQuery over SetTheory : formula of 2 := fun q y =>
  combineWitnessQueries
    (fun p z => (tripleWitnessQuery (fun a n e r => (formulaExtension a n e r)))(p, z))
    (fun p z => (tripleWitnessQuery (fun a t r b => truthSetSection(a, t, r, b)))(p, z)) q y

/-- Ask for a truth set, a section, or a counterexample. -/
fol_def definitionEvaluationQuery over SetTheory : formula of 2 := fun q y =>
  combineWitnessQueries (fun p z => definitionTruthQuery(p, z))
    (fun p z => (tripleWitnessQuery (fun a e t x => skolemCounterexample(a, e, t, x)))(p, z)) q y

/-- The five witness requirements for definability and satisfaction over a domain in the hull. -/
fol_def condensationDefinitionQuery over SetTheory : formula of 2 := fun q y =>
  combineWitnessQueries (fun p z => definitionParameterQuery(p, z))
    (fun p z => definitionEvaluationQuery(p, z)) q y

/-- The queries needed to collapse both the hierarchy of stages and their definable powersets. -/
fol_def condensationQuery over SetTheory : formula of 2 := fun q y =>
  combineWitnessQueries (fun t v => condensationStageQuery(t, v))
    (fun t v => condensationDefinitionQuery(t, v)) q y

end SetTheory

namespace ZF

open SetTheory

/-- The empty ordinal and its successor distinguish the two branches of a witness query. -/
fol_theorem hullWitnessClosed_of_combined (P : formula of 2) (Q : formula of 2) : ZF ⊢ ∀ h,
    pairClosed(h) → (∀ n, finiteOrdinal n → n ∈ h) →
    (hullWitnessClosed (fun q y => (combineWitnessQueries P Q q y)))(h) →
    (hullWitnessClosed P)(h) ∧ (hullWitnessClosed Q)(h) := by
  pintro h pairs finite closed
  pcases ZF.emptySet with ⟨z, empty⟩
  pcases successor_exists(z) with ⟨o, one⟩
  phave fz := finiteOrdinal_empty(z)[empty]
  phave oh := finite(o)[finiteOrdinal_successor(z, o)[fz, one]]
  papply (witnessClosed_of_combineWitnessQueries P Q)(h, z, o)[pairs, finite(z)[fz], oh, empty]
  · pintro no
    pexact no(z)[successor_mem_self(z, o)[one]]
  · pexact closed

/-- A hull answering the tagged query has witnesses for each of the five operations. -/
fol_theorem definition_witnesses_of_query : ZF ⊢ ∀ h,
    pairClosed(h) → (∀ n, finiteOrdinal n → n ∈ h) →
    (hullWitnessClosed (fun q y => condensationDefinitionQuery(q, y)))(h) →
    (∀ p i, p ∈ h → i ∈ h → (∃ v, valueAt p i v) →
      ∃ v, v ∈ h ∧ valueAt p i v) ∧
    (∀ a y, a ∈ h → y ∈ h → (∃ p, subsetParameter(a, y, p)) →
      ∃ p, p ∈ h ∧ subsetParameter(a, y, p)) ∧
    (∀ a n e, a ∈ h → n ∈ h → e ∈ h → (∃ r, formulaExtension a n e r) →
      ∃ r, r ∈ h ∧ formulaExtension a n e r) ∧
    (∀ a p r, a ∈ h → p ∈ h → r ∈ h → (∃ y, truthSetSection(a, p, r, y)) →
      ∃ y, y ∈ h ∧ truthSetSection(a, p, r, y)) ∧
    ∀ a e p, a ∈ h → e ∈ h → p ∈ h → (∃ x, skolemCounterexample(a, e, p, x)) →
      ∃ x, x ∈ h ∧ skolemCounterexample(a, e, p, x) := by
  pintro h pairs finite closed
  pcases (hullWitnessClosed_of_combined (fun q z => definitionParameterQuery(q, z))
      (fun q z => definitionEvaluationQuery(q, z)))(h)[pairs, finite, closed]
      with ⟨params, evals⟩
  pcases (hullWitnessClosed_of_combined
      (fun q z => (packWitnessQuery (fun p i v => (valueAt p i v)))(q, z))
      (fun q z => (packWitnessQuery (fun a y p =>
        subsetParameter(a, y, p)))(q, z)))(h)[pairs, finite, params]
      with ⟨readClosed, paramsClosed⟩
  pcases (hullWitnessClosed_of_combined (fun q z => definitionTruthQuery(q, z))
      (fun q z => (tripleWitnessQuery (fun a e p x =>
        skolemCounterexample(a, e, p, x)))(q, z)))(h)[pairs, finite, evals]
      with ⟨truths, counterClosed⟩
  pcases (hullWitnessClosed_of_combined
      (fun q z => (tripleWitnessQuery (fun a n e r => (formulaExtension a n e r)))(q, z))
      (fun q z => (tripleWitnessQuery (fun a p r y =>
        truthSetSection(a, p, r, y)))(q, z)))(h)[pairs, finite, truths]
      with ⟨truthClosed, sectionClosed⟩
  pconstructor
  · pexact (witnessClosed_of_packWitnessQuery
        (fun p i v => (valueAt p i v)))(h)[pairs, readClosed]
  pconstructor
  · pexact (witnessClosed_of_packWitnessQuery
        (fun a y p => subsetParameter(a, y, p)))(h)[pairs, paramsClosed]
  pconstructor
  · pexact (witnessClosed_of_triple_query
        (fun a n e r => (formulaExtension a n e r)))(h)[pairs, truthClosed]
  pconstructor
  · pexact (witnessClosed_of_triple_query
        (fun a p r y => truthSetSection(a, p, r, y)))(h)[pairs, sectionClosed]
  · pexact (witnessClosed_of_triple_query
        (fun a e p x => skolemCounterexample(a, e, p, x)))(h)[pairs, counterClosed]

/-- Witness closure for the component queries supplies the definable-powerset hypotheses. -/
fol_theorem condensationSuccessorClosed_of_definition_witnesses : ZF ⊢ ∀ h,
    (∀ n, finiteOrdinal n → n ∈ h) →
    (∀ n p, finiteOrdinal n → assignment h n p → p ∈ h) →
    (∀ p i, p ∈ h → i ∈ h → (∃ x, valueAt p i x) →
      ∃ x, x ∈ h ∧ valueAt p i x) →
    (∀ a y, a ∈ h → y ∈ h → definableSubset a y →
      ∃ p, p ∈ h ∧ ∃ m n e r, finiteOrdinal m ∧ assignment a m p ∧ successor m n ∧
        finiteOrdinal e ∧ formulaExtension a n e r ∧
        ∀ x, x ∈ y ↔ x ∈ a ∧ ∃ s, prependAssignment p x s ∧ s ∈ r) →
    (∀ a n e, a ∈ h → n ∈ h → e ∈ h → (∃ r, formulaExtension a n e r) →
      ∃ r, r ∈ h ∧ formulaExtension a n e r) →
    (∀ a p r, a ∈ h → p ∈ h → r ∈ h →
      ∃ y, y ∈ h ∧ ∀ x, x ∈ y ↔ x ∈ a ∧ ∃ s, prependAssignment p x s ∧ s ∈ r) →
    (∀ a e p, a ∈ h → e ∈ h → p ∈ h → (∃ x, skolemCounterexample(a, e, p, x)) →
      ∃ x, x ∈ h ∧ skolemCounterexample(a, e, p, x)) →
    condensationSuccessorClosed(h) := by
  pintro h finiteIn rowsIn lookup describe evaluate chooseSection pick
  pconstructor
  · pintro a b ah bmem n m p e r pb next truth counter
    pcases and_left[assignment_on_trace_iff(h, a, b, n, p)[bmem], pb] with ⟨pa, ph⟩
    phave fm := and_left[formulaExtension_cases(a, m, e, r)[truth]]
    phave finiteN := finiteOrdinal_of_mem(m, n)[fm, successor_mem_self(n, m)[next]]
    phave eh := finiteIn(e)[finiteOrdinal_of_formulaExtension_code(a, m, e, r)[truth]]
    phave phull := rowsIn(n, p)[finiteN, ph]
    phave chosen : ∃ x, x ∈ h ∧ skolemCounterexample(a, e, p, x)
    · papply pick(a, e, p)[ah, eh, phull]
      pcases counter with ⟨x, t, xa, cons, ta, outside⟩
      pexact ⟨x, xa, n, m, r, t, pa, next, truth, cons, ta, outside⟩
    pcases chosen with ⟨x, xh, xa, i, j, u, t, row, istep, itruth, cons, ta, outside⟩
    phave eqN : i = n := assignment_length_unique(a, p, i, n)[row, pa]
    prw [eqN] at istep
    phave eqM : j = m := successor_unique(n, j, m)[istep, next]
    prw [eqM] at itruth
    prw [eqM] at ta
    phave eqR : u = r := formulaExtension_unique(a, m, e, u, r)[itruth, truth]
    prw [eqR] at outside
    pexact ⟨x, t, and_right[bmem(x), ⟨xh, xa⟩], cons, ta, outside⟩
  pconstructor
  · pintro a y ah yh definable
    pcases describe(a, y)[ah, yh, definable]
        with ⟨p, ph, m, n, e, r, fm, pa, next, fe, hr, ymem⟩
    phave rows : assignment h m p
    · pcases pa with ⟨graph, _⟩
      pconstructor
      · pexact graph
      · pintro i x pix
        phave im := mem_of_valueAt(p, m, i, x)[graph, pix]
        phave ih := finiteIn(i)[finiteOrdinal_of_mem(m, i)[fm, im]]
        pcases lookup(p, i)[ph, ih, ⟨x, pix⟩] with ⟨z, zh, piz⟩
        psubst valueAt_unique(p, m, i, x, z)[graph, im, pix, piz]
        pexact zh
    pexact ⟨m, p, n, e, r, fm, pa, rows, next, fe, hr, ymem⟩
  · pintro a m p n e r ah fm pa ph next fe hr
    phave nh := finiteIn(n)[finiteOrdinal_successor(m, n)[fm, next]]
    pcases evaluate(a, n, e)[ah, nh, finiteIn(e)[fe], ⟨r, hr⟩] with ⟨u, uh, hu⟩
    psubst formulaExtension_unique(a, n, e, r, u)[hr, hu]
    pexact chooseSection(a, p, u)[ah, rowsIn(m, p)[fm, ph], uh]

/-- Closure under the bundled definition query provides the witnesses for the successor case. -/
fol_theorem condensationSuccessorClosed_of_query : ZF ⊢ ∀ h,
    pairClosed(h) → (∀ n, finiteOrdinal n → n ∈ h) → finiteAssignmentClosed(h) →
    (hullWitnessClosed (fun q y => condensationDefinitionQuery(q, y)))(h) →
    condensationSuccessorClosed(h) := by
  pintro h pairHull finiteIn rowsIn closed
  pcases definition_witnesses_of_query(h)[pairHull, finiteIn, closed]
      with ⟨lookup, describe, evaluate, chooseSection, pick⟩
  papply condensationSuccessorClosed_of_definition_witnesses(h)[finiteIn, rowsIn, lookup]
  · pintro a y ah yh ⟨m, p, n, e, r, fm, pa, next, fe, hr, ymem⟩
    pexact describe(a, y)[ah, yh, ⟨p, m, n, e, r, fm, pa, next, fe, hr, ymem⟩]
  · pexact evaluate
  · pintro a p r ah ph rh
    pexact chooseSection(a, p, r)[ah, ph, rh, sectionExistence_provable(a, p, r)]
  · pexact pick

end ZF

namespace ZFL

open SetTheory

/-- A hull of size at most κ contains x and all members of κ and has the witnesses required
for condensation. -/
fol_theorem exists_condensation_hull : ZFL ⊢ ∀ k x, cardinal(k) → infinite(k) →
    ∃ h, x ∈ h ∧ subset k h ∧ injectsInto(h, k) ∧
      condensationStageClosed(h) ∧ condensationSuccessorClosed(h) := by
  pintro k x ck inf
  pcases ZF.common_constructible_level(k, x)[all_constructible(k), all_constructible(x)]
      with ⟨i, a, level, ka, xa⟩
  pcases ZF.level_transitive_and_contains_earlier(i, a)[level] with ⟨trans, _⟩
  pcases ZFC.exists_small_hull_seed(a, k, x)[trans, ka, xa, ck, inf]
      with ⟨s, ks, _, xs, _, size⟩
  pcases (exists_small_packed_hull (fun q y => condensationQuery(q, y)))(s, k)[ck, inf, size]
      with ⟨h, contains, small, pairs, answers, rows⟩
  phave kh : subset k h
  · pintro j hj
    pexact contains(j)[ks(j)[hj]]
  pcases ZF.exists_omega with ⟨w, omegaW⟩
  phave wk := ZF.omega_subset_of_infinite_ordinal(w, k)[omegaW, and_left[ck], inf]
  phave finite : ∀ n, finiteOrdinal n → n ∈ h
  · pintro n fn
    pexact kh(n)[wk(n)[and_right[omegaW(n), fn]]]
  pcases (ZF.hullWitnessClosed_of_combined (fun q y => condensationStageQuery(q, y))
      (fun q y => condensationDefinitionQuery(q, y)))(h)[pairs, finite, answers]
      with ⟨stages, definitions⟩
  pcases ZF.emptySet with ⟨z, empty⟩
  pcases ZF.successor_exists(z) with ⟨o, succ⟩
  phave fz := ZF.finiteOrdinal_empty(z)[empty]
  phave oh := finite(o)[ZF.finiteOrdinal_successor(z, o)[fz, succ]]
  pexact ⟨h, contains(x)[xs], kh, small,
      stage_closure_of_query(h, z, o)[pairs, finite(z)[fz], oh, empty, succ, stages],
      ZF.condensationSuccessorClosed_of_query(h)[pairs, finite, rows, definitions]⟩

end ZFL

/-!
## Identifying the collapse as `L_d` and bounding subsets of `k`
- `ZF.exists_constructibleLevel_of_collapse` proves that the Mostowski collapse of any hull
  satisfying `condensationStageClosed` and `condensationSuccessorClosed` is a constructible
  level `L_d` with `d ⊆ L_d`.
- `ZF.subset_mem_successor_level_of_small_collapse` uses `|d| ≤ |h| ≤ k` to conclude `d ∈ k⁺`
  and fixes `x ⊆ k` under the collapse, placing `x` inside `L_{k⁺}`.
-/

namespace ZF

open SetTheory

/-- A recursive collapse of a hull closed under the stage and successor witnesses is a
constructible level whose index is a subset of the collapse. -/
fol_theorem exists_constructibleLevel_of_collapse : ZF ⊢ ∀ h f m,
    condensationStageClosed(h) → condensationSuccessorClosed(h) →
    collapseRecursion(h, h, f) →
    (∀ y, y ∈ m ↔ ∃ x, x ∈ h ∧ valueAt f x y) →
    ∃ d, constructibleLevel d m ∧ subset d m := by
  pintro h f m ⟨seed, next, previous, levels, ranks, ext⟩ succ hf range
  papply exists_level_of_condensation_hull(h, f, m)[hf, ext, range, seed, next]
  · pintro i j hi oi step
    pexact previous(j, i)[hi, step]
  · pexact levels
  · pintro x hx
    pcases ranks(x)[hx] with ⟨i, hi, rank⟩
    pcases and_left[rank] with ⟨b, levelB, xb⟩
    pcases levels(i)[hi, and_left[levelB]] with ⟨a, ha, levelA⟩
    phave eq : b = a := constructibleLevel_unique(i, b, a)[levelB, levelA]
    prw [eq] at xb
    pexact ⟨i, a, hi, ha, rank, levelA, xb⟩
  · pintro a b u v ha hb power au bv
    pexact collapseRecursion_definablePowerset(h, f, a, b, u, v)[hf, ext, succ, ha, hb,
        power, au, bv]

/-- Suppose a hull h embeds into κ and its injective collapse is the constructible level at
the ordinal height of the collapse. Each subset of κ in h is in the level at κ's successor
cardinal if every member of κ is in h. -/
fol_theorem subset_mem_successor_level_of_small_collapse : ZF ⊢ ∀ k s a x h f m i,
    successorCardinal(k, s) → constructibleLevel s a →
    x ∈ h → subset x k → subset k h → injectsInto(h, k) →
    collapseRecursion(h, h, f) →
    (∀ y, y ∈ m ↔ ∃ z, z ∈ h ∧ valueAt f z y) →
    (∀ y, y ∈ h → ∀ z b, z ∈ h → valueAt f y b → valueAt f z b → y = z) →
    constructibleLevel i m → subset i m → x ∈ a := by
  pintro k s a x h f m i next levelS hx xk kh hk collapse range injective levelI im
  phave hm := equinumerous_of_collapse(h, f, m)[collapse, range, injective]
  phave mh := injectsInto_of_equinumerous(m, h)[equinumerous_symm(h, m)[hm]]
  phave mk := injectsInto_trans(m, h, k)[mh, hk]
  pcases next with ⟨ck, cs, ks, _⟩
  phave is : i ∈ s := ordinal_mem_of_injectsInto_cardinal(i, k, s)[and_left[levelI], ck, cs, ks,
      injectsInto_trans(i, m, k)[injectsInto_of_subset(i, m)[im], mk]]
  phave tk : transitive k := and_left[and_left[ck]]
  phave graph : functionOn f h := and_left[and_right[collapse]]
  pcases and_right[graph](x)[hx] with ⟨y, hxy, _⟩
  phave eq := collapseRecursion_fixes_subset(h, f, k, x, y)[collapse, tk, kh, hx, xk, hxy]
  prw [eq] at hxy
  phave xm : x ∈ m := and_right[range(x), ⟨x, hx, hxy⟩]
  pcases constructibleLevel_transitive_mono(s)[and_left[cs]](a)[levelS] with ⟨_, mono⟩
  pexact mono(i, m)[is, levelI](x)[xm]

end ZF

end FOL

end
