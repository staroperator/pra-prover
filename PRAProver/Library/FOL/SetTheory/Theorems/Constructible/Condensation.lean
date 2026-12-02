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
  ∃ m n e r, finiteOrdinal(m) ∧ assignment(a, m, p) ∧ successor(m, n) ∧
    finiteOrdinal(e) ∧ formulaExtension(a, n, e, r) ∧ truthSetSection(a, p, r, y)

/-- Three inputs are represented by a nested ordered pair. -/
fol_def tripleWitnessQuery over SetTheory (R : formula of 4) : formula of 2 :=
  fun p y => (packWitnessQuery (fun t w z => ∃ u v, orderedPair(u, v, t) ∧ R(u, v, w, z)))(p, y)

/-- Look up a tuple entry or choose the parameters of a definition. -/
fol_def definitionParameterQuery over SetTheory : formula of 2 := fun q y =>
  (combineWitnessQueries (fun p z => (packWitnessQuery (fun t i x => valueAt(t, i, x)))(p, z))
    (fun p z => (packWitnessQuery (fun a b t => subsetParameter(a, b, t)))(p, z)))(q, y)

/-- Evaluate a formula or form one of its sections. -/
fol_def definitionTruthQuery over SetTheory : formula of 2 := fun q y =>
  (combineWitnessQueries
    (fun p z => (tripleWitnessQuery (fun a n e r => formulaExtension(a, n, e, r)))(p, z))
    (fun p z => (tripleWitnessQuery (fun a t r b => truthSetSection(a, t, r, b)))(p, z)))(q, y)

/-- Ask for a truth set, a section, or a counterexample. -/
fol_def definitionEvaluationQuery over SetTheory : formula of 2 := fun q y =>
  (combineWitnessQueries (fun p z => definitionTruthQuery(p, z))
    (fun p z => (tripleWitnessQuery (fun a e t x => skolemCounterexample(a, e, t, x)))(p, z)))(q, y)

/-- The five witness requirements for definability and satisfaction over a domain in the hull. -/
fol_def condensationDefinitionQuery over SetTheory : formula of 2 := fun q y =>
  (combineWitnessQueries (fun p z => definitionParameterQuery(p, z))
    (fun p z => definitionEvaluationQuery(p, z)))(q, y)

/-- The queries needed to collapse both the hierarchy of stages and their definable powersets. -/
fol_def condensationQuery over SetTheory : formula of 2 := fun q y =>
  (combineWitnessQueries (fun t v => condensationStageQuery(t, v))
    (fun t v => condensationDefinitionQuery(t, v)))(q, y)

end SetTheory

namespace ZF

open SetTheory

/-- The empty ordinal and its successor distinguish the two branches of a witness query. -/
fol_theorem hullWitnessClosed_of_combined (P : formula of 2) (Q : formula of 2) : ZF ⊢ ∀ h,
    pairClosed(h) → (∀ n, finiteOrdinal(n) → n ∈ h) →
    (hullWitnessClosed (fun q y => (combineWitnessQueries P Q)(q, y)))(h) →
    (hullWitnessClosed P)(h) ∧ (hullWitnessClosed Q)(h) := by
  pintro h pairs finite closed
  pcases ZF.emptySet with ⟨z, empty⟩
  pcases successor_exists[z] with ⟨o, one⟩
  phave fz : finiteOrdinal(z)
  · papply finiteOrdinal_empty[z]
    pexact empty
  papply (witnessClosed_of_combineWitnessQueries P Q)[h, z, o]
  · pexact pairs
  · papply finite[z]
    pexact fz
  · papply finite[o]
    papply finiteOrdinal_successor[z, o]
    · pexact fz
    · pexact one
  · pexact empty
  · pintro no
    papply no[z]
    papply successor_mem_self[z, o]
    pexact one
  · pexact closed

/-- A hull answering the tagged query has witnesses for each of the five operations. -/
fol_theorem definition_witnesses_of_query : ZF ⊢ ∀ h,
    pairClosed(h) → (∀ n, finiteOrdinal(n) → n ∈ h) →
    (hullWitnessClosed (fun q y => condensationDefinitionQuery(q, y)))(h) →
    (∀ p i, p ∈ h → i ∈ h → (∃ v, valueAt(p, i, v)) →
      ∃ v, v ∈ h ∧ valueAt(p, i, v)) ∧
    (∀ a y, a ∈ h → y ∈ h → (∃ p, subsetParameter(a, y, p)) →
      ∃ p, p ∈ h ∧ subsetParameter(a, y, p)) ∧
    (∀ a n e, a ∈ h → n ∈ h → e ∈ h → (∃ r, formulaExtension(a, n, e, r)) →
      ∃ r, r ∈ h ∧ formulaExtension(a, n, e, r)) ∧
    (∀ a p r, a ∈ h → p ∈ h → r ∈ h → (∃ y, truthSetSection(a, p, r, y)) →
      ∃ y, y ∈ h ∧ truthSetSection(a, p, r, y)) ∧
    (∀ a e p, a ∈ h → e ∈ h → p ∈ h → (∃ x, skolemCounterexample(a, e, p, x)) →
      ∃ x, x ∈ h ∧ skolemCounterexample(a, e, p, x)) := by
  pintro h pairs finite closed
  phave parts :
      (hullWitnessClosed (fun q z => definitionParameterQuery(q, z)))(h) ∧
      (hullWitnessClosed (fun q z => definitionEvaluationQuery(q, z)))(h)
  · papply (hullWitnessClosed_of_combined
      (fun q z => definitionParameterQuery(q, z))
      (fun q z => definitionEvaluationQuery(q, z)))[h]
    · pexact pairs
    · pexact finite
    · pexact closed
  pcases parts with ⟨params, evals⟩
  phave ps :
      (hullWitnessClosed (fun q z => (packWitnessQuery (fun p i v => valueAt(p, i, v)))(q, z)))(h) ∧
      (hullWitnessClosed (fun q z => (packWitnessQuery (fun a y p =>
          subsetParameter(a, y, p)))(q, z)))(h)
  · papply (hullWitnessClosed_of_combined
      (fun q z => (packWitnessQuery (fun p i v => valueAt(p, i, v)))(q, z))
      (fun q z => (packWitnessQuery (fun a y p => subsetParameter(a, y, p)))(q, z)))[h]
    · pexact pairs
    · pexact finite
    · pexact params
  pcases ps with ⟨readClosed, paramsClosed⟩
  phave es :
      (hullWitnessClosed (fun q z => definitionTruthQuery(q, z)))(h) ∧
      (hullWitnessClosed (fun q z => (tripleWitnessQuery (fun a e p x =>
          skolemCounterexample(a, e, p, x)))(q, z)))(h)
  · papply (hullWitnessClosed_of_combined
      (fun q z => definitionTruthQuery(q, z))
      (fun q z => (tripleWitnessQuery (fun a e p x => skolemCounterexample(a, e, p, x)))(q, z)))[h]
    · pexact pairs
    · pexact finite
    · pexact evals
  pcases es with ⟨truths, counterClosed⟩
  phave ts :
      (hullWitnessClosed (fun q z => (tripleWitnessQuery (fun a n e r =>
          formulaExtension(a, n, e, r)))(q, z)))(h) ∧
      (hullWitnessClosed (fun q z => (tripleWitnessQuery (fun a p r y =>
          truthSetSection(a, p, r, y)))(q, z)))(h)
  · papply (hullWitnessClosed_of_combined
      (fun q z => (tripleWitnessQuery (fun a n e r => formulaExtension(a, n, e, r)))(q, z))
      (fun q z => (tripleWitnessQuery (fun a p r y => truthSetSection(a, p, r, y)))(q, z)))[h]
    · pexact pairs
    · pexact finite
    · pexact truths
  pcases ts with ⟨truthClosed, sectionClosed⟩
  pconstructor
  · papply (witnessClosed_of_packWitnessQuery (fun p i v => valueAt(p, i, v)))[h]
    · pexact pairs
    · pexact readClosed
  · pconstructor
    · papply (witnessClosed_of_packWitnessQuery (fun a y p => subsetParameter(a, y, p)))[h]
      · pexact pairs
      · pexact paramsClosed
    · pconstructor
      · papply (witnessClosed_of_triple_query (fun a n e r => formulaExtension(a, n, e, r)))[h]
        · pexact pairs
        · pexact truthClosed
      · pconstructor
        · papply (witnessClosed_of_triple_query (fun a p r y => truthSetSection(a, p, r, y)))[h]
          · pexact pairs
          · pexact sectionClosed
        · papply (witnessClosed_of_triple_query (fun a e p x =>
            skolemCounterexample(a, e, p, x)))[h]
          · pexact pairs
          · pexact counterClosed

/-- Witness closure for the component queries supplies the definable-powerset hypotheses. -/
fol_theorem condensationSuccessorClosed_of_definition_witnesses : ZF ⊢ ∀ h,
    (∀ n, finiteOrdinal(n) → n ∈ h) →
    (∀ n p, finiteOrdinal(n) → assignment(h, n, p) → p ∈ h) →
    (∀ p i, p ∈ h → i ∈ h → (∃ x, valueAt(p, i, x)) →
      ∃ x, x ∈ h ∧ valueAt(p, i, x)) →
    (∀ a y, a ∈ h → y ∈ h → definableSubset(a, y) →
      ∃ p, p ∈ h ∧ ∃ m n e r, finiteOrdinal(m) ∧ assignment(a, m, p) ∧ successor(m, n) ∧
        finiteOrdinal(e) ∧ formulaExtension(a, n, e, r) ∧
        ∀ x, x ∈ y ↔ x ∈ a ∧ (∃ s, prependAssignment(p, x, s) ∧ s ∈ r)) →
    (∀ a n e, a ∈ h → n ∈ h → e ∈ h → (∃ r, formulaExtension(a, n, e, r)) →
      ∃ r, r ∈ h ∧ formulaExtension(a, n, e, r)) →
    (∀ a p r, a ∈ h → p ∈ h → r ∈ h →
      ∃ y, y ∈ h ∧ ∀ x, x ∈ y ↔ x ∈ a ∧ (∃ s, prependAssignment(p, x, s) ∧ s ∈ r)) →
    (∀ a e p, a ∈ h → e ∈ h → p ∈ h → (∃ x, skolemCounterexample(a, e, p, x)) →
      ∃ x, x ∈ h ∧ skolemCounterexample(a, e, p, x)) →
    condensationSuccessorClosed(h) := by
  pintro h finiteIn rowsIn lookup describe evaluate chooseSection pick
  pconstructor
  · pintro a b ah bmem n m p e r pb next truth counter
    phave assignmentTrace : assignment(b, n, p) ↔ assignment(a, n, p) ∧ assignment(h, n, p)
    · papply assignment_on_trace_iff[h, a, b, n, p]
      pexact bmem
    phave pRows : assignment(a, n, p) ∧ assignment(h, n, p)
    · papply assignmentTrace
      pexact pb
    pcases pRows with ⟨pa, ph⟩
    phave finiteN : finiteOrdinal(n)
    · papply finiteOrdinal_of_mem[m, n]
      · phave info : finiteOrdinal(m) ∧ ∃ g, extensionRule(a, g, m, e, r) ∧
            ∀ l k v, extensionEntry(g, l, k, v) → formulaExtension(a, l, k, v)
        · papply formulaExtension_cases[a, m, e, r]
          pexact truth
        pcases info with ⟨fm, _⟩
        pexact fm
      · papply successor_mem_self[n, m]
        pexact next
    phave eh : e ∈ h
    · papply finiteIn[e]
      papply finiteOrdinal_of_formulaExtension_code[a, m, e, r]
      pexact truth
    phave phull : p ∈ h
    · papply rowsIn[n, p]
      · pexact finiteN
      · pexact ph
    phave chosen : ∃ x, x ∈ h ∧ skolemCounterexample(a, e, p, x)
    · papply pick[a, e, p]
      · pexact ah
      · pexact eh
      · pexact phull
      · pcases counter with ⟨x, t, xa, cons, ta, outside⟩
        pexists x
        pconstructor
        · pexact xa
        · pexists n
          pexists m
          pexists r
          pexists t
          pconstructor
          · pexact pa
          · pconstructor
            · pexact next
            · pconstructor
              · pexact truth
              · pconstructor
                · pexact cons
                · pconstructor
                  · pexact ta
                  · pexact outside
    pcases chosen with ⟨x, xh, fail⟩
    pcases fail with ⟨xa, i, j, u, t, row, istep, itruth, cons, ta, outside⟩
    phave eqN : i = n
    · papply assignment_length_unique[a, p, i, n]
      · pexact row
      · pexact pa
    prw [eqN] at istep
    phave eqM : j = m
    · papply successor_unique[n, j, m]
      · pexact istep
      · pexact next
    prw [eqM] at itruth
    prw [eqM] at ta
    phave eqR : u = r
    · papply formulaExtension_unique[a, m, e, u, r]
      · pexact itruth
      · pexact truth
    prw [eqR] at outside
    pexists x
    pexists t
    pconstructor
    · papply bmem[x]
      pconstructor
      · pexact xh
      · pexact xa
    · pconstructor
      · pexact cons
      · pconstructor
        · pexact ta
        · pexact outside
  · pconstructor
    · pintro a y ah yh definable
      phave chosen : ∃ p, p ∈ h ∧ ∃ m n e r, finiteOrdinal(m) ∧ assignment(a, m, p) ∧
          successor(m, n) ∧ finiteOrdinal(e) ∧ formulaExtension(a, n, e, r) ∧
          ∀ x, x ∈ y ↔ x ∈ a ∧ (∃ s, prependAssignment(p, x, s) ∧ s ∈ r)
      · papply describe[a, y]
        · pexact ah
        · pexact yh
        · pexact definable
      pcases chosen with ⟨p, ph, m, n, e, r, fm, pa, next, fe, hr, ymem⟩
      pexists m
      pexists p
      pexists n
      pexists e
      pexists r
      pconstructor
      · pexact fm
      · pconstructor
        · pexact pa
        · pconstructor
          · pcases pa with ⟨graph, _⟩
            pconstructor
            · pexact graph
            · pintro i x pix
              phave im : i ∈ m
              · papply mem_of_valueAt[p, m, i, x]
                · pexact graph
                · pexact pix
              phave ih : i ∈ h
              · papply finiteIn[i]
                papply finiteOrdinal_of_mem[m, i]
                · pexact fm
                · pexact im
              phave value : ∃ z, z ∈ h ∧ valueAt(p, i, z)
              · papply lookup[p, i]
                · pexact ph
                · pexact ih
                · pexists x
                  pexact pix
              pcases value with ⟨z, zh, piz⟩
              phave eq : x = z
              · papply valueAt_unique[p, m, i, x, z]
                · pexact graph
                · pexact im
                · pexact pix
                · pexact piz
              psubst eq
              pexact zh
          · pconstructor
            · pexact next
            · pconstructor
              · pexact fe
              · pconstructor
                · pexact hr
                · pexact ymem
    · pintro a m p n e r ah fm pa ph next fe hr
      phave phull : p ∈ h
      · papply rowsIn[m, p]
        · pexact fm
        · pexact ph
      phave nh : n ∈ h
      · papply finiteIn[n]
        papply finiteOrdinal_successor[m, n]
        · pexact fm
        · pexact next
      phave eh : e ∈ h
      · papply finiteIn[e]
        pexact fe
      phave result : ∃ u, u ∈ h ∧ formulaExtension(a, n, e, u)
      · papply evaluate[a, n, e]
        · pexact ah
        · pexact nh
        · pexact eh
        · pexists r
          pexact hr
      pcases result with ⟨u, uh, hu⟩
      phave eq : r = u
      · papply formulaExtension_unique[a, n, e, r, u]
        · pexact hr
        · pexact hu
      psubst eq
      papply chooseSection[a, p, u]
      · pexact ah
      · pexact phull
      · pexact uh

/-- Closure under the bundled definition query provides the witnesses for the successor case. -/
fol_theorem condensationSuccessorClosed_of_query : ZF ⊢ ∀ h,
    pairClosed(h) → (∀ n, finiteOrdinal(n) → n ∈ h) → finiteAssignmentClosed(h) →
    (hullWitnessClosed (fun q y => condensationDefinitionQuery(q, y)))(h) →
    condensationSuccessorClosed(h) := by
  pintro h pairHull finiteIn rowsIn closed
  phave witnesses :
      (∀ p i, p ∈ h → i ∈ h → (∃ v, valueAt(p, i, v)) →
        ∃ v, v ∈ h ∧ valueAt(p, i, v)) ∧
      (∀ a y, a ∈ h → y ∈ h → (∃ p, subsetParameter(a, y, p)) →
        ∃ p, p ∈ h ∧ subsetParameter(a, y, p)) ∧
      (∀ a n e, a ∈ h → n ∈ h → e ∈ h → (∃ r, formulaExtension(a, n, e, r)) →
        ∃ r, r ∈ h ∧ formulaExtension(a, n, e, r)) ∧
      (∀ a p r, a ∈ h → p ∈ h → r ∈ h → (∃ y, truthSetSection(a, p, r, y)) →
        ∃ y, y ∈ h ∧ truthSetSection(a, p, r, y)) ∧
      (∀ a e p, a ∈ h → e ∈ h → p ∈ h → (∃ x, skolemCounterexample(a, e, p, x)) →
        ∃ x, x ∈ h ∧ skolemCounterexample(a, e, p, x))
  · papply definition_witnesses_of_query[h]
    · pexact pairHull
    · pexact finiteIn
    · pexact closed
  pcases witnesses with ⟨lookup, describe, evaluate, chooseSection, pick⟩
  papply condensationSuccessorClosed_of_definition_witnesses[h]
  · pexact finiteIn
  · pexact rowsIn
  · pexact lookup
  · pintro a y ah yh definable
    papply describe[a, y]
    · pexact ah
    · pexact yh
    · pcases definable with ⟨m, p, n, e, r, fm, pa, next, fe, hr, ymem⟩
      pexists p
      pexists m
      pexists n
      pexists e
      pexists r
      pconstructor
      · pexact fm
      · pconstructor
        · pexact pa
        · pconstructor
          · pexact next
          · pconstructor
            · pexact fe
            · pconstructor
              · pexact hr
              · pexact ymem
  · pexact evaluate
  · pintro a p r ah ph rh
    papply chooseSection[a, p, r]
    · pexact ah
    · pexact ph
    · pexact rh
    · papply sectionExistence_provable[a, p, r]
  · pexact pick

end ZF

namespace ZFL

open SetTheory

/-- A hull of size at most κ contains x and all members of κ and has the witnesses required
for condensation. -/
fol_theorem exists_condensation_hull : ZFL ⊢ ∀ k x, cardinal(k) → infinite(k) →
    ∃ h, x ∈ h ∧ subset(k, h) ∧ injectsInto(h, k) ∧
      condensationStageClosed(h) ∧ condensationSuccessorClosed(h) := by
  pintro k x ck inf
  phave ambient : ∃ i a, constructibleLevel(i, a) ∧ k ∈ a ∧ x ∈ a
  · papply ZF.common_constructible_level[k, x]
    · pexact all_constructible[k]
    · pexact all_constructible[x]
  pcases ambient with ⟨i, a, level, ka, xa⟩
  phave facts : transitive(a) ∧ ∀ j b, j ∈ i → constructibleLevel(j, b) → subset(b, a)
  · papply ZF.level_transitive_and_contains_earlier[i, a]
    pexact level
  pcases facts with ⟨trans, _⟩
  phave initial : ∃ s, subset(k, s) ∧ k ∈ s ∧ x ∈ s ∧ subset(s, a) ∧ injectsInto(s, k)
  · papply ZFC.exists_small_hull_seed[a, k, x]
    · pexact trans
    · pexact ka
    · pexact xa
    · pexact ck
    · pexact inf
  pcases initial with ⟨s, ks, _, xs, _, size⟩
  phave hull : ∃ h, subset(s, h) ∧ injectsInto(h, k) ∧ pairClosed(h) ∧
      (hullWitnessClosed (fun q y => condensationQuery(q, y)))(h) ∧ finiteAssignmentClosed(h)
  · papply (exists_small_packed_hull (fun q y => condensationQuery(q, y)))[s, k]
    · pexact ck
    · pexact inf
    · pexact size
  pcases hull with ⟨h, contains, small, pairs, answers, rows⟩
  phave kh : subset(k, h)
  · pintro j hj
    papply contains[j]
    papply ks[j]
    pexact hj
  pcases ZF.exists_omega with ⟨w, omegaW⟩
  phave wk : subset(w, k)
  · papply ZF.omega_subset_of_infinite_ordinal[w, k]
    · pexact omegaW
    · pcases ck with ⟨ok, _⟩
      pexact ok
    · pexact inf
  phave finite : ∀ n, finiteOrdinal(n) → n ∈ h
  · pintro n fn
    papply kh[n]
    papply wk[n]
    papply omegaW[n]
    pexact fn
  phave both : (hullWitnessClosed (fun q y => condensationStageQuery(q, y)))(h) ∧
      (hullWitnessClosed (fun q y => condensationDefinitionQuery(q, y)))(h)
  · papply (ZF.hullWitnessClosed_of_combined (fun q y => condensationStageQuery(q, y))
      (fun q y => condensationDefinitionQuery(q, y)))[h]
    · pexact pairs
    · pexact finite
    · pexact answers
  pcases both with ⟨stages, definitions⟩
  pexists h
  pconstructor
  · papply contains[x]
    pexact xs
  · pconstructor
    · pexact kh
    · pconstructor
      · pexact small
      · pconstructor
        · pcases ZF.emptySet with ⟨z, empty⟩
          pcases ZF.successor_exists[z] with ⟨o, succ⟩
          phave fz : finiteOrdinal(z)
          · papply ZF.finiteOrdinal_empty[z]
            pexact empty
          papply stage_closure_of_query[h, z, o]
          · pexact pairs
          · papply finite[z]
            pexact fz
          · papply finite[o]
            papply ZF.finiteOrdinal_successor[z, o]
            · pexact fz
            · pexact succ
          · pexact empty
          · pexact succ
          · pexact stages
        · papply ZF.condensationSuccessorClosed_of_query[h]
          · pexact pairs
          · pexact finite
          · pexact rows
          · pexact definitions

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
    (∀ y, y ∈ m ↔ ∃ x, x ∈ h ∧ valueAt(f, x, y)) →
    ∃ d, constructibleLevel(d, m) ∧ subset(d, m) := by
  pintro h f m stage succ hf range
  pcases stage with ⟨seed, next, previous, levels, ranks, ext⟩
  papply exists_level_of_condensation_hull[h, f, m]
  · pexact hf
  · pexact ext
  · pexact range
  · pexact seed
  · pexact next
  · pintro i j hi oi step
    papply previous[j, i]
    · pexact hi
    · pexact step
  · pexact levels
  · pintro x hx
    phave ranked : ∃ i, i ∈ h ∧ constructibleRank(x, i)
    · papply ranks[x]
      pexact hx
    pcases ranked with ⟨i, hi, rank⟩
    phave occurs : ∃ b, constructibleLevel(i, b) ∧ x ∈ b
    · pcases rank with ⟨occurs, _⟩
      pexact occurs
    pcases occurs with ⟨b, levelB, xb⟩
    phave level : ∃ a, a ∈ h ∧ constructibleLevel(i, a)
    · papply levels[i]
      · pexact hi
      · pcases levelB with ⟨oi, _⟩
        pexact oi
    pcases level with ⟨a, ha, levelA⟩
    phave eq : b = a
    · papply constructibleLevel_unique[i, b, a]
      · pexact levelB
      · pexact levelA
    pexists i
    pexists a
    pconstructor
    · pexact hi
    · pconstructor
      · pexact ha
      · pconstructor
        · pexact rank
        · pconstructor
          · pexact levelA
          · prw [← eq]
            pexact xb
  · pintro a b u v ha hb power au bv
    papply collapseRecursion_definablePowerset[h, f, a, b, u, v]
    · pexact hf
    · pexact ext
    · pexact succ
    · pexact ha
    · pexact hb
    · pexact power
    · pexact au
    · pexact bv

/-- Suppose a hull h embeds into κ and its injective collapse is the constructible level at
the ordinal height of the collapse. Each subset of κ in h is in the level at κ's successor
cardinal if every member of κ is in h. -/
fol_theorem subset_mem_successor_level_of_small_collapse : ZF ⊢ ∀ k s a x h f m i,
    successorCardinal(k, s) → constructibleLevel(s, a) →
    x ∈ h → subset(x, k) → subset(k, h) → injectsInto(h, k) →
    collapseRecursion(h, h, f) →
    (∀ y, y ∈ m ↔ ∃ z, z ∈ h ∧ valueAt(f, z, y)) →
    (∀ y, y ∈ h → ∀ z b, z ∈ h → valueAt(f, y, b) → valueAt(f, z, b) → y = z) →
    constructibleLevel(i, m) → subset(i, m) → x ∈ a := by
  pintro k s a x h f m i next levelS hx xk kh hk collapse range injective levelI im
  phave hm : equinumerous(h, m)
  · papply equinumerous_of_collapse[h, f, m]
    · pexact collapse
    · pexact range
    · pexact injective
  phave mk : injectsInto(m, k)
  · papply injectsInto_trans[m, h, k]
    · papply injectsInto_of_equinumerous[m, h]
      papply equinumerous_symm[h, m]
      pexact hm
    · pexact hk
  phave oi : ordinal(i)
  · pcases levelI with ⟨ord, _⟩
    pexact ord
  pcases next with ⟨ck, cs, ks, _⟩
  phave is : i ∈ s
  · papply ordinal_mem_of_injectsInto_cardinal[i, k, s]
    · pexact oi
    · pexact ck
    · pexact cs
    · pexact ks
    · papply injectsInto_trans[i, m, k]
      · papply injectsInto_of_subset[i, m]
        pexact im
      · pexact mk
  phave tk : transitive(k)
  · pcases ck with ⟨ok, _⟩
    pcases ok with ⟨transitive, _⟩
    pexact transitive
  phave atX : ∃ y, valueAt(f, x, y) ∧ ∀ z, valueAt(f, x, z) → z = y
  · pcases collapse with ⟨_, graph, _, _⟩
    pcases graph with ⟨_, total⟩
    papply total[x]
    pexact hx
  pcases atX with ⟨y, hxy, _⟩
  phave eq : y = x
  · papply collapseRecursion_fixes_subset[h, f, k, x, y]
    · pexact collapse
    · pexact tk
    · pexact kh
    · pexact hx
    · pexact xk
    · pexact hxy
  phave xm : x ∈ m
  · papply range[x]
    pexists x
    pconstructor
    · pexact hx
    · prw [eq] at hxy
      pexact hxy
  phave os : ordinal(s)
  · pcases cs with ⟨ord, _⟩
    pexact ord
  phave levelBounds : transitive(a) ∧
      ∀ j b, j ∈ s → constructibleLevel(j, b) → ∀ y, y ∈ b → y ∈ a
  · phave atS : ∀ b, constructibleLevel(s, b) → transitive(b) ∧
        ∀ j c, j ∈ s → constructibleLevel(j, c) → ∀ y, y ∈ c → y ∈ b
    · papply constructibleLevel_transitive_mono[s]
      pexact os
    · papply atS[a]
      pexact levelS
  pcases levelBounds with ⟨_, mono⟩
  phave inclusion : ∀ y, y ∈ m → y ∈ a
  · papply mono[i, m]
    · pexact is
    · pexact levelI
  papply inclusion[x]
  pexact xm

end ZF

end FOL

end
