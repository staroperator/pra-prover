module

public import PRAProver.Library.FOL.SetTheory.RelativeConsistency.Constructible.Replacement
public import PRAProver.Library.FOL.SetTheory.RelativeConsistency.Constructible.Separation
public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.Absoluteness.Definability
public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.Absoluteness.Hierarchy
meta import PRAProver.Library.Tactic.Witness.Scoped

/-!
# Relative consistency of ZF + V = L over ZF

This module assembles the inner-model interpretation of `ZFL` (`ZF + V = L`) in `ZF` within the
PRA language and proves `Con(ZF) → Con(ZF + V = L)`.

First, Levy reflection, coded row sections, class adequacy, and parameter packing combine into a
uniform numerical function `ZF.relativizeSeparationProof` producing `ZF` proofs for every guarded
`L`-relativized Separation instance. Next, pairing and union closure, power set, and infinity in
`L` supply the seven single-sentence `ZF` axioms in `L`, while Collection and Separation in `L`
prove every guarded `L`-relativized Replacement instance. Together these translate arbitrary `ZF`
theorems into `L` (`ZF.provable_in_L` and `ZF.relativize_of_provable`). Applying this translator to
the closed `ZF` theorems for level existence, truth-set evaluation, and section existence proves
`internalLevelExistence` and `internalLevelCorrect`, and hierarchy absoluteness deduces `(V = L)^L`
in `ZF`. Finally, adjoining `(V = L)^L` extends the theorem translator to all derivations in `ZFL`
and establishes `ZFL.consistent_of_ZF`.

- `ZF.relativizeSeparationProof_correct` and `ZF.relativize_separation` prove every guarded
  `L`-relativized Separation instance in `ZF`.
- `ZF.exists_translateSingleAxiom_in_L` and `ZF.relativize_replacement` prove the single-sentence
  `ZF` axioms and every guarded Replacement instance in `L`.
- `ZF.provable_in_L` and `ZF.relativize_of_provable` translate arbitrary `ZF` derivations into `L`.
- `ZF.internalLevelExistence_provable`, `ZF.internalLevelCorrect_provable`, and
  `ZF.relativize_vEqualsL` prove `(V = L)^L` in `ZF` by hierarchy absoluteness.
- `ZFL.relativize_of_provable` and `ZFL.consistent_of_ZF` translate `ZFL` sentences into `ZF` and
  conclude that `ZF + V = L` is consistent relative to `ZF`.
-/

@[expose] public section

set_option pra.maxDepth 4096

pra

/-! ## Open relativization to L -/

namespace FOL

open SetTheory

/-- The `L`-relativization of a formula guarded by `L`-membership premises for its free variables.
For a closed sentence, the guard prefix is empty. -/
def ZFL.openInL : Nat → Nat := fun A =>
  guardedFormula (L (Term.var language 0)) A

theorem ZFL.openInL_of_closed : ∀ A, Formula.Closed language A →
    ZFL.openInL A = relativize (L (Term.var language 0)) A := by
  intro A closed
  have n : Formula.bound language A = 0 := closed
  rw [ZFL.openInL, guardedFormula, n, guarded_zero]

/-- A ZF proof of an unguarded relativization lifts under the free-variable `L`-guards. -/
theorem ZFL.openInL_of_provable_relativize : ∀ A,
    Provable language ZF.isAxiom (relativize (L (Term.var language 0)) A) →
    Provable language ZF.isAxiom (ZFL.openInL A) := by
  rintro A (p, proof)
  let C := L (Term.var language 0)
  let n := Formula.bound language A
  exact (guardOpenLift C n (relativize C A) p,
    guardOpenLift_correct ZF.isAxiom C n (relativize C A) p proof)

end FOL

/-! ## Uniform Levy reflection and Separation in L -/

namespace FOL.SetTheory.Reflection

open Formula

def levelRule (w p q : Nat) : Nat := imp (reflectsPacked w p q) (reflectingLevels p q)

theorem levelRule_provable : ∀ w p q, Provable language ZF.isAxiom (levelRule w p q) := by
  intro w p q
  have rule : Provable language ZF.isAxiom
      (levelRule (underTwo 0 w) (underOne 0 p) (underTwo 0 q)) :=
    ZF.exists_level_of_reflectsPacked w p q
  rw [underTwo_zero w, underOne_zero p, underTwo_zero q] at rule
  exact rule

extract_scoped_witness levelRule_provable

def reflectingLevelsProof (implicationProof : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (universalProof levelProof : Nat → Nat → Nat → Nat) : Nat → Nat := fun A =>
  let atomProof := fun p => ZF.reflectsPacked_atom.witness falsum p;
  let d := formulaDescription A;
  Proof.mp (reflectingLevels (inL d) (atLevel d)) (levelProof (query d) (inL d) (atLevel d))
    (unpairRight (reflectFormula atomProof implicationProof universalProof A))

theorem reflectingLevelsProof_correct (implicationProof : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (universalProof levelProof : Nat → Nat → Nat → Nat) :
    (∀ w v p r q s, IsProofOf language ZF.isAxiom (impRule w v p r q s)
      (implicationProof w v p r q s)) →
    (∀ w p q, IsProofOf language ZF.isAxiom (allRule w p q) (universalProof w p q)) →
    (∀ w p q, IsProofOf language ZF.isAxiom (levelRule w p q) (levelProof w p q)) →
    ∀ A, IsProofOf language ZF.isAxiom
      (reflectingLevels (inL (formulaDescription A)) (atLevel (formulaDescription A)))
      (reflectingLevelsProof implicationProof universalProof levelProof A) := by
  intro implications universals levels A
  let d := formulaDescription A
  let atomProof := fun p => ZF.reflectsPacked_atom.witness falsum p
  let run := reflectFormula atomProof implicationProof universalProof
  have atoms : ∀ p, Valid (atom atomProof p) := fun p =>
    atom_valid atomProof p (ZF.reflectsPacked_atom.witness_correct falsum p)
  have checked : IsProofOf language ZF.isAxiom (claim (unpairLeft (run A))) (unpairRight (run A)) :=
    reflectFormula_valid atomProof implicationProof universalProof atoms
      (implication_valid implicationProof implications)
      (universal_valid universalProof universals) A
  have premise := eq_subst (fun x => IsProofOf language ZF.isAxiom (claim x) (unpairRight (run A)))
    (reflectFormula_description atomProof implicationProof universalProof A) checked
  have rule := levels (query d) (inL d) (atLevel d)
  exact IsProofOf.mp language ZF.isAxiom (claim d) (reflectingLevels (inL d) (atLevel d))
    (levelProof (query d) (inL d) (atLevel d)) (unpairRight (run A)) rule premise

end FOL.SetTheory.Reflection

namespace FOL

open SetTheory Formula SetTheory.Reflection

/-- Construct the ZF proof of the guarded `L`-relativized Separation instance for predicate `p`
from the reflection, coded-section, class-adequacy, and tuple-packing rule witnesses. -/
def ZF.relativizeSeparationProof
    (implications : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (packing sectionRule : Nat → Nat → Nat → Nat → Nat)
    (impProof : Nat → Nat → Nat → Nat → Nat)
    (universals levels testRule : Nat → Nat → Nat → Nat)
    (packRule eqProof memProof allProof : Nat → Nat → Nat)
    (rule rows tail : Nat → Nat)
    (base head zeroProof : Nat) : Nat → Nat := fun p =>
  let rec := classAdequacyRec zeroProof eqProof memProof impProof allProof;
  let prepend := prependGuardProof tail head;
  let reflect := reflectingLevelsProof implications universals levels;
  let test := fun q =>
    let n := S (bound language (ZF.separation.formula q));
    let a := conj (ZF.separation.member 0 1) q;
    testRule q (prepend n) (unpairRight (rec a));
  let packed := fun k => sectionPackingProof tail packRule head base k;
  let sections := ZF.separation.guardedSectionProof packing sectionRule reflect rows test packed;
  ZF.separation.proofOfSection rule sections p

theorem ZF.relativizeSeparationProof_correct
    (implications : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (packing sectionRule : Nat → Nat → Nat → Nat → Nat)
    (impProof : Nat → Nat → Nat → Nat → Nat)
    (universals levels testRule : Nat → Nat → Nat → Nat)
    (packRule eqProof memProof allProof : Nat → Nat → Nat)
    (rule rows tail : Nat → Nat) : ∀ base head zeroProof,
    (∀ w v p r q s, IsProofOf language ZF.isAxiom (impRule w v p r q s)
      (implications w v p r q s)) →
    (∀ w p q, IsProofOf language ZF.isAxiom (allRule w p q) (universals w p q)) →
    (∀ w p q, IsProofOf language ZF.isAxiom (levelRule w p q) (levels w p q)) →
    (∀ G H D P, IsProofOf language ZF.isAxiom (imp (sectionTest G H D P)
      (imp (sectionPacking G) (sectionParameterWitness H D P))) (packing G H D P)) →
    (∀ H D Q P, IsProofOf language ZF.isAxiom (imp (reflectingLevels H Q)
      (imp (sectionRowsTarget Q P D) (imp (sectionParameterWitness H D P) (separationSection P))))
      (sectionRule H D Q P)) →
    (∀ q, IsProofOf language ZF.isAxiom (imp (separationSection q) (separationInL q)) (rule q)) →
    (∀ p, let n := bound language (ZF.separation.formula p);
      let d := formulaDescription (conj (ZF.separation.member 0 1) p);
      IsProofOf language ZF.isAxiom (sectionRowsTarget (atLevel d)
        (relativize (L (Term.var language 0)) p) (ex (packedCoordinate n))) (rows p)) →
    (∀ p prepend adequacy,
      IsProofOf language ZF.isAxiom
        (imp (prependGuard (S (bound language (ZF.separation.formula p))))
          (prependConclusion (S (bound language (ZF.separation.formula p))))) prepend →
      IsProofOf language ZF.isAxiom (classAdequacy (conj (ZF.separation.member 0 1) p)) adequacy →
      IsProofOf language ZF.isAxiom (sectionTestFormula p) (testRule p prepend adequacy)) →
    IsProofOf language ZF.isAxiom (tuplePacking 0) base →
    IsProofOf language ZF.isAxiom
      (imp prependPair (coordinateValue 0 (Term.var language 0) (Term.var language 1))) head →
    (∀ i, IsProofOf language ZF.isAxiom (prependCoordinateRule i) (tail i)) →
    (∀ P Q, IsProofOf language ZF.isAxiom (packTupleRule P Q) (packRule P Q)) →
    IsProofOf language ZF.isAxiom (classAdequacy falsum) zeroProof →
    (∀ i j, IsProofOf language ZF.isAxiom (classAdequacy (equal language
      (Term.var language i) (Term.var language j))) (eqProof i j)) →
    (∀ i j, IsProofOf language ZF.isAxiom (classAdequacy (ZF.separation.member i j))
      (memProof i j)) →
    (∀ A B p, IsProofOf language ZF.isAxiom (classAdequacy A) p →
      ∀ q, IsProofOf language ZF.isAxiom (classAdequacy B) q →
      IsProofOf language ZF.isAxiom (classAdequacy (imp A B)) (impProof A B p q)) →
    (∀ A p, IsProofOf language ZF.isAxiom (classAdequacy A) p →
      IsProofOf language ZF.isAxiom (classAdequacy (all A)) (allProof A p)) →
    ∀ p, IsProofOf language ZF.isAxiom (ZFL.openInL (ZF.separation.formula p))
      (ZF.relativizeSeparationProof implications packing sectionRule impProof universals levels
        testRule packRule eqProof memProof allProof rule rows tail base head zeroProof p) := by
  intro base head zeroProof impCorrect allCorrect levelCorrect packCorrect sectionCorrect
    rules rowProofs testCorrect baseCorrect headCorrect tailCorrect packRuleCorrect
    hz he hm hi ha
  let rec := classAdequacyRec zeroProof eqProof memProof impProof allProof
  have classImp : ∀ A B p q, IsProofOf language ZF.isAxiom (classAdequacy A) p →
      IsProofOf language ZF.isAxiom (classAdequacy B) q →
      IsProofOf language ZF.isAxiom (classAdequacy (imp A B)) (impProof A B p q) := by
    intro A B p q hp hq
    exact hi A B p hp q hq
  have adequate := classAdequacyRec_correct zeroProof eqProof memProof impProof allProof
    hz he hm classImp ha
  let prepend := prependGuardProof tail head
  have prepended := prependGuardProof_correct tail head headCorrect tailCorrect
  let n := fun q => S (bound language (ZF.separation.formula q))
  let a := fun q => conj (ZF.separation.member 0 1) q
  let test := fun q => testRule q (prepend (n q)) (unpairRight (rec (a q)))
  have tests : ∀ q, IsProofOf language ZF.isAxiom (sectionTestFormula q) (test q) := by
    intro q
    exact testCorrect q (prepend (n q)) (unpairRight (rec (a q))) (prepended (n q)) (adequate (a q))
  let packed := fun k => sectionPackingProof tail packRule head base k
  have tupleProofs := sectionPackingProof_correct tail packRule head base headCorrect baseCorrect
    tailCorrect packRuleCorrect
  let reflect := reflectingLevelsProof implications universals levels
  have reflected := reflectingLevelsProof_correct implications universals levels
    impCorrect allCorrect levelCorrect
  let sections := ZF.separation.guardedSectionProof packing sectionRule reflect rows test packed
  have checkedSections := ZF.separation.guardedSectionProof_correct packing sectionRule reflect
    rows test packed packCorrect sectionCorrect reflected rowProofs tests tupleProofs
  exact ZF.separation.proofOfSection_correct rule sections rules checkedSections

/-- ZF proves every guarded `L`-relativized instance of the Separation schema. -/
theorem ZF.relativize_separation : ∀ p,
    Provable language ZF.isAxiom (ZFL.openInL (ZF.separation.formula p)) := by
  obtain_witness
    implications, impCorrect from impRule_provable
    universals, allCorrect from allRule_provable
    levels, levelCorrect from levelRule_provable
    packing, packCorrect from ZF.sectionPacking_rule
    sectionRule, sectionCorrect from ZF.reflectingSection_rule
    rule, rules from ZF.separation.sectionImplication_provable
    rows, rowProofs from ZF.separation.rowSection_provable
    testRule, testCorrect from sectionTestProof_provable
    base, baseCorrect from ZF.packTuple_empty
    head, headCorrect from ZF.coordinateValue_zero_under_pair
    tail, tailCorrect from prependCoordinate_provable
    packRule, packRuleCorrect from packTupleRule_provable
    zeroProof, hz from classAdequacy_falsum
    eqProof, he from classAdequacy_equal
    memProof, hm from classAdequacy_mem
    impProof, hi from classAdequacy_imp
    allProof, ha from classAdequacy_all_provable
  intro p
  exact (ZF.relativizeSeparationProof implications packing sectionRule impProof universals levels
      testRule packRule eqProof memProof allProof rule rows tail base head zeroProof p,
    ZF.relativizeSeparationProof_correct implications packing sectionRule impProof universals levels
      testRule packRule eqProof memProof allProof rule rows tail base head zeroProof
      impCorrect allCorrect levelCorrect packCorrect sectionCorrect rules rowProofs testCorrect
      baseCorrect headCorrect tailCorrect packRuleCorrect hz he hm hi ha p)

end FOL

/-! ## Single-sentence axioms, Replacement, and ZF derivations in L -/

namespace FOL

open SetTheory Formula SetTheory.Reflection

/-- ZF proves every single-sentence ZF axiom relativized to L. -/
theorem ZF.exists_translateSingleAxiom_in_L :
    ∃ ext emp pair union power inf found,
      ∀ A, ZF.isSingleAxiom A = 1 → IsProofOf language ZF.isAxiom (ZFL.openInL A)
        (ZF.translateSingleAxiom ext emp pair union power inf found A) := by
  have he := ZFL.openInL_of_provable_relativize ZF.extensionality.formula
    ZF.relativize_extensionality
  have hm := ZFL.openInL_of_provable_relativize ZF.emptySet.formula ZF.relativize_emptySet
  have hp := ZFL.openInL_of_provable_relativize ZF.pairing.formula
    (ZF.relativize_pairing_of_closed ZF.pairingClosedInL)
  have hu := ZFL.openInL_of_provable_relativize ZF.unionSet.formula
    (ZF.relativize_unionSet_of_closed ZF.unionClosedInL)
  have hw := ZFL.openInL_of_provable_relativize ZF.powerSet.formula ZF.relativize_powerSet
  have hi := ZFL.openInL_of_provable_relativize ZF.infinity.formula ZF.relativize_infinity
  have hf := ZFL.openInL_of_provable_relativize ZF.foundation.formula ZF.relativize_foundation
  exact ZF.exists_translateSingleAxiom ZFL.openInL he hm hp hu hw hi hf

/-- ZF proves every guarded `L`-relativized instance of the Replacement schema. -/
theorem ZF.relativize_replacement : ∀ p,
    Provable language ZF.isAxiom (ZFL.openInL (ZF.replacement.formula p)) := by
  obtain_witness
    implications, impCorrect from impRule_provable
    universals, allCorrect from allRule_provable
    levels, levelCorrect from levelRule_provable
    packing, packCorrect from ZF.sectionPacking_rule
    sectionRule, sectionCorrect from ZF.reflectingSection_rule
    rule, rules from ZF.separation.sectionImplication_provable
    rows, rowProofs from ZF.separation.rowSection_provable
    testRule, testCorrect from sectionTestProof_provable
    base, baseCorrect from ZF.packTuple_empty
    head, headCorrect from ZF.coordinateValue_zero_under_pair
    tail, tailCorrect from prependCoordinate_provable
    packRule, packRuleCorrect from packTupleRule_provable
    zeroProof, hz from classAdequacy_falsum
    eqProof, he from classAdequacy_equal
    memProof, hm from classAdequacy_mem
    impProof, hi from classAdequacy_imp
    allProof, ha from classAdequacy_all_provable
  let sep := ZF.relativizeSeparationProof implications packing sectionRule impProof universals
    levels testRule packRule eqProof memProof allProof rule rows tail base head zeroProof
  have separation := ZF.relativizeSeparationProof_correct implications packing sectionRule impProof
    universals levels testRule packRule eqProof memProof allProof rule rows tail base head zeroProof
    impCorrect allCorrect levelCorrect packCorrect sectionCorrect rules rowProofs testCorrect
    baseCorrect headCorrect tailCorrect packRuleCorrect hz he hm hi ha
  rcases ZF.constructible_inhabited with (inhabited, hInhabited)
  rcases ZF.constructibleRangeBounds_provable with (bounds, hBounds)
  intro p
  exact (ZF.replacement.proofOfSeparation sep inhabited bounds p,
    ZF.replacement.proofOfSeparation_correct sep inhabited bounds hInhabited hBounds separation p)

/-- Translate a ZF derivation into L from uniform Separation proofs in L. -/
theorem ZF.provable_in_L_of_separation (sep : Nat → Nat) :
    (∀ p, IsProofOf language ZF.isAxiom (ZFL.openInL (ZF.separation.formula p)) (sep p)) →
    ∀ A, Provable language ZF.isAxiom A → Provable language ZF.isAxiom (ZFL.openInL A) := by
  rintro separation A (p, hp)
  let C := L (Term.var language 0)
  rcases ZF.constructible_inhabited with (inhabited, hi)
  rcases ZF.constructibleRangeBounds_provable with (bounds, hb)
  let rep := ZF.replacement.proofOfSeparation sep inhabited bounds
  have replacement := ZF.replacement.proofOfSeparation_correct sep inhabited bounds hi hb separation
  rcases ZF.exists_translateSingleAxiom_in_L with (ext, emp, pair, union, power, inf, found, hf)
  let single := ZF.translateSingleAxiom ext emp pair union power inf found
  exact (ZF.relativizeProof ZF.isAxiom single sep rep C inhabited p,
    ZF.relativizeProof_correct ZF.isAxiom single sep rep C inhabited bound_L hi hf
      separation replacement A p hp)

/-- Every ZF derivation translates into a ZF derivation of its guarded `L`-relativization. -/
theorem ZF.provable_in_L : ∀ A,
    Provable language ZF.isAxiom A → Provable language ZF.isAxiom (ZFL.openInL A) := by
  obtain_witness
    implications, impCorrect from impRule_provable
    universals, allCorrect from allRule_provable
    levels, levelCorrect from levelRule_provable
    packing, packCorrect from ZF.sectionPacking_rule
    sectionRule, sectionCorrect from ZF.reflectingSection_rule
    rule, rules from ZF.separation.sectionImplication_provable
    rows, rowProofs from ZF.separation.rowSection_provable
    testRule, testCorrect from sectionTestProof_provable
    base, baseCorrect from ZF.packTuple_empty
    head, headCorrect from ZF.coordinateValue_zero_under_pair
    tail, tailCorrect from prependCoordinate_provable
    packRule, packRuleCorrect from packTupleRule_provable
    zeroProof, hz from classAdequacy_falsum
    eqProof, he from classAdequacy_equal
    memProof, hm from classAdequacy_mem
    impProof, hi from classAdequacy_imp
    allProof, ha from classAdequacy_all_provable
  exact ZF.provable_in_L_of_separation
    (ZF.relativizeSeparationProof implications packing sectionRule impProof universals levels
      testRule packRule eqProof memProof allProof rule rows tail base head zeroProof)
    (ZF.relativizeSeparationProof_correct implications packing sectionRule impProof universals
      levels testRule packRule eqProof memProof allProof rule rows tail base head zeroProof
      impCorrect allCorrect levelCorrect packCorrect sectionCorrect rules rowProofs testCorrect
      baseCorrect headCorrect tailCorrect packRuleCorrect hz he hm hi ha)

/-- Every closed sentence provable in ZF has its `L`-relativization provable in ZF. -/
theorem ZF.relativize_of_provable : ∀ A, Closed language A →
    Provable language ZF.isAxiom A →
    Provable language ZF.isAxiom (relativize (L (Term.var language 0)) A) := by
  intro A closed proof
  exact eq_subst (fun B => Provable language ZF.isAxiom B) (ZFL.openInL_of_closed A closed)
    (ZF.provable_in_L A proof)

theorem ZF.relativize_of_provable_eq : ∀ A B, Closed language A →
    relativize (L (Term.var language 0)) A = B →
    Provable language ZF.isAxiom A → Provable language ZF.isAxiom B := by
  intro A B closed code proof
  exact eq_subst (fun q => Provable language ZF.isAxiom q) code
    (ZF.relativize_of_provable A closed proof)

end FOL

/-! ## Hierarchy absoluteness and (V = L)^L in ZF -/

namespace FOL

open SetTheory Formula

/-- ZF proves that every constructible ordinal has an internal constructible level in L. -/
theorem ZF.internalLevelExistence_provable :
    Provable language ZF.isAxiom (internalLevelExistence constructibleLevelInL) :=
  ZF.relativize_of_provable_eq levelExistence (internalLevelExistence constructibleLevelInL)
    closed_levelExistence relativize_levelExistence ZF.levelExistence_provable

/-- ZF proves that internal constructible levels satisfy the ambient level equations. -/
theorem ZF.internalLevelCorrect_provable :
    Provable language ZF.isAxiom (internalLevelCorrect constructibleLevelInL) := by
  let T := ZF.isAxiom
  have operations := ZF.relativize_of_provable_eq evaluationOperations evaluationOperationsInL
    closed_evaluationOperations evaluationOperations_terms ZF.evaluationOperations_provable
  have sections := ZF.relativize_of_provable_eq sectionExistence sectionExistenceInL
    closed_sectionExistence sectionExistence_terms ZF.sectionExistence_provable
  have evaluated := Provable.mp language T evaluationOperationsInL evaluationCorrectInL
    ZF.evaluationCorrect_of_operations operations
  have powers := Provable.mp language T evaluationCorrectInL definablePowersetCorrectInL
    (Provable.mp language T sectionExistenceInL
      (imp evaluationCorrectInL definablePowersetCorrectInL)
      ZF.definablePowerset_correct_in_L_of_sections_and_evaluation sections) evaluated
  have levels := Provable.mp language T definablePowersetCorrectInL hierarchyLevelCorrectInL
    ZF.hierarchyLevelCorrect_of_definablePowersetCorrect powers
  exact eq_subst (fun A => Provable language T A) (eq_symm internalLevelCorrect_eq) levels

theorem ZF.internalLevel_rule : ∀ P, Provable language ZF.isAxiom
    (imp (internalLevelExistence P) (imp (internalLevelCorrect P) (levelAgreement P))) := by
  intro P
  let result := fun q => imp (internalLevelExistence q)
    (imp (internalLevelCorrect q) (levelAgreement q))
  have rule : Provable language ZF.isAxiom
      (result (subst ZF.separation.identitySubst language P)) :=
    ZF.levelAgreement_of_internal_levels P
  exact eq_subst (fun q => Provable language ZF.isAxiom (result q))
    (ZF.separation.subst_identitySubst P) rule

/-- ZF proves that every ambient constructible level is also an internal constructible level. -/
theorem ZF.constructibleLevelAgreement_provable :
    Provable language ZF.isAxiom constructibleLevelAgreement := by
  let P := constructibleLevelInL
  let E := internalLevelExistence P
  let U := internalLevelCorrect P
  let D := levelAgreement P
  exact Provable.mp language ZF.isAxiom U D
    (Provable.mp language ZF.isAxiom E (imp U D)
      (ZF.internalLevel_rule P) ZF.internalLevelExistence_provable)
    ZF.internalLevelCorrect_provable

/-- ZF proves the axiom of constructibility `V = L` relativized to `L`. -/
theorem ZF.relativize_vEqualsL :
    Provable language ZF.isAxiom (relativize (L (Term.var language 0)) vEqualsL) :=
  ZF.relativize_vEqualsL_of_level_agreement ZF.constructibleLevelAgreement_provable

end FOL

/-! ## Translating ZFL derivations and relative consistency -/

namespace FOL.ZFL

open SetTheory

theorem isAxiom_eq : ∀ A, isAxiom A = bor (ZF.isAxiom A) (bor (constructibility.isAxiom A) 0) :=
  fun A => rfl

theorem axiom_cases : ∀ A, isAxiom A = 1 → ZF.isAxiom A = 1 ∨ A = vEqualsL := by
  intro A h
  rw [isAxiom_eq A] at h
  rcases and_left (bor_eq_one_of_bool (ZF.isAxiom A) (bor (constructibility.isAxiom A) 0)
    (ZF.isAxiom_bool A) (bor_bool (constructibility.isAxiom A) 0)) h with parent | extra
  · left
    exact parent
  · right
    have recognize : constructibility.isAxiom A = eqb A vEqualsL := rfl
    rw [recognize] at extra
    rcases and_left (bor_eq_one_of_bool (eqb A vEqualsL) 0
      (eqb_bool A vEqualsL) (or_left rfl)) extra with he | impossible
    · exact and_left (eqb_eq_one A vEqualsL) he
    · exact false_elim (zero_ne_succ 0 impossible)

/-- Extend a translation of ZF axioms with the proof of the translated sentence `V = L`. -/
def extendAxiom (zf : Nat → Nat) : Nat → Nat → Nat := fun vl A =>
  ite (ZF.isAxiom A) (zf A) vl

theorem extendAxiom_correct (view zf : Nat → Nat) : ∀ vl,
    (∀ A, ZF.isAxiom A = 1 → IsProofOf language ZF.isAxiom (view A) (zf A)) →
    IsProofOf language ZF.isAxiom (view vEqualsL) vl →
    ∀ A, isAxiom A = 1 → IsProofOf language ZF.isAxiom (view A) (extendAxiom zf vl A) := by
  intro vl parentProof hv A h
  rw [extendAxiom]
  by_cases parent : ZF.isAxiom A = 0
  · rcases axiom_cases A h with z | extra
    · exact false_elim (zero_ne_succ 0 (eq_trans (eq_symm parent) z))
    · rw [parent, ite_zero]
      exact eq_subst (fun B => IsProofOf language ZF.isAxiom (view B) vl) (eq_symm extra) hv
  · rw [ite_of_ne_zero _ _ _ parent]
    exact parentProof A (and_right (bool_eq_one (ZF.isAxiom A) (ZF.isAxiom_bool A)) parent)

/-- Translate a closed ZFL derivation into a ZF derivation of its `L`-relativization using a
translation of the parent ZF axioms and a proof code for `(V = L)^L`. -/
theorem translate_correct_of_ZF (zf : Nat → Nat) : ∀ inhabited vl,
    IsProofOf language ZF.isAxiom (Formula.ex (L (Term.var language 0))) inhabited →
    (∀ A, ZF.isAxiom A = 1 → IsProofOf language ZF.isAxiom (openInL A) (zf A)) →
    IsProofOf language ZF.isAxiom (openInL vEqualsL) vl →
    ∀ A p, Formula.Closed language A → IsProofOf language isAxiom A p →
      IsProofOf language ZF.isAxiom (relativize (L (Term.var language 0)) A)
        (translateProof ZF.isAxiom (extendAxiom zf vl)
          (L (Term.var language 0)) inhabited p) := by
  intro inhabited vl hi parent hv A p closed hp
  have checked := translateProof_correct isAxiom ZF.isAxiom (extendAxiom zf vl)
    (L (Term.var language 0)) inhabited bound_L hi (extendAxiom_correct openInL zf vl
      parent hv) A p hp
  exact eq_subst
    (fun B => IsProofOf language ZF.isAxiom B
      (translateProof ZF.isAxiom (extendAxiom zf vl) (L (Term.var language 0)) inhabited p))
    (openInL_of_closed A closed) checked

/-- Translate closed ZFL sentences into ZF from uniform Separation proofs in L. -/
theorem relativize_of_provable_of_separation (sep : Nat → Nat) :
    (∀ p, IsProofOf language ZF.isAxiom (openInL (ZF.separation.formula p)) (sep p)) →
    ∀ A, Formula.Closed language A → Provable language isAxiom A →
      Provable language ZF.isAxiom (relativize (L (Term.var language 0)) A) := by
  intro separation
  rcases ZF.constructible_inhabited with (inhabited, hi)
  rcases ZF.constructibleRangeBounds_provable with (bounds, hb)
  rcases ZF.exists_translateSingleAxiom_in_L with (ext, emp, pair, union, power, inf, found, hf)
  rcases ZF.relativize_vEqualsL with (vl, hvl)
  let C := L (Term.var language 0)
  let single := ZF.translateSingleAxiom ext emp pair union power inf found
  let rep := ZF.replacement.proofOfSeparation sep inhabited bounds
  have replacement := ZF.replacement.proofOfSeparation_correct sep inhabited bounds hi hb separation
  let zf := ZF.relativizeAxiom ZF.isAxiom single sep rep C
  have parent := ZF.relativizeAxiom_correct ZF.isAxiom single sep rep C bound_L hf
    separation replacement
  rw [← openInL_of_closed vEqualsL closed_vEqualsL] at hvl
  rintro A closed (p, hp)
  exact (translateProof ZF.isAxiom (extendAxiom zf vl) C inhabited p,
    translate_correct_of_ZF zf inhabited vl hi parent hvl A p closed hp)

/-- Every closed sentence provable in `ZF + V = L` has its `L`-relativization provable in `ZF`. -/
theorem relativize_of_provable : ∀ A, Formula.Closed language A →
    Provable language isAxiom A →
    Provable language ZF.isAxiom (relativize (L (Term.var language 0)) A) := by
  obtain_witness
    implications, impCorrect from SetTheory.Reflection.impRule_provable
    universals, allCorrect from SetTheory.Reflection.allRule_provable
    levels, levelCorrect from SetTheory.Reflection.levelRule_provable
    packing, packCorrect from ZF.sectionPacking_rule
    sectionRule, sectionCorrect from ZF.reflectingSection_rule
    rule, rules from ZF.separation.sectionImplication_provable
    rows, rowProofs from ZF.separation.rowSection_provable
    testRule, testCorrect from SetTheory.Reflection.sectionTestProof_provable
    base, baseCorrect from ZF.packTuple_empty
    head, headCorrect from ZF.coordinateValue_zero_under_pair
    tail, tailCorrect from SetTheory.Reflection.prependCoordinate_provable
    packRule, packRuleCorrect from SetTheory.Reflection.packTupleRule_provable
    zeroProof, hz from SetTheory.Reflection.classAdequacy_falsum
    eqProof, he from SetTheory.Reflection.classAdequacy_equal
    memProof, hm from SetTheory.Reflection.classAdequacy_mem
    impProof, hi from SetTheory.Reflection.classAdequacy_imp
    allProof, ha from SetTheory.Reflection.classAdequacy_all_provable
  exact relativize_of_provable_of_separation
    (ZF.relativizeSeparationProof implications packing sectionRule impProof universals levels
      testRule packRule eqProof memProof allProof rule rows tail base head zeroProof)
    (ZF.relativizeSeparationProof_correct implications packing sectionRule impProof universals
      levels testRule packRule eqProof memProof allProof rule rows tail base head zeroProof
      impCorrect allCorrect levelCorrect packCorrect sectionCorrect rules rowProofs testCorrect
      baseCorrect headCorrect tailCorrect packRuleCorrect hz he hm hi ha)

/-- The consistency of ZF implies the consistency of ZF + V = L. -/
theorem consistent_of_ZF :
    Consistent language ZF.isAxiom → Consistent language isAxiom := by
  intro consistent contradiction
  have falseInL := relativize_of_provable Formula.falsum (Formula.bound_falsum language)
    contradiction
  rw [relativize_falsum (L (Term.var language 0))] at falseInL
  exact consistent falseInL

end FOL.ZFL

end
