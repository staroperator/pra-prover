module

public import PRAProver.Library.Computability.Derive.Computability
public import PRAProver.Library.FOL.Common.Proof

/-!
# Shared programs for first-order proof checkers

The derivations here produce numerical programs, computation trees, and correctness proofs for the
syntax and proof functions shared by first-order proof checkers.

- `FOL.isLogicalAxiomOf` tests whether a witness produces a given formula code as an instance of a
  logical axiom schema.
- `FOL.Formula.successorInstance` computes the successor substitution used in induction axioms.
- `FOL.Formula.isQuantifierFree` tests whether a formula contains no quantifiers.
- `FOL.Proof.rule`, `FOL.Proof.conclusion`, and `FOL.Proof.premises` extract the fields of an
  encoded proof tree node.
- `FOL.isProof.code L e` builds the program code of a unary proof checker for language code `L` and
  axiom test program `e`.
- `FOL.isProof.computedBy` produces verified computation trees for `FOL.isProof`.
-/

namespace FOL

pra

derive_primrec Language.make Language.constants Language.functions Language.relations
  Language.constantFamilyCount Language.functionFamilies Language.relationFamilies
  Language.functionCount Language.relationCount Language.functionFamilyCount
  Language.relationFamilyCount Language.functionArity Language.functionFamilyArity
  Language.functionFamilyMember Language.relationFamilyMember Language.functionSymbolArity
  Language.relationSymbolArity

derive_primrec Term.const Term.var Term.app Term.head Term.arg Term.rec Term.subst
  Term.shift Term.instantiateAt

derive_primrec Formula.falsum Formula.verum Formula.equal Formula.rel Formula.imp Formula.conj
  Formula.disj Formula.all Formula.ex Formula.neg Formula.head Formula.arg Formula.relationIndex
  Formula.equalPremises Formula.recWithDepthStep
  Formula.recWithDepth Formula.rec Formula.isQuantifierFree
  Formula.substWithDepth Formula.instantiateAt Formula.instantiate Formula.shift
  Formula.successorInstance

derive_primrec consSubst shiftSubst liftSubst Formula.subst

derive_primrec LogicalAxiom.verum LogicalAxiom.implication LogicalAxiom.implicationDistribution
  LogicalAxiom.contraposition LogicalAxiom.conjunctionIntro LogicalAxiom.conjunctionLeft
  LogicalAxiom.conjunctionRight LogicalAxiom.disjunctionLeft LogicalAxiom.disjunctionRight
  LogicalAxiom.disjunctionElim
  LogicalAxiom.instantiation LogicalAxiom.quantifierImplication LogicalAxiom.existentialIntro
  LogicalAxiom.existentialElim LogicalAxiom.reflexivity
  LogicalAxiom.symmetry LogicalAxiom.transitivity LogicalAxiom.functionCongruence
  LogicalAxiom.relationCongruence

derive_primrec isLogicalAxiomOf

derive_primrec Proof.axiom Proof.mp Proof.rule Proof.conclusion Proof.premises Proof.rec isProof

end

end FOL
