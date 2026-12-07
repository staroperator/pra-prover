module

public import PRAProver.Library.FOL.SetTheory.Defs.Choice
public import PRAProver.Library.FOL.SetTheory.Defs.Constructible
meta import PRAProver.Library.FOL.DSL.AxiomDecider

/-!
# Formula-only axiom deciders for ZF, ZFC, ZFL

For each theory `T` among `FOL.ZF`, `FOL.ZFC`, and `FOL.ZFL`, `T.isAxiom` tests whether a formula
code is an axiom of `T`, and `T.decidedBy_isAxiom` proves that `T.isAxiom A` decides
`∃ w, T.isAxiomOf A w = 1` for every formula code `A`.
-/

pra

namespace FOL

derive_fol_axiom_decider ZF

derive_fol_axiom_decider ZFC

derive_fol_axiom_decider ZFL

end FOL

end
