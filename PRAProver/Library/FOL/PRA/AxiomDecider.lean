module

public import PRAProver.Library.FOL.PRA.Defs
meta import PRAProver.Library.FOL.DSL.AxiomDecider

/-!
# Formula-only axiom deciders for PRA

`FOL.PRA.isAxiom` tests whether a formula code is an axiom of first-order PRA, and
`FOL.PRA.decidedBy_isAxiom` proves that `FOL.PRA.isAxiom A` decides `∃ w, FOL.PRA.isAxiomOf A w = 1`
for every formula code `A`.
-/

open PRAProver.Library.FOL.DSL in
run_cmd do
  registerAxiomIndexProjection `Primrec.Code.rec `Primrec.Code.left_rec
  registerAxiomIndexProjection `Primrec.Code.rec `Primrec.Code.right_rec

pra

namespace FOL

derive_fol_axiom_decider PRA

end FOL

end
