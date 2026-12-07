module

public import PRAProver.Library.FOL.SetTheory.RelativeConsistency.Constructible
public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.CH

/-!
# Relative consistency of ZFC with GCH and CH over ZF

- `ZFC.subtheory_with_GCH_ZFL` and `ZFC.subtheory_with_CH_ZFL` substitute the constructible proofs
  of choice, GCH, and CH for hypothesis leaves in derivations from `ZFC + GCH` and `ZFC + CH`.
- `ZFC.consistent_with_GCH_of_ZF` and `ZFC.consistent_with_CH_of_ZF` combine these substitutions
  with the interpretation of ZFL in ZF.
-/

pra

namespace FOL

namespace ZFC

open SetTheory

/-- Every theorem of ZFC + GCH is provable in ZFL. -/
theorem subtheory_with_GCH_ZFL :
    Subtheory language (withAxiom ZFC.isAxiomOf GCH) ZFL.isAxiomOf := by
  rcases ZFL.AC with ⟨p, hp⟩
  exact subtheory_withAxiom_of_isProofOf language isAxiomOf ZFL.isAxiomOf
    (fun A w => ite (ZF.isAxiomOf A w) (Proof.hypothesis A w) p) GCH (isProofOf_axiom_ZFL p hp)
      ZFL.GCH

/-- Every theorem of ZFC + CH is provable in ZFL. -/
theorem subtheory_with_CH_ZFL :
    Subtheory language (withAxiom ZFC.isAxiomOf CH) ZFL.isAxiomOf := by
  rcases ZFL.AC with ⟨p, hp⟩
  exact subtheory_withAxiom_of_isProofOf language isAxiomOf ZFL.isAxiomOf
    (fun A w => ite (ZF.isAxiomOf A w) (Proof.hypothesis A w) p) CH (isProofOf_axiom_ZFL p hp)
      ZFL.CH

/-- Consistency of ZF implies consistency of ZFC + GCH. -/
theorem consistent_with_GCH_of_ZF :
    Consistent language ZF.isAxiomOf →
      Consistent language (withAxiom ZFC.isAxiomOf GCH) := by
  intro zf
  exact Consistent.of_subtheory language (withAxiom ZFC.isAxiomOf GCH) ZFL.isAxiomOf
    subtheory_with_GCH_ZFL (ZFL.consistent_of_ZF zf)

/-- Consistency of ZF implies consistency of ZFC + CH. -/
theorem consistent_with_CH_of_ZF :
    Consistent language ZF.isAxiomOf →
      Consistent language (withAxiom ZFC.isAxiomOf CH) := by
  intro zf
  exact Consistent.of_subtheory language (withAxiom ZFC.isAxiomOf CH) ZFL.isAxiomOf
    subtheory_with_CH_ZFL (ZFL.consistent_of_ZF zf)

end ZFC

end FOL

end
