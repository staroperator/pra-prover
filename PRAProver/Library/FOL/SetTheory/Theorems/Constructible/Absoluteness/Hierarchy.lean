module

public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.Absoluteness.Satisfaction

/-!
# Absoluteness of the constructible hierarchy and V = L inside L

This module proves that the constructible hierarchy `L_α` is absolute for `L`, completing the
proof of `(V = L)^L` from the relativized level-existence and definable-powerset sentences. By
transfinite recursion absoluteness, internal level sequences satisfy the ambient level
equations and therefore match `L_α` at every ordinal, supplying an internal level witness in
`L` for every constructible set.

The first section proves `ZF.relativize_vEqualsL_of_level_agreement`, which derives `(V = L)^L`
once every ambient level `L_i` is also an internal level `(L_i)^L`. The later sections reduce
that agreement to internal level existence and to `definablePowersetCorrectInL`, the agreement
between the definable powerset computed inside `L` and the ambient definable powerset.
-/

pra

/-!
## Constructibility inside L from agreement on levels
`constructibleLevelAgreement` says that each ambient level with constructible index
and value also satisfies the level formula interpreted in L.
`ZF.relativize_vEqualsL_of_level_agreement` uses a ZF derivation of that sentence to
derive the numerical relativization of V = L.
-/

namespace FOL.SetTheory

open Formula

/-- The level formula interpreted in L, with the level in slot 0 and its index in slot 1. -/
def constructibleLevelInL : Nat :=
  relativize L (constructibleLevel (Term.var language 1)
    (Term.var language 0))

/-- Use `P` as the level formula after restricting its quantifiers to L. -/
fol_def levelAgreement over SetTheory (P : formula of 2) : formula :=
  ∀ i a, L(i) → L(a) → constructibleLevel i a → P(i, a)

/-- Downward agreement for the actual level formula used to define L. -/
def constructibleLevelAgreement : Nat := levelAgreement constructibleLevelInL

fol_def levelLocation over SetTheory : formula :=
  ∀ x, L(x) → ∃ i a, L(i) ∧ L(a) ∧ constructibleLevel i a ∧ x ∈ a

fol_def levelWitness over SetTheory (P : formula of 2) : formula :=
  ∀ x, L(x) → ¬ ∀ i, L(i) → ¬ ¬ ∀ a, L(a) → ¬ (P(i, a) ∧ x ∈ a)

theorem subst_constructibleLevelInL (f : Nat → Nat) :
    f 0 = Term.var language 0 → f 1 = Term.var language 1 →
    subst f language constructibleLevelInL = constructibleLevelInL := by
  intro zero one
  let C := L
  let A := constructibleLevel (Term.var language 1) (Term.var language 0)
  have same : subst f language A = A := by
    change subst f language (constructibleLevel (Term.var language 1) (Term.var language 0)) = A
    rw [constructibleLevel.subst f (Term.var language 1) (Term.var language 0),
      Term.subst_var f, Term.subst_var f, one, zero]
  change subst f language (relativize C A) = relativize C A
  rw [← relativize_subst_of_bound_le_one f C bound_L A, same]

def levelContextSubst (n : Nat) : Nat → Nat :=
  consSubst (Term.var language 0) (consSubst (Term.var language 1) (shiftSubst language n))

theorem subst_levelContextSubst_constructibleLevelInL : ∀ n,
    subst (levelContextSubst n) language constructibleLevelInL = constructibleLevelInL := by
  intro n
  let f := consSubst (Term.var language 1) (shiftSubst language n)
  have zero : levelContextSubst n 0 = Term.var language 0 :=
    consSubst_zero (Term.var language 0) f
  have one : levelContextSubst n 1 = Term.var language 1 :=
    eq_trans (consSubst_succ (Term.var language 0) f 0)
      (consSubst_zero (Term.var language 1) (shiftSubst language n))
  exact subst_constructibleLevelInL (levelContextSubst n) zero one

theorem constructibleLevelAgreement_eq :
    constructibleLevelAgreement = all (all (imp (Formula.subst (consSubst (Term.var language 1) (shiftSubst language 0)) language L)
      (imp L (imp (constructibleLevel (Term.var language 1)
        (Term.var language 0)) constructibleLevelInL)))) := by
  change all (all (imp (Formula.subst (consSubst (Term.var language 1) (shiftSubst language 0)) language L) (imp L
    (imp (constructibleLevel (Term.var language 1) (Term.var language 0))
      (subst (levelContextSubst 2) language constructibleLevelInL))))) = _
  rw [subst_levelContextSubst_constructibleLevelInL 2]

theorem levelWitness_eq : ∀ P,
    levelWitness P = all (imp L
      (existsInClass L (existsInClass L
        (conj (subst (levelContextSubst 3) language P)
          (rel language language.mem (pair (Term.var language 2) (Term.var language 0))))))) :=
  fun P => rfl

theorem levelWitness_constructibleLevelInL :
    levelWitness constructibleLevelInL = relativize L vEqualsL := by
  let C := L
  let member := rel language language.mem (pair (Term.var language 2) (Term.var language 0))
  let sentence := fun P => all (imp C (existsInClass C (existsInClass C (conj P member))))
  have hL : levelWitness constructibleLevelInL = all (imp C levelWitnessInL) :=
    eq_trans (levelWitness_eq constructibleLevelInL)
      (eq_congr sentence (subst_levelContextSubst_constructibleLevelInL 3))
  have hR : relativize C vEqualsL = all (imp C levelWitnessInL) :=
    eq_trans relativize_vEqualsL (eq_congr (fun B => all (imp C B)) relativize_L)
  exact eq_trans hL (eq_symm hR)

end FOL.SetTheory

namespace FOL.ZF

open SetTheory Formula

fol_theorem level_witness_of_agreement (P : formula of 2) :
    ZF ⊢ (∀ x, L(x) → ∃ i a, L(i) ∧ L(a) ∧ constructibleLevel i a ∧ x ∈ a) →
      (∀ i a, L(i) → L(a) → constructibleLevel i a → P(i, a)) →
      ∀ x, L(x) → ¬ ∀ i, L(i) → ¬ ¬ ∀ a, L(a) → ¬ (P(i, a) ∧ x ∈ a) := by
  pintro locate agree x hx none
  pcases locate(x)[hx] with ⟨i, a, hi, ha, level, member⟩
  papply none(i)[hi]
  pintro denied
  pexact denied(a)[ha, ⟨agree(i, a)[hi, ha, level], member⟩]

/-- A checked ZF derivation of downward agreement for constructible levels gives a ZF derivation
of V = L with every quantifier restricted to L. -/
theorem relativize_vEqualsL_of_level_agreement :
    Provable language isAxiom constructibleLevelAgreement →
    Provable language isAxiom (relativize L vEqualsL) := by
  intro agreement
  have locate : Provable language isAxiom levelLocation := exists_constructible_level_of_L
  have implication : Provable language isAxiom (imp levelLocation
    (imp constructibleLevelAgreement (levelWitness constructibleLevelInL))) :=
    level_witness_of_agreement constructibleLevelInL
  have witnesses := Provable.mp language isAxiom constructibleLevelAgreement
    (levelWitness constructibleLevelInL)
    (Provable.mp language isAxiom levelLocation _ implication locate) agreement
  rw [levelWitness_constructibleLevelInL] at witnesses
  exact witnesses

end FOL.ZF

/-!
## Comparing internal levels with the ambient hierarchy
Every constructible ordinal has a level inside L as soon as the ZF existence theorem can be
interpreted there. If each of these internal levels satisfies the ambient level formula,
uniqueness identifies it with the ambient level at the same ordinal.
- `relativize_levelExistence` computes the interpreted existence theorem.
- `ZF.levelAgreement_of_internal_levels` derives downward agreement from internal existence
  `internalLevelExistence` and the correctness of internal levels `internalLevelCorrect`.
-/

namespace FOL.SetTheory

open Formula OrdinalRelativization

/-- The assertion of level existence at a given ordinal. -/
fol_def levelExistsAt over SetTheory : term → formula := fun i =>
  ordinal i → ∃ a, constructibleLevel i a

fol_def levelExistence over SetTheory : formula := ∀ i, levelExistsAt i

fol_def internalLevelExistence over SetTheory (P : formula of 2) : formula :=
  ∀ i, L(i) → ordinalInL i → ¬ ∀ a, L(a) → ¬ P(i, a)

fol_def internalLevelCorrect over SetTheory (P : formula of 2) : formula :=
  ∀ i a, L(i) → L(a) → P(i, a) → constructibleLevel i a

theorem closed_levelExistence : Closed language levelExistence := by
  let v := Term.var language
  let f := fun i => v 0
  have fixed : subst f language (levelExistsAt (v 0)) = levelExistsAt (v 0) := by
    rw [levelExistsAt.subst f (v 0), Term.subst_var f language 0]
  have bounded := bound_subst_var_zero_le (levelExistsAt (v 0))
  rw [fixed] at bounded
  change bound language (all (levelExistsAt (v 0))) = 0
  rw [bound_all language]
  have h : bound language (levelExistsAt (v 0)) - 1 = 0 := bounded
  rw [sub_succ, sub_zero] at h
  exact h

theorem relativize_levelExistence :
    relativize L levelExistence =
      internalLevelExistence constructibleLevelInL := by
  let v := Term.var language
  let C := L
  let A := constructibleLevel (v 1) (v 0)
  have shape : levelExistence = all (imp (ordinal (v 0)) (ex A)) := by
    rw [levelExistence, levelExistsAt, Term.shift_var language 1 0, zero_add]
  have actual : internalLevelExistence constructibleLevelInL =
      all (imp C (imp (ordinalInL (v 0)) (existsInClass C constructibleLevelInL))) := by
    change all (imp C (imp (ordinalInL (v 0))
      (existsInClass C (subst (levelContextSubst 2) language constructibleLevelInL)))) = _
    rw [subst_levelContextSubst_constructibleLevelInL 2]
  rw [shape, actual, relativize_all C, relativize_imp C, relativize_ex C, relativize_ordinal 0]
  rfl

end FOL.SetTheory

namespace FOL.ZF

open SetTheory

theorem levelExistence_provable : Provable language ZF.isAxiom levelExistence := by
  let v := Term.var language
  change Provable language ZF.isAxiom (Formula.all (levelExistsAt (v 0)))
  rw [levelExistsAt, Term.shift_var language 1 0, zero_add]
  exact exists_level

/-- Each ambient level equals the internal level at the same ordinal if every internal
level computes the ambient hierarchy correctly. -/
fol_theorem levelAgreement_of_internal_levels (P : formula of 2) : ZF ⊢
    internalLevelExistence P → internalLevelCorrect P → levelAgreement P := by
  pintro existsLevel correct i a hi ha ambient
  phave oiL : ordinalInL i := and_left[ordinal_iff_in_L_forall(i)[hi], and_left[ambient]]
  phave found : ∃ b, L(b) ∧ P(i, b)
  · pcontradiction
    pintro none
    papply existsLevel(i)[hi, oiL]
    pintro b hb internal
    pexact none[⟨b, hb, internal⟩]
  pcases found with ⟨b, hb, internal⟩
  phave alsoAmbient := correct(i, b)[hi, hb, internal]
  prw [constructibleLevel_unique(i, b, a)[alsoAmbient, ambient]] at internal
  pexact internal

end FOL.ZF

/-!
## Agreement of internal and ambient level sequences
Assume that `definablePowersetCorrectInL` holds.
- `ZF.levelSequence_of_in_L` shows that a level sequence built inside `L` satisfies the ambient
  defining equations of the hierarchy.
- `ZF.hierarchyLevelCorrect_of_definablePowersetCorrect` concludes that every level computed
  inside `L` equals the ambient level at the same ordinal.
-/

namespace FOL.SetTheory

open Formula RelativizedFormulas

fol_def levelSequenceInL over SetTheory : term → term → formula := fun h length =>
  ${functionOnInL h length} ∧ ∀ᴸ i b, i ∈ length → valueAtInL h i b →
    (emptyInL i → emptyInL b) ∧
    (∀ᴸ j a, successorInL j i → valueAtInL h j a → definablePowersetInL a b) ∧
    (limitOrdinalInL i → iUnionInL h i b)

theorem levelSequence_terms : ∀ h length,
    relativize guard (levelSequence h length) = levelSequenceInL h length := by
  intro h length
  relativize_definition

fol_def hierarchyLevelInL over SetTheory : term → term → formula := fun i a =>
  ${ordinalInL i} ∧ ∃ᴸ d h, successorInL i d ∧ levelSequenceInL h d ∧ valueAtInL h i a

theorem constructibleLevel_terms : ∀ i a,
    relativize guard (constructibleLevel i a) = hierarchyLevelInL i a := by
  intro i a
  relativize_definition

fol_def hierarchyLevelCorrectInL over SetTheory : formula :=
  ${all (all (imp (Formula.subst (consSubst (Term.var language 1) (shiftSubst language 0)) language L) (imp L
    (imp (hierarchyLevelInL (Term.var language 1) (Term.var language 0))
      (constructibleLevel (Term.var language 1) (Term.var language 0))))))}

theorem internalLevelCorrect_eq : internalLevelCorrect constructibleLevelInL =
    hierarchyLevelCorrectInL := by
  let v := Term.var language
  let C := fun A => all (all (imp (Formula.subst (consSubst (v 1) (shiftSubst language 0)) language L) (imp L
    (imp A (constructibleLevel (v 1) (v 0))))))
  change C (subst (levelContextSubst 2) language constructibleLevelInL) =
    C (hierarchyLevelInL (v 1) (v 0))
  exact eq_congr C (eq_trans (subst_levelContextSubst_constructibleLevelInL 2)
    (constructibleLevel_terms (v 1) (v 0)))

end FOL.SetTheory

namespace FOL.ZF

open SetTheory

/-- Once the successor operation agrees, an internal sequence satisfies the three defining
equations of the hierarchy on its whole domain. -/
fol_theorem levelSequence_of_in_L : ZF ⊢ definablePowersetCorrectInL → ∀ h d,
    L(h) → L(d) → levelSequenceInL h d → levelSequence h d := by
  pintro powers h d lh ld ⟨graph, stages⟩
  pconstructor
  · pexact and_right[functionOn_iff_in_L_forall(h, d)[lh, ld], graph]
  pintro i b index lookup
  pcases valueAt_coordinates_in_L(h, i, b)[lh, lookup] with ⟨li, lb⟩
  phave lookupL := and_left[valueAt_iff_in_L_forall(h, i, b)[lh, li, lb], lookup]
  pcases stages(i)[li](b)[lb, index, lookupL] with ⟨zero, step, limit⟩
  pconstructor
  · pintro empty
    pexact and_right[empty_iff_in_L(b)[lb], zero[and_left[empty_iff_in_L(i)[li], empty]]]
  pconstructor
  · pintro j a succ previous
    pcases valueAt_coordinates_in_L(h, j, a)[lh, previous] with ⟨lj, la⟩
    phave succL := and_left[successor_iff_in_L(j, i)[lj, li], succ]
    phave previousL := and_left[valueAt_iff_in_L_forall(h, j, a)[lh, lj, la], previous]
    pexact powers(a, b)[la, lb, step(j)[lj](a)[la, succL, previousL]]
  · pintro lim
    pexact iUnion_of_in_L(h, i, b)[lh, li, lb, limit[limitOrdinal_in_L(i)[li, lim]]]

/-- A sequence in L that witnesses a level gives an ambient witness for the same level. -/
fol_theorem hierarchyLevelCorrect_of_definablePowersetCorrect : ZF ⊢
    definablePowersetCorrectInL → hierarchyLevelCorrectInL := by
  pintro powers i a li la ⟨oi, sequence⟩
  pconstructor
  · pexact and_right[ordinal_iff_in_L_forall(i)[li], oi]
  · pcontradiction
    pintro missing
    papply sequence
    pintro d ld graph
    papply graph
    pintro h lh ⟨step, stages, lookup⟩
    phave ambientSequence := levelSequence_of_in_L[powers](h, d)[lh, ld, stages]
    pexact missing[⟨d, h, and_right[successor_iff_in_L(i, d)[li, ld], step], ambientSequence,
        and_right[valueAt_iff_in_L_forall(h, i, a)[lh, li, la], lookup]⟩]

end FOL.ZF

end
