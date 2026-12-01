module

public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.Absoluteness.Satisfaction

/-!
# Absoluteness of the constructible hierarchy and V = L inside L

This module proves that the constructible hierarchy `L_α` is absolute for `L`, completing the
proof of `(V = L)^L` from the relativized level-existence and definable-powerset sentences. By
transfinite recursion absoluteness, internal level sequences satisfy the ambient level
equations and therefore match `L_α` at every ordinal, supplying an internal level witness in
`L` for every constructible set.

- `ZF.relativize_vEqualsL_of_level_agreement` derives `(V = L)^L` once every ambient level
  `L_i` is also an internal level `(L_i)^L`.
- `ZF.levelAgreement_of_internal_levels` reduces level agreement to internal level existence
  `levelExistenceInL` and soundness of internal levels `internalLevelCorrect`.
- `ZF.levelSequence_of_in_L` and
  `ZF.hierarchyLevelCorrect_of_definablePowersetCorrect` prove by ordinal agreement that
  internal level sequences coincide with ambient level sequences whenever
  `definablePowersetCorrectInL` holds.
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
  relativize (L (Term.var language 0)) (constructibleLevel (Term.var language 1)
    (Term.var language 0))

/-- Use `P` as the level formula after restricting its quantifiers to L. -/
fol_def levelAgreement over SetTheory (P : formula of 2) : formula :=
  ∀ i a, L(i) → L(a) → constructibleLevel(i, a) → P(i, a)

/-- Downward agreement for the actual level formula used to define L. -/
def constructibleLevelAgreement : Nat := levelAgreement constructibleLevelInL

fol_def levelLocation over SetTheory : formula :=
  ∀ x, L(x) → ∃ i a, L(i) ∧ L(a) ∧ constructibleLevel(i, a) ∧ x ∈ a

fol_def levelWitness over SetTheory (P : formula of 2) : formula :=
  ∀ x, L(x) → ¬ (∀ i, L(i) → ¬ (¬ (∀ a, L(a) → ¬ (P(i, a) ∧ x ∈ a))))

theorem subst_constructibleLevelInL (f : Nat → Nat) :
    f 0 = Term.var language 0 → f 1 = Term.var language 1 →
    subst f language constructibleLevelInL = constructibleLevelInL := by
  intro zero one
  let C := L (Term.var language 0)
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
    constructibleLevelAgreement = all (all (imp (L (Term.var language 1))
      (imp (L (Term.var language 0)) (imp (constructibleLevel (Term.var language 1)
        (Term.var language 0)) constructibleLevelInL)))) := by
  change all (all (imp (L (Term.var language 1)) (imp (L (Term.var language 0))
    (imp (constructibleLevel (Term.var language 1) (Term.var language 0))
      (subst (levelContextSubst 2) language constructibleLevelInL))))) = _
  rw [subst_levelContextSubst_constructibleLevelInL 2]

theorem levelWitness_eq : ∀ P,
    levelWitness P = all (imp (L (Term.var language 0))
      (existsInClass (L (Term.var language 0)) (existsInClass (L (Term.var language 0))
        (conj (subst (levelContextSubst 3) language P)
          (rel language 0 (pair (Term.var language 2) (Term.var language 0))))))) :=
  fun P => rfl

theorem levelWitness_constructibleLevelInL :
    levelWitness constructibleLevelInL = relativize (L (Term.var language 0)) vEqualsL := by
  let C := L (Term.var language 0)
  let member := rel language 0 (pair (Term.var language 2) (Term.var language 0))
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
    ZF ⊢ (∀ x, L(x) → ∃ i a, L(i) ∧ L(a) ∧ constructibleLevel(i, a) ∧ x ∈ a) →
      (∀ i a, L(i) → L(a) → constructibleLevel(i, a) → P(i, a)) →
      ∀ x, L(x) → ¬ (∀ i, L(i) → ¬ (¬ (∀ a, L(a) → ¬ (P(i, a) ∧ x ∈ a)))) := by
  pintro locate agree x hx none
  phave located : ∃ i a, L(i) ∧ L(a) ∧ constructibleLevel(i, a) ∧ x ∈ a
  · papply locate[x]
    pexact hx
  pcases located with ⟨i, a, hi, ha, level, member⟩
  papply none[i]
  · pexact hi
  · pintro denied
    papply denied[a]
    · pexact ha
    · pconstructor
      · papply agree[i, a]
        · pexact hi
        · pexact ha
        · pexact level
      · pexact member

/-- A checked ZF derivation of downward agreement for constructible levels gives a ZF derivation
of V = L with every quantifier restricted to L. -/
theorem relativize_vEqualsL_of_level_agreement :
    Provable language isAxiom constructibleLevelAgreement →
    Provable language isAxiom (relativize (L (Term.var language 0)) vEqualsL) := by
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
  and the correctness of internal levels.
-/

namespace FOL.SetTheory

open Formula OrdinalRelativization

/-- The assertion of level existence at a given ordinal. -/
fol_def levelExistsAt over SetTheory : formula of 1 := fun i =>
  ordinal(i) → ∃ a, constructibleLevel(i, a)

fol_def levelExistence over SetTheory : formula := ∀ i, levelExistsAt(i)

fol_def internalLevelExistence over SetTheory (P : formula of 2) : formula :=
  ∀ i, L(i) → ordinalInL(i) → ¬ (∀ a, L(a) → ¬ P(i, a))

fol_def internalLevelCorrect over SetTheory (P : formula of 2) : formula :=
  ∀ i a, L(i) → L(a) → P(i, a) → constructibleLevel(i, a)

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
    relativize (L (Term.var language 0)) levelExistence =
      internalLevelExistence constructibleLevelInL := by
  let v := Term.var language
  let C := L (v 0)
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
    (internalLevelExistence P) → (internalLevelCorrect P) → (levelAgreement P) := by
  pintro existsLevel correct i a hi ha ambient
  phave oi : ordinal(i)
  · pcases ambient with ⟨oi, _⟩
    pexact oi
  phave oiL : ordinalInL(i)
  · papply ordinal_iff_in_L_forall[i]
    · pexact hi
    · pexact oi
  phave found : ∃ b, L(b) ∧ P(i, b)
  · pcontradiction
    pintro none
    papply existsLevel[i]
    · pexact hi
    · pexact oiL
    · pintro b hb internal
      papply none
      pexists b
      pconstructor
      · pexact hb
      · pexact internal
  pcases found with ⟨b, hb, internal⟩
  phave alsoAmbient : constructibleLevel(i, b)
  · papply correct[i, b]
    · pexact hi
    · pexact hb
    · pexact internal
  phave same : b = a
  · papply constructibleLevel_unique[i, b, a]
    · pexact alsoAmbient
    · pexact ambient
  prw [same] at internal
  pexact internal

end FOL.ZF

/-! ## Agreement of internal and ambient level sequences -/

namespace FOL.SetTheory

open Formula RelativizedFormulas

fol_def levelSequenceInL over SetTheory : formula of 2 := fun h length =>
  ${functionOnInL h length} ∧ (∀ᴸ i b, i ∈ length → valueAtInL(h, i, b) →
    (isEmptyInL(i) → isEmptyInL(b)) ∧
    (∀ᴸ j a, successorInL(j, i) → valueAtInL(h, j, a) → definablePowersetInL(a, b)) ∧
    (limitOrdinalInL(i) → unionOfLevelsInL(h, i, b)))

theorem levelSequence_terms : ∀ h length,
    relativize guard (levelSequence h length) = levelSequenceInL h length := by
  intro h length
  relativize_definition

fol_def hierarchyLevelInL over SetTheory : formula of 2 := fun i a =>
  ${ordinalInL i} ∧ (∃ᴸ d h, successorInL(i, d) ∧ levelSequenceInL(h, d) ∧ valueAtInL(h, i, a))

theorem constructibleLevel_terms : ∀ i a,
    relativize guard (constructibleLevel i a) = hierarchyLevelInL i a := by
  intro i a
  relativize_definition

fol_def hierarchyLevelCorrectInL over SetTheory : formula :=
  ${all (all (imp (L (Term.var language 1)) (imp (L (Term.var language 0))
    (imp (hierarchyLevelInL (Term.var language 1) (Term.var language 0))
      (constructibleLevel (Term.var language 1) (Term.var language 0))))))}

theorem internalLevelCorrect_eq : internalLevelCorrect constructibleLevelInL =
    hierarchyLevelCorrectInL := by
  let v := Term.var language
  let C := fun A => all (all (imp (L (v 1)) (imp (L (v 0))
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
    L(h) → L(d) → levelSequenceInL(h, d) → levelSequence(h, d) := by
  pintro powers h d lh ld sequence
  pcases sequence with ⟨graph, stages⟩
  pconstructor
  · phave comparison : functionOn(h, d) ↔ functionOnInL(h, d)
    · papply functionOn_iff_in_L_forall[h, d]
      · pexact lh
      · pexact ld
    pcases comparison with ⟨_, fromL⟩
    papply fromL
    pexact graph
  pintro i b index lookup
  phave coords : L(i) ∧ L(b)
  · papply valueAt_coordinates_in_L[h, i, b]
    · pexact lh
    · pexact lookup
  pcases coords with ⟨li, lb⟩
  phave atI : ∀ b, L(b) → i ∈ d → valueAtInL(h, i, b) →
      ((isEmptyInL(i) → isEmptyInL(b)) ∧
        (∀ j, L(j) → ∀ a, L(a) → successorInL(j, i) → valueAtInL(h, j, a) →
          definablePowersetInL(a, b)) ∧
        (limitOrdinalInL(i) → unionOfLevelsInL(h, i, b)))
  · papply stages[i]
    pexact li
  phave rules : (isEmptyInL(i) → isEmptyInL(b)) ∧
      (∀ j, L(j) → ∀ a, L(a) → successorInL(j, i) → valueAtInL(h, j, a) →
        definablePowersetInL(a, b)) ∧
      (limitOrdinalInL(i) → unionOfLevelsInL(h, i, b))
  · papply atI[b]
    · pexact lb
    · pexact index
    · phave comparison : valueAt(h, i, b) ↔ valueAtInL(h, i, b)
      · papply valueAt_iff_in_L_forall[h, i, b]
        · pexact lh
        · pexact li
        · pexact lb
      pcases comparison with ⟨toL, _⟩
      papply toL
      pexact lookup
  pcases rules with ⟨zero, step, limit⟩
  pconstructor
  · pintro empty
    phave output : isEmpty(b) ↔ isEmptyInL(b)
    · papply isEmpty_iff_in_L[b]
      pexact lb
    phave input : isEmpty(i) ↔ isEmptyInL(i)
    · papply isEmpty_iff_in_L[i]
      pexact li
    pcases output with ⟨_, fromL⟩
    pcases input with ⟨toL, _⟩
    papply fromL
    papply zero
    papply toL
    pexact empty
  pconstructor
  · pintro j a succ previous
    phave coordinates : L(j) ∧ L(a)
    · papply valueAt_coordinates_in_L[h, j, a]
      · pexact lh
      · pexact previous
    pcases coordinates with ⟨lj, la⟩
    papply powers[a, b]
    · pexact la
    · pexact lb
    · phave atJ : ∀ a, L(a) → successorInL(j, i) → valueAtInL(h, j, a) →
          definablePowersetInL(a, b)
      · papply step[j]
        pexact lj
      papply atJ[a]
      · pexact la
      · phave comparison : successor(j, i) ↔ successorInL(j, i)
        · papply successor_iff_in_L[j, i]
          · pexact lj
          · pexact li
        pcases comparison with ⟨toL, _⟩
        papply toL
        pexact succ
      · phave comparison : valueAt(h, j, a) ↔ valueAtInL(h, j, a)
        · papply valueAt_iff_in_L_forall[h, j, a]
          · pexact lh
          · pexact lj
          · pexact la
        pcases comparison with ⟨toL, _⟩
        papply toL
        pexact previous
  · pintro lim
    papply unionOfLevels_of_in_L[h, i, b]
    · pexact lh
    · pexact li
    · pexact lb
    · papply limit
      papply limitOrdinal_in_L[i]
      · pexact li
      · pexact lim

/-- A sequence in L that witnesses a level gives an ambient witness for the same level. -/
fol_theorem hierarchyLevelCorrect_of_definablePowersetCorrect : ZF ⊢
    definablePowersetCorrectInL → hierarchyLevelCorrectInL := by
  pintro powers i a li la level
  pcases level with ⟨oi, sequence⟩
  pconstructor
  · phave comparison : ordinal(i) ↔ ordinalInL(i)
    · papply ordinal_iff_in_L_forall[i]
      pexact li
    pcases comparison with ⟨_, fromL⟩
    papply fromL
    pexact oi
  · pcontradiction
    pintro missing
    papply sequence
    pintro d ld graph
    papply graph
    pintro h lh data
    pcases data with ⟨step, stages, lookup⟩
    papply missing
    pexists d
    pexists h
    pconstructor
    · phave comparison : successor(i, d) ↔ successorInL(i, d)
      · papply successor_iff_in_L[i, d]
        · pexact li
        · pexact ld
      pcases comparison with ⟨_, fromL⟩
      papply fromL
      pexact step
    pconstructor
    · phave sound : ∀ h d, L(h) → L(d) → levelSequenceInL(h, d) → levelSequence(h, d)
      · papply levelSequence_of_in_L
        pexact powers
      papply sound[h, d]
      · pexact lh
      · pexact ld
      · pexact stages
    · phave comparison : valueAt(h, i, a) ↔ valueAtInL(h, i, a)
      · papply valueAt_iff_in_L_forall[h, i, a]
        · pexact lh
        · pexact li
        · pexact la
      pcases comparison with ⟨_, fromL⟩
      papply fromL
      pexact lookup

end FOL.ZF

end
