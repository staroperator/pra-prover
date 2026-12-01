module

public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.ZF.RowMatching
meta import PRAProver.Library.Tactic.Witness.Scoped

/-!
# Separation in L from reflected truth-set sections

This module compiles any reflected formula into an internal formula code over a reflecting
level `L_β`, extracts the resulting truth-set section as an element of `L_{β+1}`, and proves
that such coded sections yield Separation in `L`.

- `ZF.separation_in_L_of_section` proves an instance of Separation in `L` once every
  constructible domain admits a coded truth-set section over some level `L_β`.
- `ZF.indexedRows_imp` and `ZF.indexedRows_all` propagate row truth sets across implication
  and universal quantification.
- `SetTheory.Reflection.rowTruth_formulaDescription` compiles any external formula `A` into a
  ZF proof that `A`'s reflected description over `L_β` has a matching internal truth set.
- `ZF.sectionRows_of_reflection_succ` and `ZF.sectionRows_of_reflection_zero` produce the
  coded section assertion over `L_β` for Separation predicates with or without extra
  parameters.
-/

pra

/-! ## Separation from coded sections over a level -/

namespace FOL.SetTheory

/-- Every constructible domain belongs to a level with a coded truth set and a finite
parameter assignment whose section tests membership in the domain and `P`. -/
fol_def separationSection over SetTheory (P : formula of 2) : formula :=
  ∀ d, L(d) → ∃ i a m t n e r, constructibleLevel(i, a) ∧ d ∈ a ∧ finiteOrdinal(m) ∧
    assignment(a, m, t) ∧ successor(m, n) ∧ finiteOrdinal(e) ∧
    formulaExtension(a, n, e, r) ∧
    ∀ x s, x ∈ a → prependAssignment(t, x, s) → assignment(a, n, s) →
      (s ∈ r ↔ (x ∈ d ∧ P(d, x)))

/-- The Separation instance for a predicate `P` bounded by the domain, with all quantifiers
restricted to constructible sets. -/
fol_def separationInL over SetTheory (P : formula of 2) : formula :=
  ∀ d, L(d) → (∀ x, L(x) → P(d, x) → x ∈ d) →
    ¬ (∀ r, L(r) → ¬ (∀ x, L(x) → (x ∈ r ↔ P(d, x))))

end FOL.SetTheory

namespace FOL.ZF

open SetTheory

/-- If a definable relation on assignments tests membership in the domain and the predicate
`Q`, its section at the given parameter assignment is the subset of the domain satisfying
`Q`. The domain belongs to the level so its members can serve as the first coordinate. -/
fol_theorem separation_in_L_of_definesRelation (P : formula of 1) (Q : formula of 2) :
    ZF ⊢ ∀ i a d m p n, constructibleLevel(i, a) → d ∈ a → finiteOrdinal(m) →
      assignment(a, m, p) → successor(m, n) → (definesRelation P)(a, n) →
      (∀ x s, x ∈ a → prependAssignment(p, x, s) → assignment(a, n, s) →
        (P(s) ↔ (x ∈ d ∧ Q(d, x)))) →
      ∃ b, L(b) ∧ ∀ x, x ∈ b ↔ (x ∈ d ∧ Q(d, x)) := by
  pintro i a d m p n level hd finite params succ defined agree
  phave properties : transitive(a) ∧
      (∀ j c, j ∈ i → constructibleLevel(j, c) → (∀ x, x ∈ c → x ∈ a))
  · papply level_transitive_and_contains_earlier[i, a]
    pexact level
  pcases properties with ⟨trans, _⟩
  phave subset : ∃ b, ∀ x, x ∈ b ↔ (x ∈ d ∧ Q(d, x))
  · papply (separate_bounded_predicate (fun x => x ∈ d ∧ Q(d, x)))[d]
    pintro x hx
    pcases hx with ⟨member, _⟩
    pexact member
  pcases subset with ⟨b, members⟩
  pexists b
  pconstructor
  · papply constructible_of_definableSubset[i, a, b]
    · pexact level
    · papply (definableSubset_of_relation P)[a, b, m, p, n]
      · pexact finite
      · pexact params
      · pexact succ
      · pexact defined
      · pintro x hx
        phave inDomain : x ∈ d ∧ Q(d, x)
        · papply members[x]
          pexact hx
        pcases inDomain with ⟨member, _⟩
        papply trans[d, x]
        · pexact hd
        · pexact member
      · pintro x s hx prepended row
        phave test : P(s) ↔ (x ∈ d ∧ Q(d, x))
        · papply agree[x, s]
          · pexact hx
          · pexact prepended
          · pexact row
        pconstructor
        · pintro hp
          papply members[x]
          papply test
          pexact hp
        · pintro hb
          papply test
          papply members[x]
          pexact hb
  · pexact members

/-- Sectioning a coded truth set at a fixed assignment gives a constructible subset of
the level. Its membership test uses any assignment that extends the fixed one. -/
fol_theorem constructible_section_of_formulaExtension : ZF ⊢
    ∀ i a m p n e r, constructibleLevel(i, a) → finiteOrdinal(m) →
      assignment(a, m, p) → successor(m, n) → finiteOrdinal(e) →
      formulaExtension(a, n, e, r) →
      ∃ b, L(b) ∧ (∀ x, x ∈ b → x ∈ a) ∧
        ∀ x s, x ∈ a → prependAssignment(p, x, s) → assignment(a, n, s) →
          (x ∈ b ↔ s ∈ r) := by
  pintro i a m p n e r level finite params succ finiteCode extension
  phave rules : finiteOrdinal(n) ∧ ∃ h, extensionRule(a, h, n, e, r) ∧
      ∀ k f u, extensionEntry(h, k, f, u) → formulaExtension(a, k, f, u)
  · papply formulaExtension_cases[a, n, e, r]
    pexact extension
  phave rows : ∀ s, s ∈ r → assignment(a, n, s)
  · pcases rules with ⟨_, h, rule, _⟩
    pintro s hs
    pcases rule with bot | equal | mem | imp | all
    · pcases bot with ⟨_, empty⟩
      pexfalso
      papply empty[s]
      pexact hs
    · pcases equal with ⟨_, _, _, _, _, truth⟩
      papply truth[s]
      pexact hs
    · pcases mem with ⟨_, _, _, _, _, truth⟩
      papply truth[s]
      pexact hs
    · pcases imp with ⟨_, _, _, _, _, _, _, truth⟩
      papply truth[s]
      pexact hs
    · pcases all with ⟨_, _, _, _, _, _, truth⟩
      papply truth[s]
      pexact hs
  phave slice : ∃ b, ∀ x, x ∈ b ↔
      (x ∈ a ∧ ∃ s, prependAssignment(p, x, s) ∧ s ∈ r)
  · papply (separate (fun domain x => ∃ s, prependAssignment(p, x, s) ∧ s ∈ r))[a]
  pcases slice with ⟨b, members⟩
  pexists b
  pconstructor
  · papply constructible_of_definableSubset[i, a, b]
    · pexact level
    · pexists m
      pexists p
      pexists n
      pexists e
      pexists r
      pconstructor
      · pexact finite
      pconstructor
      · pexact params
      pconstructor
      · pexact succ
      pconstructor
      · pexact finiteCode
      pconstructor
      · pexact extension
      · pexact members
  pconstructor
  · pintro x hx
    papply members[x]
    pexact hx
  · pintro x s hx cons hs
    pconstructor
    · pintro hb
      phave cell : x ∈ a ∧ ∃ t, prependAssignment(p, x, t) ∧ t ∈ r
      · papply members[x]
        pexact hb
      pcases cell with ⟨_, t, consT, hr⟩
      phave ht : assignment(a, n, t)
      · papply rows[t]
        pexact hr
      pcases hs with ⟨graphS, _⟩
      pcases ht with ⟨graphT, _⟩
      phave same : t = s
      · papply ZF.extensionality[t, s]
        pintro u
        pconstructor
        · phave subsetT : ∀ v, v ∈ t → v ∈ s
          · papply graph_subset_of_values[t, s, n]
            · pexact graphT
            · pintro j y hj value
              papply cons[j, y]
              papply consT[j, y]
              pexact value
          pintro hu
          papply subsetT[u]
          pexact hu
        · phave subsetS : ∀ v, v ∈ s → v ∈ t
          · papply graph_subset_of_values[s, t, n]
            · pexact graphS
            · pintro j y hj value
              papply consT[j, y]
              papply cons[j, y]
              pexact value
          pintro hu
          papply subsetS[u]
          pexact hu
      prw [← same]
      pexact hr
    · pintro hr
      papply members[x]
      pconstructor
      · pexact hx
      · pexists s
        pconstructor
        · pexact cons
        · pexact hr

/-- The section of a coded truth set gives the separating subset when prepending an element
of the level to the parameter assignment tests membership in the domain and `Q`. -/
fol_theorem separation_in_L_of_formulaExtension (Q : formula of 2) :
    ZF ⊢ ∀ i a d m p n e r, constructibleLevel(i, a) → d ∈ a → finiteOrdinal(m) →
      assignment(a, m, p) → successor(m, n) → finiteOrdinal(e) →
      formulaExtension(a, n, e, r) →
      (∀ x s, x ∈ a → prependAssignment(p, x, s) → assignment(a, n, s) →
        (s ∈ r ↔ (x ∈ d ∧ Q(d, x)))) →
      ∃ b, L(b) ∧ ∀ x, x ∈ b ↔ (x ∈ d ∧ Q(d, x)) := by
  pintro i a d m p n e r level hd finite params succ finiteCode extension agree
  phave slice : ∃ b, L(b) ∧ (∀ x, x ∈ b → x ∈ a) ∧
      ∀ x s, x ∈ a → prependAssignment(p, x, s) → assignment(a, n, s) →
        (x ∈ b ↔ s ∈ r)
  · papply constructible_section_of_formulaExtension[i, a, m, p, n, e, r]
    · pexact level
    · pexact finite
    · pexact params
    · pexact succ
    · pexact finiteCode
    · pexact extension
  pcases slice with ⟨b, lb, sub, members⟩
  phave properties : transitive(a) ∧
      (∀ j c, j ∈ i → constructibleLevel(j, c) → (∀ x, x ∈ c → x ∈ a))
  · papply level_transitive_and_contains_earlier[i, a]
    pexact level
  pcases properties with ⟨trans, _⟩
  phave test : ∀ x, x ∈ a → (x ∈ b ↔ (x ∈ d ∧ Q(d, x)))
  · pintro x hx
    phave existsRow : ∃ s, assignment(a, n, s) ∧ prependAssignment(p, x, s)
    · papply prependAssignment_exists[a, m, n, p, x]
      · pexact finite
      · pexact succ
      · pexact params
      · pexact hx
    pcases existsRow with ⟨s, hs, cons⟩
    phave membership : x ∈ b ↔ s ∈ r
    · papply members[x, s]
      · pexact hx
      · pexact cons
      · pexact hs
    phave related : s ∈ r ↔ (x ∈ d ∧ Q(d, x))
    · papply agree[x, s]
      · pexact hx
      · pexact cons
      · pexact hs
    pconstructor
    · pintro hb
      papply related
      papply membership
      pexact hb
    · pintro hdq
      papply membership
      papply related
      pexact hdq
  pexists b
  pconstructor
  · pexact lb
  · pintro x
    pconstructor
    · pintro hb
      papply test[x]
      · papply sub[x]
        pexact hb
      · pexact hb
    · pintro hdq
      papply test[x]
      · papply trans[d, x]
        · pexact hd
        · pcases hdq with ⟨member, _⟩
          pexact member
      · pexact hdq

/-- A coded section for each constructible domain suffices for the Separation instance in L. -/
fol_theorem separation_in_L_of_section (P : formula of 2) : ZF ⊢
    (separationSection P) → (separationInL P) := by
  pintro sections d ld bounded
  phave sectionForDomain : ∃ i a m t n e r, constructibleLevel(i, a) ∧ d ∈ a ∧
      finiteOrdinal(m) ∧ assignment(a, m, t) ∧ successor(m, n) ∧ finiteOrdinal(e) ∧
      formulaExtension(a, n, e, r) ∧
      ∀ x s, x ∈ a → prependAssignment(t, x, s) → assignment(a, n, s) →
        (s ∈ r ↔ (x ∈ d ∧ P(d, x)))
  · papply sections[d]
    pexact ld
  pcases sectionForDomain with ⟨i, a, m, t, n, e, r, level, hd, finite, params, succ,
    finiteCode, extension, agree⟩
  phave separated : ∃ b, L(b) ∧ ∀ x, x ∈ b ↔ (x ∈ d ∧ P(d, x))
  · papply (separation_in_L_of_formulaExtension P)[i, a, d, m, t, n, e, r]
    · pexact level
    · pexact hd
    · pexact finite
    · pexact params
    · pexact succ
    · pexact finiteCode
    · pexact extension
    · pexact agree
  pcases separated with ⟨b, lb, members⟩
  pintro denied
  papply denied[b]
  · pexact lb
  · pintro x lx
    pconstructor
    · pintro hx
      papply members[x]
      pexact hx
    · pintro hp
      papply members[x]
      pconstructor
      · papply bounded[x]
        · pexact lx
        · pexact hp
      · pexact hp

end FOL.ZF

/-! ## Propagating row truth sets across connectives -/

namespace FOL.SetTheory.Reflection

open Formula RowBounds IndexedRows OrdinalNumerals

theorem bound_equalPacked : ∀ i j, bound language (equalPacked i j) ≤ 1 := by
  intro i j
  let v := Term.var language
  let f := clampVars 1
  let U := packedCoordinate i
  let V := packedCoordinate j
  have fixed : subst f language (equalPacked i j) = equalPacked i j := by
    rw [equalPacked_eq i j, equalPackedCoordinates.subst f U V (v 0),
      subst_liftSlots f 2 U (bound_packedCoordinate i),
      subst_liftSlots f 2 V (bound_packedCoordinate j),
      Term.subst_var f language 0, clampVars_below 1 0 rfl]
  rw [← fixed]
  exact bound_subst_le f language 1 (bound_lift_clampVars 1 rfl) (equalPacked i j)

theorem bound_memPacked : ∀ i j, bound language (memPacked i j) ≤ 1 := by
  intro i j
  let v := Term.var language
  let f := clampVars 1
  let U := packedCoordinate i
  let V := packedCoordinate j
  have fixed : subst f language (memPacked i j) = memPacked i j := by
    rw [memPacked_eq i j, memPackedCoordinates.subst f U V (v 0),
      subst_liftSlots f 2 U (bound_packedCoordinate i),
      subst_liftSlots f 2 V (bound_packedCoordinate j),
      Term.subst_var f language 0, clampVars_below 1 0 rfl]
  rw [← fixed]
  exact bound_subst_le f language 1 (bound_lift_clampVars 1 rfl) (memPacked i j)

theorem atomLevel_of_bound : ∀ P, bound language P ≤ 1 →
    atomLevel P = packedAtomLevel P (Term.var language 1) (Term.var language 0) := by
  intro P hp
  rw [atomLevel, underOne, subst_consSubst_var_zero (shiftSubst language 3) P hp]

theorem atLevel_description : ∀ w p q, atLevel (description w p q) = q := by
  intro w p q
  change unpairRight (unpairRight (pair w (pair p q))) = q
  rw [unpairRight_pair w (pair p q), unpairRight_pair p q]

theorem atLevel_atomDescription : ∀ P, atLevel (atomDescription P) = atomLevel P := by
  intro P
  rw [atomDescription, atLevel_description falsum P (atomLevel P)]

theorem atLevel_impDescription : ∀ A B, atLevel (impDescription A B) =
    impAtLevel (atLevel A) (atLevel B) := by
  intro A B
  rw [impDescription, atLevel_description]

theorem atLevel_allDescription : ∀ A, atLevel (allDescription A) = allAtLevel (atLevel A) := by
  intro A
  rw [allDescription, atLevel_description]

theorem underTwo_of_bound : ∀ k P, bound language P ≤ 2 → underTwo k P = P := by
  intro k P hp
  rw [underTwo, subst_consSubst_var_zero_one (shiftSubst language (S (S k))) P hp]

theorem impAtLevel_of_bound : ∀ P Q, bound language P ≤ 2 → bound language Q ≤ 2 →
    impAtLevel P Q = packedLevelImp P Q (Term.var language 1) (Term.var language 0) := by
  intro P Q hp hq
  rw [impAtLevel, underTwo_of_bound 2 P hp, underTwo_of_bound 2 Q hq]

theorem allAtLevel_of_bound : ∀ P, bound language P ≤ 2 →
    allAtLevel P = allPackedLevel P (Term.var language 1) (Term.var language 0) := by
  intro P hp
  rw [allAtLevel, underTwo_of_bound 2 P hp]

theorem bound_atomLevel : ∀ P, bound language P ≤ 1 → bound language (atomLevel P) ≤ 2 := by
  intro P hp
  let v := Term.var language
  let f := clampVars 2
  let A := packedAtomLevel P (v 1) (v 0)
  rw [atomLevel_of_bound P hp]
  have fixed : subst f language A = A := by
    change subst f language (packedAtomLevel P (v 1) (v 0)) = A
    rw [packedAtomLevel.subst f P (v 1) (v 0), subst_liftSlots f 1 P hp,
      Term.subst_var f language 1, Term.subst_var f language 0,
      clampVars_below 2 1 rfl, clampVars_below 2 0 rfl]
  change bound language A ≤ 2
  rw [← fixed]
  exact bound_subst_le f language 2 (bound_lift_clampVars 2 rfl) A

theorem bound_impAtLevel : ∀ P Q, bound language P ≤ 2 → bound language Q ≤ 2 →
    bound language (impAtLevel P Q) ≤ 2 := by
  intro P Q hp hq
  let v := Term.var language
  let f := clampVars 2
  let A := packedLevelImp P Q (v 1) (v 0)
  rw [impAtLevel_of_bound P Q hp hq]
  have fixed : subst f language A = A := by
    change subst f language (packedLevelImp P Q (v 1) (v 0)) = A
    rw [packedLevelImp.subst f P Q (v 1) (v 0), subst_liftSlots f 2 P hp,
      subst_liftSlots f 2 Q hq, Term.subst_var f language 1, Term.subst_var f language 0,
      clampVars_below 2 1 rfl, clampVars_below 2 0 rfl]
  change bound language A ≤ 2
  rw [← fixed]
  exact bound_subst_le f language 2 (bound_lift_clampVars 2 rfl) A

theorem bound_allAtLevel : ∀ P, bound language P ≤ 2 →
    bound language (allAtLevel P) ≤ 2 := by
  intro P hp
  let v := Term.var language
  let f := clampVars 2
  let A := allPackedLevel P (v 1) (v 0)
  rw [allAtLevel_of_bound P hp]
  have fixed : subst f language A = A := by
    change subst f language (allPackedLevel P (v 1) (v 0)) = A
    rw [allPackedLevel.subst f P (v 1) (v 0), subst_liftSlots f 2 P hp,
      Term.subst_var f language 1, Term.subst_var f language 0,
      clampVars_below 2 1 rfl, clampVars_below 2 0 rfl]
  change bound language A ≤ 2
  rw [← fixed]
  exact bound_subst_le f language 2 (bound_lift_clampVars 2 rfl) A

/-- Every reflected level predicate has only its level and tuple arguments free. -/
theorem bound_atLevel_formulaDescription : ∀ A,
    bound language (atLevel (formulaDescription A)) ≤ 2 := by
  let B := fun A => bound language (atLevel (formulaDescription A))
  apply Formula.induction_of_bool (fun A => B A ≤ 2) (fun A => leb (B A) 2) language
  · intro A
    constructor
    · intro positive
      by_contra absent
      exact positive (and_right (leb_eq_zero (B A) 2) absent)
    · intro yes no
      exact and_left (leb_eq_zero (B A) 2) no yes
  · rw [formulaDescription_falsum, atLevel_atomDescription]
    apply bound_atomLevel falsum
    rw [bound_falsum language]
    exact zero_le 1
  · intro t u
    rw [formulaDescription, Formula.rec_equal _ _ _ _ language _ t u, atLevel_atomDescription]
    exact bound_atomLevel _ (bound_equalPacked (Term.arg language t) (Term.arg language u))
  · intro j xs hj
    rw [formulaDescription, Formula.rec_rel _ _ _ _ language _ j xs hj, atLevel_atomDescription]
    exact bound_atomLevel _
      (bound_memPacked (Term.arg language (unpairLeft xs)) (Term.arg language (unpairRight xs)))
  · intro A D hA hD
    rw [formulaDescription_imp A D, atLevel_impDescription]
    exact bound_impAtLevel _ _ hA hD
  · intro A hA
    rw [formulaDescription_all A, atLevel_allDescription]
    exact bound_allAtLevel _ hA

end FOL.SetTheory.Reflection

namespace FOL.ZF

open SetTheory Formula SetTheory.Reflection

/-- The reflected false predicate has a coded truth set for any matching row length. -/
theorem indexedRows_atom_false : ∀ k, Provable language isAxiom
    (indexedRowsClaim (rowTuple k) (atomLevel falsum) (finiteOrdinalNumeral k)) := by
  intro k
  have empty : bound language falsum ≤ 1 := by
    rw [bound_falsum language]
    exact zero_le 1
  rw [atomLevel_of_bound falsum empty]
  exact indexedRows_false k

/-- An indexed reflected equality predicate has a coded truth set when both indices are in range. -/
theorem indexedRows_atom_equal : ∀ k i j, i < k → j < k → Provable language isAxiom
    (indexedRowsClaim (rowTuple k) (atomLevel (equalPacked i j)) (finiteOrdinalNumeral k)) := by
  intro k i j hi hj
  rw [atomLevel_of_bound (equalPacked i j) (bound_equalPacked i j)]
  exact indexedRows_equal k i j hi hj

/-- A reflected membership test has a coded truth set when both indices are in range. -/
theorem indexedRows_atom_mem : ∀ k i j, i < k → j < k → Provable language isAxiom
    (indexedRowsClaim (rowTuple k) (atomLevel (memPacked i j)) (finiteOrdinalNumeral k)) := by
  intro k i j hi hj
  rw [atomLevel_of_bound (memPacked i j) (bound_memPacked i j)]
  exact indexedRows_mem k i j hi hj

fol_theorem indexedRows_imp_rule (M P Q : formula of 2) (N : formula of 1) : ZF ⊢
    (∀ n, N(n) → finiteOrdinal(n)) →
    (∀ a n, N(n) → (codedTupleRelation M P)(a, n)) →
    (∀ a n, N(n) → (codedTupleRelation M Q)(a, n)) →
    ∀ a n, N(n) → (codedTupleRelation M (packedLevelImp P Q))(a, n) := by
  pintro finite left right a n hn
  papply (codedTupleRelation_imp M P Q)[a, n]
  · papply finite[n]
    pexact hn
  · papply left[a, n]
    pexact hn
  · papply right[a, n]
    pexact hn

fol_theorem indexedRows_all_rule (M P : formula of 2) (N : formula of 1) : ZF ⊢
    (∀ n, N(n) → finiteOrdinal(n)) →
    (∀ a m, (finiteOrdinalNumeralStep N)(m) →
      (codedTupleRelation (extendedRowTuple M) P)(a, m)) →
    ∀ a n, N(n) → (codedTupleRelation M (allPackedLevel P))(a, n) := by
  pintro finite child a n hn
  pcases successor_exists[n] with ⟨m, succ⟩
  papply (codedTupleRelation_all M P)[a, n, m]
  · papply finite[n]
    pexact hn
  · pexact succ
  · papply child[a, m]
    pexists n
    pconstructor
    · pexact hn
    · pexact succ

namespace CodedReflection

open SetTheory.IndexedRows OrdinalNumerals

def scopedPredicate (P : Nat) : Nat := binarySlots 4 1 0 P

def deeperPredicate (P : Nat) : Nat := binarySlots 6 1 0 P

def impRule (M P Q N : Nat) : Nat :=
  let v := Term.var language;
  let C := scopedPredicate M;
  let D := unarySlot 2 N;
  let R := packedLevelImp (deeperPredicate P) (deeperPredicate Q) (v 1) (v 0);
  imp (finiteClaim (unarySlot 1 N))
    (imp (indexedRowsClaim C (scopedPredicate P) D)
      (imp (indexedRowsClaim C (scopedPredicate Q) D) (indexedRowsClaim C R D)))

def allRule (M P N : Nat) : Nat :=
  let v := Term.var language;
  let C := extendedRowTuple (deeperPredicate M) (v 1) (v 0);
  let D := finiteOrdinalNumeralStep (unarySlot 3 N) (v 0);
  let R := allPackedLevel (deeperPredicate P) (v 1) (v 0);
  imp (finiteClaim (unarySlot 1 N))
    (imp (indexedRowsClaim C (scopedPredicate P) D)
      (indexedRowsClaim (scopedPredicate M) R (unarySlot 2 N)))

theorem impRule_provable : ∀ M P Q N, Provable language isAxiom (impRule M P Q N) := by
  intro M P Q N
  exact indexedRows_imp_rule M P Q N

theorem allRule_provable : ∀ M P N, Provable language isAxiom (allRule M P N) := by
  intro M P N
  exact indexedRows_all_rule M P N

theorem scopedPredicate_eq : ∀ P, bound language P ≤ 2 → scopedPredicate P = P := by
  intro P hp
  exact binarySlots_id 4 P hp

theorem deeperPredicate_eq : ∀ P, bound language P ≤ 2 → deeperPredicate P = P := by
  intro P hp
  exact binarySlots_id 6 P hp

theorem impRule_eq : ∀ k P Q, bound language P ≤ 2 → bound language Q ≤ 2 →
    impRule (rowTuple k) P Q (finiteOrdinalNumeral k) =
      imp (finiteClaim (finiteOrdinalNumeral k))
        (imp (indexedRowsClaim (rowTuple k) P (finiteOrdinalNumeral k))
          (imp (indexedRowsClaim (rowTuple k) Q (finiteOrdinalNumeral k))
            (indexedRowsClaim (rowTuple k) (impAtLevel P Q) (finiteOrdinalNumeral k)))) := by
  intro k P Q hp hq
  let M := rowTuple k
  let N := finiteOrdinalNumeral k
  have hm := bound_rowTuple k
  have hn := bound_finiteOrdinalNumeral k
  rw [impRule, unarySlot_eq 1 N hn, unarySlot_eq 2 N hn,
    scopedPredicate_eq M hm, scopedPredicate_eq P hp, scopedPredicate_eq Q hq,
    deeperPredicate_eq P hp, deeperPredicate_eq Q hq, impAtLevel_of_bound P Q hp hq]

theorem allRule_eq : ∀ k P, bound language P ≤ 2 →
    allRule (rowTuple k) P (finiteOrdinalNumeral k) =
      imp (finiteClaim (finiteOrdinalNumeral k))
        (imp (indexedRowsClaim (rowTuple (S k)) P (finiteOrdinalNumeral (S k)))
          (indexedRowsClaim (rowTuple k) (allAtLevel P) (finiteOrdinalNumeral k))) := by
  intro k P hp
  let M := rowTuple k
  let N := finiteOrdinalNumeral k
  have hm := bound_rowTuple k
  have hn := bound_finiteOrdinalNumeral k
  rw [allRule, unarySlot_eq 1 N hn, unarySlot_eq 2 N hn, unarySlot_eq 3 N hn,
    scopedPredicate_eq M hm, scopedPredicate_eq P hp,
    deeperPredicate_eq M hm, deeperPredicate_eq P hp,
    rowTuple_succ k, finiteOrdinalNumeral_succ k, allAtLevel_of_bound P hp]

end CodedReflection

open CodedReflection OrdinalNumerals

/-- Implication combines the two coded truth sets at the same indexed row length. -/
theorem indexedRows_imp : ∀ k P Q, bound language P ≤ 2 → bound language Q ≤ 2 →
    Provable language isAxiom (indexedRowsClaim (rowTuple k) P (finiteOrdinalNumeral k)) →
    Provable language isAxiom (indexedRowsClaim (rowTuple k) Q (finiteOrdinalNumeral k)) →
    Provable language isAxiom
      (indexedRowsClaim (rowTuple k) (impAtLevel P Q) (finiteOrdinalNumeral k)) := by
  intro k P Q hp hq left right
  let M := rowTuple k
  let N := finiteOrdinalNumeral k
  have rule := CodedReflection.impRule_provable M P Q N
  rw [impRule_eq k P Q hp hq] at rule
  have step := Provable.mp language isAxiom (finiteClaim N) _ rule (finiteOrdinalNumeral_finite k)
  have premise := Provable.mp language isAxiom (indexedRowsClaim M P N) _ step left
  exact Provable.mp language isAxiom (indexedRowsClaim M Q N)
    (indexedRowsClaim M (impAtLevel P Q) N) premise right

/-- Universal quantification uses the coded truth set at the successor row length. -/
theorem indexedRows_all : ∀ k P, bound language P ≤ 2 →
    Provable language isAxiom
      (indexedRowsClaim (rowTuple (S k)) P (finiteOrdinalNumeral (S k))) →
    Provable language isAxiom
      (indexedRowsClaim (rowTuple k) (allAtLevel P) (finiteOrdinalNumeral k)) := by
  intro k P hp child
  let M := rowTuple k
  let N := finiteOrdinalNumeral k
  have rule := CodedReflection.allRule_provable M P N
  rw [allRule_eq k P hp] at rule
  have step := Provable.mp language isAxiom (finiteClaim N) _ rule (finiteOrdinalNumeral_finite k)
  exact Provable.mp language isAxiom
    (indexedRowsClaim (rowTuple (S k)) P (finiteOrdinalNumeral (S k)))
      (indexedRowsClaim M (allAtLevel P) N) step child

end FOL.ZF

/-! ## Compiling external formulas to internal row truth sets -/

namespace FOL.SetTheory.Reflection

open Formula

/-- The ZF assertion for a coded truth set at the specified numerical row length. -/
def rowTruth (k P : Nat) : Nat :=
  indexedRowsClaim (rowTuple k) P (finiteOrdinalNumeral k)

namespace TruthSetCompiler

def onFalse (w : Nat → Nat) : Nat → Nat := fun k =>
  pair (atomLevel falsum) (w k)

def onEqual (w : Nat → Nat → Nat → Nat) : Nat → Nat → Nat → Nat := fun k t u =>
  let i := Term.arg language t;
  let j := Term.arg language u;
  pair (atomLevel (equalPacked i j)) (w k i j)

def onMem (w : Nat → Nat → Nat → Nat) : Nat → Nat → Nat → Nat := fun k _ xs =>
  let i := Term.arg language (unpairLeft xs);
  let j := Term.arg language (unpairRight xs);
  pair (atomLevel (memPacked i j)) (w k i j)

def onImp (w : Nat → Nat → Nat → Nat → Nat → Nat) : Nat → Nat → Nat → Nat :=
  fun k x y =>
    let P := unpairLeft x;
    let Q := unpairLeft y;
    pair (impAtLevel P Q) (w k P Q (unpairRight x) (unpairRight y))

def onAll (w : Nat → Nat → Nat → Nat) : Nat → Nat → Nat := fun k x =>
  let P := unpairLeft x;
  pair (allAtLevel P) (w k P (unpairRight x))

/-- Compute the level predicate and its proof code, using k as the starting row length. -/
def compile (f : Nat → Nat) (e m : Nat → Nat → Nat → Nat)
    (p : Nat → Nat → Nat → Nat → Nat → Nat) (a : Nat → Nat → Nat → Nat) :
    Nat → Nat → Nat :=
  recWithDepth (onFalse f) (onEqual e) (onMem m) (onImp p) (onAll a) language

def Valid (A k D : Nat) : QFProp :=
  unpairLeft D = atLevel (formulaDescription A) ∧
    (bound language A ≤ k → IsProofOf language ZF.isAxiom
      (rowTruth k (atLevel (formulaDescription A))) (unpairRight D))

theorem valid_pair : ∀ A k P p, P = atLevel (formulaDescription A) →
    (bound language A ≤ k → IsProofOf language ZF.isAxiom (rowTruth k P) p) →
    Valid A k (pair P p) := by
  intro A k P p same checked
  change unpairLeft (pair P p) = atLevel (formulaDescription A) ∧
    (bound language A ≤ k → IsProofOf language ZF.isAxiom
      (rowTruth k (atLevel (formulaDescription A))) (unpairRight (pair P p)))
  rw [unpairLeft_pair P p, unpairRight_pair P p]
  constructor
  · exact same
  · intro h
    exact eq_subst (fun Q => IsProofOf language ZF.isAxiom (rowTruth k Q) p) same (checked h)

theorem term_index_lt : ∀ t k, Term.bound language t ≤ k → Term.arg language t < k := by
  intro t k h
  have code := eq_symm (var_eq_index t)
  rw [code, Term.arg_var language t]
  rw [code, Term.bound_var language t] at h
  exact h

theorem equal_indices_lt : ∀ t u k, bound language (equal language t u) ≤ k →
    Term.arg language t < k ∧ Term.arg language u < k := by
  intro t u k h
  rw [bound_equal language t u] at h
  constructor
  · exact term_index_lt t k (le_trans _ _ _ (le_max_left _ _) h)
  · exact term_index_lt u k (le_trans _ _ _ (le_max_right _ _) h)

theorem mem_indices_lt : ∀ j xs k, Language.IsRelation language j →
    bound language (rel language j xs) ≤ k →
    Term.arg language (unpairLeft xs) < k ∧ Term.arg language (unpairRight xs) < k := by
  intro j xs k hj h
  let t := unpairLeft xs
  let u := unpairRight xs
  have hj0 := eq_zero_of_isRelation j hj
  have htu : xs = pair t u := eq_symm (pair_unpair xs)
  rw [hj0, htu, bound_rel language 0 _ isRelation_mem, mem_arity,
    Tuple.map_two (Term.bound language), Tuple.max_two] at h
  constructor
  · exact term_index_lt t k (le_trans _ _ _ (le_max_left _ _) h)
  · exact term_index_lt u k (le_trans _ _ _ (le_max_right _ _) h)

theorem bound_all_child : ∀ A k, bound language (all A) ≤ k → bound language A ≤ S k := by
  intro A k h
  rw [bound_all language A] at h
  have remaining : pred (bound language A) - k = 0 := h
  rw [← pred_sub, ← sub_succ] at remaining
  exact remaining

theorem compile_valid (f : Nat → Nat) (e m : Nat → Nat → Nat → Nat)
    (p : Nat → Nat → Nat → Nat → Nat → Nat) (a : Nat → Nat → Nat → Nat) :
    (∀ k, IsProofOf language ZF.isAxiom (rowTruth k (atomLevel falsum)) (f k)) →
    (∀ k i j, i < k → j < k →
      IsProofOf language ZF.isAxiom (rowTruth k (atomLevel (equalPacked i j))) (e k i j)) →
    (∀ k i j, i < k → j < k →
      IsProofOf language ZF.isAxiom (rowTruth k (atomLevel (memPacked i j))) (m k i j)) →
    (∀ k P Q x y, bound language P ≤ 2 → bound language Q ≤ 2 →
      IsProofOf language ZF.isAxiom (rowTruth k P) x →
      IsProofOf language ZF.isAxiom (rowTruth k Q) y →
      IsProofOf language ZF.isAxiom (rowTruth k (impAtLevel P Q)) (p k P Q x y)) →
    (∀ k P x, bound language P ≤ 2 →
      IsProofOf language ZF.isAxiom (rowTruth (S k) P) x →
      IsProofOf language ZF.isAxiom (rowTruth k (allAtLevel P)) (a k P x)) →
    ∀ A k, Valid A k (compile f e m p a A k) := by
  intro fOk eOk mOk pOk aOk
  let run := compile f e m p a
  let level := fun A => atLevel (formulaDescription A)
  let checked := fun A k =>
    let proof := unpairRight (run A k);
    eqb (pair (isProof language ZF.isAxiom proof) (Proof.conclusion proof))
      (pair 1 (rowTruth k (level A)))
  let accepts := fun A k => band (eqb (unpairLeft (run A k)) (level A))
    (bimp (leb (bound language A) k) (checked A k))
  apply Formula.inductionWithDepth_of_bool (fun A k => Valid A k (run A k)) accepts language
  · intro A k
    let P := unpairLeft (run A k)
    let Q := level A
    let b := leb (bound language A) k
    let c := checked A k
    let x := unpairRight (run A k)
    have hb : ¬ b = 0 ↔ bound language A ≤ k := by
      constructor
      · intro yes
        exact and_left (leb_eq_one (bound language A) k)
          (and_right (bool_eq_one b (leb_bool (bound language A) k)) yes)
      · intro permitted
        exact and_left (bool_eq_one b (leb_bool (bound language A) k))
          (and_right (leb_eq_one (bound language A) k) permitted)
    have hc : ¬ c = 0 ↔ IsProofOf language ZF.isAxiom (rowTruth k Q) x := by
      let lhs := pair (isProof language ZF.isAxiom x) (Proof.conclusion x)
      let rhs := pair 1 (rowTruth k Q)
      constructor
      · intro yes
        exact pair_injective _ _ _ _ (and_left (eqb_ne_zero lhs rhs) yes)
      · intro yes
        exact and_right (eqb_ne_zero lhs rhs) (eq_congr₂ pair (and_left yes) (and_right yes))
    have hBand := band_eq_one (eqb P Q) (bimp b c)
    have bImp := bimp_eq_one b c
    have impBool := bool_eq_one (bimp b c) (bimp_bool b c)
    have bandBool := bool_eq_one (accepts A k) (band_bool (eqb P Q) (bimp b c))
    change ¬ accepts A k = 0 ↔ (P = Q ∧
      (bound language A ≤ k → IsProofOf language ZF.isAxiom (rowTruth k Q) x))
    constructor
    · intro yes
      have both := and_left hBand (and_right bandBool yes)
      constructor
      · exact and_left (eqb_ne_zero P Q) (and_left both)
      · intro permitted
        exact and_left hc (and_left bImp (and_right impBool (and_right both))
          (and_right hb permitted))
    · intro valid
      apply and_left bandBool
      apply and_right hBand
      constructor
      · exact and_right (eqb_ne_zero P Q) (and_left valid)
      · apply and_left impBool
        apply and_right bImp
        intro permitted
        exact and_right hc (and_right valid (and_left hb permitted))
  · intro k
    rw [compile, recWithDepth_falsum _ _ _ _ _ language k]
    apply valid_pair falsum k (atomLevel falsum) (f k)
    · rw [formulaDescription_falsum, atLevel_atomDescription]
    · intro h
      exact fOk k
  · intro t u k
    rw [compile, recWithDepth_equal _ _ _ _ _ language t u k]
    let i := Term.arg language t
    let j := Term.arg language u
    let P := atomLevel (equalPacked i j)
    apply valid_pair (equal language t u) k P (e k i j)
    · rw [formulaDescription, Formula.rec_equal _ _ _ _ language _ t u, atLevel_atomDescription]
    · intro h
      have both := equal_indices_lt t u k h
      exact eOk k i j (and_left both) (and_right both)
  · intro j xs k hj
    rw [compile, recWithDepth_rel _ _ _ _ _ language j xs k hj]
    let i := Term.arg language (unpairLeft xs)
    let l := Term.arg language (unpairRight xs)
    let P := atomLevel (memPacked i l)
    apply valid_pair (rel language j xs) k P (m k i l)
    · rw [formulaDescription, Formula.rec_rel _ _ _ _ language _ j xs hj, atLevel_atomDescription]
    · intro h
      have both := mem_indices_lt j xs k hj h
      exact mOk k i l (and_left both) (and_right both)
  · intro A B k hA hB
    rw [compile, recWithDepth_imp _ _ _ _ _ language A B k]
    let x := run A k
    let y := run B k
    let P := unpairLeft x
    let Q := unpairLeft y
    let r := unpairRight x
    let s := unpairRight y
    have vx := hA k (le_refl k)
    have vy := hB k (le_refl k)
    have ax : P = level A := and_left vx
    have ay : Q = level B := and_left vy
    apply valid_pair (imp A B) k (impAtLevel P Q) (p k P Q r s)
    · rw [formulaDescription_imp, atLevel_impDescription, ax, ay]
    · intro h
      rw [bound_imp language A B] at h
      rw [ax, ay]
      exact pOk k (level A) (level B) r s
        (bound_atLevel_formulaDescription A) (bound_atLevel_formulaDescription B)
        (and_right vx (le_trans _ _ _ (le_max_left _ _) h))
        (and_right vy (le_trans _ _ _ (le_max_right _ _) h))
  · intro A k hA
    rw [compile, recWithDepth_all _ _ _ _ _ language A k]
    let x := run A (S k)
    let P := unpairLeft x
    let r := unpairRight x
    have vx := hA (S k) (le_refl (S k))
    have ax : P = level A := and_left vx
    apply valid_pair (all A) k (allAtLevel P) (a k P r)
    · rw [formulaDescription_all, atLevel_allDescription, ax]
    · intro h
      rw [ax]
      exact aOk k (level A) r (bound_atLevel_formulaDescription A)
        (and_right vx (bound_all_child A k h))

end TruthSetCompiler

end FOL.SetTheory.Reflection

namespace FOL.ZF

open SetTheory Formula SetTheory.Reflection SetTheory.Reflection.TruthSetCompiler

namespace CodedReflection

open SetTheory.IndexedRows SetTheory.AtomicRows OrdinalNumerals

def proveFalse (rule finite k : Nat) : Nat :=
  Proof.mp (rowTruth k (atomLevel falsum)) rule finite

def proveAtom (P k i j rule finite existsI existsJ memI memJ lookupI lookupJ : Nat) : Nat :=
  let result := rowTruth k (atomLevel P);
  let I := finiteOrdinalNumeral i;
  let J := finiteOrdinalNumeral j;
  let L1 := rowLookup k i;
  let L2 := rowLookup k j;
  let B1 := numeralMem i k;
  let B2 := numeralMem j k;
  let p := Proof.mp (imp (existsClaim I) (imp (existsClaim J)
    (imp B1 (imp B2 (imp L1 (imp L2 result)))))) rule finite;
  let p := Proof.mp (imp (existsClaim J) (imp B1 (imp B2 (imp L1 (imp L2 result))))) p existsI;
  let p := Proof.mp (imp B1 (imp B2 (imp L1 (imp L2 result)))) p existsJ;
  let p := Proof.mp (imp B2 (imp L1 (imp L2 result))) p memI;
  let p := Proof.mp (imp L1 (imp L2 result)) p memJ;
  let p := Proof.mp (imp L2 result) p lookupI;
  Proof.mp result p lookupJ

def proveImp (k P Q rule finite p q : Nat) : Nat :=
  let result := rowTruth k (impAtLevel P Q);
  let step := Proof.mp (imp (rowTruth k P) (imp (rowTruth k Q) result)) rule finite;
  Proof.mp result (Proof.mp (imp (rowTruth k Q) result) step p) q

def proveAll (k P rule finite p : Nat) : Nat :=
  let result := rowTruth k (allAtLevel P);
  let step := Proof.mp (imp (rowTruth (S k) P) result) rule finite;
  Proof.mp result step p

theorem proveFalse_valid : ∀ k rule finite,
    IsProofOf language isAxiom
      (imp (finiteClaim (unarySlot 1 (finiteOrdinalNumeral k)))
        (indexedRowsClaim (binarySlots 4 1 0 (rowTuple k)) falsum
          (unarySlot 2 (finiteOrdinalNumeral k)))) rule →
    IsProofOf language isAxiom (finiteClaim (finiteOrdinalNumeral k)) finite →
    IsProofOf language isAxiom (rowTruth k (atomLevel falsum)) (proveFalse rule finite k) := by
  intro k rule finite hRule hFinite
  let M := rowTuple k
  let N := finiteOrdinalNumeral k
  let v := Term.var language
  have hb := bound_finiteOrdinalNumeral k
  have empty : bound language falsum ≤ 1 := by
    rw [bound_falsum language]
    exact zero_le 1
  have code : rowTruth k (atomLevel falsum) = indexedRowsClaim M falsum N := by
    rw [rowTruth, atomLevel_of_bound falsum empty, packedAtomLevel,
      subst_falsum (consSubst (v 0) (shiftSubst language 0))]
  rw [unarySlot_eq 1 N hb, unarySlot_eq 2 N hb, binarySlots_id 4 M (bound_rowTuple k),
    ← code] at hRule
  exact IsProofOf.mp language isAxiom (finiteClaim N) (rowTruth k (atomLevel falsum))
    rule finite hRule hFinite

theorem proveAtom_valid (T : Nat → Nat → Nat) :
    ∀ k i j P rule finite existsI existsJ memI memJ lookupI lookupJ,
    P = T (packedCoordinate i) (packedCoordinate j) → bound language P ≤ 1 →
    IsProofOf language isAxiom (indexedAtomRule T (rowTuple k) (packedCoordinate i)
      (packedCoordinate j) (finiteOrdinalNumeral k) (finiteOrdinalNumeral i)
      (finiteOrdinalNumeral j)) rule →
    IsProofOf language isAxiom (finiteClaim (finiteOrdinalNumeral k)) finite →
    IsProofOf language isAxiom (existsClaim (finiteOrdinalNumeral i)) existsI →
    IsProofOf language isAxiom (existsClaim (finiteOrdinalNumeral j)) existsJ →
    IsProofOf language isAxiom (numeralMem i k) memI →
    IsProofOf language isAxiom (numeralMem j k) memJ →
    IsProofOf language isAxiom (rowLookup k i) lookupI →
    IsProofOf language isAxiom (rowLookup k j) lookupJ →
    IsProofOf language isAxiom (rowTruth k (atomLevel P))
      (proveAtom P k i j rule finite existsI existsJ memI memJ lookupI lookupJ) := by
  intro k i j P rule finite existsI existsJ memI memJ lookupI lookupJ
    code bounded hr hf hei hej hmi hmj hli hlj
  let M := rowTuple k
  let K := finiteOrdinalNumeral k
  let I := finiteOrdinalNumeral i
  let J := finiteOrdinalNumeral j
  let U := packedCoordinate i
  let V := packedCoordinate j
  let Q := packedAtomLevel (T U V) (Term.var language 1) (Term.var language 0)
  let A := rowTruth k (atomLevel P)
  let L1 := rowLookup k i
  let L2 := rowLookup k j
  let B1 := numeralMem i k
  let B2 := numeralMem j k
  have same : indexedRowsClaim M Q K = A := by
    change indexedRowsClaim M Q K = rowTruth k (atomLevel P)
    rw [rowTruth, atomLevel_of_bound P bounded, code]
  rw [indexedAtomRule_eq T k i j, indexedAtomPremises, same] at hr
  have p1 := IsProofOf.mp language isAxiom (finiteClaim K)
    (imp (existsClaim I) (imp (existsClaim J) (imp B1 (imp B2 (imp L1 (imp L2 A))))))
    _ _ hr hf
  have p2 := IsProofOf.mp language isAxiom (existsClaim I)
    (imp (existsClaim J) (imp B1 (imp B2 (imp L1 (imp L2 A))))) _ _ p1 hei
  have p3 := IsProofOf.mp language isAxiom (existsClaim J)
    (imp B1 (imp B2 (imp L1 (imp L2 A)))) _ _ p2 hej
  have p4 := IsProofOf.mp language isAxiom B1 (imp B2 (imp L1 (imp L2 A))) _ _ p3 hmi
  have p5 := IsProofOf.mp language isAxiom B2 (imp L1 (imp L2 A)) _ _ p4 hmj
  have p6 := IsProofOf.mp language isAxiom L1 (imp L2 A) _ _ p5 hli
  exact IsProofOf.mp language isAxiom L2 A _ _ p6 hlj

theorem proveImp_valid : ∀ k P Q rule finite p q,
    bound language P ≤ 2 → bound language Q ≤ 2 →
    IsProofOf language isAxiom (impRule (rowTuple k) P Q (finiteOrdinalNumeral k)) rule →
    IsProofOf language isAxiom (finiteClaim (finiteOrdinalNumeral k)) finite →
    IsProofOf language isAxiom (rowTruth k P) p →
    IsProofOf language isAxiom (rowTruth k Q) q →
    IsProofOf language isAxiom (rowTruth k (impAtLevel P Q)) (proveImp k P Q rule finite p q) := by
  intro k P Q rule finite p q bp bq hr hf hp hq
  rw [impRule_eq k P Q bp bq] at hr
  let A := rowTruth k (impAtLevel P Q)
  have step := IsProofOf.mp language isAxiom (finiteClaim (finiteOrdinalNumeral k))
    (imp (rowTruth k P) (imp (rowTruth k Q) A)) _ _ hr hf
  have next := IsProofOf.mp language isAxiom (rowTruth k P) (imp (rowTruth k Q) A) _ _ step hp
  exact IsProofOf.mp language isAxiom (rowTruth k Q) A _ _ next hq

theorem proveAll_valid : ∀ k P rule finite p, bound language P ≤ 2 →
    IsProofOf language isAxiom (allRule (rowTuple k) P (finiteOrdinalNumeral k)) rule →
    IsProofOf language isAxiom (finiteClaim (finiteOrdinalNumeral k)) finite →
    IsProofOf language isAxiom (rowTruth (S k) P) p →
    IsProofOf language isAxiom (rowTruth k (allAtLevel P)) (proveAll k P rule finite p) := by
  intro k P rule finite p bp hr hf hp
  rw [allRule_eq k P bp] at hr
  let A := rowTruth k (allAtLevel P)
  have step := IsProofOf.mp language isAxiom (finiteClaim (finiteOrdinalNumeral k))
    (imp (rowTruth (S k) P) A) _ _ hr hf
  exact IsProofOf.mp language isAxiom (rowTruth (S k) P) A _ _ step hp

end CodedReflection

open CodedReflection OrdinalNumerals SetTheory.AtomicRows

extract_scoped_witness indexedFalseRule indexedAtomRule_equal indexedAtomRule_mem
  CodedReflection.impRule_provable CodedReflection.allRule_provable
  finiteOrdinalNumeral_exists finiteOrdinalNumeral_mem rowTuple_lookup

/-- Every reflected predicate has a ZF-provable coded truth set for rows covering its free slots. -/
theorem rowTruth_formulaDescription : ∀ A k, bound language A ≤ k →
    Provable language isAxiom (rowTruth k (atLevel (formulaDescription A))) := by
  obtain_witness
    fRule, hfRule from indexedFalseRule
    eRule, heRule from indexedAtomRule_equal
    mRule, hmRule from indexedAtomRule_mem
    pRule, hpRule from CodedReflection.impRule_provable
    aRule, haRule from CodedReflection.allRule_provable
    finite, hFinite from finiteOrdinalNumeral_finite
    existsN, hExists from finiteOrdinalNumeral_exists
    mem, hMem from finiteOrdinalNumeral_mem
    lookup, hLookup from rowTuple_lookup
  let f := fun k => proveFalse (fRule (rowTuple k) (finiteOrdinalNumeral k)) (finite k) k
  let e := fun k i j => proveAtom (equalPacked i j) k i j
    (eRule (rowTuple k) (packedCoordinate i) (packedCoordinate j) (finiteOrdinalNumeral k)
      (finiteOrdinalNumeral i) (finiteOrdinalNumeral j))
    (finite k) (existsN i) (existsN j) (mem k i) (mem k j) (lookup k i) (lookup k j)
  let m := fun k i j => proveAtom (memPacked i j) k i j
    (mRule (rowTuple k) (packedCoordinate i) (packedCoordinate j) (finiteOrdinalNumeral k)
      (finiteOrdinalNumeral i) (finiteOrdinalNumeral j))
    (finite k) (existsN i) (existsN j) (mem k i) (mem k j) (lookup k i) (lookup k j)
  let p := fun k P Q x y => proveImp k P Q
    (pRule (rowTuple k) P Q (finiteOrdinalNumeral k)) (finite k) x y
  let a := fun k P x => proveAll k P
    (aRule (rowTuple k) P (finiteOrdinalNumeral k)) (finite k) x
  have hf : ∀ k, IsProofOf language isAxiom (rowTruth k (atomLevel falsum)) (f k) := by
    intro k
    exact proveFalse_valid k _ _ (hfRule (rowTuple k) (finiteOrdinalNumeral k)) (hFinite k)
  have he : ∀ k i j, i < k → j < k →
      IsProofOf language isAxiom (rowTruth k (atomLevel (equalPacked i j))) (e k i j) := by
    intro k i j hi hj
    exact proveAtom_valid equalTest k i j _ _ _ _ _ _ _ _ _
      (equalPacked_eq i j) (bound_equalPacked i j)
      (heRule (rowTuple k) (packedCoordinate i) (packedCoordinate j) (finiteOrdinalNumeral k)
        (finiteOrdinalNumeral i) (finiteOrdinalNumeral j))
      (hFinite k) (hExists i) (hExists j) (hMem k i hi) (hMem k j hj)
      (hLookup k i hi) (hLookup k j hj)
  have hm : ∀ k i j, i < k → j < k →
      IsProofOf language isAxiom (rowTruth k (atomLevel (memPacked i j))) (m k i j) := by
    intro k i j hi hj
    exact proveAtom_valid memTest k i j _ _ _ _ _ _ _ _ _
      (memPacked_eq i j) (bound_memPacked i j)
      (hmRule (rowTuple k) (packedCoordinate i) (packedCoordinate j) (finiteOrdinalNumeral k)
        (finiteOrdinalNumeral i) (finiteOrdinalNumeral j))
      (hFinite k) (hExists i) (hExists j) (hMem k i hi) (hMem k j hj)
      (hLookup k i hi) (hLookup k j hj)
  have hp : ∀ k P Q x y, bound language P ≤ 2 → bound language Q ≤ 2 →
      IsProofOf language isAxiom (rowTruth k P) x →
      IsProofOf language isAxiom (rowTruth k Q) y →
      IsProofOf language isAxiom (rowTruth k (impAtLevel P Q)) (p k P Q x y) := by
    intro k P Q x y bp bq hx hy
    exact proveImp_valid k P Q _ _ x y bp bq
      (hpRule (rowTuple k) P Q (finiteOrdinalNumeral k)) (hFinite k) hx hy
  have ha : ∀ k P x, bound language P ≤ 2 →
      IsProofOf language isAxiom (rowTruth (S k) P) x →
      IsProofOf language isAxiom (rowTruth k (allAtLevel P)) (a k P x) := by
    intro k P x bp hx
    exact proveAll_valid k P _ _ x bp
      (haRule (rowTuple k) P (finiteOrdinalNumeral k)) (hFinite k) hx
  intro A k h
  let run := compile f e m p a
  have valid := compile_valid f e m p a hf he hm hp ha A k
  exact (unpairRight (run A k), and_right valid h)

end FOL.ZF

/-! ## Coded sections for reflected Separation predicates -/

namespace FOL.SetTheory

/-- The coded section data over a specified level a for the domain d and predicate P. -/
fol_def codedSectionData over SetTheory (P : formula of 2) : formula of 2 := fun a d =>
  ∃ n p m e r, finiteOrdinal(n) ∧ assignment(a, n, p) ∧ successor(n, m) ∧
    finiteOrdinal(e) ∧ formulaExtension(a, m, e, r) ∧
    ∀ x s, x ∈ a → prependAssignment(p, x, s) → assignment(a, m, s) →
      (s ∈ r ↔ (x ∈ d ∧ P(d, x)))

/-- The inner section assertion after choosing the level and parameter tuple. -/
fol_def sectionRowsTarget over SetTheory (Q P : formula of 2) (D : formula of 1) : formula :=
  ∀ i a d t, constructibleLevel(i, a) → t ∈ a → D(t) →
    (∀ x f, x ∈ a → orderedPair(x, t, f) → (Q(a, f) ↔ (x ∈ d ∧ P(d, x)))) →
    (codedSectionData P)(a, d)

namespace SectionRows

open Formula IndexedRows NumeralOrder RowExistence

def matchingCode (M N D : Nat) : Nat :=
  let v := Term.var language;
  all (all (all (imp (transitive (v 2)) (imp (OrdinalNumerals.memberVar 0 2)
    (imp N (imp D (assignmentResult M)))))))

def matchingAssumption (M N D : Nat) : Nat :=
  matchingCode (binarySlots 4 0 1 M) (firstSlot 3 N) (unarySlot 3 D)

def truthAssumption (M Q N : Nat) : Nat :=
  let v := Term.var language;
  indexedRowsClaim (extendedRowTuple (binarySlots 6 1 0 M) (v 1) (v 0))
    (binarySlots 4 1 0 Q) (finiteOrdinalNumeralStep (unarySlot 3 N) (v 0))

def sectionRule (M Q P N D : Nat) : Nat :=
  imp (ZF.OrdinalNumerals.existsClaim (unarySlot 1 N))
    (imp (matchingAssumption M N D) (imp (truthAssumption M Q N) (sectionRowsTarget Q P D)))

theorem truthAssumption_eq : ∀ k Q, bound language Q ≤ 2 →
    truthAssumption (rowTuple k) Q (finiteOrdinalNumeral k) = Reflection.rowTruth (S k) Q := by
  intro k Q hQ
  let M := rowTuple k
  let N := finiteOrdinalNumeral k
  rw [truthAssumption, binarySlots_id 6 M (bound_rowTuple k), binarySlots_id 4 Q hQ,
    unarySlot_eq 3 N (bound_finiteOrdinalNumeral k), Reflection.rowTruth,
    rowTuple_succ k, finiteOrdinalNumeral_succ k]

theorem matchingAssumption_succ : ∀ k,
    matchingAssumption (rowTuple (S k)) (finiteOrdinalNumeral (S k))
      (ex (packedCoordinate k)) = rowExistence k := by
  intro k
  let M := rowTuple (S k)
  let N := finiteOrdinalNumeral (S k)
  let P := packedCoordinate k
  have deep : bound language (ex P) ≤ 1 :=
    PackedCoordinates.bound_ex_le P 1 (bound_packedCoordinate k)
  rw [matchingAssumption, binarySlots_eq 4 0 0 1 M (bound_rowTuple (S k)),
    firstSlot_eq 3 0 N (bound_finiteOrdinalNumeral (S k)), unarySlot_eq 3 (ex P) deep,
    rowExistence_eq k]
  rfl

theorem matchingAssumption_zero :
    matchingAssumption (rowTuple 0) (finiteOrdinalNumeral 0) (neg falsum) =
      matchingCode (emptyRowTuple (Term.var language 0) (Term.var language 1))
        (isEmpty (Term.var language 1)) (neg falsum) := by
  have closed : bound language (neg falsum) ≤ 1 := by
    rw [PackedCoordinates.bound_neg, bound_falsum language]
    exact zero_le 1
  rw [matchingAssumption, binarySlots_eq 4 0 0 1 (rowTuple 0) (bound_rowTuple 0),
    firstSlot_eq 3 0 (finiteOrdinalNumeral 0) (bound_finiteOrdinalNumeral 0),
    unarySlot_eq 3 (neg falsum) closed, rowTuple_reversed_zero, firstSlot_zero]

end SectionRows

end FOL.SetTheory

namespace FOL.ZF

open SetTheory

/-- A reflected tuple test gives a coded section when the parameter row can be formed
and the coded truth set is available at the successor length. -/
fol_theorem codedSectionData_of_matching (M Q P : formula of 2) (N D : formula of 1) : ZF ⊢
    (∃ n, N(n) ∧ finiteOrdinal(n)) →
    (∀ a n t, transitive(a) → t ∈ a → N(n) → D(t) →
      ∃ p, assignment(a, n, p) ∧ M(p, t)) →
    (∀ a m, (finiteOrdinalNumeralStep N)(m) →
      (codedTupleRelation (extendedRowTuple M) Q)(a, m)) →
    ∀ i a d t, constructibleLevel(i, a) → t ∈ a → D(t) →
      (∀ x f, x ∈ a → orderedPair(x, t, f) → (Q(a, f) ↔ (x ∈ d ∧ P(d, x)))) →
      (codedSectionData P)(a, d) := by
  pintro numeral matching truth i a d t level ht deep evaluate
  pcases numeral with ⟨n, hn, finite⟩
  phave trans : transitive(a)
  · papply level_transitive_and_contains_earlier[i, a]
    pexact level
  phave tail : ∃ p, assignment(a, n, p) ∧ M(p, t)
  · papply matching[a, n, t]
    · pexact trans
    · pexact ht
    · pexact hn
    · pexact deep
  pcases tail with ⟨p, assigned, matched⟩
  pcases successor_exists[n] with ⟨m, next⟩
  phave coded : ∃ e r, finiteOrdinal(e) ∧ formulaExtension(a, m, e, r) ∧
      ∀ x s, x ∈ a → prependAssignment(p, x, s) → assignment(a, m, s) →
        (s ∈ r ↔ (x ∈ d ∧ P(d, x)))
  · papply (section_of_codedTupleRelation M Q P)[a, m, p, t, d]
    · pexact matched
    · papply truth[a, m]
      pexists n
      pconstructor
      · pexact hn
      · pexact next
    · pexact evaluate
  pcases coded with ⟨e, r, formula, extension, agree⟩
  pexists n
  pexists p
  pexists m
  pexists e
  pexists r
  pconstructor
  · pexact finite
  pconstructor
  · pexact assigned
  pconstructor
  · pexact next
  pconstructor
  · pexact formula
  pconstructor
  · pexact extension
  · pexact agree

fol_theorem sectionRows_matching_zero_rule : ZF ⊢
    ∀ a n t, transitive(a) → t ∈ a → isEmpty(n) → ¬ ⊥ →
    ∃ p, assignment(a, n, p) ∧ emptyRowTuple(p, t) := by
  pintro a n t trans member empty triv
  papply rowExistence_zero_rule[a, n, t]
  pexact empty

open Formula SetTheory.SectionRows SetTheory.IndexedRows OrdinalNumerals Reflection

theorem sectionRule_provable : ∀ M Q P N D,
    Provable language isAxiom (sectionRule M Q P N D) := by
  intro M Q P N D
  exact codedSectionData_of_matching M Q P N D

/-- At positive parameter length, a coded truth set over the successor length yields the
section for every level and parameter tuple satisfying the stated conditions. -/
theorem sectionRows_of_rowTruth_succ : ∀ k Q P, bound language Q ≤ 2 →
    Provable language isAxiom (rowTruth (S (S k)) Q) →
    Provable language isAxiom (sectionRowsTarget Q P (ex (packedCoordinate k))) := by
  intro k Q P hQ truth
  let n := S k
  let M := rowTuple n
  let N := finiteOrdinalNumeral n
  let D := ex (packedCoordinate k)
  let C := sectionRowsTarget Q P D
  have proof := sectionRule_provable M Q P N D
  rw [sectionRule, unarySlot_eq 1 N (bound_finiteOrdinalNumeral n),
    matchingAssumption_succ k, truthAssumption_eq n Q hQ] at proof
  have next := Provable.mp language isAxiom (existsClaim N) _ proof (finiteOrdinalNumeral_exists n)
  have last := Provable.mp language isAxiom (rowExistence k) (imp (rowTruth (S n) Q) C)
    next (rowTuple_exists_succ k)
  exact Provable.mp language isAxiom (rowTruth (S n) Q) C last truth

/-- There is no coordinate condition on the original tuple when the parameter row is empty. -/
theorem sectionRows_of_rowTruth_zero : ∀ Q P, bound language Q ≤ 2 →
    Provable language isAxiom (rowTruth 1 Q) →
    Provable language isAxiom (sectionRowsTarget Q P (neg falsum)) := by
  intro Q P hQ truth
  let M := rowTuple 0
  let N := finiteOrdinalNumeral 0
  let D := neg falsum
  let C := sectionRowsTarget Q P D
  have proof := sectionRule_provable M Q P N D
  rw [sectionRule, unarySlot_eq 1 N (bound_finiteOrdinalNumeral 0),
    matchingAssumption_zero, truthAssumption_eq 0 Q hQ] at proof
  have next := Provable.mp language isAxiom (existsClaim N) _ proof (finiteOrdinalNumeral_exists 0)
  let v := Term.var language
  let R := matchingCode (emptyRowTuple (v 0) (v 1)) (isEmpty (v 1)) D
  have hR : Provable language isAxiom R := sectionRows_matching_zero_rule
  have last := Provable.mp language isAxiom R (imp (rowTruth 1 Q) C) next hR
  exact Provable.mp language isAxiom (rowTruth 1 Q) C last truth

/-- An in-range reflected formula supplies the coded section for a nonempty parameter row. -/
theorem sectionRows_of_reflection_succ : ∀ A k P, bound language A ≤ S (S k) →
    Provable language isAxiom
      (sectionRowsTarget (atLevel (formulaDescription A)) P (ex (packedCoordinate k))) := by
  intro A k P h
  exact sectionRows_of_rowTruth_succ k (atLevel (formulaDescription A)) P
    (bound_atLevel_formulaDescription A) (rowTruth_formulaDescription A (S (S k)) h)

/-- A reflected formula using at most the tested slot needs no parameter row. -/
theorem sectionRows_of_reflection_zero : ∀ A P, bound language A ≤ 1 →
    Provable language isAxiom (sectionRowsTarget (atLevel (formulaDescription A)) P (neg falsum)) :=
  by
  intro A P h
  exact sectionRows_of_rowTruth_zero (atLevel (formulaDescription A)) P
    (bound_atLevel_formulaDescription A) (rowTruth_formulaDescription A 1 h)

end FOL.ZF

end
