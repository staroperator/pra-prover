module

public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.ZF.RowMatching
meta import PRAProver.Library.Tactic.Witness.Scoped

/-!
# Separation in L from reflected truth-set sections

This module compiles any reflected formula into an internal formula code over a reflecting
level `L_β`, extracts the resulting truth-set section as an element of `L_{β+1}`, and proves
that such coded sections yield Separation in `L`.

The reduction theorem `ZF.separation_in_L_of_section` shows that an instance of Separation in
`L` holds once every constructible domain has a coded truth-set section over some level `L_β`.
The last section proves the coded section assertions over `L_β` from reflection:
`ZF.sectionRows_of_reflection_succ` handles predicates with extra parameters and
`ZF.sectionRows_of_reflection_zero` handles predicates without extra parameters.
-/

pra

/-! ## Separation from coded sections over a level -/

namespace FOL.SetTheory

/-- Every constructible domain belongs to a level with a coded truth set and a finite
parameter assignment whose section tests membership in the domain and `P`. -/
fol_def separationSection over SetTheory (P : formula of 2) : formula :=
  ∀ d, L(d) → ∃ i a m t n e r, constructibleLevel i a ∧ d ∈ a ∧ finiteOrdinal m ∧
    assignment a m t ∧ successor m n ∧ finiteOrdinal e ∧
    formulaExtension a n e r ∧
    ∀ x s, x ∈ a → prependAssignment t x s → assignment a n s →
      (s ∈ r ↔ x ∈ d ∧ P(d, x))

/-- The Separation instance for a predicate `P` bounded by the domain, with all quantifiers
restricted to constructible sets. -/
fol_def separationInL over SetTheory (P : formula of 2) : formula :=
  ∀ d, L(d) → (∀ x, L(x) → P(d, x) → x ∈ d) →
    ¬ ∀ r, L(r) → ¬ ∀ x, L(x) → (x ∈ r ↔ P(d, x))

end FOL.SetTheory

namespace FOL.ZF

open SetTheory

/-- If a definable relation on assignments tests membership in the domain and the predicate
`Q`, its section at the given parameter assignment is the subset of the domain satisfying
`Q`. The domain belongs to the level so its members can serve as the first coordinate. -/
fol_theorem separation_in_L_of_definesRelation (P : formula of 1) (Q : formula of 2) :
    ZF ⊢ ∀ i a d m p n, constructibleLevel i a → d ∈ a → finiteOrdinal m →
      assignment a m p → successor m n → (definesRelation P)(a, n) →
      (∀ x s, x ∈ a → prependAssignment p x s → assignment a n s →
        (P(s) ↔ x ∈ d ∧ Q(d, x))) →
      ∃ b, L(b) ∧ ∀ x, x ∈ b ↔ x ∈ d ∧ Q(d, x) := by
  pintro i a d m p n level hd finite params succ defined agree
  pcases level_transitive_and_contains_earlier(i, a)[level] with ⟨trans, _⟩
  phave subset : ∃ b, ∀ x, x ∈ b ↔ x ∈ d ∧ Q(d, x)
  · papply (separate_bounded_predicate (fun x => x ∈ d ∧ Q(d, x)))(d)
    pintro x ⟨member, _⟩
    pexact member
  pcases subset with ⟨b, members⟩
  pexists b
  pconstructor
  · papply constructible_of_definableSubset(i, a, b)[level]
    papply (definableSubset_of_relation P)(a, b, m, p, n)[finite, params, succ, defined]
    · pintro x hx
      pexact trans(d, x)[hd, and_left[and_left[members(x), hx]]]
    · pintro x s hx prepended row
      phave test : P(s) ↔ x ∈ d ∧ Q(d, x) := agree(x, s)[hx, prepended, row]
      pconstructor
      · pintro hp
        pexact and_right[members(x), and_left[test, hp]]
      · pintro hb
        pexact and_right[test, and_left[members(x), hb]]
  · pexact members

/-- Sectioning a coded truth set at a fixed assignment gives a constructible subset of
the level. Its membership test uses any assignment that extends the fixed one. -/
fol_theorem constructible_section_of_formulaExtension : ZF ⊢
    ∀ i a m p n e r, constructibleLevel i a → finiteOrdinal m →
      assignment a m p → successor m n → finiteOrdinal e →
      formulaExtension a n e r →
      ∃ b, L(b) ∧ (∀ x, x ∈ b → x ∈ a) ∧
        ∀ x s, x ∈ a → prependAssignment p x s → assignment a n s →
          (x ∈ b ↔ s ∈ r) := by
  pintro i a m p n e r level finite params succ finiteCode extension
  phave rows := assignment_of_mem_formulaExtension(a, n, e, r)[extension]
  pcases (separate (fun domain x => ∃ s, prependAssignment p x s ∧ s ∈ r))(a)
    with ⟨b, members⟩
  pexists b
  pconstructor
  · pexact constructible_of_definableSubset(i, a, b)[level,
        ⟨m, p, n, e, r, finite, params, succ, finiteCode, extension, members⟩]
  pconstructor
  · pintro x hx
    pexact and_left[and_left[members(x), hx]]
  · pintro x s hx cons hs
    pconstructor
    · pintro hb
      pcases and_left[members(x), hb] with ⟨_, t, consT, hr⟩
      pcases hs with ⟨graphS, _⟩
      pcases rows(t)[hr] with ⟨graphT, _⟩
      phave same : t = s
      · papply ZF.extensionality(t, s)
        pintro u
        pconstructor
        · phave subsetT : ∀ v, v ∈ t → v ∈ s
          · papply graph_subset_of_values(t, s, n)[graphT]
            pintro j y hj value
            pexact and_right[cons(j, y), and_left[consT(j, y), value]]
          pexact subsetT(u)
        · phave subsetS : ∀ v, v ∈ s → v ∈ t
          · papply graph_subset_of_values(s, t, n)[graphS]
            pintro j y hj value
            pexact and_right[consT(j, y), and_left[cons(j, y), value]]
          pexact subsetS(u)
      prw [← same]
      pexact hr
    · pintro hr
      pexact and_right[members(x), ⟨hx, s, cons, hr⟩]

/-- The section of a coded truth set gives the separating subset when prepending an element
of the level to the parameter assignment tests membership in the domain and `Q`. -/
fol_theorem separation_in_L_of_formulaExtension (Q : formula of 2) :
    ZF ⊢ ∀ i a d m p n e r, constructibleLevel i a → d ∈ a → finiteOrdinal m →
      assignment a m p → successor m n → finiteOrdinal e →
      formulaExtension a n e r →
      (∀ x s, x ∈ a → prependAssignment p x s → assignment a n s →
        (s ∈ r ↔ x ∈ d ∧ Q(d, x))) →
      ∃ b, L(b) ∧ ∀ x, x ∈ b ↔ x ∈ d ∧ Q(d, x) := by
  pintro i a d m p n e r level hd finite params succ finiteCode extension agree
  pcases constructible_section_of_formulaExtension(i, a, m, p, n, e, r)[level, finite,
      params, succ, finiteCode, extension] with ⟨b, lb, sub, members⟩
  pcases level_transitive_and_contains_earlier(i, a)[level] with ⟨trans, _⟩
  phave test : ∀ x, x ∈ a → (x ∈ b ↔ x ∈ d ∧ Q(d, x))
  · pintro x hx
    pcases prependAssignment_exists(a, m, n, p, x)[finite, succ, params, hx]
      with ⟨s, hs, cons⟩
    phave membership : x ∈ b ↔ s ∈ r := members(x, s)[hx, cons, hs]
    phave related : s ∈ r ↔ x ∈ d ∧ Q(d, x) := agree(x, s)[hx, cons, hs]
    pconstructor
    · pintro hb
      pexact and_left[related, and_left[membership, hb]]
    · pintro hdq
      pexact and_right[membership, and_right[related, hdq]]
  pexists b
  pconstructor
  · pexact lb
  · pintro x
    pconstructor
    · pintro hb
      pexact and_left[test(x)[sub(x)[hb]], hb]
    · pintro hdq
      pexact and_right[test(x)[trans(d, x)[hd, and_left[hdq]]], hdq]

/-- A coded section for each constructible domain suffices for the Separation instance in L. -/
fol_theorem separation_in_L_of_section (P : formula of 2) : ZF ⊢
    separationSection P → separationInL P := by
  pintro sections d ld bounded
  pcases sections(d)[ld] with ⟨i, a, m, t, n, e, r, level, hd, finite, params, succ,
    finiteCode, extension, agree⟩
  pcases (separation_in_L_of_formulaExtension P)(i, a, d, m, t, n, e, r)[level, hd, finite,
      params, succ, finiteCode, extension, agree] with ⟨b, lb, members⟩
  pintro denied
  papply denied(b)[lb]
  pintro x lx
  pconstructor
  · pintro hx
    pexact and_right[and_left[members(x), hx]]
  · pintro hp
    pexact and_right[members(x), ⟨bounded(x)[lx, hp], hp⟩]

end FOL.ZF

/-!
## Propagating row truth sets across connectives
Binary connectives combine two truth sets at the same row length. Each quantifier uses the
truth set of its body at the next row length.
-/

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

theorem atLevel_conjDescription : ∀ A B, atLevel (conjDescription A B) =
    conjAtLevel (atLevel A) (atLevel B) := by
  intro A B
  rw [conjDescription, atLevel_description]

theorem atLevel_disjDescription : ∀ A B, atLevel (disjDescription A B) =
    disjAtLevel (atLevel A) (atLevel B) := by
  intro A B
  rw [disjDescription, atLevel_description]

theorem atLevel_allDescription : ∀ A, atLevel (allDescription A) = allAtLevel (atLevel A) := by
  intro A
  rw [allDescription, atLevel_description]

theorem atLevel_exDescription : ∀ A, atLevel (exDescription A) = exAtLevel (atLevel A) := by
  intro A
  rw [exDescription, atLevel_description]

theorem underTwo_of_bound : ∀ k P, bound language P ≤ 2 → underTwo k P = P := by
  intro k P hp
  rw [underTwo, subst_consSubst_var_zero_one (shiftSubst language (S (S k))) P hp]

theorem impAtLevel_of_bound : ∀ P Q, bound language P ≤ 2 → bound language Q ≤ 2 →
    impAtLevel P Q = packedLevelImp P Q (Term.var language 1) (Term.var language 0) := by
  intro P Q hp hq
  rw [impAtLevel, underTwo_of_bound 2 P hp, underTwo_of_bound 2 Q hq]

theorem conjAtLevel_of_bound : ∀ P Q, bound language P ≤ 2 → bound language Q ≤ 2 →
    conjAtLevel P Q = packedLevelConj P Q (Term.var language 1) (Term.var language 0) := by
  intro P Q hp hq
  rw [conjAtLevel, underTwo_of_bound 2 P hp, underTwo_of_bound 2 Q hq]

theorem disjAtLevel_of_bound : ∀ P Q, bound language P ≤ 2 → bound language Q ≤ 2 →
    disjAtLevel P Q = packedLevelDisj P Q (Term.var language 1) (Term.var language 0) := by
  intro P Q hp hq
  rw [disjAtLevel, underTwo_of_bound 2 P hp, underTwo_of_bound 2 Q hq]

theorem allAtLevel_of_bound : ∀ P, bound language P ≤ 2 →
    allAtLevel P = allPackedLevel P (Term.var language 1) (Term.var language 0) := by
  intro P hp
  rw [allAtLevel, underTwo_of_bound 2 P hp]

theorem exAtLevel_of_bound : ∀ P, bound language P ≤ 2 →
    exAtLevel P = exPackedLevel P (Term.var language 1) (Term.var language 0) := by
  intro P hp
  rw [exAtLevel, underTwo_of_bound 2 P hp]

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

theorem bound_conjAtLevel : ∀ P Q, bound language P ≤ 2 → bound language Q ≤ 2 →
    bound language (conjAtLevel P Q) ≤ 2 := by
  intro P Q hp hq
  let v := Term.var language
  let f := clampVars 2
  let A := packedLevelConj P Q (v 1) (v 0)
  rw [conjAtLevel_of_bound P Q hp hq]
  have fixed : subst f language A = A := by
    change subst f language (packedLevelConj P Q (v 1) (v 0)) = A
    rw [packedLevelConj.subst f P Q (v 1) (v 0), subst_liftSlots f 2 P hp,
      subst_liftSlots f 2 Q hq, Term.subst_var f language 1, Term.subst_var f language 0,
      clampVars_below 2 1 rfl, clampVars_below 2 0 rfl]
  change bound language A ≤ 2
  rw [← fixed]
  exact bound_subst_le f language 2 (bound_lift_clampVars 2 rfl) A

theorem bound_disjAtLevel : ∀ P Q, bound language P ≤ 2 → bound language Q ≤ 2 →
    bound language (disjAtLevel P Q) ≤ 2 := by
  intro P Q hp hq
  let v := Term.var language
  let f := clampVars 2
  let A := packedLevelDisj P Q (v 1) (v 0)
  rw [disjAtLevel_of_bound P Q hp hq]
  have fixed : subst f language A = A := by
    change subst f language (packedLevelDisj P Q (v 1) (v 0)) = A
    rw [packedLevelDisj.subst f P Q (v 1) (v 0), subst_liftSlots f 2 P hp,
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

theorem bound_exAtLevel : ∀ P, bound language P ≤ 2 →
    bound language (exAtLevel P) ≤ 2 := by
  intro P hp
  let v := Term.var language
  let f := clampVars 2
  let A := exPackedLevel P (v 1) (v 0)
  rw [exAtLevel_of_bound P hp]
  have fixed : subst f language A = A := by
    change subst f language (exPackedLevel P (v 1) (v 0)) = A
    rw [exPackedLevel.subst f P (v 1) (v 0), subst_liftSlots f 2 P hp,
      Term.subst_var f language 1, Term.subst_var f language 0,
      clampVars_below 2 1 rfl, clampVars_below 2 0 rfl]
  change bound language A ≤ 2
  rw [← fixed]
  exact bound_subst_le f language 2 (bound_lift_clampVars 2 rfl) A

/-- Every reflected level predicate has only its level and tuple arguments free. -/
theorem bound_atLevel_formulaDescription : ∀ A,
    bound language (atLevel (formulaDescription A)) ≤ 2 := by
  let B := fun A => bound language (atLevel (formulaDescription A))
  intro A
  induction A using Formula.induction_of_bool _ language (by decide)
  · rw [formulaDescription_falsum, atLevel_atomDescription]
    apply bound_atomLevel falsum
    rw [bound_falsum language]
    exact zero_le 1
  · rw [formulaDescription_verum, atLevel_atomDescription]
    apply bound_atomLevel verum
    rw [bound_verum language]
    exact zero_le 1

  · intro t u
    rw [formulaDescription, Formula.rec_equal _ _ _ _ _ _ _ language _ _ t u, equalDescription,
      atLevel_atomDescription]
    exact bound_atomLevel _ (bound_equalPacked (Term.arg language t) (Term.arg language u))
  · intro j xs hj
    rw [formulaDescription, Formula.rec_rel _ _ _ _ _ _ _ language _ _ j xs hj, memDescription,
      atLevel_atomDescription]
    exact bound_atomLevel _
      (bound_memPacked (Term.arg language (unpairLeft xs)) (Term.arg language (unpairRight xs)))
  · intro A D hA hD
    rw [formulaDescription_imp A D, atLevel_impDescription]
    exact bound_impAtLevel _ _ hA hD
  · intro A D hA hD
    rw [formulaDescription_conj A D, atLevel_conjDescription]
    exact bound_conjAtLevel _ _ hA hD
  · intro A D hA hD
    rw [formulaDescription_disj A D, atLevel_disjDescription]
    exact bound_disjAtLevel _ _ hA hD

  · intro A hA
    rw [formulaDescription_all A, atLevel_allDescription]
    exact bound_allAtLevel _ hA
  · intro A hA
    rw [formulaDescription_ex A, atLevel_exDescription]
    exact bound_exAtLevel _ hA

end FOL.SetTheory.Reflection

namespace FOL.ZF

open SetTheory Formula SetTheory.Reflection

/-- The reflected false predicate has a coded truth set for any matching row length. -/
theorem indexedRows_atom_false : ∀ k, Provable language isAxiomOf
    (indexedRowsClaim (rowTuple k) (atomLevel falsum) (finiteOrdinalNumeral k)) := by
  intro k
  have empty : bound language falsum ≤ 1 := by
    rw [bound_falsum language]
    exact zero_le 1
  rw [atomLevel_of_bound falsum empty]
  exact indexedRows_false k

/-- An indexed reflected equality predicate has a coded truth set when both indices are in range. -/
theorem indexedRows_atom_equal : ∀ k i j, i < k → j < k → Provable language isAxiomOf
    (indexedRowsClaim (rowTuple k) (atomLevel (equalPacked i j)) (finiteOrdinalNumeral k)) := by
  intro k i j hi hj
  rw [atomLevel_of_bound (equalPacked i j) (bound_equalPacked i j)]
  exact indexedRows_equal k i j hi hj

/-- A reflected membership test has a coded truth set when both indices are in range. -/
theorem indexedRows_atom_mem : ∀ k i j, i < k → j < k → Provable language isAxiomOf
    (indexedRowsClaim (rowTuple k) (atomLevel (memPacked i j)) (finiteOrdinalNumeral k)) := by
  intro k i j hi hj
  rw [atomLevel_of_bound (memPacked i j) (bound_memPacked i j)]
  exact indexedRows_mem k i j hi hj

fol_theorem indexedRows_imp_rule (M P Q : formula of 2) (N : formula of 1) : ZF ⊢
    (∀ n, N(n) → finiteOrdinal n) →
    (∀ a n, N(n) → codedTupleRelation M P a n) →
    (∀ a n, N(n) → codedTupleRelation M Q a n) →
    ∀ a n, N(n) → codedTupleRelation M (packedLevelImp P Q) a n := by
  pintro finite left right a n hn
  pexact (codedTupleRelation_imp M P Q)(a, n)[finite(n)[hn], left(a, n)[hn], right(a, n)[hn]]

fol_theorem indexedRows_conj_rule (M P Q : formula of 2) (N : formula of 1) : ZF ⊢
    (∀ n, N(n) → finiteOrdinal n) →
    (∀ a n, N(n) → codedTupleRelation M P a n) →
    (∀ a n, N(n) → codedTupleRelation M Q a n) →
    ∀ a n, N(n) → codedTupleRelation M (packedLevelConj P Q) a n := by
  pintro finite left right a n hn
  pexact (codedTupleRelation_conj M P Q)(a, n)[finite(n)[hn], left(a, n)[hn], right(a, n)[hn]]

fol_theorem indexedRows_disj_rule (M P Q : formula of 2) (N : formula of 1) : ZF ⊢
    (∀ n, N(n) → finiteOrdinal n) →
    (∀ a n, N(n) → codedTupleRelation M P a n) →
    (∀ a n, N(n) → codedTupleRelation M Q a n) →
    ∀ a n, N(n) → codedTupleRelation M (packedLevelDisj P Q) a n := by
  pintro finite left right a n hn
  pexact (codedTupleRelation_disj M P Q)(a, n)[finite(n)[hn], left(a, n)[hn], right(a, n)[hn]]

fol_theorem indexedRows_all_rule (M P : formula of 2) (N : formula of 1) : ZF ⊢
    (∀ n, N(n) → finiteOrdinal n) →
    (∀ a m, finiteOrdinalNumeralStep N m →
      codedTupleRelation (extendedRowTuple M) P a m) →
    ∀ a n, N(n) → codedTupleRelation M (allPackedLevel P) a n := by
  pintro finite child a n hn
  pcases successor_exists(n) with ⟨m, succ⟩
  pexact (codedTupleRelation_all M P)(a, n, m)[finite(n)[hn], succ,
    child(a, m)[⟨n, hn, succ⟩]]

fol_theorem indexedRows_ex_rule (M P : formula of 2) (N : formula of 1) : ZF ⊢
    (∀ n, N(n) → finiteOrdinal n) →
    (∀ a m, finiteOrdinalNumeralStep N m →
      codedTupleRelation (extendedRowTuple M) P a m) →
    ∀ a n, N(n) → codedTupleRelation M (exPackedLevel P) a n := by
  pintro finite child a n hn
  pcases successor_exists(n) with ⟨m, succ⟩
  pexact (codedTupleRelation_ex M P)(a, n, m)[finite(n)[hn], succ,
    child(a, m)[⟨n, hn, succ⟩]]

fol_theorem indexedRows_verum_rule (M : formula of 2) (N : formula of 1) : ZF ⊢
    (∀ n, N(n) → finiteOrdinal n) → ∀ a n, N(n) → codedTupleRelation M (fun a t => ⊤) a n := by
  pintro finite a n hn
  pexact (codedTupleRelation_verum M)(a, n)[finite(n)[hn]]

namespace CodedReflection

open SetTheory.IndexedRows OrdinalNumerals

def scopedPredicate (P : Nat) : Nat := binarySlots 4 1 0 P

def deeperPredicate (P : Nat) : Nat := binarySlots 6 1 0 P

def binaryRule (op : Nat → Nat → Nat) (M P Q N : Nat) : Nat :=
  let C := scopedPredicate M;
  let D := unarySlot 2 N;
  let R := op (deeperPredicate P) (deeperPredicate Q);
  fol_formula[SetTheory | ${finiteClaim N} →
    ${indexedRowsClaim C (scopedPredicate P) D} → ${indexedRowsClaim C (scopedPredicate Q) D} →
    ${indexedRowsClaim C R D}]

def quantifierRule (op : Nat → Nat) (M P N : Nat) : Nat :=
  let v := Term.var language;
  let C := extendedRowTuple (deeperPredicate M) (v 1) (v 0);
  let D := finiteOrdinalNumeralStep (unarySlot 3 N) (v 0);
  let R := op (deeperPredicate P);
  fol_formula[SetTheory | ${finiteClaim N} →
    ${indexedRowsClaim C (scopedPredicate P) D} →
    ${indexedRowsClaim (scopedPredicate M) R (unarySlot 2 N)}]

theorem impRule_provable : ∀ M P Q N, Provable language isAxiomOf
    (binaryRule (fun P Q => packedLevelImp P Q (Term.var language 1) (Term.var language 0))
      M P Q N) := by
  intro M P Q N
  exact indexedRows_imp_rule M P Q N

theorem conjRule_provable : ∀ M P Q N, Provable language isAxiomOf
    (binaryRule (fun P Q => packedLevelConj P Q (Term.var language 1) (Term.var language 0))
      M P Q N) := by
  intro M P Q N
  exact indexedRows_conj_rule M P Q N

theorem disjRule_provable : ∀ M P Q N, Provable language isAxiomOf
    (binaryRule (fun P Q => packedLevelDisj P Q (Term.var language 1) (Term.var language 0))
      M P Q N) := by
  intro M P Q N
  exact indexedRows_disj_rule M P Q N

theorem allRule_provable : ∀ M P N, Provable language isAxiomOf
    (quantifierRule (fun P => allPackedLevel P (Term.var language 1) (Term.var language 0))
      M P N) := by
  intro M P N
  exact indexedRows_all_rule M P N

theorem exRule_provable : ∀ M P N, Provable language isAxiomOf
    (quantifierRule (fun P => exPackedLevel P (Term.var language 1) (Term.var language 0))
      M P N) := by
  intro M P N
  exact indexedRows_ex_rule M P N

theorem scopedPredicate_eq : ∀ P, bound language P ≤ 2 → scopedPredicate P = P := by
  intro P hp
  exact binarySlots_id 4 P hp

theorem deeperPredicate_eq : ∀ P, bound language P ≤ 2 → deeperPredicate P = P := by
  intro P hp
  exact binarySlots_id 6 P hp

theorem binaryRule_eq (op : Nat → Nat → Nat) : ∀ k P Q,
    bound language P ≤ 2 → bound language Q ≤ 2 →
    binaryRule op (rowTuple k) P Q (finiteOrdinalNumeral k) =
      imp (finiteClaim (finiteOrdinalNumeral k))
        (imp (indexedRowsClaim (rowTuple k) P (finiteOrdinalNumeral k))
          (imp (indexedRowsClaim (rowTuple k) Q (finiteOrdinalNumeral k))
            (indexedRowsClaim (rowTuple k) (op P Q) (finiteOrdinalNumeral k)))) := by
  intro k P Q hp hq
  let M := rowTuple k
  let N := finiteOrdinalNumeral k
  have hm := bound_rowTuple k
  have hn := bound_finiteOrdinalNumeral k
  rw [binaryRule, unarySlot_eq 2 N hn,
    scopedPredicate_eq M hm, scopedPredicate_eq P hp, scopedPredicate_eq Q hq,
    deeperPredicate_eq P hp, deeperPredicate_eq Q hq]

theorem quantifierRule_eq (op : Nat → Nat) : ∀ k P, bound language P ≤ 2 →
    quantifierRule op (rowTuple k) P (finiteOrdinalNumeral k) =
      imp (finiteClaim (finiteOrdinalNumeral k))
        (imp (indexedRowsClaim (rowTuple (S k)) P (finiteOrdinalNumeral (S k)))
          (indexedRowsClaim (rowTuple k) (op P) (finiteOrdinalNumeral k))) := by
  intro k P hp
  let M := rowTuple k
  let N := finiteOrdinalNumeral k
  have hm := bound_rowTuple k
  have hn := bound_finiteOrdinalNumeral k
  rw [quantifierRule, unarySlot_eq 2 N hn, unarySlot_eq 3 N hn,
    scopedPredicate_eq M hm, scopedPredicate_eq P hp,
    deeperPredicate_eq M hm, deeperPredicate_eq P hp,
    rowTuple_succ k, finiteOrdinalNumeral_succ k]

end CodedReflection

end FOL.ZF

/-!
## Compiling external formulas to internal row truth sets
`ZF.rowTruth_formulaDescription` compiles any external formula `A` into a ZF proof that `A`'s
reflected description over `L_β` has a matching internal truth set.
-/

namespace FOL.SetTheory.Reflection

open Formula

/-- The ZF assertion for a coded truth set at the specified numerical row length. -/
def rowTruth (k P : Nat) : Nat :=
  indexedRowsClaim (rowTuple k) P (finiteOrdinalNumeral k)

namespace TruthSetCompiler

def onConstant (P : Nat) (w : Nat → Nat) : Nat → Nat := fun k =>
  pair (atomLevel P) (w k)

def onEqual (w : Nat → Nat → Nat → Nat) : Nat → Nat → Nat → Nat := fun k t u =>
  let i := Term.arg language t;
  let j := Term.arg language u;
  pair (atomLevel (equalPacked i j)) (w k i j)

def onMem (w : Nat → Nat → Nat → Nat) : Nat → Nat → Nat → Nat := fun k _ xs =>
  let i := Term.arg language (unpairLeft xs);
  let j := Term.arg language (unpairRight xs);
  pair (atomLevel (memPacked i j)) (w k i j)

def onBinary (op : Nat → Nat → Nat) (w : Nat → Nat → Nat → Nat → Nat → Nat) :
    Nat → Nat → Nat → Nat := fun k x y =>
    let P := unpairLeft x;
    let Q := unpairLeft y;
    pair (op P Q) (w k P Q (unpairRight x) (unpairRight y))

def onQuantifier (op : Nat → Nat) (w : Nat → Nat → Nat → Nat) : Nat → Nat → Nat := fun k x =>
  let P := unpairLeft x;
  pair (op P) (w k P (unpairRight x))

/-- Compute the level predicate and its proof code, using k as the starting row length. -/
def compile (f v : Nat → Nat) (e m : Nat → Nat → Nat → Nat)
    (p c j : Nat → Nat → Nat → Nat → Nat → Nat) (a x : Nat → Nat → Nat → Nat) :
    Nat → Nat → Nat :=
  Formula.recWithDepth (onConstant falsum f) (onConstant verum v) (onEqual e) (onMem m)
    (onBinary (fun P Q => impAtLevel P Q) p) (onBinary (fun P Q => conjAtLevel P Q) c)
    (onBinary (fun P Q => disjAtLevel P Q) j) (onQuantifier (fun P => allAtLevel P) a)
    (onQuantifier (fun P => exAtLevel P) x) language

def Valid (A k D : Nat) : QFProp :=
  unpairLeft D = atLevel (formulaDescription A) ∧
    (bound language A ≤ k → IsProofOf language ZF.isAxiomOf
      (rowTruth k (atLevel (formulaDescription A))) (unpairRight D))

theorem valid_pair : ∀ A k P p, P = atLevel (formulaDescription A) →
    (bound language A ≤ k → IsProofOf language ZF.isAxiomOf (rowTruth k P) p) →
    Valid A k (pair P p) := by
  intro A k P p same checked
  change unpairLeft (pair P p) = atLevel (formulaDescription A) ∧
    (bound language A ≤ k → IsProofOf language ZF.isAxiomOf
      (rowTruth k (atLevel (formulaDescription A))) (unpairRight (pair P p)))
  rw [unpairLeft_pair P p, unpairRight_pair P p]
  constructor
  · exact same
  · intro h
    exact eq_subst (fun Q => IsProofOf language ZF.isAxiomOf (rowTruth k Q) p) same (checked h)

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
  have hj0 := eq_mem_of_isRelation j hj
  have htu : xs = pair t u := eq_symm (pair_unpair xs)
  rw [hj0, htu, bound_rel language language.mem _ isRelation_mem, mem_arity,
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

theorem bound_ex_child : ∀ A k, bound language (ex A) ≤ k → bound language A ≤ S k := by
  intro A k h
  rw [bound_ex language A] at h
  have remaining : pred (bound language A) - k = 0 := h
  rw [← pred_sub, ← sub_succ] at remaining
  exact remaining

theorem compile_valid (f v : Nat → Nat) (e m : Nat → Nat → Nat → Nat)
    (p c j : Nat → Nat → Nat → Nat → Nat → Nat) (a x : Nat → Nat → Nat → Nat) :
    (∀ k, IsProofOf language ZF.isAxiomOf (rowTruth k (atomLevel falsum)) (f k)) →
    (∀ k, IsProofOf language ZF.isAxiomOf (rowTruth k (atomLevel verum)) (v k)) →
    (∀ k i j, i < k → j < k →
      IsProofOf language ZF.isAxiomOf (rowTruth k (atomLevel (equalPacked i j))) (e k i j)) →
    (∀ k i j, i < k → j < k →
      IsProofOf language ZF.isAxiomOf (rowTruth k (atomLevel (memPacked i j))) (m k i j)) →
    (∀ k P Q x y, bound language P ≤ 2 → bound language Q ≤ 2 →
      IsProofOf language ZF.isAxiomOf (rowTruth k P) x →
      IsProofOf language ZF.isAxiomOf (rowTruth k Q) y →
      IsProofOf language ZF.isAxiomOf (rowTruth k (impAtLevel P Q)) (p k P Q x y)) →
    (∀ k P Q x y, bound language P ≤ 2 → bound language Q ≤ 2 →
      IsProofOf language ZF.isAxiomOf (rowTruth k P) x →
      IsProofOf language ZF.isAxiomOf (rowTruth k Q) y →
      IsProofOf language ZF.isAxiomOf (rowTruth k (conjAtLevel P Q)) (c k P Q x y)) →
    (∀ k P Q x y, bound language P ≤ 2 → bound language Q ≤ 2 →
      IsProofOf language ZF.isAxiomOf (rowTruth k P) x →
      IsProofOf language ZF.isAxiomOf (rowTruth k Q) y →
      IsProofOf language ZF.isAxiomOf (rowTruth k (disjAtLevel P Q)) (j k P Q x y)) →
    (∀ k P x, bound language P ≤ 2 →
      IsProofOf language ZF.isAxiomOf (rowTruth (S k) P) x →
      IsProofOf language ZF.isAxiomOf (rowTruth k (allAtLevel P)) (a k P x)) →
    (∀ k P r, bound language P ≤ 2 →
      IsProofOf language ZF.isAxiomOf (rowTruth (S k) P) r →
      IsProofOf language ZF.isAxiomOf (rowTruth k (exAtLevel P)) (x k P r)) →
    ∀ A k, Valid A k (compile f v e m p c j a x A k) := by
  intro fOk vOk eOk mOk pOk cOk jOk aOk xOk
  let run := compile f v e m p c j a x
  let level := fun A => atLevel (formulaDescription A)
  intro A k
  induction A k using Formula.inductionWithDepth_of_bool _ language (by decide)
  · intro k
    rw [compile, Formula.recWithDepth_falsum _ _ _ _ _ _ _ _ _ language k]
    apply valid_pair falsum k (atomLevel falsum) (f k)
    · rw [formulaDescription_falsum, atLevel_atomDescription]
    · intro h
      exact fOk k
  · intro k
    rw [compile, Formula.recWithDepth_verum _ _ _ _ _ _ _ _ _ language k]
    apply valid_pair verum k (atomLevel verum) (v k)
    · rw [formulaDescription_verum, atLevel_atomDescription]
    · intro h
      exact vOk k
  · intro t u k
    rw [compile, Formula.recWithDepth_equal _ _ _ _ _ _ _ _ _ language t u k]
    let i := Term.arg language t
    let j := Term.arg language u
    let P := atomLevel (equalPacked i j)
    apply valid_pair (equal language t u) k P (e k i j)
    · rw [formulaDescription, Formula.rec_equal _ _ _ _ _ _ _ language _ _ t u, equalDescription,
      atLevel_atomDescription]
    · intro h
      have both := equal_indices_lt t u k h
      exact eOk k i j (and_left both) (and_right both)
  · intro j xs k hj
    rw [compile, Formula.recWithDepth_rel _ _ _ _ _ _ _ _ _ language j xs k hj]
    let i := Term.arg language (unpairLeft xs)
    let l := Term.arg language (unpairRight xs)
    let P := atomLevel (memPacked i l)
    apply valid_pair (rel language j xs) k P (m k i l)
    · rw [formulaDescription, Formula.rec_rel _ _ _ _ _ _ _ language _ _ j xs hj, memDescription,
      atLevel_atomDescription]
    · intro h
      have both := mem_indices_lt j xs k hj h
      exact mOk k i l (and_left both) (and_right both)
  · intro A B k hA hB
    rw [compile, Formula.recWithDepth_imp _ _ _ _ _ _ _ _ _ language A B k]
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
  · intro A B k hA hB
    rw [compile, Formula.recWithDepth_conj _ _ _ _ _ _ _ _ _ language A B k]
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
    apply valid_pair (conj A B) k (conjAtLevel P Q) (c k P Q r s)
    · rw [formulaDescription_conj, atLevel_conjDescription, ax, ay]
    · intro h
      rw [bound_conj language A B] at h
      rw [ax, ay]
      exact cOk k (level A) (level B) r s
        (bound_atLevel_formulaDescription A) (bound_atLevel_formulaDescription B)
        (and_right vx (le_trans _ _ _ (le_max_left _ _) h))
        (and_right vy (le_trans _ _ _ (le_max_right _ _) h))
  · intro A B k hA hB
    rw [compile, Formula.recWithDepth_disj _ _ _ _ _ _ _ _ _ language A B k]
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
    apply valid_pair (disj A B) k (disjAtLevel P Q) (j k P Q r s)
    · rw [formulaDescription_disj, atLevel_disjDescription, ax, ay]
    · intro h
      rw [bound_disj language A B] at h
      rw [ax, ay]
      exact jOk k (level A) (level B) r s
        (bound_atLevel_formulaDescription A) (bound_atLevel_formulaDescription B)
        (and_right vx (le_trans _ _ _ (le_max_left _ _) h))
        (and_right vy (le_trans _ _ _ (le_max_right _ _) h))
  · intro A k hA
    rw [compile, Formula.recWithDepth_all _ _ _ _ _ _ _ _ _ language A k]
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
  · intro A k hA
    rw [compile, Formula.recWithDepth_ex _ _ _ _ _ _ _ _ _ language A k]
    let z := run A (S k)
    let P := unpairLeft z
    let r := unpairRight z
    have vx := hA (S k) (le_refl (S k))
    have ax : P = level A := and_left vx
    apply valid_pair (ex A) k (exAtLevel P) (x k P r)
    · rw [formulaDescription_ex, atLevel_exDescription, ax]
    · intro h
      rw [ax]
      exact xOk k (level A) r (bound_atLevel_formulaDescription A)
        (and_right vx (bound_ex_child A k h))

end TruthSetCompiler

end FOL.SetTheory.Reflection

namespace FOL.ZF

open SetTheory Formula SetTheory.Reflection SetTheory.Reflection.TruthSetCompiler

namespace CodedReflection

open SetTheory.IndexedRows SetTheory.AtomicRows OrdinalNumerals

def proveConstant (P rule finite k : Nat) : Nat :=
  Proof.mp (rowTruth k (atomLevel P)) rule finite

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

def proveBinary (k P Q result rule finite p q : Nat) : Nat :=
  let step := Proof.mp (imp (rowTruth k P) (imp (rowTruth k Q) result)) rule finite;
  Proof.mp result (Proof.mp (imp (rowTruth k Q) result) step p) q

def proveQuantifier (k P result rule finite p : Nat) : Nat :=
  let step := Proof.mp (imp (rowTruth (S k) P) result) rule finite;
  Proof.mp result step p

theorem proveFalse_valid : ∀ k rule finite,
    IsProofOf language isAxiomOf
      (imp (finiteClaim (finiteOrdinalNumeral k))
        (indexedRowsClaim (binarySlots 4 1 0 (rowTuple k)) falsum
          (unarySlot 2 (finiteOrdinalNumeral k)))) rule →
    IsProofOf language isAxiomOf (finiteClaim (finiteOrdinalNumeral k)) finite →
    IsProofOf language isAxiomOf (rowTruth k (atomLevel falsum))
      (proveConstant falsum rule finite k) := by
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
  rw [unarySlot_eq 2 N hb, binarySlots_id 4 M (bound_rowTuple k),
    ← code] at hRule
  exact IsProofOf.mp language isAxiomOf (finiteClaim N) (rowTruth k (atomLevel falsum))
    rule finite hRule hFinite

theorem proveVerum_valid : ∀ k rule finite,
    IsProofOf language isAxiomOf
      (imp (finiteClaim (finiteOrdinalNumeral k))
        (indexedRowsClaim (binarySlots 4 1 0 (rowTuple k)) verum
          (unarySlot 2 (finiteOrdinalNumeral k)))) rule →
    IsProofOf language isAxiomOf (finiteClaim (finiteOrdinalNumeral k)) finite →
    IsProofOf language isAxiomOf (rowTruth k (atomLevel verum))
      (proveConstant verum rule finite k) := by
  intro k rule finite hRule hFinite
  let M := rowTuple k
  let N := finiteOrdinalNumeral k
  let v := Term.var language
  have hb := bound_finiteOrdinalNumeral k
  have empty : bound language verum ≤ 1 := by
    rw [bound_verum language]
    exact zero_le 1
  have code : rowTruth k (atomLevel verum) = indexedRowsClaim M verum N := by
    rw [rowTruth, atomLevel_of_bound verum empty, packedAtomLevel,
      subst_verum (consSubst (v 0) (shiftSubst language 0))]
  rw [unarySlot_eq 2 N hb, binarySlots_id 4 M (bound_rowTuple k),
    ← code] at hRule
  exact IsProofOf.mp language isAxiomOf (finiteClaim N) (rowTruth k (atomLevel verum))
    rule finite hRule hFinite

theorem proveAtom_valid (T : Nat → Nat → Nat) :
    ∀ k i j P rule finite existsI existsJ memI memJ lookupI lookupJ,
    P = T (packedCoordinate i) (packedCoordinate j) → bound language P ≤ 1 →
    IsProofOf language isAxiomOf (indexedAtomRule T (rowTuple k) (packedCoordinate i)
      (packedCoordinate j) (finiteOrdinalNumeral k) (finiteOrdinalNumeral i)
      (finiteOrdinalNumeral j)) rule →
    IsProofOf language isAxiomOf (finiteClaim (finiteOrdinalNumeral k)) finite →
    IsProofOf language isAxiomOf (existsClaim (finiteOrdinalNumeral i)) existsI →
    IsProofOf language isAxiomOf (existsClaim (finiteOrdinalNumeral j)) existsJ →
    IsProofOf language isAxiomOf (numeralMem i k) memI →
    IsProofOf language isAxiomOf (numeralMem j k) memJ →
    IsProofOf language isAxiomOf (rowLookup k i) lookupI →
    IsProofOf language isAxiomOf (rowLookup k j) lookupJ →
    IsProofOf language isAxiomOf (rowTruth k (atomLevel P))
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
  have p1 := IsProofOf.mp language isAxiomOf (finiteClaim K)
    (imp (existsClaim I) (imp (existsClaim J) (imp B1 (imp B2 (imp L1 (imp L2 A))))))
    _ _ hr hf
  have p2 := IsProofOf.mp language isAxiomOf (existsClaim I)
    (imp (existsClaim J) (imp B1 (imp B2 (imp L1 (imp L2 A))))) _ _ p1 hei
  have p3 := IsProofOf.mp language isAxiomOf (existsClaim J)
    (imp B1 (imp B2 (imp L1 (imp L2 A)))) _ _ p2 hej
  have p4 := IsProofOf.mp language isAxiomOf B1 (imp B2 (imp L1 (imp L2 A))) _ _ p3 hmi
  have p5 := IsProofOf.mp language isAxiomOf B2 (imp L1 (imp L2 A)) _ _ p4 hmj
  have p6 := IsProofOf.mp language isAxiomOf L1 (imp L2 A) _ _ p5 hli
  exact IsProofOf.mp language isAxiomOf L2 A _ _ p6 hlj

theorem proveBinary_valid (op : Nat → Nat → Nat) : ∀ k P Q R rule finite p q,
    bound language P ≤ 2 → bound language Q ≤ 2 → R = op P Q →
    IsProofOf language isAxiomOf (binaryRule op (rowTuple k) P Q (finiteOrdinalNumeral k)) rule →
    IsProofOf language isAxiomOf (finiteClaim (finiteOrdinalNumeral k)) finite →
    IsProofOf language isAxiomOf (rowTruth k P) p →
    IsProofOf language isAxiomOf (rowTruth k Q) q →
    IsProofOf language isAxiomOf (rowTruth k R)
      (proveBinary k P Q (rowTruth k R) rule finite p q) := by
  intro k P Q R rule finite p q bp bq same hr hf hp hq
  rw [binaryRule_eq op k P Q bp bq, ← same] at hr
  let A := rowTruth k R
  have step := IsProofOf.mp language isAxiomOf (finiteClaim (finiteOrdinalNumeral k))
    (imp (rowTruth k P) (imp (rowTruth k Q) A)) _ _ hr hf
  have next := IsProofOf.mp language isAxiomOf (rowTruth k P) (imp (rowTruth k Q) A) _ _ step hp
  exact IsProofOf.mp language isAxiomOf (rowTruth k Q) A _ _ next hq

theorem proveQuantifier_valid (op : Nat → Nat) : ∀ k P R rule finite p,
    bound language P ≤ 2 → R = op P →
    IsProofOf language isAxiomOf (quantifierRule op (rowTuple k) P (finiteOrdinalNumeral k)) rule →
    IsProofOf language isAxiomOf (finiteClaim (finiteOrdinalNumeral k)) finite →
    IsProofOf language isAxiomOf (rowTruth (S k) P) p →
    IsProofOf language isAxiomOf (rowTruth k R)
      (proveQuantifier k P (rowTruth k R) rule finite p) := by
  intro k P R rule finite p bp same hr hf hp
  rw [quantifierRule_eq op k P bp, ← same] at hr
  let A := rowTruth k R
  have step := IsProofOf.mp language isAxiomOf (finiteClaim (finiteOrdinalNumeral k))
    (imp (rowTruth (S k) P) A) _ _ hr hf
  exact IsProofOf.mp language isAxiomOf (rowTruth (S k) P) A _ _ step hp

end CodedReflection

open CodedReflection OrdinalNumerals SetTheory.AtomicRows SetTheory.IndexedRows

theorem indexedVerumRule : ∀ M N, Provable language isAxiomOf
    (imp (finiteClaim N) (indexedRowsClaim (binarySlots 4 1 0 M) verum (unarySlot 2 N))) := by
  intro M N
  exact indexedRows_verum_rule M N

extract_scoped_witness indexedFalseRule indexedVerumRule indexedAtomRule_equal indexedAtomRule_mem
  CodedReflection.impRule_provable CodedReflection.conjRule_provable
  CodedReflection.disjRule_provable CodedReflection.allRule_provable CodedReflection.exRule_provable
  finiteOrdinalNumeral_exists finiteOrdinalNumeral_mem rowTuple_lookup

/-- Every reflected predicate has a ZF-provable coded truth set for rows covering its free slots. -/
theorem rowTruth_formulaDescription : ∀ A k, bound language A ≤ k →
    Provable language isAxiomOf (rowTruth k (atLevel (formulaDescription A))) := by
  obtain_witness
    fRule, hfRule from indexedFalseRule
    vRule, hvRule from indexedVerumRule
    eRule, heRule from indexedAtomRule_equal
    mRule, hmRule from indexedAtomRule_mem
    pRule, hpRule from CodedReflection.impRule_provable
    cRule, hcRule from CodedReflection.conjRule_provable
    jRule, hjRule from CodedReflection.disjRule_provable
    aRule, haRule from CodedReflection.allRule_provable
    xRule, hxRule from CodedReflection.exRule_provable
    finite, hFinite from finiteOrdinalNumeral_finite
    existsN, hExists from finiteOrdinalNumeral_exists
    mem, hMem from finiteOrdinalNumeral_mem
    lookup, hLookup from rowTuple_lookup
  let f := fun k => proveConstant falsum (fRule (rowTuple k) (finiteOrdinalNumeral k)) (finite k) k
  let v := fun k => proveConstant verum (vRule (rowTuple k) (finiteOrdinalNumeral k)) (finite k) k
  let e := fun k i j => proveAtom (equalPacked i j) k i j
    (eRule (rowTuple k) (packedCoordinate i) (packedCoordinate j) (finiteOrdinalNumeral k)
      (finiteOrdinalNumeral i) (finiteOrdinalNumeral j))
    (finite k) (existsN i) (existsN j) (mem k i) (mem k j) (lookup k i) (lookup k j)
  let m := fun k i j => proveAtom (memPacked i j) k i j
    (mRule (rowTuple k) (packedCoordinate i) (packedCoordinate j) (finiteOrdinalNumeral k)
      (finiteOrdinalNumeral i) (finiteOrdinalNumeral j))
    (finite k) (existsN i) (existsN j) (mem k i) (mem k j) (lookup k i) (lookup k j)
  let p := fun k P Q x y => proveBinary k P Q (rowTruth k (impAtLevel P Q))
    (pRule (rowTuple k) P Q (finiteOrdinalNumeral k)) (finite k) x y
  let c := fun k P Q x y => proveBinary k P Q (rowTruth k (conjAtLevel P Q))
    (cRule (rowTuple k) P Q (finiteOrdinalNumeral k)) (finite k) x y
  let j := fun k P Q x y => proveBinary k P Q (rowTruth k (disjAtLevel P Q))
    (jRule (rowTuple k) P Q (finiteOrdinalNumeral k)) (finite k) x y
  let a := fun k P x => proveQuantifier k P (rowTruth k (allAtLevel P))
    (aRule (rowTuple k) P (finiteOrdinalNumeral k)) (finite k) x
  let x := fun k P x => proveQuantifier k P (rowTruth k (exAtLevel P))
    (xRule (rowTuple k) P (finiteOrdinalNumeral k)) (finite k) x
  have hf : ∀ k, IsProofOf language isAxiomOf (rowTruth k (atomLevel falsum)) (f k) := by
    intro k
    exact proveFalse_valid k _ _ (hfRule (rowTuple k) (finiteOrdinalNumeral k)) (hFinite k)
  have hv : ∀ k, IsProofOf language isAxiomOf (rowTruth k (atomLevel verum)) (v k) := by
    intro k
    exact proveVerum_valid k _ _ (hvRule (rowTuple k) (finiteOrdinalNumeral k)) (hFinite k)
  have he : ∀ k i j, i < k → j < k →
      IsProofOf language isAxiomOf (rowTruth k (atomLevel (equalPacked i j))) (e k i j) := by
    intro k i j hi hj
    exact proveAtom_valid equalTest k i j _ _ _ _ _ _ _ _ _
      (equalPacked_eq i j) (bound_equalPacked i j)
      (heRule (rowTuple k) (packedCoordinate i) (packedCoordinate j) (finiteOrdinalNumeral k)
        (finiteOrdinalNumeral i) (finiteOrdinalNumeral j))
      (hFinite k) (hExists i) (hExists j) (hMem k i hi) (hMem k j hj)
      (hLookup k i hi) (hLookup k j hj)
  have hm : ∀ k i j, i < k → j < k →
      IsProofOf language isAxiomOf (rowTruth k (atomLevel (memPacked i j))) (m k i j) := by
    intro k i j hi hj
    exact proveAtom_valid memTest k i j _ _ _ _ _ _ _ _ _
      (memPacked_eq i j) (bound_memPacked i j)
      (hmRule (rowTuple k) (packedCoordinate i) (packedCoordinate j) (finiteOrdinalNumeral k)
        (finiteOrdinalNumeral i) (finiteOrdinalNumeral j))
      (hFinite k) (hExists i) (hExists j) (hMem k i hi) (hMem k j hj)
      (hLookup k i hi) (hLookup k j hj)
  have hp : ∀ k P Q x y, bound language P ≤ 2 → bound language Q ≤ 2 →
      IsProofOf language isAxiomOf (rowTruth k P) x →
      IsProofOf language isAxiomOf (rowTruth k Q) y →
      IsProofOf language isAxiomOf (rowTruth k (impAtLevel P Q)) (p k P Q x y) := by
    intro k P Q x y bp bq hx hy
    exact proveBinary_valid
      (fun P Q => packedLevelImp P Q (Term.var language 1) (Term.var language 0))
      k P Q _ _ _ x y bp bq (impAtLevel_of_bound P Q bp bq)
      (hpRule (rowTuple k) P Q (finiteOrdinalNumeral k)) (hFinite k) hx hy
  have hc : ∀ k P Q x y, bound language P ≤ 2 → bound language Q ≤ 2 →
      IsProofOf language isAxiomOf (rowTruth k P) x →
      IsProofOf language isAxiomOf (rowTruth k Q) y →
      IsProofOf language isAxiomOf (rowTruth k (conjAtLevel P Q)) (c k P Q x y) := by
    intro k P Q x y bp bq hx hy
    exact proveBinary_valid
      (fun P Q => packedLevelConj P Q (Term.var language 1) (Term.var language 0))
      k P Q _ _ _ x y bp bq (conjAtLevel_of_bound P Q bp bq)
      (hcRule (rowTuple k) P Q (finiteOrdinalNumeral k)) (hFinite k) hx hy
  have hj : ∀ k P Q x y, bound language P ≤ 2 → bound language Q ≤ 2 →
      IsProofOf language isAxiomOf (rowTruth k P) x →
      IsProofOf language isAxiomOf (rowTruth k Q) y →
      IsProofOf language isAxiomOf (rowTruth k (disjAtLevel P Q)) (j k P Q x y) := by
    intro k P Q x y bp bq hx hy
    exact proveBinary_valid
      (fun P Q => packedLevelDisj P Q (Term.var language 1) (Term.var language 0))
      k P Q _ _ _ x y bp bq (disjAtLevel_of_bound P Q bp bq)
      (hjRule (rowTuple k) P Q (finiteOrdinalNumeral k)) (hFinite k) hx hy
  have ha : ∀ k P r, bound language P ≤ 2 →
      IsProofOf language isAxiomOf (rowTruth (S k) P) r →
      IsProofOf language isAxiomOf (rowTruth k (allAtLevel P)) (a k P r) := by
    intro k P r bp hx
    exact proveQuantifier_valid
      (fun P => allPackedLevel P (Term.var language 1) (Term.var language 0))
      k P _ _ _ r bp (allAtLevel_of_bound P bp)
      (haRule (rowTuple k) P (finiteOrdinalNumeral k)) (hFinite k) hx
  have hx : ∀ k P r, bound language P ≤ 2 →
      IsProofOf language isAxiomOf (rowTruth (S k) P) r →
      IsProofOf language isAxiomOf (rowTruth k (exAtLevel P)) (x k P r) := by
    intro k P r bp hx
    exact proveQuantifier_valid
      (fun P => exPackedLevel P (Term.var language 1) (Term.var language 0))
      k P _ _ _ r bp (exAtLevel_of_bound P bp)
      (hxRule (rowTuple k) P (finiteOrdinalNumeral k)) (hFinite k) hx
  intro A k h
  let run := compile f v e m p c j a x
  have valid := compile_valid f v e m p c j a x hf hv he hm hp hc hj ha hx A k
  exact ⟨unpairRight (run A k), and_right valid h⟩

end FOL.ZF

/-! ## Coded sections for reflected Separation predicates -/

namespace FOL.SetTheory

/-- The coded section data over a specified level a for the domain d and predicate P. -/
fol_def codedSectionData over SetTheory (P : formula of 2) : formula of 2 := fun a d =>
  ∃ n p m e r, finiteOrdinal n ∧ assignment a n p ∧ successor n m ∧
    finiteOrdinal e ∧ formulaExtension a m e r ∧
    ∀ x s, x ∈ a → prependAssignment p x s → assignment a m s →
      (s ∈ r ↔ x ∈ d ∧ P(d, x))

/-- The inner section assertion after choosing the level and parameter tuple. -/
fol_def sectionRowsTarget over SetTheory (Q P : formula of 2) (D : formula of 1) : formula :=
  ∀ i a d t, constructibleLevel i a → t ∈ a → D(t) →
    (∀ x f, x ∈ a → orderedPair x t f → (Q(a, f) ↔ x ∈ d ∧ P(d, x))) →
    (codedSectionData P)(a, d)

namespace SectionRows

open Formula IndexedRows NumeralOrder RowExistence

fol_def matchingCode over SetTheory (M : formula of 4) (N D : formula of 3) : formula :=
  ∀ a n t, transitive a → t ∈ a → N(a, n, t) → D(a, n, t) →
    ∃ r, assignment a n r ∧ M(a, n, t, r)

def matchingAssumption (M N D : Nat) : Nat :=
  matchingCode (binarySlots 4 0 1 M) (firstSlot 3 N) (unarySlot 3 D)

def truthAssumption (M Q N : Nat) : Nat :=
  let v := Term.var language;
  indexedRowsClaim (extendedRowTuple (binarySlots 6 1 0 M) (v 1) (v 0))
    (binarySlots 4 1 0 Q) (finiteOrdinalNumeralStep (unarySlot 3 N) (v 0))

fol_def sectionRule over SetTheory (M Q P : formula of 2) (N D : formula of 1) : formula :=
  ZF.OrdinalNumerals.existsClaim N →
    ${matchingAssumption M N D} → ${truthAssumption M Q N} → sectionRowsTarget Q P D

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
        (empty (Term.var language 1)) (neg falsum) := by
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
    (∃ n, N(n) ∧ finiteOrdinal n) →
    (∀ a n t, transitive a → t ∈ a → N(n) → D(t) →
      ∃ p, assignment a n p ∧ M(p, t)) →
    (∀ a m, finiteOrdinalNumeralStep N m →
      codedTupleRelation (extendedRowTuple M) Q a m) →
    ∀ i a d t, constructibleLevel i a → t ∈ a → D(t) →
      (∀ x f, x ∈ a → orderedPair x t f → (Q(a, f) ↔ x ∈ d ∧ P(d, x))) →
      (codedSectionData P)(a, d) := by
  pintro ⟨n, hn, finite⟩ matching truth i a d t level ht deep evaluate
  phave trans : transitive a := and_left[level_transitive_and_contains_earlier(i, a)[level]]
  pcases matching(a, n, t)[trans, ht, hn, deep] with ⟨p, assigned, matched⟩
  pcases successor_exists(n) with ⟨m, next⟩
  pcases (section_of_codedTupleRelation M Q P)(a, m, p, t, d)[matched,
      truth(a, m)[⟨n, hn, next⟩], evaluate] with ⟨e, r, formula, extension, agree⟩
  pexact ⟨n, p, m, e, r, finite, assigned, next, formula, extension, agree⟩

fol_theorem sectionRows_matching_zero_rule : ZF ⊢
    ∀ a n t, transitive a → t ∈ a → empty n → ¬ ⊥ →
    ∃ p, assignment a n p ∧ emptyRowTuple p t := by
  pintro a n t trans member empty triv
  pexact rowExistence_zero_rule(a, n, t)[empty]

open Formula SetTheory.SectionRows SetTheory.IndexedRows OrdinalNumerals Reflection

theorem sectionRule_provable : ∀ M Q P N D,
    Provable language isAxiomOf (sectionRule M Q P N D) := by
  intro M Q P N D
  exact codedSectionData_of_matching M Q P N D

/-- At positive parameter length, a coded truth set over the successor length yields the
section for every level and parameter tuple satisfying the stated conditions. -/
theorem sectionRows_of_rowTruth_succ : ∀ k Q P, bound language Q ≤ 2 →
    Provable language isAxiomOf (rowTruth (S (S k)) Q) →
    Provable language isAxiomOf (sectionRowsTarget Q P (ex (packedCoordinate k))) := by
  intro k Q P hQ truth
  let n := S k
  let M := rowTuple n
  let N := finiteOrdinalNumeral n
  let D := ex (packedCoordinate k)
  let C := sectionRowsTarget Q P D
  have proof := sectionRule_provable M Q P N D
  rw [sectionRule, matchingAssumption_succ k, truthAssumption_eq n Q hQ] at proof
  have next := Provable.mp language isAxiomOf (existsClaim N) _ proof (finiteOrdinalNumeral_exists
    n)
  have last := Provable.mp language isAxiomOf (rowExistence k) (imp (rowTruth (S n) Q) C)
    next (rowTuple_exists_succ k)
  exact Provable.mp language isAxiomOf (rowTruth (S n) Q) C last truth

/-- There is no coordinate condition on the original tuple when the parameter row is empty. -/
theorem sectionRows_of_rowTruth_zero : ∀ Q P, bound language Q ≤ 2 →
    Provable language isAxiomOf (rowTruth 1 Q) →
    Provable language isAxiomOf (sectionRowsTarget Q P (neg falsum)) := by
  intro Q P hQ truth
  let M := rowTuple 0
  let N := finiteOrdinalNumeral 0
  let D := neg falsum
  let C := sectionRowsTarget Q P D
  have proof := sectionRule_provable M Q P N D
  rw [sectionRule, matchingAssumption_zero, truthAssumption_eq 0 Q hQ] at proof
  have next := Provable.mp language isAxiomOf (existsClaim N) _ proof (finiteOrdinalNumeral_exists
    0)
  let v := Term.var language
  let R := matchingCode (emptyRowTuple (v 0) (v 1)) (empty (v 1)) D
  have hR : Provable language isAxiomOf R := sectionRows_matching_zero_rule
  have last := Provable.mp language isAxiomOf R (imp (rowTruth 1 Q) C) next hR
  exact Provable.mp language isAxiomOf (rowTruth 1 Q) C last truth

/-- An in-range reflected formula supplies the coded section for a nonempty parameter row. -/
theorem sectionRows_of_reflection_succ : ∀ A k P, bound language A ≤ S (S k) →
    Provable language isAxiomOf
      (sectionRowsTarget (atLevel (formulaDescription A)) P (ex (packedCoordinate k))) := by
  intro A k P h
  exact sectionRows_of_rowTruth_succ k (atLevel (formulaDescription A)) P
    (bound_atLevel_formulaDescription A) (rowTruth_formulaDescription A (S (S k)) h)

/-- A reflected formula using at most the tested slot needs no parameter row. -/
theorem sectionRows_of_reflection_zero : ∀ A P, bound language A ≤ 1 →
    Provable language isAxiomOf (sectionRowsTarget (atLevel (formulaDescription A)) P (neg
      falsum)) :=
  by
  intro A P h
  exact sectionRows_of_rowTruth_zero (atLevel (formulaDescription A)) P
    (bound_atLevel_formulaDescription A) (rowTruth_formulaDescription A 1 h)

end FOL.ZF

end
