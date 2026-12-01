module

public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.ZF.Axioms

/-!
# Absoluteness of ordinals, pairs, and assignments in L

This module proves in ZF that basic set-theoretic predicates—ordinals, limit ordinals,
unordered and ordered pairs, function-graph lookups, variable assignments, assignment
extension, and unions of earlier levels—are absolute between the ambient universe and `L` for
constructible arguments.

- `ZF.ordinal_iff_in_L` and `ZF.ordinal_iff_relativize` prove absoluteness of `ordinal` on
  constructible sets by transitivity of `L`.
- `ZF.unorderedPair_iff_in_L`, `ZF.orderedPair_iff_in_L`, and `ZF.valueAt_iff_in_L` prove
  absoluteness of pairs and graph lookup and show that members and coordinates of
  constructible pairs belong to `L`.
- `ZF.functionOn_iff_in_L`, `ZF.assignment_iff_in_L`, and `ZF.prependAssignment_iff_in_L`
  prove absoluteness of function graphs, variable assignments, and prepending an entry.
- `ZF.limitOrdinal_in_L` and `ZF.unionOfLevels_of_in_L` prove absoluteness of limit ordinals
  and level unions.
-/

pra

/-! ## Ordinals in a transitive class -/

namespace FOL.SetTheory

/-- Both universal quantifiers in the transitivity formula range over the class C. -/
fol_def transitiveInClass over SetTheory (C : formula of 1) : formula of 1 := fun a =>
  ∀ x, C(x) → ∀ y, C(y) → x ∈ a → y ∈ x → y ∈ a

/-- The transitivity conditions for an ordinal, with quantified variables restricted to L. -/
fol_def ordinalInL over SetTheory : formula of 1 := fun a =>
  (∀ x, L(x) → ∀ y, L(y) → x ∈ a → y ∈ x → y ∈ a) ∧
    ∀ x, L(x) → x ∈ a → ∀ y, L(y) → ∀ z, L(z) → y ∈ x → z ∈ y → z ∈ x

namespace OrdinalRelativization

open Formula

def membership : Nat → Nat → Nat := fun i j =>
  rel language 0 (pair (Term.var language i) (Term.var language j))

def transitiveFormula (C : Nat) : Nat → Nat := fun n =>
  all (imp C (all (imp C (imp (membership 1 (n + 2))
    (imp (membership 0 1) (membership 0 (n + 2)))))))

theorem relativize_membership (C : Nat) : ∀ i j,
    relativize C (membership i j) = membership i j := by
  intro i j
  have index : 0 < Language.relationCount language := by
    rw [relationCount_language]
    exact lt_succ_self 0
  exact relativize_rel C 0 _ index

theorem relativize_transitive_at_var (C : Nat) : ∀ n,
    relativize C (transitive (Term.var language n)) = transitiveFormula C n := by
  intro n
  let A := membership 1 (n + 2)
  let B := membership 0 1
  let D := membership 0 (n + 2)
  have code : transitive (Term.var language n) = all (all (imp A (imp B D))) := by
    rw [transitive, Term.shift_var]
    rfl
  have inner : relativize C (imp B D) = imp B D := by
    rw [relativize_imp C B D, relativize_membership C 0 1,
      relativize_membership C 0 (n + 2)]
  have memberships : relativize C (imp A (imp B D)) = imp A (imp B D) := by
    rw [relativize_imp C A (imp B D), relativize_membership C 1 (n + 2), inner]
  have oneBinder : relativize C (all (imp A (imp B D))) =
      all (imp C (imp A (imp B D))) := by
    rw [relativize_all C (imp A (imp B D)), memberships]
  have twoBinders : relativize C (all (all (imp A (imp B D)))) = transitiveFormula C n := by
    rw [relativize_all C (all (imp A (imp B D))), oneBinder]
    rfl
  exact eq_trans (eq_congr (relativize C) code) twoBinders

end OrdinalRelativization

end FOL.SetTheory

namespace FOL.ZF

open SetTheory SetTheory.OrdinalRelativization Formula

/-- In a class closed under membership, a member is transitive if it is transitive inside
the class. The converse holds in any class. -/
fol_theorem transitive_iff_in_class (C : formula of 1) : ZF ⊢
    (∀ a x, C(a) → x ∈ a → C(x)) →
    ∀ a, C(a) → (transitive(a) ↔ (transitiveInClass C)(a)) := by
  pintro closed a ha
  pconstructor
  · pintro trans x hx y hy hxa hyx
    papply trans[x, y]
    · pexact hxa
    · pexact hyx
  · pintro trans x y hxa hyx
    phave hx : C(x)
    · papply closed[a, x]
      · pexact ha
      · pexact hxa
    phave atX : ∀ y, C(y) → x ∈ a → y ∈ x → y ∈ a
    · papply trans[x]
      pexact hx
    papply atX[y]
    · papply closed[x, y]
      · pexact hx
      · pexact hyx
    · pexact hxa
    · pexact hyx

fol_theorem ordinal_iff_in_class (C : formula of 1) : ZF ⊢
    (∀ a x, C(a) → x ∈ a → C(x)) →
    ∀ a, C(a) → (ordinal(a) ↔
      (transitiveInClass C)(a) ∧ ∀ x, C(x) → x ∈ a → (transitiveInClass C)(x)) := by
  pintro closed a ha
  phave transport : ∀ x, C(x) → (transitive(x) ↔ (transitiveInClass C)(x))
  · papply (transitive_iff_in_class C)
    pexact closed
  phave atA : transitive(a) ↔ (transitiveInClass C)(a)
  · papply transport[a]
    pexact ha
  pconstructor
  · pintro oa
    pcases oa with ⟨trans, members⟩
    pconstructor
    · papply atA
      pexact trans
    · pintro x hx hxa
      phave atX : transitive(x) ↔ (transitiveInClass C)(x)
      · papply transport[x]
        pexact hx
      papply atX
      papply members[x]
      pexact hxa
  · pintro oa
    pcases oa with ⟨trans, members⟩
    pconstructor
    · papply atA
      pexact trans
    · pintro x hxa
      phave hx : C(x)
      · papply closed[a, x]
        · pexact ha
        · pexact hxa
      phave atX : transitive(x) ↔ (transitiveInClass C)(x)
      · papply transport[x]
        pexact hx
      papply atX
      papply members[x]
      · pexact hx
      · pexact hxa

fol_theorem ordinal_iff_in_L : ZF ⊢ free a |
    L(a) → (ordinal(a) ↔ ordinalInL(a)) := by
  pintro ha
  prw [ordinalInL]
  papply (ordinal_iff_in_class L)[a]
  · pexact transitive_L
  · pexact ha

/-- For a constructible set the actual relativization of the ordinal formula is equivalent
to the ordinary ordinal formula. The set is named by free variable zero. -/
theorem ordinal_iff_relativize :
    Provable language isAxiom
      (imp (L (Term.var language 0))
        (conj (imp (ordinal (Term.var language 0))
          (relativize (L (Term.var language 0)) (ordinal (Term.var language 0))))
          (imp (relativize (L (Term.var language 0)) (ordinal (Term.var language 0)))
            (ordinal (Term.var language 0))))) := by
  let C := L (Term.var language 0)
  let A := ordinal (Term.var language 0)
  let T := transitive (Term.var language 0)
  let M := membership 0 1
  have code : A = conj T (all (imp M T)) := by
    change ordinal (Term.var language 0) = conj T (all (imp M T))
    rw [ordinal, Term.shift_var, zero_add]
    rfl
  have translated : relativize C A =
      conj (transitiveFormula C 0) (all (imp C (imp M (transitiveFormula C 0)))) := by
    rw [code, relativize_conj C, relativize_all C, relativize_imp C,
      relativize_membership C, relativize_transitive_at_var C]
  have guardedCode : ordinalInL (Term.var language 0) =
      conj (transitiveFormula C 0) (all (imp C (imp M (transitiveFormula C 0)))) := by
    rw [ordinalInL, Term.shift_var language 2 0, Term.shift_var language 1 0, zero_add 2,
      zero_add 1]
    rfl
  let inClass := fun f => Provable language isAxiom (imp C (conj (imp A f) (imp f A)))
  exact eq_subst inClass (eq_trans guardedCode (eq_symm translated)) ordinal_iff_in_L

end FOL.ZF

/-! ## Pairs and graph values inside L -/

namespace FOL.SetTheory

/-- Unordered pairing with the membership test restricted to constructible sets. -/
fol_def unorderedPairInL over SetTheory : formula of 3 := fun x y p =>
  ∀ z, L(z) → (z ∈ p ↔ (z = x ∨ z = y))

/-- Kuratowski pairing with both witnesses and all membership tests restricted to L. -/
fol_def orderedPairInL over SetTheory : formula of 3 := fun x y p =>
  ¬ (∀ s, L(s) → ¬ (¬ (∀ t, L(t) → ¬
    (unorderedPairInL(x, x, s) ∧ unorderedPairInL(x, y, t) ∧ unorderedPairInL(s, t, p)))))

/-- Graph lookup using the ordered pair formula inside L. -/
fol_def valueAtInL over SetTheory : formula of 3 := fun f x y =>
  ¬ (∀ p, L(p) → ¬ (p ∈ f ∧ orderedPairInL(x, y, p)))

open Formula

open OrdinalRelativization

/-- Relativization of the unordered pair formula with variables as arguments. -/
theorem relativize_unorderedPair : ∀ i j k,
    relativize (L (Term.var language 0))
      (unorderedPair (Term.var language i) (Term.var language j) (Term.var language k)) =
        unorderedPairInL (Term.var language i) (Term.var language j) (Term.var language k) := by
  intro i j k
  let C := L (Term.var language 0)
  let M := membership 0 (k + 1)
  let A := equal language (Term.var language 0) (Term.var language (i + 1))
  let B := equal language (Term.var language 0) (Term.var language (j + 1))
  let D := disj A B
  have code : unorderedPair (Term.var language i) (Term.var language j) (Term.var language k) =
      all (conj (imp M D) (imp D M)) := by
    rw [unorderedPair, Term.shift_var language 1 i, Term.shift_var language 1 j,
      Term.shift_var language 1 k]
    rfl
  have guardedCode :
      unorderedPairInL (Term.var language i) (Term.var language j) (Term.var language k) =
        all (imp C (conj (imp M D) (imp D M))) := by
    rw [unorderedPairInL, Term.shift_var language 1 i, Term.shift_var language 1 j,
      Term.shift_var language 1 k]
    rfl
  have disjunction : relativize C D = D := by
    change relativize C (disj A B) = disj A B
    rw [disj, relativize_imp C, relativize_neg C, relativize_equal C, relativize_equal C]
  rw [code, guardedCode, relativize_all C, relativize_conj C, relativize_imp C, relativize_imp C,
    relativize_membership C, disjunction]

/-- Relativization of the Kuratowski pair formula with variables as arguments. -/
theorem relativize_orderedPair : ∀ i j k,
    relativize (L (Term.var language 0))
      (orderedPair (Term.var language i) (Term.var language j) (Term.var language k)) =
        orderedPairInL (Term.var language i) (Term.var language j) (Term.var language k) := by
  intro i j k
  let C := L (Term.var language 0)
  let A := unorderedPair (Term.var language (i + 2)) (Term.var language (i + 2))
    (Term.var language 1)
  let B := unorderedPair (Term.var language (i + 2)) (Term.var language (j + 2))
    (Term.var language 0)
  let D := unorderedPair (Term.var language 1) (Term.var language 0) (Term.var language (k + 2))
  have code : orderedPair (Term.var language i) (Term.var language j) (Term.var language k) =
      ex (ex (conj A (conj B D))) := by
    rw [orderedPair, Term.shift_var language 2 i, Term.shift_var language 2 j,
      Term.shift_var language 2 k]
  rw [code, relativize_ex C, relativize_ex C, relativize_conj C, relativize_conj C]
  rw [relativize_unorderedPair, relativize_unorderedPair, relativize_unorderedPair]
  rw [orderedPairInL, Term.shift_var language 2 i, Term.shift_var language 2 j,
      Term.shift_var language 2 k]
  rfl

/-- Relativization of graph lookup with variables as arguments. -/
theorem relativize_valueAt : ∀ i j k,
    relativize (L (Term.var language 0))
      (valueAt (Term.var language i) (Term.var language j) (Term.var language k)) =
        valueAtInL (Term.var language i) (Term.var language j) (Term.var language k) := by
  intro i j k
  let C := L (Term.var language 0)
  let M := membership 0 (i + 1)
  let A := orderedPair (Term.var language (j + 1)) (Term.var language (k + 1)) (Term.var language 0)
  have code : valueAt (Term.var language i) (Term.var language j) (Term.var language k) =
      ex (conj M A) := by
    rw [valueAt, Term.shift_var language 1 i, Term.shift_var language 1 j,
      Term.shift_var language 1 k]
    rfl
  rw [code, relativize_ex C, relativize_conj C, relativize_membership C, relativize_orderedPair]
  rw [valueAtInL, Term.shift_var language 1 i, Term.shift_var language 1 j,
      Term.shift_var language 1 k]
  rfl

end FOL.SetTheory

namespace FOL.ZF

open SetTheory Formula

/-- For constructible arguments the restricted membership test identifies the same unordered
pair as the ordinary test. -/
fol_theorem unorderedPair_iff_in_L : ZF ⊢ ∀ x y p, L(x) → L(y) → L(p) →
    (unorderedPair(x, y, p) ↔ unorderedPairInL(x, y, p)) := by
  pintro x y p hx hy hp
  pconstructor
  · pintro pair z hz
    pexact pair[z]
  · pintro pair z
    pconstructor
    · pintro hz
      phave hLz : L(z)
      · papply transitive_L[p, z]
        · pexact hp
        · pexact hz
      phave test : z ∈ p ↔ (z = x ∨ z = y)
      · papply pair[z]
        pexact hLz
      papply test
      pexact hz
    · pintro either
      phave hLz : L(z)
      · pcases either with zx | zy
        · prw [zx]
          pexact hx
        · prw [zy]
          pexact hy
      phave test : z ∈ p ↔ (z = x ∨ z = y)
      · papply pair[z]
        pexact hLz
      papply test
      pexact either

/-- The two witnesses in an ordinary Kuratowski pair belong to the pair, so transitivity
supplies their constructibility. -/
fol_theorem orderedPair_iff_in_L : ZF ⊢ ∀ x y p, L(x) → L(y) → L(p) →
    (orderedPair(x, y, p) ↔ orderedPairInL(x, y, p)) := by
  pintro x y p hx hy hp
  pconstructor
  · pintro pair
    pcases pair with ⟨s, t, singleton, doubleton, outer⟩
    phave hs : L(s)
    · papply transitive_L[p, s]
      · pexact hp
      · papply outer[s]
        pleft
        prefl
    phave ht : L(t)
    · papply transitive_L[p, t]
      · pexact hp
      · papply outer[t]
        pright
        prefl
    phave tests : unorderedPairInL(x, x, s) ∧ unorderedPairInL(x, y, t) ∧
        unorderedPairInL(s, t, p)
    · pconstructor
      · papply unorderedPair_iff_in_L[x, x, s]
        · pexact hx
        · pexact hx
        · pexact hs
        · pexact singleton
      · pconstructor
        · papply unorderedPair_iff_in_L[x, y, t]
          · pexact hx
          · pexact hy
          · pexact ht
          · pexact doubleton
        · papply unorderedPair_iff_in_L[s, t, p]
          · pexact hs
          · pexact ht
          · pexact hp
          · pexact outer
    pintro denied
    papply denied[s]
    · pexact hs
    · pintro deniedAtS
      papply deniedAtS[t]
      · pexact ht
      · pexact tests
  · pintro pair denied
    papply pair
    pintro s hs inner
    papply inner
    pintro t ht tests
    pcases tests with ⟨singleton, doubleton, outer⟩
    papply denied[s]
    pexists t
    pconstructor
    · papply unorderedPair_iff_in_L[x, x, s]
      · pexact hx
      · pexact hx
      · pexact hs
      · pexact singleton
    · pconstructor
      · papply unorderedPair_iff_in_L[x, y, t]
        · pexact hx
        · pexact hy
        · pexact ht
        · pexact doubleton
      · papply unorderedPair_iff_in_L[s, t, p]
        · pexact hs
        · pexact ht
        · pexact hp
        · pexact outer

/-- A constructible graph has the same values at constructible arguments when graph lookup
is restricted to L. -/
fol_theorem valueAt_iff_in_L_forall : ZF ⊢ ∀ f x y, L(f) → L(x) → L(y) →
    (valueAt(f, x, y) ↔ valueAtInL(f, x, y)) := by
  pintro f x y hf hx hy
  pconstructor
  · pintro value denied
    pcases value with ⟨p, member, pair⟩
    phave hp : L(p)
    · papply transitive_L[f, p]
      · pexact hf
      · pexact member
    papply denied[p]
    · pexact hp
    · pconstructor
      · pexact member
      · papply orderedPair_iff_in_L[x, y, p]
        · pexact hx
        · pexact hy
        · pexact hp
        · pexact pair
  · pintro value denied
    papply value
    pintro p hp witness
    pcases witness with ⟨member, pair⟩
    papply denied[p]
    pconstructor
    · pexact member
    · papply orderedPair_iff_in_L[x, y, p]
      · pexact hx
      · pexact hy
      · pexact hp
      · pexact pair

fol_theorem valueAt_iff_in_L : ZF ⊢ free f x y | L(f) → L(x) → L(y) →
    (valueAt(f, x, y) ↔ valueAtInL(f, x, y)) := by
  pexact valueAt_iff_in_L_forall[f, x, y]

/-- For a constructible graph and constructible arguments, graph lookup agrees with its
actual relativization to L. Free variables zero, one, and two name the graph, input, and output. -/
theorem valueAt_iff_relativize :
    let f := Term.var language 0;
    let x := Term.var language 1;
    let y := Term.var language 2;
    let A := valueAt f x y;
    let B := relativize (L (Term.var language 0)) A;
    Provable language isAxiom
      (imp (L f) (imp (L x) (imp (L y) (conj (imp A B) (imp B A))))) := by
  rw [relativize_valueAt 0 1 2]
  exact valueAt_iff_in_L

/-- Both coordinates of a constructible Kuratowski pair are constructible. -/
fol_theorem orderedPair_coordinates_in_L : ZF ⊢ ∀ x y p,
    L(p) → orderedPair(x, y, p) → L(x) ∧ L(y) := by
  pintro x y p hp pair
  pcases pair with ⟨s, t, singleton, doubleton, outer⟩
  phave ht : L(t)
  · papply transitive_L[p, t]
    · pexact hp
    · papply outer[t]
      pright
      prefl
  pconstructor
  · papply transitive_L[t, x]
    · pexact ht
    · papply doubleton[x]
      pleft
      prefl
  · papply transitive_L[t, y]
    · pexact ht
    · papply doubleton[y]
      pright
      prefl

/-- Both coordinates of an edge of a constructible graph are constructible. -/
fol_theorem valueAt_coordinates_in_L : ZF ⊢ ∀ f x y,
    L(f) → valueAt(f, x, y) → L(x) ∧ L(y) := by
  pintro f x y hf value
  pcases value with ⟨p, member, pair⟩
  papply orderedPair_coordinates_in_L[x, y, p]
  · papply transitive_L[f, p]
    · pexact hf
    · pexact member
  · pexact pair

/-- A value of a constructible graph is constructible. -/
fol_theorem valueAt_output_in_L : ZF ⊢ ∀ f x y, L(f) → valueAt(f, x, y) → L(y) := by
  pintro f x y hf value
  papply valueAt_coordinates_in_L[f, x, y]
  · pexact hf
  · pexact value

end FOL.ZF

/-! ## Function graphs and assignments inside L -/

namespace FOL.SetTheory

/-- The graph and uniqueness tests in `functionOn` with quantifiers restricted to L. -/
fol_def functionOnInL over SetTheory : formula of 2 := fun f d =>
  (∀ p, L(p) → p ∈ f → ¬ (∀ x, L(x) → ¬ (¬ (∀ y, L(y) → ¬
    (x ∈ d ∧ orderedPairInL(x, y, p)))))) ∧
  ∀ x, L(x) → x ∈ d → ¬ (∀ y, L(y) → ¬ (valueAtInL(f, x, y) ∧
    ∀ z, L(z) → valueAtInL(f, x, z) → z = y))

/-- The assignment predicate with each quantifier restricted to L. -/
fol_def assignmentInL over SetTheory : formula of 3 := fun a n s =>
  functionOnInL(s, n) ∧ ∀ i, L(i) → ∀ x, L(x) → valueAtInL(s, i, x) → x ∈ a

open Formula OrdinalRelativization

/-- Relativization of the function graph predicate with variables as arguments. -/
theorem relativize_functionOn : ∀ i j,
    relativize (L (Term.var language 0))
      (functionOn (Term.var language i) (Term.var language j)) =
        functionOnInL (Term.var language i) (Term.var language j) := by
  intro i j
  let C := L (Term.var language 0)
  let M := membership 0 (i + 1)
  let N := membership 1 (j + 3)
  let O := membership 0 (j + 1)
  let P := orderedPair (Term.var language 1) (Term.var language 0) (Term.var language 2)
  let V := valueAt (Term.var language (i + 2)) (Term.var language 1) (Term.var language 0)
  let W := valueAt (Term.var language (i + 3)) (Term.var language 2) (Term.var language 0)
  let E := equal language (Term.var language 0) (Term.var language 1)
  let edges := all (imp M (ex (ex (conj N P))))
  let values := all (imp O (ex (conj V (all (imp W E)))))
  have code : functionOn (Term.var language i) (Term.var language j) =
      conj edges values := by
    rw [functionOn, Term.shift_var language 1 i, Term.shift_var language 3 j,
      Term.shift_var language 1 j, Term.shift_var language 2 i, Term.shift_var language 3 i]
    rfl
  have edgeCode : relativize C edges =
      all (imp C (imp M (existsInClass C (existsInClass C
        (conj N (orderedPairInL (Term.var language 1) (Term.var language 0)
          (Term.var language 2))))))) := by
    change relativize C (all (imp M (ex (ex (conj N P))))) = _
    rw [relativize_all C, relativize_imp C, relativize_membership C, relativize_ex C,
      relativize_ex C, relativize_conj C, relativize_membership C, relativize_orderedPair]
  have valueCode : relativize C values =
      all (imp C (imp O (existsInClass C
        (conj (valueAtInL (Term.var language (i + 2)) (Term.var language 1) (Term.var language 0))
          (all (imp C (imp (valueAtInL (Term.var language (i + 3)) (Term.var language 2)
            (Term.var language 0)) E))))))) := by
    change relativize C (all (imp O (ex (conj V (all (imp W E)))))) = _
    rw [relativize_all C, relativize_imp C, relativize_membership C, relativize_ex C,
      relativize_conj C, relativize_all C, relativize_imp C, relativize_valueAt,
      relativize_valueAt, relativize_equal C]
  rw [code, relativize_conj C edges values, edgeCode, valueCode]
  rw [functionOnInL, Term.shift_var language 1 i, Term.shift_var language 3 j,
    Term.shift_var language 1 j, Term.shift_var language 2 i, Term.shift_var language 3 i]
  rfl

/-- Relativization of the assignment predicate with variables as arguments. -/
theorem relativize_assignment : ∀ i j k,
    relativize (L (Term.var language 0))
      (assignment (Term.var language i) (Term.var language j) (Term.var language k)) =
        assignmentInL (Term.var language i) (Term.var language j) (Term.var language k) := by
  intro i j k
  let C := L (Term.var language 0)
  let F := functionOn (Term.var language k) (Term.var language j)
  let G := functionOnInL (Term.var language k) (Term.var language j)
  let V := valueAt (Term.var language (k + 2)) (Term.var language 1) (Term.var language 0)
  let W := valueAtInL (Term.var language (k + 2)) (Term.var language 1) (Term.var language 0)
  let M := membership 0 (i + 2)
  have code : assignment (Term.var language i) (Term.var language j) (Term.var language k) =
      conj F (all (all (imp V M))) := by
    rw [assignment, Term.shift_var language 2 i, Term.shift_var language 2 k]
    rfl
  have guardedCode :
      assignmentInL (Term.var language i) (Term.var language j) (Term.var language k) =
        conj G (all (imp C (all (imp C (imp W M))))) := by
    rw [assignmentInL, Term.shift_var language 2 i, Term.shift_var language 2 k]
    rfl
  rw [code, guardedCode, relativize_conj C F, relativize_functionOn k j,
    relativize_all_all C, relativize_imp C V M, relativize_valueAt, relativize_membership C]

end FOL.SetTheory

namespace FOL.ZF

open SetTheory Formula

/-- On a constructible domain, a constructible graph is a function exactly when its
relativized graph conditions hold. -/
fol_theorem functionOn_iff_in_L_forall : ZF ⊢ ∀ f d, L(f) → L(d) →
    (functionOn(f, d) ↔ functionOnInL(f, d)) := by
  pintro f d hf hd
  pconstructor
  · pintro graph
    pcases graph with ⟨edges, values⟩
    pconstructor
    · pintro p hp member
      phave edge : ∃ x y, x ∈ d ∧ orderedPair(x, y, p)
      · papply edges[p]
        pexact member
      pcases edge with ⟨x, y, domain, pair⟩
      phave coordinates : L(x) ∧ L(y)
      · papply orderedPair_coordinates_in_L[x, y, p]
        · pexact hp
        · pexact pair
      pcases coordinates with ⟨hx, hy⟩
      pintro denied
      papply denied[x]
      · pexact hx
      · pintro deniedAtX
        papply deniedAtX[y]
        · pexact hy
        · pconstructor
          · pexact domain
          · papply orderedPair_iff_in_L[x, y, p]
            · pexact hx
            · pexact hy
            · pexact hp
            · pexact pair
    · pintro x hx domain
      phave result : ∃ y, valueAt(f, x, y) ∧ ∀ z, valueAt(f, x, z) → z = y
      · papply values[x]
        pexact domain
      pcases result with ⟨y, lookup, unique⟩
      phave hy : L(y)
      · papply valueAt_output_in_L[f, x, y]
        · pexact hf
        · pexact lookup
      pintro denied
      papply denied[y]
      · pexact hy
      · pconstructor
        · papply valueAt_iff_in_L_forall[f, x, y]
          · pexact hf
          · pexact hx
          · pexact hy
          · pexact lookup
        · pintro z hz lookupZ
          papply unique[z]
          papply valueAt_iff_in_L_forall[f, x, z]
          · pexact hf
          · pexact hx
          · pexact hz
          · pexact lookupZ
  · pintro graph
    pcases graph with ⟨edges, values⟩
    pconstructor
    · pintro p member
      phave hp : L(p)
      · papply transitive_L[f, p]
        · pexact hf
        · pexact member
      phave hasEdge : ¬ (∀ x, L(x) → ¬ (¬ (∀ y, L(y) → ¬
          (x ∈ d ∧ orderedPairInL(x, y, p)))))
      · papply edges[p]
        · pexact hp
        · pexact member
      pintro denied
      papply hasEdge
      pintro x hx inner
      papply inner
      pintro y hy edge
      pcases edge with ⟨domain, pair⟩
      papply denied[x]
      pexists y
      pconstructor
      · pexact domain
      · papply orderedPair_iff_in_L[x, y, p]
        · pexact hx
        · pexact hy
        · pexact hp
        · pexact pair
    · pintro x domain
      phave hx : L(x)
      · papply transitive_L[d, x]
        · pexact hd
        · pexact domain
      phave hasValue : ¬ (∀ y, L(y) → ¬ (valueAtInL(f, x, y) ∧
          ∀ z, L(z) → valueAtInL(f, x, z) → z = y))
      · papply values[x]
        · pexact hx
        · pexact domain
      pintro denied
      papply hasValue
      pintro y hy result
      pcases result with ⟨lookup, unique⟩
      papply denied[y]
      pconstructor
      · papply valueAt_iff_in_L_forall[f, x, y]
        · pexact hf
        · pexact hx
        · pexact hy
        · pexact lookup
      · pintro z lookupZ
        phave hz : L(z)
        · papply valueAt_output_in_L[f, x, z]
          · pexact hf
          · pexact lookupZ
        papply unique[z]
        · pexact hz
        · papply valueAt_iff_in_L_forall[f, x, z]
          · pexact hf
          · pexact hx
          · pexact hz
          · pexact lookupZ

fol_theorem functionOn_iff_in_L : ZF ⊢ free f d | L(f) → L(d) →
    (functionOn(f, d) ↔ functionOnInL(f, d)) := by
  pexact functionOn_iff_in_L_forall[f, d]

/-- For a constructible graph and domain, `functionOn` agrees with its relativization to L.
Free variables zero and one name the graph and its domain. -/
theorem functionOn_iff_relativize :
    let f := Term.var language 0;
    let d := Term.var language 1;
    let A := functionOn f d;
    let B := relativize (L (Term.var language 0)) A;
    Provable language isAxiom (imp (L f) (imp (L d) (conj (imp A B) (imp B A)))) := by
  rw [relativize_functionOn 0 1]
  exact functionOn_iff_in_L

/-- A constructible assignment graph satisfies the same domain and range requirements in L. -/
fol_theorem assignment_iff_in_L : ZF ⊢ free a n s | L(a) → L(n) → L(s) →
    (assignment(a, n, s) ↔ assignmentInL(a, n, s)) := by
  pintro ha hn hs
  pconstructor
  · pintro assign
    pcases assign with ⟨graph, range⟩
    pconstructor
    · papply functionOn_iff_in_L_forall[s, n]
      · pexact hs
      · pexact hn
      · pexact graph
    · pintro i hi x hx lookup
      papply range[i, x]
      papply valueAt_iff_in_L_forall[s, i, x]
      · pexact hs
      · pexact hi
      · pexact hx
      · pexact lookup
  · pintro assign
    pcases assign with ⟨graph, range⟩
    pconstructor
    · papply functionOn_iff_in_L_forall[s, n]
      · pexact hs
      · pexact hn
      · pexact graph
    · pintro i x lookup
      phave coordinates : L(i) ∧ L(x)
      · papply valueAt_coordinates_in_L[s, i, x]
        · pexact hs
        · pexact lookup
      pcases coordinates with ⟨hi, hx⟩
      phave rangeAtI : ∀ x, L(x) → valueAtInL(s, i, x) → x ∈ a
      · papply range[i]
        pexact hi
      papply rangeAtI[x]
      · pexact hx
      · papply valueAt_iff_in_L_forall[s, i, x]
        · pexact hs
        · pexact hi
        · pexact hx
        · pexact lookup

/-- For constructible parameters, the assignment predicate agrees with its relativization to L.
Free variables zero, one, and two name the range bound, domain, and graph. -/
theorem assignment_iff_relativize :
    let a := Term.var language 0;
    let n := Term.var language 1;
    let s := Term.var language 2;
    let A := assignment a n s;
    let B := relativize (L (Term.var language 0)) A;
    Provable language isAxiom
      (imp (L a) (imp (L n) (imp (L s) (conj (imp A B) (imp B A))))) := by
  rw [relativize_assignment 0 1 2]
  exact assignment_iff_in_L

end FOL.ZF

/-! ## Prepending an assignment entry inside L -/

namespace FOL.SetTheory

fol_def isEmptyInL over SetTheory : formula of 1 := fun a =>
  ∀ z, L(z) → z ∉ a

fol_def successorInL over SetTheory : formula of 2 := fun a b =>
  ∀ z, L(z) → (z ∈ b ↔ (z ∈ a ∨ z = a))

fol_def prependedValueInL over SetTheory : formula of 4 := fun p x i y =>
  (isEmptyInL(i) ∧ y = x) ∨
    ¬ (∀ j, L(j) → ¬ (successorInL(j, i) ∧ valueAtInL(p, j, y)))

fol_def prependAssignmentInL over SetTheory : formula of 3 := fun p x s =>
  ∀ i, L(i) → ∀ y, L(y) → (valueAtInL(s, i, y) ↔ prependedValueInL(p, x, i, y))

open Formula OrdinalRelativization

theorem relativize_isEmpty : ∀ i,
    relativize (L (Term.var language 0)) (isEmpty (Term.var language i)) =
      isEmptyInL (Term.var language i) := by
  intro i
  let C := L (Term.var language 0)
  let M := membership 0 (i + 1)
  have code : isEmpty (Term.var language i) = all (neg M) := by
    rw [isEmpty, Term.shift_var language 1 i]
    rfl
  have restricted : isEmptyInL (Term.var language i) = all (imp C (neg M)) := by
    rw [isEmptyInL, Term.shift_var language 1 i]
    rfl
  rw [code, restricted, relativize_all C, relativize_neg C, relativize_membership C]

theorem relativize_successor : ∀ i j,
    relativize (L (Term.var language 0)) (successor (Term.var language i) (Term.var language j)) =
      successorInL (Term.var language i) (Term.var language j) := by
  intro i j
  let C := L (Term.var language 0)
  let M := membership 0 (j + 1)
  let N := membership 0 (i + 1)
  let E := equal language (Term.var language 0) (Term.var language (i + 1))
  let D := disj N E
  have code : successor (Term.var language i) (Term.var language j) =
      all (conj (imp M D) (imp D M)) := by
    rw [successor, Term.shift_var language 1 i, Term.shift_var language 1 j]
    rfl
  have restricted : successorInL (Term.var language i) (Term.var language j) =
      all (imp C (conj (imp M D) (imp D M))) := by
    rw [successorInL, Term.shift_var language 1 i, Term.shift_var language 1 j]
    rfl
  have disjunction : relativize C D = D := by
    change relativize C (disj N E) = disj N E
    rw [disj, relativize_imp C, relativize_neg C, relativize_membership C, relativize_equal C]
  rw [code, restricted, relativize_all C, relativize_conj C, relativize_imp C, relativize_imp C,
    relativize_membership C, disjunction]

theorem relativize_prependedValue : ∀ i j k l,
    relativize (L (Term.var language 0)) (prependedValue (Term.var language i)
      (Term.var language j) (Term.var language k) (Term.var language l)) =
      prependedValueInL (Term.var language i) (Term.var language j)
        (Term.var language k) (Term.var language l) := by
  intro i j k l
  let v := Term.var language
  let C := L (v 0)
  let E := equal language (v l) (v j)
  let S := successor (v 0) (v (k + 1))
  let T := successorInL (v 0) (v (k + 1))
  let V := valueAt (v (i + 1)) (v 0) (v (l + 1))
  let W := valueAtInL (v (i + 1)) (v 0) (v (l + 1))
  have code : prependedValue (v i) (v j) (v k) (v l) =
      disj (conj (isEmpty (v k)) E) (ex (conj S V)) := by
    rw [prependedValue, natZero, Term.shift_var language 1 i, Term.shift_var language 1 k,
      Term.shift_var language 1 l]
  have restricted : prependedValueInL (v i) (v j) (v k) (v l) =
      disj (conj (isEmptyInL (v k)) E) (existsInClass C (conj T W)) := by
    rw [prependedValueInL, Term.shift_var language 1 i, Term.shift_var language 1 k,
      Term.shift_var language 1 l]
    rfl
  rw [code, restricted, disj, relativize_imp C, relativize_neg C, relativize_conj C,
    relativize_isEmpty k, relativize_equal C, relativize_ex C, relativize_conj C,
    relativize_successor 0 (k + 1), relativize_valueAt (i + 1) 0 (l + 1)]
  rfl

/-- The computed relativization of assignment extension on variables is `prependAssignmentInL`. -/
theorem relativize_prependAssignment : ∀ i j k,
    relativize (L (Term.var language 0)) (prependAssignment (Term.var language i)
      (Term.var language j) (Term.var language k)) =
      prependAssignmentInL (Term.var language i) (Term.var language j) (Term.var language k) := by
  intro i j k
  let v := Term.var language
  let C := L (v 0)
  let A := valueAt (v (k + 2)) (v 1) (v 0)
  let B := prependedValue (v (i + 2)) (v (j + 2)) (v 1) (v 0)
  let D := valueAtInL (v (k + 2)) (v 1) (v 0)
  let E := prependedValueInL (v (i + 2)) (v (j + 2)) (v 1) (v 0)
  have code : prependAssignment (v i) (v j) (v k) =
      all (all (conj (imp A B) (imp B A))) := by
    rw [prependAssignment, Term.shift_var language 2 i, Term.shift_var language 2 j,
      Term.shift_var language 2 k]
  have restricted : prependAssignmentInL (v i) (v j) (v k) =
      all (imp C (all (imp C (conj (imp D E) (imp E D))))) := by
    rw [prependAssignmentInL, Term.shift_var language 2 i, Term.shift_var language 2 j,
      Term.shift_var language 2 k]
  rw [code, restricted, relativize_all_all C, relativize_conj C, relativize_imp C,
    relativize_imp C, relativize_valueAt (k + 2) 1 0,
    relativize_prependedValue (i + 2) (j + 2) 1 0]

end FOL.SetTheory

namespace FOL.ZF

open SetTheory Formula

fol_theorem isEmpty_iff_in_L : ZF ⊢ ∀ a, L(a) → (isEmpty(a) ↔ isEmptyInL(a)) := by
  pintro a ha
  pconstructor
  · pintro empty z hz
    pexact empty[z]
  · pintro empty z hz
    phave lz : L(z)
    · papply transitive_L[a, z]
      · pexact ha
      · pexact hz
    papply empty[z]
    · pexact lz
    · pexact hz

fol_theorem successor_iff_in_L : ZF ⊢ ∀ a b, L(a) → L(b) →
    (successor(a, b) ↔ successorInL(a, b)) := by
  pintro a b ha hb
  pconstructor
  · pintro succ z hz
    pexact succ[z]
  · pintro succ z
    pconstructor
    · pintro member
      phave hz : L(z)
      · papply transitive_L[b, z]
        · pexact hb
        · pexact member
      papply succ[z]
      · pexact hz
      · pexact member
    · pintro added
      phave hz : L(z)
      · pcases added with member | same
        · papply transitive_L[a, z]
          · pexact ha
          · pexact member
        · psubst same
          pexact ha
      papply succ[z]
      · pexact hz
      · pexact added

/-- The successor of a constructible set is definable over a level containing that set. -/
fol_theorem successor_constructible : ZF ⊢ ∀ a b, L(a) → successor(a, b) → L(b) := by
  pintro a b ha succ
  pcases ha with ⟨i, c, level, hc⟩
  phave properties : transitive(c) ∧
      (∀ j d, j ∈ i → constructibleLevel(j, d) → ∀ z, z ∈ d → z ∈ c)
  · papply level_transitive_and_contains_earlier[i, c]
    pexact level
  pcases properties with ⟨trans, _⟩
  papply constructible_of_definableSubset[i, c, b]
  · pexact level
  · papply definableSubset_successor[c, a, b]
    · pexact trans
    · pexact hc
    · pexact succ

fol_theorem prependedValue_coordinates_in_L : ZF ⊢ ∀ p x i y, L(p) → L(x) →
    prependedValue(p, x, i, y) → L(i) ∧ L(y) := by
  pintro p x i y hp hx value
  pcases value with ⟨empty, same⟩ | ⟨j, succ, lookup⟩
  · pconstructor
    · papply empty_constructible[i]
      pexact empty
    · psubst same
      pexact hx
  · phave coordinates : L(j) ∧ L(y)
    · papply valueAt_coordinates_in_L[p, j, y]
      · pexact hp
      · pexact lookup
    pcases coordinates with ⟨hj, hy⟩
    pconstructor
    · papply successor_constructible[j, i]
      · pexact hj
      · pexact succ
    · pexact hy

fol_theorem prependedValue_iff_in_L : ZF ⊢ ∀ p x i y, L(p) → L(i) → L(y) →
    (prependedValue(p, x, i, y) ↔ prependedValueInL(p, x, i, y)) := by
  pintro p x i y hp hi hy
  pconstructor
  · phave emptyIff : isEmpty(i) ↔ isEmptyInL(i)
    · papply isEmpty_iff_in_L[i]
      pexact hi
    pcases emptyIff with ⟨emptyToL, _⟩
    pintro value
    pcases value with ⟨empty, same⟩ | ⟨j, succ, lookup⟩
    · pleft
      pconstructor
      · papply emptyToL
        pexact empty
      · pexact same
    · pright
      phave hj : L(j)
      · papply transitive_L[i, j]
        · pexact hi
        · papply successor_mem_self[j, i]
          pexact succ
      phave succIff : successor(j, i) ↔ successorInL(j, i)
      · papply successor_iff_in_L[j, i]
        · pexact hj
        · pexact hi
      pcases succIff with ⟨succToL, _⟩
      phave lookupIff : valueAt(p, j, y) ↔ valueAtInL(p, j, y)
      · papply valueAt_iff_in_L_forall[p, j, y]
        · pexact hp
        · pexact hj
        · pexact hy
      pcases lookupIff with ⟨lookupToL, _⟩
      pintro denied
      papply denied[j]
      · pexact hj
      · pconstructor
        · papply succToL
          pexact succ
        · papply lookupToL
          pexact lookup
  · phave emptyIff : isEmpty(i) ↔ isEmptyInL(i)
    · papply isEmpty_iff_in_L[i]
      pexact hi
    pcases emptyIff with ⟨_, emptyFromL⟩
    pintro value
    pcases value with ⟨empty, same⟩ | existsShift
    · pleft
      pconstructor
      · papply emptyFromL
        pexact empty
      · pexact same
    · pright
      pintro denied
      papply existsShift
      pintro j hj shift
      pcases shift with ⟨succ, lookup⟩
      phave succIff : successor(j, i) ↔ successorInL(j, i)
      · papply successor_iff_in_L[j, i]
        · pexact hj
        · pexact hi
      pcases succIff with ⟨_, succFromL⟩
      phave lookupIff : valueAt(p, j, y) ↔ valueAtInL(p, j, y)
      · papply valueAt_iff_in_L_forall[p, j, y]
        · pexact hp
        · pexact hj
        · pexact hy
      pcases lookupIff with ⟨_, lookupFromL⟩
      papply denied[j]
      pconstructor
      · papply succFromL
        pexact succ
      · papply lookupFromL
        pexact lookup

/-- Extending an assignment agrees inside and outside L for constructible inputs. -/
fol_theorem prependAssignment_iff_in_L : ZF ⊢ free p x s | L(p) → L(x) → L(s) →
    (prependAssignment(p, x, s) ↔ prependAssignmentInL(p, x, s)) := by
  pintro hp hx hs
  pconstructor
  · pintro prepend i hi y hy
    pconstructor
    · pintro lookup
      papply prependedValue_iff_in_L[p, x, i, y]
      · pexact hp
      · pexact hi
      · pexact hy
      · papply prepend[i, y]
        papply valueAt_iff_in_L_forall[s, i, y]
        · pexact hs
        · pexact hi
        · pexact hy
        · pexact lookup
    · pintro value
      papply valueAt_iff_in_L_forall[s, i, y]
      · pexact hs
      · pexact hi
      · pexact hy
      · papply prepend[i, y]
        papply prependedValue_iff_in_L[p, x, i, y]
        · pexact hp
        · pexact hi
        · pexact hy
        · pexact value
  · pintro prepend i y
    pconstructor
    · pintro lookup
      phave coordinates : L(i) ∧ L(y)
      · papply valueAt_coordinates_in_L[s, i, y]
        · pexact hs
        · pexact lookup
      pcases coordinates with ⟨hi, hy⟩
      papply prependedValue_iff_in_L[p, x, i, y]
      · pexact hp
      · pexact hi
      · pexact hy
      · phave atI : ∀ z, L(z) → (valueAtInL(s, i, z) ↔ prependedValueInL(p, x, i, z))
        · papply prepend[i]
          pexact hi
        papply atI[y]
        · pexact hy
        · papply valueAt_iff_in_L_forall[s, i, y]
          · pexact hs
          · pexact hi
          · pexact hy
          · pexact lookup
    · pintro value
      phave coordinates : L(i) ∧ L(y)
      · papply prependedValue_coordinates_in_L[p, x, i, y]
        · pexact hp
        · pexact hx
        · pexact value
      pcases coordinates with ⟨hi, hy⟩
      papply valueAt_iff_in_L_forall[s, i, y]
      · pexact hs
      · pexact hi
      · pexact hy
      · phave atI : ∀ z, L(z) → (valueAtInL(s, i, z) ↔ prependedValueInL(p, x, i, z))
        · papply prepend[i]
          pexact hi
        papply atI[y]
        · pexact hy
        · papply prependedValue_iff_in_L[p, x, i, y]
          · pexact hp
          · pexact hi
          · pexact hy
          · pexact value

/-- Assignment extension agrees with its numerical relativization to L. Free positions zero,
one, and two name the original graph, the new first entry, and the extended graph. -/
theorem prependAssignment_iff_relativize :
    let p := Term.var language 0;
    let x := Term.var language 1;
    let s := Term.var language 2;
    let A := prependAssignment p x s;
    let B := relativize (L (Term.var language 0)) A;
    Provable language isAxiom
      (imp (L p) (imp (L x) (imp (L s) (conj (imp A B) (imp B A))))) := by
  rw [relativize_prependAssignment 0 1 2]
  exact prependAssignment_iff_in_L

end FOL.ZF

/-! ## Limit ordinals and level unions inside L -/

namespace FOL.SetTheory

fol_def limitOrdinalInL over SetTheory : formula of 1 := fun i =>
  ordinalInL(i) ∧ (¬ (∀ x, L(x) → ¬ (x ∈ i))) ∧
    ¬ (¬ (∀ j, L(j) → ¬ successorInL(j, i)))

fol_def unionOfLevelsInL over SetTheory : formula of 3 := fun h i b =>
  ∀ x, L(x) → (x ∈ b ↔ ¬ (∀ j, L(j) → ¬ (¬ (∀ a, L(a) → ¬
    (j ∈ i ∧ valueAtInL(h, j, a) ∧ x ∈ a)))))

open Formula OrdinalRelativization

theorem relativize_ordinal : ∀ i, relativize (L (Term.var language 0))
    (ordinal (Term.var language i)) = ordinalInL (Term.var language i) := by
  intro i
  let v := Term.var language
  let C := L (v 0)
  let T := transitive (v i)
  let U := transitive (v 0)
  let M := membership 0 (i + 1)
  have shape : ordinal (v i) = conj T (all (imp M U)) := by
    rw [ordinal, Term.shift_var language 1 i]
    rfl
  have restricted : ordinalInL (v i) =
      conj (transitiveFormula C i) (all (imp C (imp M (transitiveFormula C 0)))) := by
    rw [ordinalInL, Term.shift_var language 2 i, Term.shift_var language 1 i]
    rfl
  rw [shape, restricted, relativize_conj C, relativize_all C, relativize_imp C,
    relativize_membership C, relativize_transitive_at_var C i, relativize_transitive_at_var C 0]

theorem relativize_limitOrdinal : ∀ i, relativize (L (Term.var language 0))
    (limitOrdinal (Term.var language i)) = limitOrdinalInL (Term.var language i) := by
  intro i
  let v := Term.var language
  let C := L (v 0)
  let M := membership 0 (i + 1)
  let S := successor (v 0) (v (i + 1))
  let T := successorInL (v 0) (v (i + 1))
  have shape : limitOrdinal (v i) = conj (ordinal (v i)) (conj (ex M) (neg (ex S))) := by
    rw [limitOrdinal, Term.shift_var language 1 i]
    rfl
  have restricted : limitOrdinalInL (v i) =
      conj (ordinalInL (v i)) (conj (existsInClass C M) (neg (existsInClass C T))) := by
    rw [limitOrdinalInL, Term.shift_var language 1 i]
    rfl
  rw [shape, restricted, relativize_conj C, relativize_ordinal, relativize_conj C,
    relativize_ex C M, relativize_membership C, relativize_neg C, relativize_ex C S,
    relativize_successor]

theorem relativize_unionOfLevels : ∀ h i b, relativize (L (Term.var language 0))
    (unionOfLevels (Term.var language h) (Term.var language i) (Term.var language b)) =
      unionOfLevelsInL (Term.var language h) (Term.var language i) (Term.var language b) := by
  intro h i b
  let v := Term.var language
  let C := L (v 0)
  let M := membership 0 (b + 1)
  let J := membership 1 (i + 3)
  let X := membership 2 0
  let V := valueAt (v (h + 3)) (v 1) (v 0)
  let W := valueAtInL (v (h + 3)) (v 1) (v 0)
  let E := ex (ex (conj J (conj V X)))
  let R := existsInClass C (existsInClass C (conj J (conj W X)))
  have shape : unionOfLevels (v h) (v i) (v b) =
      all (conj (imp M E) (imp E M)) := by
    rw [unionOfLevels, Term.shift_var language 1 b, Term.shift_var language 3 i,
      Term.shift_var language 3 h]
    rfl
  have restricted : unionOfLevelsInL (v h) (v i) (v b) =
      all (imp C (conj (imp M R) (imp R M))) := by
    rw [unionOfLevelsInL, Term.shift_var language 1 b, Term.shift_var language 3 i,
      Term.shift_var language 3 h]
    rfl
  have located : relativize C E = R := by
    change relativize C (ex (ex (conj J (conj V X)))) = _
    rw [relativize_ex C, relativize_ex C, relativize_conj C, relativize_membership C,
      relativize_conj C, relativize_valueAt, relativize_membership C]
  rw [shape, restricted, relativize_all C, relativize_conj C, relativize_imp C,
    relativize_imp C, relativize_membership C, located]

end FOL.SetTheory

namespace FOL.ZF

open SetTheory

fol_theorem ordinal_iff_in_L_forall : ZF ⊢ ∀ i, L(i) → (ordinal(i) ↔ ordinalInL(i)) :=
    by
  pintro i
  pexact ordinal_iff_in_L

/-- The membership test and the exclusion of successor ordinals hold inside L. -/
fol_theorem limitOrdinal_in_L : ZF ⊢ ∀ i, L(i) → limitOrdinal(i) → limitOrdinalInL(i) := by
  pintro i hi limit
  pcases limit with ⟨oi, populated, noPred⟩
  pconstructor
  · papply ordinal_iff_in_L_forall[i]
    · pexact hi
    · pexact oi
  pconstructor
  · pcases populated with ⟨x, hx⟩
    pintro none
    papply none[x]
    · papply transitive_L[i, x]
      · pexact hi
      · pexact hx
    · pexact hx
  · pintro pred
    papply pred
    pintro j hj step
    papply noPred
    pexists j
    papply successor_iff_in_L[j, i]
    · pexact hj
    · pexact hi
    · pexact step

/-- All earlier indices and all values read from the constructible graph belong to L.
Their elements therefore suffice to test equality with the union. -/
fol_theorem unionOfLevels_of_in_L : ZF ⊢ ∀ h i b, L(h) → L(i) → L(b) →
    unionOfLevelsInL(h, i, b) → unionOfLevels(h, i, b) := by
  pintro h i b lh li lb union x
  pconstructor
  · pintro member
    phave lx : L(x)
    · papply transitive_L[b, x]
      · pexact lb
      · pexact member
    phave atX : x ∈ b ↔ ¬ (∀ j, L(j) → ¬ (¬ (∀ a, L(a) → ¬
        (j ∈ i ∧ valueAtInL(h, j, a) ∧ x ∈ a))))
    · papply union[x]
      pexact lx
    pcontradiction
    pintro none
    phave located : ¬ (∀ j, L(j) → ¬ (¬ (∀ a, L(a) → ¬
        (j ∈ i ∧ valueAtInL(h, j, a) ∧ x ∈ a))))
    · papply atX
      pexact member
    papply located
    pintro j lj more
    papply more
    pintro a la triple
    pcases triple with ⟨index, lookup, contains⟩
    papply none
    pexists j
    pexists a
    pconstructor
    · pexact index
    pconstructor
    · papply valueAt_iff_in_L_forall[h, j, a]
      · pexact lh
      · pexact lj
      · pexact la
      · pexact lookup
    · pexact contains
  · pintro located
    pcases located with ⟨j, a, index, lookup, contains⟩
    phave lj : L(j)
    · papply transitive_L[i, j]
      · pexact li
      · pexact index
    phave la : L(a)
    · papply valueAt_output_in_L[h, j, a]
      · pexact lh
      · pexact lookup
    phave lx : L(x)
    · papply transitive_L[a, x]
      · pexact la
      · pexact contains
    phave atX : x ∈ b ↔ ¬ (∀ j, L(j) → ¬ (¬ (∀ a, L(a) → ¬
        (j ∈ i ∧ valueAtInL(h, j, a) ∧ x ∈ a))))
    · papply union[x]
      pexact lx
    papply atX
    pintro none
    papply none[j]
    · pexact lj
    · pintro noValue
      papply noValue[a]
      · pexact la
      · pconstructor
        · pexact index
        pconstructor
        · papply valueAt_iff_in_L_forall[h, j, a]
          · pexact lh
          · pexact lj
          · pexact la
          · pexact lookup
        · pexact contains

end FOL.ZF

end
