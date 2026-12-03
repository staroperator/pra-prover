module

public import PRAProver.Library.FOL.SetTheory.RelativeConsistency.Relativization.Proof
public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.Foundations.Hierarchy

/-!
# Single-sentence ZF axioms and basic closure inside L

This module proves in ZF the relativizations to `L` of all seven non-schema ZF axioms
(Extensionality, Empty Set, Pairing, Union, Infinity, Power Set, and Foundation), together
with constructibility of all ordinals and finite function graphs, and reduces the relativized
constructibility sentence `(V = L)^L` to agreement between internal and ambient levels.

- `bound_L` and `closed_vEqualsL` bound the free variables of `L x` and `V = L`.
- `ZF.constructibility_in_L_of_level_witness` reduces `(V = L)^L` to finding an internal
  level witness for each constructible set.
- `ZF.relativize_extensionality`, `ZF.relativize_foundation`, `ZF.relativize_emptySet`,
  `ZF.relativize_pairing`, `ZF.relativize_unionSet`, `ZF.relativize_infinity`, and
  `ZF.relativize_powerSet` prove the `L`-relativized single-sentence axioms of ZF.
- `ZF.ordinal_constructible` and `ZF.assignment_constructible` show that every ordinal, ω, and
  every finite assignment of constructible sets belongs to `L`.
-/

pra

/-! ## Free variables of the constructible-class formula -/

namespace FOL.SetTheory

/-- The class formula with distinguished variable zero uses at most one free variable position.
By `L.subst`, substituting the variables after the first leaves `L` unchanged, so a substitution
acts on `L` through its value at variable zero only. -/
theorem bound_L : Formula.bound language L ≤ 1 := by
  let v := Term.var language 0
  let f := fun i => v
  let same := shiftSubst language 0
  let up := shiftSubst language 1
  have collapsed : Formula.subst (consSubst v f) language L =
      Formula.subst (consSubst v same) language L := by
    have pointwise := Term.consSubst_eq_subst_liftSubst f f same language 0 v
      (Term.eq_subst_shiftSubst_zero_liftSubst f language)
    have h := eq_trans
      (Formula.subst_congr (consSubst v f)
        (fun i => Term.subst (consSubst v same) language (liftSubst f language 1 i)) language
        pointwise L)
      (eq_symm (Formula.subst_comp (consSubst v same) (liftSubst f language 1) language L))
    rw [L.subst f] at h
    exact h
  have raised : Formula.subst (consSubst v up) language L =
      Formula.subst (consSubst v same) language L := by
    have pointwise := Term.consSubst_eq_subst_liftSubst up up same language 0 v
      (Term.eq_subst_shiftSubst_zero_liftSubst up language)
    have h := eq_trans
      (Formula.subst_congr (consSubst v up)
        (fun i => Term.subst (consSubst v same) language (liftSubst up language 1 i)) language
        pointwise L)
      (eq_symm (Formula.subst_comp (consSubst v same) (liftSubst up language 1) language L))
    rw [L.subst up] at h
    exact h
  have split : ∀ i, f i = consSubst v f i := by
    intro i
    by_cases hz : i = 0
    · rw [hz, consSubst_zero v f]
    · rw [← succ_pred i hz, consSubst_succ v f]
  have identity : ∀ i, consSubst v up i = Term.var language i := by
    intro i
    by_cases hz : i = 0
    · rw [hz, consSubst_zero v up]
    · rw [← succ_pred i hz, consSubst_succ v up, shiftSubst, add_succ, add_zero]
  have fixed : Formula.subst f language L = L :=
    eq_trans (Formula.subst_congr f (consSubst v f) language split L)
      (eq_trans collapsed
        (eq_trans (eq_symm raised)
          (eq_trans (Formula.subst_congr (consSubst v up) (Term.var language) language identity L)
            (Formula.subst_id language L))))
  have h := bound_subst_var_zero_le L
  rw [fixed] at h
  exact h

/-- The sentence asserting that every set is constructible has no free variables. -/
theorem closed_vEqualsL : Formula.Closed language vEqualsL := by
  change Formula.bound language (Formula.all L) = 0
  rw [Formula.bound_all language]
  have h : Formula.bound language L - 1 = 0 := bound_L
  rw [sub_succ, sub_zero] at h
  exact h

end FOL.SetTheory

/-! ## Derivations about the constructible universe -/

namespace FOL

open SetTheory

fol_theorem ZFL.all_constructible : ZFL ⊢ vEqualsL := by
  pexact ZFL.constructibility

extract_witness ZFL.all_constructible

end FOL

/-! ## Relativizing the constructibility sentence -/

namespace FOL.SetTheory

open Formula

/-- The outer quantifier of the constructibility axiom is guarded by the class L. -/
theorem relativize_vEqualsL :
    relativize L vEqualsL =
      all (imp L (relativize L
        L)) :=
  relativize_all L L

/-- A constructible ordinal and level witness membership of variable zero in the interpreted
hierarchy. In the innermost body, the level is variable zero and its index is variable one. -/
def levelWitnessInL : Nat :=
  let C := L;
  existsInClass C (existsInClass C
    (conj (relativize C (constructibleLevel (Term.var language 1) (Term.var language 0)))
      (rel language language.mem (pair (Term.var language 2) (Term.var language 0)))))

theorem relativize_L :
    relativize L L = levelWitnessInL := by
  let C := L
  let A := constructibleLevel (Term.var language 1) (Term.var language 0)
  let B := rel language language.mem (pair (Term.var language 2) (Term.var language 0))
  have body : L = ex (ex (conj A B)) := by
    rw [L]
  have relationZero : 0 < Language.relationCount language := by
    rw [relationCount_language]
    exact lt_succ_self 0
  have rewritten : relativize C (ex (ex (conj A B))) = levelWitnessInL := by
    rw [relativize_ex C (ex (conj A B)), relativize_ex C (conj A B), relativize_conj C A B]
    rw [relativize_rel C language.mem (pair (Term.var language 2)
      (Term.var language 0)) relationZero]
    rfl
  exact eq_trans (eq_congr (relativize C) body) rewritten

end FOL.SetTheory

namespace FOL.ZF

open SetTheory Formula

/-- A ZF derivation supplying the two witnesses for every constructible input yields a ZF
derivation of the interpreted constructibility axiom by generalization. -/
theorem constructibility_in_L_of_level_witness : ∀ p,
    IsProofOf language isAxiom (imp L levelWitnessInL) p →
    IsProofOf language isAxiom (relativize L vEqualsL)
      (Proof.gen (imp L levelWitnessInL) p) := by
  intro p witnesses
  rw [relativize_vEqualsL, relativize_L]
  exact IsProofOf.gen language isAxiom (imp L levelWitnessInL) p witnesses

end FOL.ZF

namespace FOL

open SetTheory Formula

/-! ## Extensionality inside L -/

fol_theorem ZF.extensionality_in_L : ZF ⊢
    ∀ x, L(x) → ∀ y, L(y) → (∀ z, L(z) → (z ∈ x ↔ z ∈ y)) → x = y := by
  papply (ZF.guarded_extensionality (fun t => L(t)))
  pexact ZF.transitive_L

/-- The translation of the extensionality axiom is provable in ZF for the class L. -/
theorem ZF.relativize_extensionality :
    Provable language ZF.isAxiom
      (relativize L ZF.extensionality.formula) := by
  let C := L
  let M := rel language language.mem (pair (Term.var language 0) (Term.var language 2))
  let N := rel language language.mem (pair (Term.var language 0) (Term.var language 1))
  let same := conj (imp M N) (imp N M)
  let eq := equal language (Term.var language 1) (Term.var language 0)
  have code : ZF.extensionality.formula = all (all (imp (all same) eq)) := rfl
  have index : 0 < Language.relationCount language := by
    rw [relationCount_language]
    exact lt_succ_self 0
  have mem1 : relativize C M = M :=
    relativize_rel C language.mem (pair (Term.var language 0) (Term.var language 2)) index
  have mem2 : relativize C N = N :=
    relativize_rel C language.mem (pair (Term.var language 0) (Term.var language 1)) index
  rw [code, relativize_all_all C, relativize_imp C (all same) eq, relativize_all C same]
  rw [relativize_conj C (imp M N) (imp N M), relativize_imp C M N, relativize_imp C N M,
    mem1, mem2, relativize_equal C]
  exact ZF.extensionality_in_L

/-! ## Foundation in a definable class -/

/-- Foundation holds inside a definable class by separation from the given set. -/
fol_theorem ZF.foundation_in_class (C : formula of 1) : ZF ⊢
    ∀ a, C(a) → ¬ (∀ u, C(u) → u ∉ a) →
      ¬ ∀ x, C(x) → ¬ (x ∈ a ∧ ∀ y, C(y) → y ∈ x → y ∉ a) := by
  pintro a ha nonempty
  phave separated : ∃ s, ∀ u, u ∈ s ↔ u ∈ a ∧ C(u)
  · papply (ZF.separate (fun d u => C(u)))[a]
  · pcases separated with ⟨s, hs⟩
    phave inhabited : ∃ u, u ∈ s
    · pintro empty
      papply nonempty
      pintro u huC hua
      papply empty[u]
      papply hs[u]
      pconstructor
      · pexact hua
      · pexact huC
    · phave minimal : ∃ x, x ∈ s ∧ ∀ y, y ∈ x → y ∉ s
      · papply ZF.foundation[s]
        pexact inhabited
      · pcases minimal with ⟨x, hxs, hx⟩
        phave hxa : x ∈ a ∧ C(x)
        · papply hs[x]
          pexact hxs
        · pcases hxa with ⟨hxA, hxC⟩
          pintro denied
          papply denied[x]
          · pexact hxC
          · pconstructor
            · pexact hxA
            · pintro y hyC hyx hya
              papply hx[y]
              · pexact hyx
              · papply hs[y]
                pconstructor
                · pexact hya
                · pexact hyC

fol_theorem ZF.foundation_in_L : ZF ⊢
    ∀ a, L(a) → ¬ (∀ u, L(u) → u ∉ a) →
      ¬ ∀ x, L(x) → ¬ (x ∈ a ∧ ∀ y, L(y) → y ∈ x → y ∉ a) := by
  papply (ZF.foundation_in_class (fun u => L(u)))

/-- The translation of the foundation axiom is provable in ZF for the class L. -/
theorem ZF.relativize_foundation :
    Provable language ZF.isAxiom (relativize L
      ZF.foundation.formula) := by
  let C := L
  let M := rel language language.mem (pair (Term.var language 0) (Term.var language 1))
  let N := rel language language.mem (pair (Term.var language 0) (Term.var language 2))
  let body := conj M (all (imp M (neg N)))
  have code : ZF.foundation.formula = all (imp (ex M) (ex body)) := rfl
  have index : 0 < Language.relationCount language := by
    rw [relationCount_language]
    exact lt_succ_self 0
  have mem1 : relativize C M = M :=
    relativize_rel C language.mem (pair (Term.var language 0) (Term.var language 1)) index
  have mem2 : relativize C N = N :=
    relativize_rel C language.mem (pair (Term.var language 0) (Term.var language 2)) index
  rw [code, relativize_all C, relativize_imp C (ex M) (ex body)]
  rw [relativize_ex C M, relativize_ex C body]
  rw [relativize_conj C M (all (imp M (neg N))), relativize_all C (imp M (neg N))]
  rw [relativize_imp C M (neg N), relativize_neg C N, mem1, mem2]
  exact ZF.foundation_in_L

/-! ## Relativizing the empty-set axiom to L -/

fol_theorem ZF.emptySet_in_L : ZF ⊢
    ¬ ∀ e, L(e) → ¬ ∀ z, L(z) → z ∉ e := by
  pintro denied
  pcases ZF.exists_constructible_empty with ⟨e, empty, he⟩
  papply denied[e]
  · pexact he
  · pintro z hz
    pexact empty[z]

theorem ZF.relativize_emptySet :
    Provable language ZF.isAxiom (relativize L
      ZF.emptySet.formula) := by
  let C := L
  let M := rel language language.mem (pair (Term.var language 0) (Term.var language 1))
  let translated := neg (all (imp C (neg (all (imp C (neg M))))))
  have code : ZF.emptySet.formula = ex (empty (Term.var language 0)) := rfl
  have emptyEq : empty (Term.var language 0) = all (neg M) := by
    rw [empty, Term.shift_var language 1 0]
    rfl
  have index : 0 < Language.relationCount language := by
    rw [relationCount_language]
    exact lt_succ_self 0
  have computed : relativize C ZF.emptySet.formula = translated := by
    rw [code, emptyEq, relativize_ex C, relativize_all C, relativize_neg C,
      relativize_rel C language.mem (pair (Term.var language 0) (Term.var language 1)) index]
    rfl
  rw [computed]
  exact ZF.emptySet_in_L

end FOL

/-! ## Pairing inside L -/

namespace FOL

namespace SetTheory

/-- Constructible sets are closed under unordered pairing. -/
fol_def pairingClosedInL over SetTheory : formula :=
  ∀ x y p, L(x) → L(y) → (unorderedPair x y p) → L(p)

end SetTheory

open SetTheory Formula

fol_theorem ZF.pairing_in_L_of_closed : ZF ⊢ pairingClosedInL →
    ∀ x, L(x) → ∀ y, L(y) →
      ¬ ∀ p, L(p) → ¬ ∀ z, L(z) → (z ∈ p ↔ z = x ∨ z = y) := by
  pintro closed x hx y hy denied
  pcases ZF.pairing[x, y] with ⟨p, pair⟩
  papply denied[p]
  · papply closed[x, y, p]
    · pexact hx
    · pexact hy
    · pexact pair
  · pintro z hz
    pexact pair[z]

/-- A ZF proof of closure under unordered pairing yields a ZF proof of pairing inside L. -/
theorem ZF.relativize_pairing_of_closed :
    Provable language ZF.isAxiom pairingClosedInL →
    Provable language ZF.isAxiom
      (relativize L ZF.pairing.formula) := by
  intro closed
  let C := L
  let member := rel language language.mem (pair (Term.var language 0) (Term.var language 1))
  let eqX := equal language (Term.var language 0) (Term.var language 3)
  let eqY := equal language (Term.var language 0) (Term.var language 2)
  let either := disj eqX eqY
  let body := conj (imp member either) (imp either member)
  have code : ZF.pairing.formula =
      all (all (ex (unorderedPair (Term.var language 2) (Term.var language 1)
        (Term.var language 0)))) := rfl
  have pairEq : unorderedPair (Term.var language 2) (Term.var language 1) (Term.var language 0) =
      all body := by
    rw [unorderedPair, Term.shift_var language 1 2, Term.shift_var language 1 1,
      Term.shift_var language 1 0]
    rfl
  have index : 0 < Language.relationCount language := by
    rw [relationCount_language]
    exact lt_succ_self 0
  have memEq : relativize C member = member := relativize_rel C language.mem _ index
  have disjEq : relativize C either = either := by
    rw [disj, relativize_imp C (neg eqX) eqY, relativize_neg C eqX,
      relativize_equal C (Term.var language 0) (Term.var language 3),
      relativize_equal C (Term.var language 0) (Term.var language 2)]
  rw [code, pairEq, relativize_all_all C, relativize_ex C (all body), relativize_all C body]
  rw [relativize_conj C (imp member either) (imp either member),
    relativize_imp C member either, relativize_imp C either member, memEq, disjEq]
  exact Provable.mp language ZF.isAxiom _ _ ZF.pairing_in_L_of_closed closed

fol_theorem ZF.pairingClosedInL : ZF ⊢ SetTheory.pairingClosedInL := by
  pintro x y p hx hy pair
  phave common : ∃ i a, (constructibleLevel i a) ∧ x ∈ a ∧ y ∈ a
  · papply ZF.common_constructible_level[x, y]
    · pexact hx
    · pexact hy
  pcases common with ⟨i, a, level, hxa, hya⟩
  papply ZF.constructible_of_definableSubset[i, a, p]
  · pexact level
  · papply ZF.definableSubset_pair[a, x, y, p]
    · pexact hxa
    · pexact hya
    · pexact pair

theorem ZF.relativize_pairing : Provable language ZF.isAxiom
    (relativize L ZF.pairing.formula) :=
  ZF.relativize_pairing_of_closed ZF.pairingClosedInL

end FOL

/-! ## Union inside L -/

namespace FOL

namespace SetTheory

/-- The ambient union of a constructible set is constructible. -/
fol_def unionClosedInL over SetTheory : formula :=
  ∀ a b, L(a) → (sUnion a b) → L(b)

end SetTheory

open SetTheory Formula

fol_theorem ZF.unionSet_in_L_of_closed : ZF ⊢ unionClosedInL →
    ∀ a, L(a) → ¬ ∀ b, L(b) →
      ¬ ∀ z, L(z) → (z ∈ b ↔ ¬ ∀ x, L(x) → ¬ (x ∈ a ∧ z ∈ x)) := by
  pintro closed a ha denied
  pcases ZF.unionSet[a] with ⟨b, hb⟩
  papply denied[b]
  · papply closed[a, b]
    · pexact ha
    · pexact hb
  · pintro z hz
    pcases hb[z] with ⟨read, write⟩
    pconstructor
    · pintro hzb noWitness
      phave witness : ∃ x, x ∈ a ∧ z ∈ x
      · papply read
        pexact hzb
      pcases witness with ⟨x, hxa, hzx⟩
      papply noWitness[x]
      · papply ZF.transitive_L[a, x]
        · pexact ha
        · pexact hxa
      · pconstructor
        · pexact hxa
        · pexact hzx
    · pintro guardedWitness
      papply write
      pintro noWitness
      papply guardedWitness
      pintro x hx hxz
      papply noWitness[x]
      pexact hxz

/-- A ZF proof of closure under union gives a ZF proof of the union axiom interpreted in L. -/
theorem ZF.relativize_unionSet_of_closed : Provable language ZF.isAxiom unionClosedInL →
    Provable language ZF.isAxiom (relativize L
      ZF.unionSet.formula) := by
  intro closed
  let target := relativize L ZF.unionSet.formula
  have step : Provable language ZF.isAxiom (imp unionClosedInL target) := by
    let C := L
    let M := rel language language.mem (pair (Term.var language 0) (Term.var language 1))
    let N := rel language language.mem (pair (Term.var language 0) (Term.var language 3))
    let O := rel language language.mem (pair (Term.var language 1) (Term.var language 0))
    let witness := ex (conj N O)
    let body := all (conj (imp M witness) (imp witness M))
    have code : target =
        relativize C (all (ex (sUnion (Term.var language 1) (Term.var language 0)))) := rfl
    have unionEq : sUnion (Term.var language 1) (Term.var language 0) = body := by
      rw [sUnion, Term.shift_var language 2 1, Term.shift_var language 1 0]
      rfl
    have witnessEq : witness = ex (conj N O) := rfl
    have bodyEq : body = all (conj (imp M witness) (imp witness M)) := rfl
    have index : 0 < Language.relationCount language := by
      rw [relationCount_language]
      exact lt_succ_self 0
    have memM : relativize C M = M := relativize_rel C language.mem _ index
    have memN : relativize C N = N := relativize_rel C language.mem _ index
    have memO : relativize C O = O := relativize_rel C language.mem _ index
    have witnessCode : relativize C witness = existsInClass C (conj N O) := by
      rw [witnessEq, relativize_ex C, relativize_conj C, memN, memO]
    rw [code, unionEq, relativize_all C, relativize_ex C, bodyEq, relativize_all C,
      relativize_conj C]
    rw [relativize_imp C M witness, relativize_imp C witness M, memM, witnessCode]
    exact ZF.unionSet_in_L_of_closed
  exact Provable.mp language ZF.isAxiom unionClosedInL target step closed

fol_theorem ZF.unionClosedInL : ZF ⊢ SetTheory.unionClosedInL := by
  pintro x u hx union
  pcases hx with ⟨i, a, level, hxa⟩
  papply ZF.constructible_of_definableSubset[i, a, u]
  · pexact level
  · papply ZF.definableSubset_sUnion[a, x, u]
    · papply ZF.level_transitive_and_contains_earlier[i, a]
      pexact level
    · pexact hxa
    · pexact union

theorem ZF.relativize_unionSet : Provable language ZF.isAxiom
    (relativize L ZF.unionSet.formula) :=
  ZF.relativize_unionSet_of_closed ZF.unionClosedInL

end FOL

/-! ## Infinity inside L -/

namespace FOL

open SetTheory Formula

fol_theorem ZF.infinity_in_L_of_inductiveSet : ZF ⊢
    (∃ a, L(a) ∧ (inductiveSet a)) →
    ¬ ∀ a, L(a) → ¬ (
      ¬ (∀ e, L(e) → ¬ (e ∈ a ∧ ∀ z, L(z) → z ∉ e)) ∧
      ∀ x, L(x) → x ∈ a → ¬ ∀ y, L(y) →
        ¬ (y ∈ a ∧ ∀ z, L(z) → (z ∈ y ↔ z ∈ x ∨ z = x))) := by
  pintro witness denied
  pcases witness with ⟨a, ha, hInductive⟩
  pcases hInductive with ⟨empty, successors⟩
  papply denied[a]
  · pexact ha
  · pconstructor
    · pintro noEmpty
      pcases empty with ⟨e, hea, he⟩
      papply noEmpty[e]
      · papply ZF.transitive_L[a, e]
        · pexact ha
        · pexact hea
      · pconstructor
        · pexact hea
        · pintro z hz
          papply he[z]
    · pintro x hx hxa noSuccessor
      phave witness : ∃ y, y ∈ a ∧ (successor x y)
      · papply successors[x]
        pexact hxa
      pcases witness with ⟨y, hya, hy⟩
      papply noSuccessor[y]
      · papply ZF.transitive_L[a, y]
        · pexact ha
        · pexact hya
      · pconstructor
        · pexact hya
        · pintro z hz
          pexact hy[z]

/-- A constructible inductive set witnesses infinity with its quantifiers restricted to L. -/
theorem ZF.relativize_infinity_of_inductiveSet :
    (ZF ⊢ ∃ a, L(a) ∧ (inductiveSet a)) →
    Provable language ZF.isAxiom
      (relativize L ZF.infinity.formula) := by
  intro witness
  let C := L
  let member := fun i j => rel language language.mem (pair (Term.var language i)
    (Term.var language j))
  let eqX := equal language (Term.var language 0) (Term.var language 2)
  let either := disj (member 0 2) eqX
  let hasEmpty := ex (conj (member 0 1) (empty (Term.var language 0)))
  let succ := all (conj (imp (member 0 1) either) (imp either (member 0 1)))
  let closure := all (imp (member 0 1) (ex (conj (member 0 2) succ)))
  have code : ZF.infinity.formula = ex (inductiveSet (Term.var language 0)) := rfl
  have indEq : inductiveSet (Term.var language 0) = conj hasEmpty closure := by
    rw [inductiveSet, Term.shift_var language 1 0, Term.shift_var language 2 0,
      successor, Term.shift_var language 1 1, Term.shift_var language 1 0]
    rfl
  have index : 0 < Language.relationCount language := by
    rw [relationCount_language]
    exact lt_succ_self 0
  have mem01 : relativize C (member 0 1) = member 0 1 :=
    relativize_rel C language.mem (pair (Term.var language 0) (Term.var language 1)) index
  have mem02 : relativize C (member 0 2) = member 0 2 :=
    relativize_rel C language.mem (pair (Term.var language 0) (Term.var language 2)) index
  have eitherEq : relativize C either = either := by
    rw [disj, relativize_imp C (neg (member 0 2)) eqX, relativize_neg C, mem02]
    exact eq_congr (imp (neg (member 0 2)))
      (relativize_equal C (Term.var language 0) (Term.var language 2))
  have emptyEq : hasEmpty = ex (conj (member 0 1) (all (neg (member 0 1)))) := by
    rw [empty, Term.shift_var language 1 0]
    rfl
  have closureEq : closure = all (imp (member 0 1) (ex (conj (member 0 2) succ))) := rfl
  have successorEq : succ =
      all (conj (imp (member 0 1) either) (imp either (member 0 1))) := rfl
  rw [code, indEq, relativize_ex C, relativize_conj C]
  rw [emptyEq, relativize_ex C, relativize_conj C, relativize_all C, relativize_neg C, mem01]
  rw [closureEq, relativize_all C, relativize_imp C, mem01, relativize_ex C, relativize_conj C,
    mem02, successorEq, relativize_all C, relativize_conj C, relativize_imp C, relativize_imp C,
    mem01, eitherEq]
  exact Provable.mp language ZF.isAxiom _ _ ZF.infinity_in_L_of_inductiveSet witness

/-- ZF proves the axiom of infinity with every quantifier restricted to L. -/
theorem ZF.relativize_infinity : Provable language ZF.isAxiom
    (relativize L ZF.infinity.formula) :=
  ZF.relativize_infinity_of_inductiveSet ZF.exists_constructible_inductiveSet

end FOL

/-!
## Constructibility of ordinals
- `ZF.ordinal_constructible` proves by induction that every ordinal belongs to L.
- `ZF.exists_constructible_level_of_L` gives an ambient level containing a constructible set
  whose index and level both belong to L.
-/

namespace FOL.ZF

open SetTheory

/-- Every ordinal belongs to the constructible universe. -/
fol_theorem ordinal_constructible : ZF ⊢ ∀ w, (ordinal w) → L(w) := by
  pintro w ow
  pcases successor_exists[w] with ⟨s, successorW⟩
  phave os : (ordinal s)
  · papply ordinal_successor[w, s]
    · pexact ow
    · pexact successorW
  phave induction : ∀ i, i ∈ s → L(i)
  · papply (ordinal_induction (fun i => L(i)))[s]
    · pexact os
    · pintro i hi earlier
      phave oi : (ordinal i)
      · papply ordinal_of_mem[s, i]
        · pexact os
        · pexact hi
      phave cover : ∃ j a, (constructibleLevel j a) ∧ ∀ x, x ∈ i → x ∈ a
      · papply exists_level_covering[i]
        pexact earlier
      pcases cover with ⟨j, a, level, contains⟩
      phave trans : (transitive a)
      · papply level_transitive_and_contains_earlier[j, a]
        pexact level
      pcases (ZF.separate (fun a x => (ordinal x)))[a] with ⟨d, ordinals⟩
      phave constructible : L(d)
      · papply constructible_of_definableSubset[j, a, d]
        · pexact level
        · papply definableSubset_ordinals[a, d]
          · pexact trans
          · pexact ordinals
      phave od : (ordinal d)
      · pconstructor
        · pintro x y hx hy
          phave both : x ∈ a ∧ (ordinal x)
          · papply ordinals[x]
            pexact hx
          pcases both with ⟨xa, ox⟩
          papply ordinals[y]
          pconstructor
          · papply trans[x, y]
            · pexact xa
            · pexact hy
          · papply ordinal_of_mem[x, y]
            · pexact ox
            · pexact hy
        · pintro x hx
          phave both : x ∈ a ∧ (ordinal x)
          · papply ordinals[x]
            pexact hx
          pcases both with ⟨_, ox⟩
          pcases ox with ⟨tx, _⟩
          pexact tx
      phave below : i = d ∨ i ∈ d
      · papply ordinal_eq_or_mem_of_subset[i, d]
        · pexact oi
        · pexact od
        · pintro x hx
          papply ordinals[x]
          pconstructor
          · papply contains[x]
            pexact hx
          · papply ordinal_of_mem[i, x]
            · pexact oi
            · pexact hx
      pcases below with eq | member
      · psubst eq
        pexact constructible
      · papply transitive_L[d, i]
        · pexact constructible
        · pexact member
  papply induction[w]
  papply successor_mem_self[w, s]
  pexact successorW

/--
Every constructible set lies in an ambient level whose index and value are constructible.
Here `constructibleLevel` is evaluated in ZF. Agreement with the formula interpreted in L
requires a separate proof.
-/
fol_theorem exists_constructible_level_of_L : ZF ⊢ ∀ x, L(x) →
    ∃ i a, L(i) ∧ L(a) ∧ (constructibleLevel i a) ∧ x ∈ a := by
  pintro x hx
  pcases hx with ⟨i, a, level, member⟩
  pexists i
  pexists a
  pconstructor
  · papply ordinal_constructible[i]
    pcases level with ⟨oi, _⟩
    pexact oi
  · pconstructor
    · papply constructibleLevel_constructible[i, a]
      pexact level
    · pconstructor
      · pexact level
      · pexact member

end FOL.ZF

/-!
## Constructibility of ω
`ZF.exists_constructible_omega` proves that the set of all finite ordinals belongs to L.
It applies constructibility of every ordinal to the limit ordinal formed by the finite ordinals.
-/

namespace FOL.ZF

open SetTheory

/-- The set of all finite ordinals is a constructible limit ordinal. -/
fol_theorem exists_constructible_omega : ZF ⊢
    ∃ w, L(w) ∧ (limitOrdinal w) ∧ ∀ n, n ∈ w ↔ (finiteOrdinal n) := by
  pcases exists_omega_limit with ⟨w, limit, finite⟩
  pexists w
  pconstructor
  · papply ordinal_constructible[w]
    pcases limit with ⟨ord, _⟩
    pexact ord
  · pconstructor
    · pexact limit
    · pexact finite

end FOL.ZF

/-! ## Power Set inside L -/

namespace FOL

open SetTheory Formula

/-- The constructible subsets of a constructible set form a set in L. -/
fol_theorem ZF.exists_constructible_powerSet : ZF ⊢ ∀ a, L(a) →
    ∃ d, L(d) ∧ ∀ x, x ∈ d ↔ L(x) ∧ (subset x a) := by
  pintro a ha
  pcases ZF.powerSet[a] with ⟨p, powers⟩
  phave family : ∃ d, ∀ x, x ∈ d ↔ L(x) ∧ (subset x a)
  · papply (ZF.separate_bounded_predicate (fun x => L(x) ∧ (subset x a)))[p]
    pintro x hx
    pcases hx with ⟨_, sub⟩
    papply powers[x]
    pexact sub
  pcases family with ⟨d, members⟩
  phave bound : ∃ i b, (constructibleLevel i b) ∧ ∀ x, x ∈ d → x ∈ b
  · papply ZF.exists_level_covering[d]
    pintro x hx
    phave both : L(x) ∧ (subset x a)
    · papply members[x]
      pexact hx
    pcases both with ⟨lx, _⟩
    pexact lx
  pcases bound with ⟨i, b, level, cover⟩
  pexists d
  pconstructor
  · papply ZF.constructible_of_definableSubset[i, b, d]
    · pexact level
    · papply ZF.definableSubset_subsets[b, a, d]
      · papply ZF.level_transitive_and_contains_earlier[i, b]
        pexact level
      · papply cover[a]
        papply members[a]
        pconstructor
        · pexact ha
        · pintro z hz
          pexact hz
      · pintro x
        pconstructor
        · pintro hx
          pconstructor
          · papply cover[x]
            pexact hx
          · phave both : L(x) ∧ (subset x a)
            · papply members[x]
              pexact hx
            pcases both with ⟨_, sub⟩
            pexact sub
        · pintro hx
          pcases hx with ⟨xb, sub⟩
          papply members[x]
          pconstructor
          · pexists i
            pexists b
            pconstructor
            · pexact level
            · pexact xb
          · pexact sub
  · pexact members

fol_theorem ZF.powerSet_in_L : ZF ⊢ ∀ a, L(a) → ¬ ∀ d, L(d) →
    ¬ ∀ x, L(x) → (x ∈ d ↔ ∀ z, L(z) → z ∈ x → z ∈ a) := by
  pintro a ha denied
  phave family : ∃ d, L(d) ∧ ∀ x, x ∈ d ↔ L(x) ∧ (subset x a)
  · papply ZF.exists_constructible_powerSet[a]
    pexact ha
  pcases family with ⟨d, hd, members⟩
  papply denied[d]
  · pexact hd
  · pintro x hx
    pconstructor
    · pintro mem z hz hzx
      phave both : L(x) ∧ (subset x a)
      · papply members[x]
        pexact mem
      pcases both with ⟨_, sub⟩
      papply sub[z]
      pexact hzx
    · pintro sub
      papply members[x]
      pconstructor
      · pexact hx
      · pintro z hzx
        papply sub[z]
        · papply ZF.transitive_L[x, z]
          · pexact hx
          · pexact hzx
        · pexact hzx

/-- ZF proves the Power Set axiom with every quantifier restricted to L. -/
theorem ZF.relativize_powerSet : Provable language ZF.isAxiom
    (relativize L ZF.powerSet.formula) := by
  let C := L
  let member := fun i j => rel language language.mem (pair (Term.var language i)
    (Term.var language j))
  let sub := all (imp (member 0 1) (member 0 3))
  let body := conj (imp (member 0 1) sub) (imp sub (member 0 1))
  have code : ZF.powerSet.formula =
      all (ex (powerset (Term.var language 1) (Term.var language 0))) := rfl
  have powersetEq : powerset (Term.var language 1) (Term.var language 0) = all body := by
    have shiftEq : Term.shift language 1 (Term.var language 1) = Term.var language 2 :=
      Term.shift_var language 1 1
    have subEq : subset (Term.var language 0) (Term.var language 2) = sub := by
      rw [subset, Term.shift_var language 1 0, Term.shift_var language 1 2]
      rfl
    have subShift : subset (Term.var language 0) (Term.shift language 1 (Term.var language 1)) =
        sub := by
      rw [shiftEq, subEq]
    rw [powerset, subShift, Term.shift_var language 1 0]
    rfl
  have index : 0 < Language.relationCount language := by
    rw [relationCount_language]
    exact lt_succ_self 0
  have mem01 : relativize C (member 0 1) = member 0 1 := relativize_rel C language.mem _ index
  have mem03 : relativize C (member 0 3) = member 0 3 := relativize_rel C language.mem _ index
  have subsetEq : sub = all (imp (member 0 1) (member 0 3)) := rfl
  have subsetCode : relativize C sub = all (imp C (imp (member 0 1) (member 0 3))) := by
    rw [subsetEq, relativize_all C, relativize_imp C, mem01, mem03]
  have bodyEq : body = conj (imp (member 0 1) sub) (imp sub (member 0 1)) := rfl
  rw [code, powersetEq, relativize_all C, relativize_ex C, relativize_all C, bodyEq,
    relativize_conj C, relativize_imp C (member 0 1) sub, relativize_imp C sub (member 0 1),
    mem01, subsetCode]
  exact ZF.powerSet_in_L

end FOL

/-! ## Constructibility of finite function graphs -/

namespace FOL.ZF

open SetTheory

fol_theorem orderedPair_constructible : ZF ⊢ ∀ x y p, L(x) → L(y) →
    (orderedPair x y p) → L(p) := by
  pintro x y p hx hy pair
  pcases pair with ⟨s, t, left, right, outer⟩
  phave hs : L(s)
  · papply pairingClosedInL[x, x, s]
    · pexact hx
    · pexact hx
    · pexact left
  phave ht : L(t)
  · papply pairingClosedInL[x, y, t]
    · pexact hx
    · pexact hy
    · pexact right
  papply pairingClosedInL[s, t, p]
  · pexact hs
  · pexact ht
  · pexact outer

fol_theorem adjoin_constructible : ZF ⊢ ∀ h p g, L(h) → L(p) →
    (∀ z, z ∈ g ↔ z ∈ h ∨ z = p) → L(g) := by
  pintro h p g hh hp members
  pcases ZF.pairing[p, p] with ⟨s, singleton⟩
  phave hs : L(s)
  · papply pairingClosedInL[p, p, s]
    · pexact hp
    · pexact hp
    · pexact singleton
  pcases ZF.pairing[h, s] with ⟨u, pair⟩
  phave hu : L(u)
  · papply pairingClosedInL[h, s, u]
    · pexact hh
    · pexact hs
    · pexact pair
  papply unionClosedInL[u, g]
  · pexact hu
  · pintro z
    pconstructor
    · pintro hz
      phave cases : z ∈ h ∨ z = p
      · papply members[z]
        pexact hz
      pcases cases with old | new
      · pexists h
        pconstructor
        · papply pair[h]
          pleft
          prefl
        · pexact old
      · pexists s
        pconstructor
        · papply pair[s]
          pright
          prefl
        · papply singleton[z]
          pleft
          pexact new
    · pintro witness
      pcases witness with ⟨t, ht, hz⟩
      phave cases : t = h ∨ t = s
      · papply pair[t]
        pexact ht
      papply members[z]
      pcases cases with old | new
      · pleft
        prw [old] at hz
        pexact hz
      · pright
        prw [new] at hz
        papply unorderedPair_self_mem[p, s, z]
        · pexact singleton
        · pexact hz

/-- A function graph on a finite ordinal belongs to L when all its values belong to L. -/
fol_theorem functionOn_constructible_of_finiteOrdinal : ZF ⊢ ∀ n, (finiteOrdinal n) →
    ∀ g, (functionOn g n) → (∀ i y, (valueAt g i y) → L(y)) → L(g) := by
  papply (finiteOrdinal_induction (fun n =>
    ∀ g, (functionOn g n) → (∀ i y, (valueAt g i y) → L(y)) → L(g)))
  · pintro n empty g graph range
    pcases graph with ⟨edges, _⟩
    papply empty_constructible[g]
    pintro p hp
    phave edge : ∃ x y, x ∈ n ∧ (orderedPair x y p)
    · papply edges[p]
      pexact hp
    pcases edge with ⟨x, y, hx, _⟩
    papply empty[x]
    pexact hx
  · pintro n d finite next induction g graph range
    phave restricted : ∃ h, (functionOn h n) ∧
        ∀ i y, (valueAt h i y) ↔ i ∈ n ∧ (valueAt g i y)
    · papply functionOn_restrict[g, d, n]
      · pexact graph
      · pintro i hi
        papply next[i]
        pleft
        pexact hi
    pcases restricted with ⟨h, oldGraph, values⟩
    phave lh : L(h)
    · papply induction[h]
      · pexact oldGraph
      · pintro i y lookup
        phave old : i ∈ n ∧ (valueAt g i y)
        · papply values[i, y]
          pexact lookup
        pcases old with ⟨_, found⟩
        papply range[i, y]
        pexact found
    pcases graph with ⟨edges, total⟩
    phave last : ∃ y, (valueAt g n y) ∧ ∀ z, (valueAt g n z) → z = y
    · papply total[n]
      papply successor_mem_self[n, d]
      pexact next
    pcases last with ⟨y, atN, unique⟩
    phave ly : L(y)
    · papply range[n, y]
      pexact atN
    phave ln : L(n)
    · papply ordinal_constructible[n]
      pcases finite with ⟨ord, _⟩
      pexact ord
    pcases atN with ⟨p, pg, pair⟩
    phave lp : L(p)
    · papply orderedPair_constructible[n, y, p]
      · pexact ln
      · pexact ly
      · pexact pair
    papply adjoin_constructible[h, p, g]
    · pexact lh
    · pexact lp
    · pintro q
      pconstructor
      · pintro qg
        phave edge : ∃ i z, i ∈ d ∧ (orderedPair i z q)
        · papply edges[q]
          pexact qg
        pcases edge with ⟨i, z, hi, entry⟩
        phave lookup : (valueAt g i z)
        · papply valueAt_of_orderedPair[g, i, z, q]
          · pexact qg
          · pexact entry
        phave cases : i ∈ n ∨ i = n
        · papply next[i]
          pexact hi
        pcases cases with old | atEnd
        · pleft
          phave found : (valueAt h i z)
          · papply values[i, z]
            pconstructor
            · pexact old
            · pexact lookup
          pcases found with ⟨w, wh, other⟩
          phave same : q = w
          · papply orderedPair_unique[i, z, q, w]
            · pexact entry
            · pexact other
          psubst same
          pexact wh
        · pright
          prw [atEnd] at lookup
          phave same : z = y
          · papply unique[z]
            pexact lookup
          prw [atEnd, same] at entry
          papply orderedPair_unique[n, y, q, p]
          · pexact entry
          · pexact pair
      · pintro cases
        pcases cases with qh | same
        · pcases oldGraph with ⟨oldEdges, _⟩
          phave edge : ∃ i z, i ∈ n ∧ (orderedPair i z q)
          · papply oldEdges[q]
            pexact qh
          pcases edge with ⟨i, z, _, entry⟩
          phave found : i ∈ n ∧ (valueAt g i z)
          · papply values[i, z]
            papply valueAt_of_orderedPair[h, i, z, q]
            · pexact qh
            · pexact entry
          pcases found with ⟨_, lookup⟩
          pcases lookup with ⟨w, wg, other⟩
          phave eqPair : q = w
          · papply orderedPair_unique[i, z, q, w]
            · pexact entry
            · pexact other
          psubst eqPair
          pexact wg
        · psubst same
          pexact pg

/-- Every finite assignment into a constructible set belongs to L. -/
fol_theorem assignment_constructible : ZF ⊢ ∀ a n s, L(a) → (finiteOrdinal n) →
    (assignment a n s) → L(s) := by
  pintro a n s la finite assign
  pcases assign with ⟨graph, range⟩
  phave atN : ∀ g, (functionOn g n) → (∀ i y, (valueAt g i y) → L(y)) → L(g)
  · papply functionOn_constructible_of_finiteOrdinal[n]
    pexact finite
  papply atN[s]
  · pexact graph
  · pintro i y lookup
    papply transitive_L[a, y]
    · pexact la
    · papply range[i, y]
      pexact lookup

end FOL.ZF

end
