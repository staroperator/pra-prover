module

public import PRAProver.Library.FOL.SetTheory.RelativeConsistency.Relativization.Proof
public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.Foundations.Hierarchy

/-!
# Single-sentence ZF axioms and basic closure inside L

This module proves in ZF the relativizations to `L` of all seven non-schema ZF axioms
(Extensionality, Empty Set, Pairing, Union, Infinity, Power Set, and Foundation), together
with constructibility of all ordinals and finite function graphs, and reduces the relativized
constructibility sentence `(V = L)^L` to agreement between internal and ambient levels.
Each relativized axiom has its own section: `ZF.relativize_extensionality`,
`ZF.relativize_foundation`, `ZF.relativize_emptySet`, `ZF.relativize_pairing`,
`ZF.relativize_unionSet`, `ZF.relativize_infinity`, and `ZF.relativize_powerSet`.

- `∀ᴸ` and `∃ᴸ` restrict quantifiers to `L`.
- `SetTheory.constructibleLevelInL` is the level formula interpreted in `L`.
- `SetTheory.levelWitnessInL` expresses membership in a level of that hierarchy.
-/

/-! ## Quantifiers over L -/

namespace FOL.SetTheory
public meta section
open PRAProver.Library.FOL.DSL

syntax:lead "∀ᴸ " ident+ ", " folFormula : folFormula
syntax:lead "∃ᴸ " ident+ ", " folFormula : folFormula

macro_rules
  | `(folFormula| ∀ᴸ $xs:ident* , $p:folFormula) => do
    let mut body := p
    for x in xs.reverse do
      body ← `(folFormula| ∀ $x:ident, L($x:ident) → $body)
    return body
  | `(folFormula| ∃ᴸ $xs:ident* , $p:folFormula) => do
    let mut body := p
    for x in xs.reverse do
      body ← `(folFormula| ¬ ∀ $x:ident, L($x:ident) → ¬ ($body))
    return body

end
end FOL.SetTheory

pra

/-!
## Free variables of the constructible-class formula
`bound_L` and `closed_vEqualsL` bound the free variables of `L x` and `V = L`.
-/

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

/-!
## Relativizing the constructibility sentence
`ZF.constructibility_in_L_of_level_witness` reduces `(V = L)^L` to finding an internal level
witness for each constructible set.
-/

namespace FOL.SetTheory

open Formula

/-- The outer quantifier of the constructibility axiom is guarded by the class L. -/
theorem relativize_vEqualsL :
    relativize L vEqualsL =
      all (imp L (relativize L
        L)) :=
  relativize_all L L

/-- The level formula interpreted in `L`, with the level in slot 0 and its index in slot 1. -/
fol_def constructibleLevelInL over SetTheory : formula of 2 :=
  ${relativize L (fol_formula[SetTheory | constructibleLevel #1 #0])}

/-- A constructible ordinal and level witness that `x` belongs to the interpreted hierarchy. -/
fol_def levelWitnessInL over SetTheory : formula of 1 := fun x =>
  ∃ᴸ i a, constructibleLevelInL(i, a) ∧ x ∈ a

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
    IsProofOf language isAxiomOf (imp L levelWitnessInL) p →
    IsProofOf language isAxiomOf (relativize L vEqualsL)
      (Proof.gen (imp L levelWitnessInL) p) := by
  intro p witnesses
  rw [relativize_vEqualsL, relativize_L]
  exact IsProofOf.gen language isAxiomOf (imp L levelWitnessInL) p witnesses

end FOL.ZF

namespace FOL

open SetTheory Formula

/-! ## Extensionality inside L -/

fol_theorem ZF.extensionality_in_L : ZF ⊢
    ∀ x, L(x) → ∀ y, L(y) → (∀ z, L(z) → (z ∈ x ↔ z ∈ y)) → x = y := by
  pexact (ZF.guarded_extensionality (fun t => L(t)))[ZF.transitive_L]

/-- The translation of the extensionality axiom is provable in ZF for the class L. -/
theorem ZF.relativize_extensionality :
    Provable language ZF.isAxiomOf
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
  pcases (ZF.separate (fun d u => C(u)))(a) with ⟨s, hs⟩
  phave inhabited : ∃ u, u ∈ s
  · pintro empty
    papply nonempty
    pintro u huC hua
    pexact empty(u)[and_right[hs(u), ⟨hua, huC⟩]]
  pcases ZF.foundation(s)[inhabited] with ⟨x, hxs, hx⟩
  pcases and_left[hs(x), hxs] with ⟨hxA, hxC⟩
  pintro denied
  papply denied(x)[hxC]
  pconstructor
  · pexact hxA
  · pintro y hyC hyx hya
    pexact hx(y)[hyx, and_right[hs(y), ⟨hya, hyC⟩]]

fol_theorem ZF.foundation_in_L : ZF ⊢
    ∀ a, L(a) → ¬ (∀ u, L(u) → u ∉ a) →
      ¬ ∀ x, L(x) → ¬ (x ∈ a ∧ ∀ y, L(y) → y ∈ x → y ∉ a) := by
  papply (ZF.foundation_in_class (fun u => L(u)))

/-- The translation of the foundation axiom is provable in ZF for the class L. -/
theorem ZF.relativize_foundation :
    Provable language ZF.isAxiomOf (relativize L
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
  papply denied(e)[he]
  pintro z hz
  pexact empty(z)

theorem ZF.relativize_emptySet :
    Provable language ZF.isAxiomOf (relativize L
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
  ∀ x y p, L(x) → L(y) → unorderedPair x y p → L(p)

end SetTheory

open SetTheory Formula

fol_theorem ZF.pairing_in_L_of_closed : ZF ⊢ pairingClosedInL →
    ∀ x, L(x) → ∀ y, L(y) →
      ¬ ∀ p, L(p) → ¬ ∀ z, L(z) → (z ∈ p ↔ z = x ∨ z = y) := by
  pintro closed x hx y hy denied
  pcases ZF.pairing(x, y) with ⟨p, pair⟩
  papply denied(p)[closed(x, y, p)[hx, hy, pair]]
  pintro z hz
  pexact pair(z)

/-- A ZF proof of closure under unordered pairing yields a ZF proof of pairing inside L. -/
theorem ZF.relativize_pairing_of_closed :
    Provable language ZF.isAxiomOf pairingClosedInL →
    Provable language ZF.isAxiomOf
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
  exact Provable.mp language ZF.isAxiomOf _ _ ZF.pairing_in_L_of_closed closed

fol_theorem ZF.pairingClosedInL : ZF ⊢ SetTheory.pairingClosedInL := by
  pintro x y p hx hy pair
  pcases ZF.common_constructible_level(x, y)[hx, hy] with ⟨i, a, level, hxa, hya⟩
  pexact ZF.constructible_of_definableSubset(i, a, p)[level,
      ZF.definableSubset_pair(a, x, y, p)[hxa, hya, pair]]

theorem ZF.relativize_pairing : Provable language ZF.isAxiomOf
    (relativize L ZF.pairing.formula) :=
  ZF.relativize_pairing_of_closed ZF.pairingClosedInL

end FOL

/-! ## Union inside L -/

namespace FOL

namespace SetTheory

/-- The ambient union of a constructible set is constructible. -/
fol_def unionClosedInL over SetTheory : formula :=
  ∀ a b, L(a) → sUnion a b → L(b)

end SetTheory

open SetTheory Formula

fol_theorem ZF.unionSet_in_L_of_closed : ZF ⊢ unionClosedInL →
    ∀ a, L(a) → ¬ ∀ b, L(b) →
      ¬ ∀ z, L(z) → (z ∈ b ↔ ¬ ∀ x, L(x) → ¬ (x ∈ a ∧ z ∈ x)) := by
  pintro closed a ha denied
  pcases ZF.unionSet(a) with ⟨b, hb⟩
  papply denied(b)[closed(a, b)[ha, hb]]
  pintro z hz
  pcases hb(z) with ⟨read, write⟩
  pconstructor
  · pintro hzb noWitness
    pcases read[hzb] with ⟨x, hxa, hzx⟩
    pexact noWitness(x)[ZF.transitive_L(a, x)[ha, hxa], ⟨hxa, hzx⟩]
  · pintro guardedWitness
    papply write
    pintro noWitness
    papply guardedWitness
    pintro x hx hxz
    pexact noWitness(x)[hxz]

/-- A ZF proof of closure under union gives a ZF proof of the union axiom interpreted in L. -/
theorem ZF.relativize_unionSet_of_closed : Provable language ZF.isAxiomOf unionClosedInL →
    Provable language ZF.isAxiomOf (relativize L
      ZF.unionSet.formula) := by
  intro closed
  let target := relativize L ZF.unionSet.formula
  have step : Provable language ZF.isAxiomOf (imp unionClosedInL target) := by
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
  exact Provable.mp language ZF.isAxiomOf unionClosedInL target step closed

fol_theorem ZF.unionClosedInL : ZF ⊢ SetTheory.unionClosedInL := by
  pintro x u ⟨i, a, level, hxa⟩ union
  phave trans := and_left[ZF.level_transitive_and_contains_earlier(i, a)[level]]
  pexact ZF.constructible_of_definableSubset(i, a, u)[level,
      ZF.definableSubset_sUnion(a, x, u)[trans, hxa, union]]

theorem ZF.relativize_unionSet : Provable language ZF.isAxiomOf
    (relativize L ZF.unionSet.formula) :=
  ZF.relativize_unionSet_of_closed ZF.unionClosedInL

end FOL

/-! ## Infinity inside L -/

namespace FOL

open SetTheory Formula

fol_theorem ZF.infinity_in_L_of_inductiveSet : ZF ⊢
    (∃ a, L(a) ∧ inductiveSet a) →
    ¬ ∀ a, L(a) → ¬ (
      ¬ (∀ e, L(e) → ¬ (e ∈ a ∧ ∀ z, L(z) → z ∉ e)) ∧
      ∀ x, L(x) → x ∈ a → ¬ ∀ y, L(y) →
        ¬ (y ∈ a ∧ ∀ z, L(z) → (z ∈ y ↔ z ∈ x ∨ z = x))) := by
  pintro ⟨a, ha, empty, successors⟩ denied
  papply denied(a)[ha]
  pconstructor
  · pintro noEmpty
    pcases empty with ⟨e, hea, he⟩
    papply noEmpty(e)[ZF.transitive_L(a, e)[ha, hea]]
    pconstructor
    · pexact hea
    · pintro z hz
      pexact he(z)
  · pintro x hx hxa noSuccessor
    pcases successors(x)[hxa] with ⟨y, hya, hy⟩
    papply noSuccessor(y)[ZF.transitive_L(a, y)[ha, hya]]
    pconstructor
    · pexact hya
    · pintro z hz
      pexact hy(z)

/-- A constructible inductive set witnesses infinity with its quantifiers restricted to L. -/
theorem ZF.relativize_infinity_of_inductiveSet :
    (ZF ⊢ ∃ a, L(a) ∧ inductiveSet a) →
    Provable language ZF.isAxiomOf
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
  exact Provable.mp language ZF.isAxiomOf _ _ ZF.infinity_in_L_of_inductiveSet witness

/-- ZF proves the axiom of infinity with every quantifier restricted to L. -/
theorem ZF.relativize_infinity : Provable language ZF.isAxiomOf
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
fol_theorem ordinal_constructible : ZF ⊢ ∀ w, ordinal w → L(w) := by
  pintro w ow
  pcases successor_exists(w) with ⟨s, successorW⟩
  phave os := ordinal_successor(w, s)[ow, successorW]
  phave induction : ∀ i, i ∈ s → L(i)
  · pintro i hi
    pinduction i using ordinal_induction(s)
    · pexact os
    · pintro i hi earlier
      phave oi := ordinal_of_mem(s, i)[os, hi]
      pcases exists_level_covering(i)[earlier] with ⟨j, a, level, contains⟩
      phave trans := and_left[level_transitive_and_contains_earlier(j, a)[level]]
      pcases (ZF.separate (fun a x => (ordinal x)))(a) with ⟨d, ordinals⟩
      phave constructible : L(d) := constructible_of_definableSubset(j, a, d)[level,
          definableSubset_ordinals(a, d)[trans, ordinals]]
      phave od : ordinal d
      · pconstructor
        · pintro x y hx hy
          pcases and_left[ordinals(x), hx] with ⟨xa, ox⟩
          pexact and_right[ordinals(y), ⟨trans(x, y)[xa, hy], ordinal_of_mem(x, y)[ox, hy]⟩]
        · pintro x hx
          pexact and_left[and_right[and_left[ordinals(x), hx]]]
      phave below : i = d ∨ i ∈ d
      · papply ordinal_eq_or_mem_of_subset(i, d)[oi, od]
        pintro x hx
        pexact and_right[ordinals(x), ⟨contains(x)[hx], ordinal_of_mem(i, x)[oi, hx]⟩]
      pcases below with eq | member
      · psubst eq
        pexact constructible
      · pexact transitive_L(d, i)[constructible, member]
    · pexact hi
  pexact induction(w)[successor_mem_self(w, s)[successorW]]

/--
Every constructible set lies in an ambient level whose index and value are constructible.
Here `constructibleLevel` is evaluated in ZF. Agreement with the formula interpreted in L
requires a separate proof.
-/
fol_theorem exists_constructible_level_of_L : ZF ⊢ ∀ x, L(x) →
    ∃ i a, L(i) ∧ L(a) ∧ constructibleLevel i a ∧ x ∈ a := by
  pintro x ⟨i, a, level, member⟩
  pexact ⟨i, a, ordinal_constructible(i)[and_left[level]],
      constructibleLevel_constructible(i, a)[level], level, member⟩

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
    ∃ w, L(w) ∧ limitOrdinal w ∧ ∀ n, n ∈ w ↔ finiteOrdinal n := by
  pcases exists_omega_limit with ⟨w, limit, finite⟩
  pexact ⟨w, ordinal_constructible(w)[and_left[limit]], limit, finite⟩

end FOL.ZF

/-! ## Power Set inside L -/

namespace FOL

open SetTheory Formula

/-- The constructible subsets of a constructible set form a set in L. -/
fol_theorem ZF.exists_constructible_powerSet : ZF ⊢ ∀ a, L(a) →
    ∃ d, L(d) ∧ ∀ x, x ∈ d ↔ L(x) ∧ subset x a := by
  pintro a ha
  pcases ZF.powerSet(a) with ⟨p, powers⟩
  phave family : ∃ d, ∀ x, x ∈ d ↔ L(x) ∧ subset x a
  · papply (ZF.separate_bounded_predicate (fun x => L(x) ∧ (subset x a)))(p)
    pintro x ⟨_, sub⟩
    pexact and_right[powers(x), sub]
  pcases family with ⟨d, members⟩
  phave bound : ∃ i b, constructibleLevel i b ∧ ∀ x, x ∈ d → x ∈ b
  · papply ZF.exists_level_covering(d)
    pintro x hx
    pexact and_left[and_left[members(x), hx]]
  pcases bound with ⟨i, b, level, cover⟩
  phave trans := and_left[ZF.level_transitive_and_contains_earlier(i, b)[level]]
  phave self : subset a a
  · pintro z hz
    pexact hz
  pexists d
  pconstructor
  · papply ZF.constructible_of_definableSubset(i, b, d)[level]
    papply ZF.definableSubset_subsets(b, a, d)[trans, cover(a)[and_right[members(a), ⟨ha, self⟩]]]
    pintro x
    pconstructor
    · pintro hx
      pexact ⟨cover(x)[hx], and_right[and_left[members(x), hx]]⟩
    · pintro ⟨xb, sub⟩
      pexact and_right[members(x), ⟨⟨i, b, level, xb⟩, sub⟩]
  · pexact members

fol_theorem ZF.powerSet_in_L : ZF ⊢ ∀ a, L(a) → ¬ ∀ d, L(d) →
    ¬ ∀ x, L(x) → (x ∈ d ↔ ∀ z, L(z) → z ∈ x → z ∈ a) := by
  pintro a ha denied
  pcases ZF.exists_constructible_powerSet(a)[ha] with ⟨d, hd, members⟩
  papply denied(d)[hd]
  pintro x hx
  pconstructor
  · pintro mem z hz hzx
    pexact and_right[and_left[members(x), mem]](z)[hzx]
  · pintro sub
    papply and_right[members(x)]
    pconstructor
    · pexact hx
    · pintro z hzx
      pexact sub(z)[ZF.transitive_L(x, z)[hx, hzx], hzx]

/-- ZF proves the Power Set axiom with every quantifier restricted to L. -/
theorem ZF.relativize_powerSet : Provable language ZF.isAxiomOf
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

/-!
## Constructibility of finite function graphs
`ZF.assignment_constructible` shows that every finite assignment with values in a constructible
set belongs to `L`.
-/

namespace FOL.ZF

open SetTheory

fol_theorem orderedPair_constructible : ZF ⊢ ∀ x y p, L(x) → L(y) →
    orderedPair x y p → L(p) := by
  pintro x y p hx hy ⟨s, t, left, right, outer⟩
  phave hs := pairingClosedInL(x, x, s)[hx, hx, left]
  phave ht := pairingClosedInL(x, y, t)[hx, hy, right]
  pexact pairingClosedInL(s, t, p)[hs, ht, outer]

fol_theorem adjoin_constructible : ZF ⊢ ∀ h p g, L(h) → L(p) →
    (∀ z, z ∈ g ↔ z ∈ h ∨ z = p) → L(g) := by
  pintro h p g hh hp members
  pcases ZF.pairing(p, p) with ⟨s, singleton⟩
  phave hs := pairingClosedInL(p, p, s)[hp, hp, singleton]
  pcases ZF.pairing(h, s) with ⟨u, pair⟩
  phave hu := pairingClosedInL(h, s, u)[hh, hs, pair]
  papply unionClosedInL(u, g)[hu]
  pintro z
  pconstructor
  · pintro hz
    pcases and_left[members(z), hz] with old | new
    · pexact ⟨h, and_right[pair(h), or_left[rfl]], old⟩
    · pexact ⟨s, and_right[pair(s), or_right[rfl]], and_right[singleton(z), or_left[new]]⟩
  · pintro ⟨t, ht, hz⟩
    pcases and_left[pair(t), ht] with old | new
    · prw [old] at hz
      pexact and_right[members(z), or_left[hz]]
    · prw [new] at hz
      pexact and_right[members(z), or_right[unorderedPair_self_mem(p, s, z)[singleton, hz]]]

/-- A function graph on a finite ordinal belongs to L when all its values belong to L. -/
fol_theorem functionOn_constructible_of_finiteOrdinal : ZF ⊢ ∀ n, finiteOrdinal n →
    ∀ g, functionOn g n → (∀ i y, valueAt g i y → L(y)) → L(g) := by
  pintro n fn
  pinduction n using finiteOrdinal_induction
  · pintro n empty g ⟨edges, _⟩ range
    papply empty_constructible(g)
    pintro p hp
    pcases edges(p)[hp] with ⟨x, y, hx, _⟩
    pexact empty(x)[hx]
  · pintro n d finite next induction g graph range
    phave sub : subset n d
    · pintro i hi
      pexact and_right[next(i), or_left[hi]]
    pcases functionOn_restrict(g, d, n)[graph, sub] with ⟨h, oldGraph, values⟩
    phave lh : L(h)
    · papply induction(h)[oldGraph]
      pintro i y lookup
      pexact range(i, y)[and_right[and_left[values(i, y), lookup]]]
    pcases graph with ⟨edges, total⟩
    pcases total(n)[successor_mem_self(n, d)[next]] with ⟨y, atN, unique⟩
    phave ly := range(n, y)[atN]
    phave ln := ordinal_constructible(n)[and_left[finite]]
    pcases atN with ⟨p, pg, pair⟩
    phave lp := orderedPair_constructible(n, y, p)[ln, ly, pair]
    papply adjoin_constructible(h, p, g)[lh, lp]
    pintro q
    pconstructor
    · pintro qg
      pcases edges(q)[qg] with ⟨i, z, hi, entry⟩
      phave lookup := valueAt_of_orderedPair(g, i, z, q)[qg, entry]
      pcases and_left[next(i), hi] with old | atEnd
      · pleft
        pcases and_right[values(i, z), ⟨old, lookup⟩] with ⟨w, wh, other⟩
        psubst orderedPair_unique(i, z, q, w)[entry, other]
        pexact wh
      · pright
        prw [atEnd] at lookup
        prw [atEnd, unique(z)[lookup]] at entry
        pexact orderedPair_unique(n, y, q, p)[entry, pair]
    · pintro (qh | same)
      · pcases and_left[oldGraph](q)[qh] with ⟨i, z, _, entry⟩
        phave found := and_left[values(i, z), valueAt_of_orderedPair(h, i, z, q)[qh, entry]]
        pcases found with ⟨_, w, wg, other⟩
        psubst orderedPair_unique(i, z, q, w)[entry, other]
        pexact wg
      · psubst same
        pexact pg
  · pexact fn

/-- Every finite assignment into a constructible set belongs to L. -/
fol_theorem assignment_constructible : ZF ⊢ ∀ a n s, L(a) → finiteOrdinal n →
    assignment a n s → L(s) := by
  pintro a n s la finite ⟨graph, range⟩
  papply functionOn_constructible_of_finiteOrdinal(n)[finite](s)[graph]
  pintro i y lookup
  pexact transitive_L(a, y)[la, range(i, y)[lookup]]

end FOL.ZF

end
