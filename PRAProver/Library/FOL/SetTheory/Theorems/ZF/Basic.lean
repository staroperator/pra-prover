module

public import PRAProver.Library.FOL.SetTheory.Defs.ZF

/-!
# Basic consequences of the ZF axioms

This module derives the initial set-existence and uniqueness principles of ZF together with
reusable class-relativized forms of extensionality, foundation, and the empty-set axiom.

- `ZF.guarded_foundation` and `ZF.guarded_emptySet` derive foundation and the empty-set
  axiom inside a class closed under membership and containing an empty set.
- `ZF.exists_unique_empty` proves existence and uniqueness of the empty set.
- `ZF.guarded_extensionality` derives extensionality inside any transitive class.
- `ZF.separate` and `ZF.separate_bounded_predicate` derive ordinary separation and bounded
  subset collection from the bounded comprehension schema of ZF.
-/

pra

namespace FOL

/-! ## Foundation and the empty set in a class -/

fol_theorem ZF.guarded_foundation (C : formula of 1) : ZF ⊢
    (∀ a x, C(a) → x ∈ a → C(x)) →
    ∀ a, C(a) → (∃ u, C(u) ∧ u ∈ a) →
      ∃ x, C(x) ∧ x ∈ a ∧ (∀ y, C(y) → y ∈ x → y ∉ a) := by
  pintro trans a ha member
  pcases member with ⟨u, hu, hua⟩
  phave ambient : ∃ v, v ∈ a
  · pexists u
    pexact hua
  · phave minimal : ∃ x, x ∈ a ∧ ∀ y, y ∈ x → y ∉ a
    · papply ZF.foundation[a]
      pexact ambient
    · pcases minimal with ⟨x, hxa, hx⟩
      pexists x
      pconstructor
      · papply trans[a, x]
        · pexact ha
        · pexact hxa
      · pconstructor
        · pexact hxa
        · pintro y hy hyx
          papply hx[y]
          pexact hyx

fol_theorem ZF.guarded_emptySet (C : formula of 1) : ZF ⊢
    (∃ e, C(e) ∧ SetTheory.empty(e)) → ∃ e, C(e) ∧ (∀ z, C(z) → z ∉ e) := by
  pintro empty
  pcases empty with ⟨e, he, hz⟩
  pexists e
  pconstructor
  · pexact he
  · pintro z h
    pexact hz[z]

/-! ## The empty set in ZF -/

namespace ZF

fol_theorem eq_of_empty : ZF ⊢ ∀ a b, SetTheory.empty(a) → SetTheory.empty(b) → a = b := by
  pintro a b ha hb
  papply ZF.extensionality[a, b]
  pintro x
  pconstructor
  · pintro hx
    pexfalso
    papply ha[x]
    pexact hx
  · pintro hx
    pexfalso
    papply hb[x]
    pexact hx

fol_theorem exists_unique_empty : ZF ⊢
    ∃ e, SetTheory.empty(e) ∧ ∀ a, SetTheory.empty(a) → a = e := by
  pcases ZF.emptySet with ⟨e, he⟩
  pexists e
  pconstructor
  · pexact he
  · pintro a ha
    papply ZF.extensionality[a, e]
    pintro z
    pconstructor
    · pintro hz
      pexfalso
      papply ha[z]
      pexact hz
    · pintro hz
      pexfalso
      papply he[z]
      pexact hz

/-! ## Extensionality in transitive classes -/

/-- A transitive class satisfies extensionality. The unary formula `C` describes the class,
and the premise states its closure under membership. Any other free variables in `C` are
parameters of the derivation. -/
fol_theorem guarded_extensionality (C : formula of 1) : ZF ⊢
    (∀ x z, C(x) → mem(z, x) → C(z)) →
    ∀ x, C(x) → ∀ y, C(y) →
    (∀ z, C(z) → (mem(z, x) ↔ mem(z, y))) → x = y := by
  pintro trans x hx y hy same
  papply ZF.extensionality[x, y]
  pintro z
  pconstructor
  · pintro hzx
    papply same[z]
    · papply trans[x, z]
      · pexact hx
      · pexact hzx
    · pexact hzx
  · pintro hzy
    papply same[z]
    · papply trans[y, z]
      · pexact hy
      · pexact hzy
    · pexact hzy

end ZF

/-! ## Separation in ZF -/

fol_theorem ZF.separate (p : formula of 2) : ZF ⊢
    ∀ a, ∃ b, ∀ x, x ∈ b ↔ (x ∈ a ∧ p(a, x)) := by
  pintro a
  phave h : (∀ x, (x ∈ a ∧ p(a, x)) → x ∈ a) →
      ∃ b, ∀ x, x ∈ b ↔ (x ∈ a ∧ p(a, x))
  · pexact (ZF.separation (fun d x => x ∈ d ∧ p(d, x)))[a]
  · papply h
    pintro x hx
    pcases hx with ⟨hm, hp⟩
    pexact hm

/-- Collect the instances of a unary predicate that has already been bounded by a set. -/
fol_theorem ZF.separate_bounded_predicate (q : formula of 1) : ZF ⊢ ∀ ambient,
    (∀ x, q(x) → x ∈ ambient) → ∃ d, ∀ x, x ∈ d ↔ q(x) := by
  pintro ambient
  pexact (ZF.separation (fun domain x => q(x)))[ambient]

end FOL

end
