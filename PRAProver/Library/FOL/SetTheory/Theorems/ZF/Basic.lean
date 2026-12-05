module

public import PRAProver.Library.FOL.SetTheory.Defs.ZF

/-!
# Basic consequences of the ZF axioms

This module proves basic existence and uniqueness theorems in ZF together with class-relativized
forms of extensionality, foundation, and the empty-set axiom. A class is given by a unary
formula `C`, and its relativized axioms quantify only over sets that satisfy `C`.
-/

pra

namespace FOL

/-!
## Foundation and the empty set in a class
`ZF.guarded_foundation` and `ZF.guarded_emptySet` derive foundation and the empty-set axiom
inside a class closed under membership and containing an empty set.
-/

fol_theorem ZF.guarded_foundation (C : formula of 1) : ZF ⊢
    (∀ a x, C(a) → x ∈ a → C(x)) →
    ∀ a, C(a) → (∃ u, C(u) ∧ u ∈ a) →
      ∃ x, C(x) ∧ x ∈ a ∧ ∀ y, C(y) → y ∈ x → y ∉ a := by
  pintro trans a ha ⟨u, hu, hua⟩
  pcases ZF.foundation(a)[⟨u, hua⟩] with ⟨x, hxa, hx⟩
  phave minimal : ∀ y, C(y) → y ∈ x → y ∉ a
  · pintro y hy hyx
    pexact hx(y)[hyx]
  pexact ⟨x, trans(a, x)[ha, hxa], hxa, minimal⟩

fol_theorem ZF.guarded_emptySet (C : formula of 1) : ZF ⊢
    (∃ e, C(e) ∧ SetTheory.empty e) → ∃ e, C(e) ∧ ∀ z, C(z) → z ∉ e := by
  pintro ⟨e, he, hz⟩
  phave guarded : ∀ z, C(z) → z ∉ e
  · pintro z h
    pexact hz(z)
  pexact ⟨e, he, guarded⟩

/-!
## The empty set in ZF
`ZF.exists_unique_empty` proves existence and uniqueness of the empty set.
-/

namespace ZF

fol_theorem eq_of_empty : ZF ⊢ ∀ a b, SetTheory.empty a → SetTheory.empty b → a = b := by
  pintro a b ha hb
  papply ZF.extensionality(a, b)
  pintro x
  pconstructor
  · pintro hx
    pexact false_elim[ha(x)[hx]]
  · pintro hx
    pexact false_elim[hb(x)[hx]]

fol_theorem exists_unique_empty : ZF ⊢
    ∃ e, SetTheory.empty e ∧ ∀ a, SetTheory.empty a → a = e := by
  pcases ZF.emptySet with ⟨e, he⟩
  phave unique : ∀ a, SetTheory.empty a → a = e
  · pintro a ha
    pexact eq_of_empty(a, e)[ha, he]
  pexact ⟨e, he, unique⟩

/-!
## Extensionality in transitive classes
`ZF.guarded_extensionality` derives extensionality inside any transitive class.
-/

/-- A transitive class satisfies extensionality. The unary formula `C` describes the class,
and the premise states its closure under membership. Any other free variables in `C` are
parameters of the derivation. -/
fol_theorem guarded_extensionality (C : formula of 1) : ZF ⊢
    (∀ x z, C(x) → mem(z, x) → C(z)) →
    ∀ x, C(x) → ∀ y, C(y) →
    (∀ z, C(z) → (mem(z, x) ↔ mem(z, y))) → x = y := by
  pintro trans x hx y hy same
  papply ZF.extensionality(x, y)
  pintro z
  pconstructor
  · pintro hzx
    pexact and_left[same(z)[trans(x, z)[hx, hzx]], hzx]
  · pintro hzy
    pexact and_right[same(z)[trans(y, z)[hy, hzy]], hzy]

end ZF

/-!
## Separation in ZF
`ZF.separate` and `ZF.separate_bounded_predicate` derive ordinary separation and bounded subset
collection from the bounded comprehension schema of ZF.
-/

fol_theorem ZF.separate (p : formula of 2) : ZF ⊢
    ∀ a, ∃ b, ∀ x, x ∈ b ↔ x ∈ a ∧ p(a, x) := by
  pintro a
  papply (ZF.separation (fun d x => x ∈ d ∧ p(d, x)))(a)
  pintro x ⟨hm, hp⟩
  pexact hm

/-- Collect the instances of a unary predicate that has already been bounded by a set. -/
fol_theorem ZF.separate_bounded_predicate (q : formula of 1) : ZF ⊢ ∀ ambient,
    (∀ x, q(x) → x ∈ ambient) → ∃ d, ∀ x, x ∈ d ↔ q(x) := by
  pintro ambient
  pexact (ZF.separation (fun domain x => q(x)))(ambient)

end FOL

end
