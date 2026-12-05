module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Function

/-!
# Binary unions and adjoining one element

`union_exists` forms the union of two sets. `insert` adjoins one element to a set.
-/

pra

namespace FOL

namespace SetTheory

fol_def insert over SetTheory : formula of 3 := fun a x b =>
  ∀ t, t ∈ b ↔ t ∈ a ∨ t = x

end SetTheory

namespace ZF

open SetTheory

fol_theorem union_exists : ZF ⊢ ∀ a b, ∃ c, union a b c := by
  pintro a b
  pcases unorderedPair_exists(a, b) with ⟨p, hp⟩
  pcases ZF.unionSet(p) with ⟨c, hc⟩
  pexists c
  pintro x
  pconstructor
  · pintro hx
    pcases and_left[hc(x), hx] with ⟨s, sp, xs⟩
    pcases and_left[hp(s), sp] with eq | eq
    all_goals prw [eq] at xs
    · pexact or_left[xs]
    · pexact or_right[xs]
  · pintro (ha | hb)
    · pexact and_right[hc(x), ⟨a, unorderedPair_mem_left(a, b, p)[hp], ha⟩]
    · pexact and_right[hc(x), ⟨b, unorderedPair_mem_right(a, b, p)[hp], hb⟩]

fol_theorem insert_exists : ZF ⊢ ∀ a x, ∃ b, insert(a, x, b) := by
  pintro a x
  pcases unorderedPair_exists(x, x) with ⟨s, singleton⟩
  pcases union_exists(a, s) with ⟨b, un⟩
  pexists b
  pintro t
  pconstructor
  · pintro ht
    pcases and_left[un(t), ht] with ha | hs
    · pexact or_left[ha]
    · pexact or_right[unorderedPair_self_mem(x, s, t)[singleton, hs]]
  · pintro (ha | eq)
    · pexact and_right[un(t), or_left[ha]]
    · prw [eq]
      pexact and_right[un(x), or_right[unorderedPair_mem_left(x, x, s)[singleton]]]

fol_theorem insert_inj_of_not_mem : ZF ⊢ ∀ a b x t,
    x ∉ a → x ∉ b → insert(a, x, t) → insert(b, x, t) → a = b := by
  pintro a b x t na nb first second
  papply ZF.extensionality(a, b)
  pintro s
  pconstructor
  · pintro hs
    phave st : s ∈ t := and_right[first(s), or_left[hs]]
    pcases and_left[second(s), st] with inside | eq
    · pexact inside
    · prw [eq] at hs
      pexact false_elim[na[hs]]
  · pintro hs
    phave st : s ∈ t := and_right[second(s), or_left[hs]]
    pcases and_left[first(s), st] with inside | eq
    · pexact inside
    · prw [eq] at hs
      pexact false_elim[nb[hs]]

end ZF

end FOL

end
