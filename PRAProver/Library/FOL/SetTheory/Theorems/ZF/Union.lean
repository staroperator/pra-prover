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

fol_theorem union_exists : ZF ⊢ ∀ a b, ∃ c, (union a b c) := by
  pintro a b
  pcases unorderedPair_exists[a, b] with ⟨p, hp⟩
  pcases ZF.unionSet[p] with ⟨c, hc⟩
  pexists c
  pintro x
  pconstructor
  · pintro hx
    phave member : ∃ s, s ∈ p ∧ x ∈ s
    · papply hc[x]
      pexact hx
    pcases member with ⟨s, sp, xs⟩
    phave cases : s = a ∨ s = b
    · papply hp[s]
      pexact sp
    pcases cases with eq | eq
    · pleft
      prw [← eq]
      pexact xs
    · pright
      prw [← eq]
      pexact xs
  · pintro hx
    papply hc[x]
    pcases hx with ha | hb
    · pexists a
      pconstructor
      · papply unorderedPair_mem_left[a, b, p]
        pexact hp
      · pexact ha
    · pexists b
      pconstructor
      · papply unorderedPair_mem_right[a, b, p]
        pexact hp
      · pexact hb

fol_theorem insert_exists : ZF ⊢ ∀ a x, ∃ b, insert(a, x, b) := by
  pintro a x
  pcases unorderedPair_exists[x, x] with ⟨s, singleton⟩
  pcases union_exists[a, s] with ⟨b, un⟩
  pexists b
  pintro t
  pconstructor
  · pintro ht
    phave cases : t ∈ a ∨ t ∈ s
    · papply un[t]
      pexact ht
    pcases cases with ha | hs
    · pleft
      pexact ha
    · pright
      papply unorderedPair_self_mem[x, s, t]
      · pexact singleton
      · pexact hs
  · pintro cases
    papply un[t]
    pcases cases with ha | eq
    · pleft
      pexact ha
    · pright
      prw [eq]
      papply unorderedPair_mem_left[x, x, s]
      pexact singleton

fol_theorem insert_inj_of_not_mem : ZF ⊢ ∀ a b x t,
    x ∉ a → x ∉ b → insert(a, x, t) → insert(b, x, t) → a = b := by
  pintro a b x t na nb first second
  papply ZF.extensionality[a, b]
  pintro s
  pconstructor
  · pintro hs
    phave st : s ∈ t
    · papply first[s]
      pleft
      pexact hs
    phave cases : s ∈ b ∨ s = x
    · papply second[s]
      pexact st
    pcases cases with inside | eq
    · pexact inside
    · pexfalso
      papply na
      prw [← eq]
      pexact hs
  · pintro hs
    phave st : s ∈ t
    · papply second[s]
      pleft
      pexact hs
    phave cases : s ∈ a ∨ s = x
    · papply first[s]
      pexact st
    pcases cases with inside | eq
    · pexact inside
    · pexfalso
      papply nb
      prw [← eq]
      pexact hs

end ZF

end FOL

end
