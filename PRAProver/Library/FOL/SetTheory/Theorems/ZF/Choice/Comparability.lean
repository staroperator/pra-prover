module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Cardinal.Choice
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Choice
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Hartogs

/-!
# Comparability of sets is equivalent to the axiom of choice in ZF

`AC_iff_cardinalComparability` proves in `ZF` that the axiom of choice holds exactly when, of
any two sets, one injects into the other.
-/

pra

namespace FOL

namespace ZF

open SetTheory

/-- The axiom of choice is equivalent to the comparability of any two sets. Choice puts both
sets in bijection with ordinals, and one of two ordinals is a subset of the other. Conversely,
the Hartogs ordinal of a set does not inject into the set, so comparability embeds the set into
that ordinal. -/
fol_theorem AC_iff_cardinalComparability : ZF ⊢ AC ↔ cardinalComparability := by
  pconstructor
  · pintro choice a b
    phave first : ∃ d, ordinal d ∧ equinumerous(d, a)
    · papply exists_ordinal_equinumerous[a]
      pexact choice
    pcases first with ⟨d, od, da⟩
    phave second : ∃ e, ordinal e ∧ equinumerous(e, b)
    · papply exists_ordinal_equinumerous[b]
      pexact choice
    pcases second with ⟨e, oe, eb⟩
    phave fromA : injectsInto(a, d)
    · papply injectsInto_of_equinumerous[a, d]
      papply equinumerous_symm[d, a]
      pexact da
    phave intoA : injectsInto(d, a)
    · papply injectsInto_of_equinumerous[d, a]
      pexact da
    phave fromB : injectsInto(b, e)
    · papply injectsInto_of_equinumerous[b, e]
      papply equinumerous_symm[e, b]
      pexact eb
    phave intoB : injectsInto(e, b)
    · papply injectsInto_of_equinumerous[e, b]
      pexact eb
    phave compare : d ∈ e ∨ d = e ∨ e ∈ d
    · papply ordinal_trichotomy[d, e]
      · pexact od
      · pexact oe
    pcases compare with lt | eq | gt
    · pleft
      papply injectsInto_trans[a, d, b]
      · pexact fromA
      · papply injectsInto_trans[d, e, b]
        · papply injectsInto_of_subset[d, e]
          pintro t ht
          papply mem_of_mem_of_ordinal[e, d, t]
          · pexact oe
          · pexact lt
          · pexact ht
        · pexact intoB
    · pleft
      papply injectsInto_trans[a, d, b]
      · pexact fromA
      · prw [eq]
        pexact intoB
    · pright
      papply injectsInto_trans[b, e, a]
      · pexact fromB
      · papply injectsInto_trans[e, d, a]
        · papply injectsInto_of_subset[e, d]
          pintro t ht
          papply mem_of_mem_of_ordinal[d, e, t]
          · pexact od
          · pexact gt
          · pexact ht
        · pexact intoA
  · pintro comparable
    papply AC_of_injectsInto_ordinal
    pintro u
    pcases exists_hartogs[u] with ⟨h, hg⟩
    pexists h
    pconstructor
    · pcases hg with ⟨oh, _⟩
      pexact oh
    · pcases comparable[u, h] with uh | hu
      · pexact uh
      · pexfalso
        papply not_injectsInto_hartogs_domain[u, h]
        · pexact hg
        · pexact hu

end ZF

end FOL

end
