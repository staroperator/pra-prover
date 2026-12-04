module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Powerset
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Relation

/-!
# The Hartogs ordinal

- `exists_hartogs` constructs the ordinal of all ordinals that inject into a given set.
- `not_injectsInto_hartogs_domain` proves that this ordinal cannot itself inject into the set.
- `hartogs_injectsInto_iterated_powerset` codes smaller ordinals by their sets of orderings.
-/

pra

namespace FOL

namespace ZF

open SetTheory

/-- The order types of relations on subsets of a set give a bound on all ordinals embedding
in the set. -/
fol_theorem exists_ordinal_not_injectsInto : ZF ⊢ ∀ a, ∃ d, (ordinal d) ∧ ¬ injectsInto(d, a) := by
  pintro a
  pcases exists_cartesianProduct[a, a] with ⟨c, product⟩
  pcases ZF.powerSet[c] with ⟨p, power⟩
  pcases (exists_ordinal_bounding_witnesses (fun r i => ordinalOrder(r, i)))[p] with
    ⟨d, od, bound⟩
  pexists d
  pconstructor
  · pexact od
  · pintro embedding
    phave code : ∃ r, (subset r c) ∧ ordinalOrder(r, d)
    · papply exists_ordinalOrder_of_injectsInto[d, a, c]
      · pexact od
      · pexact product
      · pexact embedding
    pcases code with ⟨r, sub, rd⟩
    phave small : ∃ i, i ∈ d ∧ ordinalOrder(r, i)
    · papply bound[r]
      · papply power[r]
        pexact sub
      · pexists d
        pconstructor
        · pexact od
        · pexact rd
    pcases small with ⟨i, hi, ri⟩
    phave eq : i = d
    · papply ordinalOrder_unique[r, i, d]
      · pexact ri
      · pexact rd
    papply not_mem_self[d]
    prw [eq] at hi
    pexact hi

fol_theorem exists_hartogs : ZF ⊢ ∀ a, ∃ h, hartogs(a, h) := by
  pintro a
  phave first : ∃ h, (ordinal h) ∧ ¬ injectsInto(h, a) ∧ ∀ j, j ∈ h → ¬ ¬ injectsInto(j, a)
  · papply (exists_least_ordinal (fun j => ¬ injectsInto(j, a)))
    pexact exists_ordinal_not_injectsInto[a]
  pcases first with ⟨h, oh, large, minimal⟩
  pexists h
  pconstructor
  · pexact oh
  · pintro i
    pconstructor
    · pintro hi
      pconstructor
      · papply ordinal_of_mem[h, i]
        · pexact oh
        · pexact hi
      · pcontradiction
        papply minimal[i]
        pexact hi
    · pintro entry
      pcases entry with ⟨oi, ia⟩
      phave compare : i ∈ h ∨ i = h ∨ h ∈ i
      · papply ordinal_trichotomy[i, h]
        · pexact oi
        · pexact oh
      pcases compare with lt | eq | gt
      · pexact lt
      · pexfalso
        papply large
        prw [← eq]
        pexact ia
      · pexfalso
        papply large
        papply injectsInto_trans[h, i, a]
        · papply injectsInto_of_subset[h, i]
          pintro x hx
          papply mem_of_mem_of_ordinal[i, h, x]
          · pexact oi
          · pexact gt
          · pexact hx
        · pexact ia

fol_theorem hartogs_unique : ZF ⊢ ∀ a h k, hartogs(a, h) → hartogs(a, k) → h = k := by
  pintro a h k first second
  pcases first with ⟨_, left⟩
  pcases second with ⟨_, right⟩
  papply ZF.extensionality[h, k]
  pintro i
  pconstructor
  · pintro hi
    papply right[i]
    papply left[i]
    pexact hi
  · pintro hi
    papply left[i]
    papply right[i]
    pexact hi

fol_theorem not_injectsInto_hartogs_domain : ZF ⊢ ∀ a h, hartogs(a, h) → ¬ injectsInto(h, a) := by
  pintro a h hg ha
  pcases hg with ⟨oh, members⟩
  papply not_mem_self[h]
  papply members[h]
  pconstructor
  · pexact oh
  · pexact ha

/-- Each smaller ordinal maps to the set of all relations of that order type on subsets of a. -/
fol_theorem hartogs_injectsInto_iterated_powerset : ZF ⊢ ∀ a h c p q, hartogs(a, h) →
    cartesianProduct(a, a, c) → (powerset c p) → (powerset p q) → injectsInto(h, q) := by
  pintro a h c p q hg product pc pp
  pcases hg with ⟨_, members⟩
  papply (injectsInto_powerset_of_separates (fun i r => ordinalOrder(r, i)))[h, p, q]
  · pexact pp
  · pintro i j hi hj agree
    phave entry : (ordinal i) ∧ injectsInto(i, a)
    · papply members[i]
      pexact hi
    pcases entry with ⟨oi, ia⟩
    phave code : ∃ r, (subset r c) ∧ ordinalOrder(r, i)
    · papply exists_ordinalOrder_of_injectsInto[i, a, c]
      · pexact oi
      · pexact product
      · pexact ia
    pcases code with ⟨r, sub, ri⟩
    phave iff : ordinalOrder(r, i) ↔ ordinalOrder(r, j)
    · papply agree[r]
      papply pc[r]
      pexact sub
    papply ordinalOrder_unique[r, i, j]
    · pexact ri
    · papply iff
      pexact ri

/-- When ordered pairs from a set inject back into it, its Hartogs ordinal injects into
its double power set. -/
fol_theorem hartogs_injectsInto_double_powerset_of_square : ZF ⊢ ∀ a h c p q,
    hartogs(a, h) → cartesianProduct(a, a, c) → injectsInto(c, a) →
    (powerset a p) → (powerset p q) → injectsInto(h, q) := by
  pintro a h c p q hg product square pa pp
  pcases ZF.powerSet[c] with ⟨u, pc⟩
  pcases ZF.powerSet[u] with ⟨v, pu⟩
  papply injectsInto_trans[h, v, q]
  · papply hartogs_injectsInto_iterated_powerset[a, h, c, u, v]
    · pexact hg
    · pexact product
    · pexact pc
    · pexact pu
  · papply powerset_injectsInto_of_injectsInto[u, p, v, q]
    · pexact pu
    · pexact pp
    · papply powerset_injectsInto_of_injectsInto[c, a, u, p]
      · pexact pc
      · pexact pa
      · pexact square

end ZF

end FOL

end
