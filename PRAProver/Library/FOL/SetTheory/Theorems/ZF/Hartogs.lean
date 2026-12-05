module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Powerset
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Relation

/-!
# The Hartogs ordinal

- `exists_hartogs` constructs the ordinal of all ordinals that inject into a given set.
- `not_injectsInto_hartogs_domain` proves that this ordinal cannot itself inject into the set.
- `cardinal_of_hartogs` proves that this ordinal is an initial ordinal.
- `hartogs_injectsInto_iterated_powerset` codes smaller ordinals by their sets of orderings.
- `successorCardinal_of_hartogs` and `hartogs_of_successorCardinal` show that the Hartogs
  ordinal of an initial ordinal `k` is the successor cardinal of `k`.
- `exists_successorCardinal` concludes that every initial ordinal has a successor cardinal.
-/

pra

namespace FOL

namespace ZF

open SetTheory

/-- The order types of relations on subsets of a set give a bound on all ordinals embedding
in the set. -/
fol_theorem exists_ordinal_not_injectsInto : ZF ⊢ ∀ a, ∃ d, ordinal d ∧ ¬ injectsInto(d, a) := by
  pintro a
  pcases exists_cartesianProduct(a, a) with ⟨c, product⟩
  pcases ZF.powerSet(c) with ⟨p, power⟩
  pcases (exists_ordinal_bounding_witnesses (fun r i => ordinalOrder(r, i)))(p) with
    ⟨d, od, bound⟩
  pexists d
  pconstructor
  · pexact od
  pintro embedding
  pcases exists_ordinalOrder_of_injectsInto(d, a, c)[od, product, embedding] with ⟨r, sub, rd⟩
  pcases bound(r)[and_right[power(r), sub], ⟨d, od, rd⟩] with ⟨i, hi, ri⟩
  phave eq : i = d := ordinalOrder_unique(r, i, d)[ri, rd]
  prw [eq] at hi
  pexact not_mem_self(d)[hi]

fol_theorem exists_hartogs : ZF ⊢ ∀ a, ∃ h, hartogs(a, h) := by
  pintro a
  phave first : ∃ h, ordinal h ∧ ¬ injectsInto(h, a) ∧ ∀ j, j ∈ h → ¬ ¬ injectsInto(j, a) :=
      (exists_least_ordinal (fun j => ¬ injectsInto(j, a)))[exists_ordinal_not_injectsInto(a)]
  pcases first with ⟨h, oh, large, minimal⟩
  pexists h
  pconstructor
  · pexact oh
  pintro i
  pconstructor
  · pintro hi
    pconstructor
    · pexact ordinal_of_mem(h, i)[oh, hi]
    · pcontradiction
      pexact minimal(i)[hi]
  · pintro ⟨oi, ia⟩
    pcases ordinal_trichotomy(i, h)[oi, oh] with lt | eq | gt
    · pexact lt
    · prw [eq] at ia
      pexact false_elim[large[ia]]
    · phave sub : subset h i
      · pintro x hx
        pexact mem_of_mem_of_ordinal(i, h, x)[oi, gt, hx]
      pexact false_elim[large[injectsInto_trans(h, i, a)[injectsInto_of_subset(h, i)[sub], ia]]]

fol_theorem hartogs_unique : ZF ⊢ ∀ a h k, hartogs(a, h) → hartogs(a, k) → h = k := by
  pintro a h k ⟨_, left⟩ ⟨_, right⟩
  papply ZF.extensionality(h, k)
  pintro i
  pconstructor
  · pintro hi
    pexact and_right[right(i), and_left[left(i), hi]]
  · pintro hi
    pexact and_right[left(i), and_left[right(i), hi]]

fol_theorem not_injectsInto_hartogs_domain : ZF ⊢ ∀ a h, hartogs(a, h) → ¬ injectsInto(h, a) := by
  pintro a h ⟨oh, members⟩ ha
  pexact not_mem_self(h)[and_right[members(h), ⟨oh, ha⟩]]

/-- The Hartogs ordinal `h` of a set `a` is an initial ordinal: a member of `h` equinumerous
with `h` would let `h` inject into `a`. -/
fol_theorem cardinal_of_hartogs : ZF ⊢ ∀ a h, hartogs(a, h) → cardinal(h) := by
  pintro a h hh
  pconstructor
  · pexact and_left[hh]
  · pintro j hj same
    papply not_injectsInto_hartogs_domain(a, h)[hh]
    pexact injectsInto_trans(h, j, a)[
        injectsInto_of_equinumerous(h, j)[equinumerous_symm(j, h)[same]],
        and_right[and_left[and_right[hh](j), hj]]]

/-- Each smaller ordinal maps to the set of all relations of that order type on subsets of a. -/
fol_theorem hartogs_injectsInto_iterated_powerset : ZF ⊢ ∀ a h c p q, hartogs(a, h) →
    cartesianProduct(a, a, c) → powerset c p → powerset p q → injectsInto(h, q) := by
  pintro a h c p q ⟨_, members⟩ product pc pp
  papply (injectsInto_powerset_of_separates (fun i r => ordinalOrder(r, i)))(h, p, q)[pp]
  pintro i j hi hj agree
  pcases and_left[members(i), hi] with ⟨oi, ia⟩
  pcases exists_ordinalOrder_of_injectsInto(i, a, c)[oi, product, ia] with ⟨r, sub, ri⟩
  phave iff : ordinalOrder(r, i) ↔ ordinalOrder(r, j) := agree(r)[and_right[pc(r), sub]]
  pexact ordinalOrder_unique(r, i, j)[ri, and_left[iff, ri]]

/-- When ordered pairs from a set inject back into it, its Hartogs ordinal injects into
its double power set. -/
fol_theorem hartogs_injectsInto_double_powerset_of_square : ZF ⊢ ∀ a h c p q,
    hartogs(a, h) → cartesianProduct(a, a, c) → injectsInto(c, a) →
    powerset a p → powerset p q → injectsInto(h, q) := by
  pintro a h c p q hg product square pa pp
  pcases ZF.powerSet(c) with ⟨u, pc⟩
  pcases ZF.powerSet(u) with ⟨v, pu⟩
  papply injectsInto_trans(h, v, q)
  · pexact hartogs_injectsInto_iterated_powerset(a, h, c, u, v)[hg, product, pc, pu]
  · pexact powerset_injectsInto_of_injectsInto(u, p, v, q)[pu, pp,
        powerset_injectsInto_of_injectsInto(c, a, u, p)[pc, pa, square]]

/-- The Hartogs ordinal `h` of an initial ordinal `k` is the successor cardinal of `k`. An
ordinal equinumerous with `h` cannot be a member of `h`, because `h` would then inject into
`k`. An initial ordinal between `k` and `h` would inject into `k` while containing `k`. -/
fol_theorem successorCardinal_of_hartogs : ZF ⊢ ∀ k h, cardinal(k) → hartogs(k, h) →
    successorCardinal(k, h) := by
  pintro k h ck hh
  pconstructor
  · pexact ck
  pconstructor
  · pconstructor
    · pexact and_left[hh]
    · pintro j hj same
      papply not_injectsInto_hartogs_domain(k, h)[hh]
      pexact injectsInto_trans(h, j, k)[
          injectsInto_of_equinumerous(h, j)[equinumerous_symm(j, h)[same]],
          and_right[and_left[and_right[hh](j), hj]]]
  pconstructor
  · pexact and_right[and_right[hh](k),
        ⟨and_left[ck], injectsInto_of_equinumerous(k, k)[equinumerous_refl(k)]⟩]
  · pintro j hj kj cj
    pexact not_injectsInto_of_mem_cardinal(k, j)[cj, kj,
        and_right[and_left[and_right[hh](j), hj]]]

/-- Every initial ordinal has a successor cardinal, namely its Hartogs ordinal. -/
fol_theorem exists_successorCardinal : ZF ⊢ ∀ k, cardinal(k) → ∃ s, successorCardinal(k, s) := by
  pintro k ck
  pcases exists_hartogs(k) with ⟨h, hh⟩
  pexact ⟨h, successorCardinal_of_hartogs(k, h)[ck, hh]⟩

/-- The successor cardinal `s` of `k` is the Hartogs ordinal of `k`: its members are the
ordinals that inject into `k`. -/
fol_theorem hartogs_of_successorCardinal : ZF ⊢ ∀ k s, successorCardinal(k, s) →
    hartogs(k, s) := by
  pintro k s next
  phave ck : cardinal(k) := and_left[next]
  phave cs : cardinal(s) := and_left[and_right[next]]
  pconstructor
  · pexact and_left[cs]
  · pintro i
    pconstructor
    · pintro hi
      pexact ⟨ordinal_of_mem(s, i)[and_left[cs], hi],
          injectsInto_of_mem_successorCardinal(k, s, i)[next, hi]⟩
    · pintro ⟨oi, into⟩
      pexact ordinal_mem_of_injectsInto_cardinal(i, k, s)[oi, ck, cs,
          and_left[and_right[and_right[next]]], into]

end ZF

end FOL

end
