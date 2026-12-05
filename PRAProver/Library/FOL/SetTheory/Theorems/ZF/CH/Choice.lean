module

public import PRAProver.Library.FOL.SetTheory.Defs.CH
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Cardinal.Diagonal
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Cardinal.Square
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Choice
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Hartogs

/-!
# The generalized continuum hypothesis implies the axiom of choice in ZF

- `injectsInto_or_powerset_injectsInto_of_continuumHypothesisAt` applies the local gap to
  the union of two images in a power set.
- `exists_ordinal_injectsInto_of_GCH` uses two consecutive gaps to embed a set into an ordinal.
- `AC_of_GCH` chooses the member with least ordinal image in each set of a family.
-/

pra

namespace FOL

namespace ZF

open SetTheory

/-- Given an embedding of h into the power set p of a, the gap at a leaves two possibilities.
Either h embeds into a, or the whole of p embeds into h. The square bound allows the diagonal
argument in the second case. -/
fol_theorem injectsInto_or_powerset_injectsInto_of_continuumHypothesisAt : ZF ⊢ ∀ a p c h,
    powerset a p → continuumHypothesisAt(a) → cartesianProduct(p, p, c) →
    injectsInto(c, p) → injectsInto(h, p) → injectsInto(h, a) ∨ injectsInto(p, h) := by
  pintro a p c h power gap product square ⟨g, second⟩
  pcases injectsInto_powerset(a, p)[power] with ⟨f, first⟩
  pcases exists_union_of_images(a, h, p, f, g)[first, second] with ⟨d, sub, fd, gd, cover⟩
  pcases gap(p, d)[power, ⟨f, fd⟩, injectsInto_of_subset(d, p)[sub]] with small | large
  · pleft
    pexact injectsInto_trans(h, d, a)[⟨g, gd⟩,
        injectsInto_of_equinumerous(d, a)[equinumerous_symm(a, d)[small]]]
  · pright
    papply powerset_injectsInto_of_cover(a, p, c, d, h, f, g)[power, product, and_left[fd], gd,
        cover]
    pexact injectsInto_trans(c, p, d)[square,
        injectsInto_of_equinumerous(p, d)[equinumerous_symm(d, p)[large]]]

/-- Two applications of the gap compare a set with its Hartogs ordinal. -/
fol_theorem injectsInto_hartogs_of_continuumHypothesisAt : ZF ⊢ ∀ b p q h c d e,
    hartogs(b, h) → powerset b p → powerset p q →
    continuumHypothesisAt(b) → continuumHypothesisAt(p) →
    cartesianProduct(b, b, c) → injectsInto(c, b) →
    cartesianProduct(p, p, d) → injectsInto(d, p) →
    cartesianProduct(q, q, e) → injectsInto(e, q) → injectsInto(b, h) := by
  pintro b p q h c d e hg pb pp gapB gapP prodB sqB prodP sqP prodQ sqQ
  phave hq := hartogs_injectsInto_double_powerset_of_square(b, h, c, p, q)[hg, prodB, sqB, pb, pp]
  phave upper : injectsInto(h, p) ∨ injectsInto(q, h) :=
      injectsInto_or_powerset_injectsInto_of_continuumHypothesisAt(..)[pp, gapP, prodQ, sqQ, hq]
  phave bp := injectsInto_powerset(b, p)[pb]
  pcases upper with hp | qh
  · phave lower : injectsInto(h, b) ∨ injectsInto(p, h) :=
        injectsInto_or_powerset_injectsInto_of_continuumHypothesisAt(..)[pb, gapB, prodP, sqP, hp]
    pcases lower with impossible | ph
    · pexact false_elim[not_injectsInto_hartogs_domain(b, h)[hg, impossible]]
    · pexact injectsInto_trans(b, p, h)[bp, ph]
  · pexact injectsInto_trans(b, p, h)[bp,
        injectsInto_trans(p, q, h)[injectsInto_powerset(p, q)[pp], qh]]

/-- Every set embeds into an ordinal under GCH. Begin with its union with ω and apply the
two gaps at the double and triple power sets of that union. -/
fol_theorem exists_ordinal_injectsInto_of_GCH : ZF ⊢ GCH → ∀ x, ∃ h, ordinal h ∧
    injectsInto(x, h) := by
  pintro gch x
  pcases exists_omega with ⟨w, hw⟩
  pcases union_exists(x, w) with ⟨a, un⟩
  phave wa : subset w a
  · pintro t ht
    pexact and_right[un(t), or_right[ht]]
  pcases ZF.powerSet(a) with ⟨u, pa⟩
  pcases ZF.powerSet(u) with ⟨b, pu⟩
  pcases ZF.powerSet(b) with ⟨p, pb⟩
  pcases ZF.powerSet(p) with ⟨q, pp⟩
  phave wu : subset w u := omega_subset_powerset(w, a, u)[hw, wa, pa]
  phave wb : subset w b := omega_subset_powerset(w, u, b)[hw, wu, pu]
  pcases exists_cartesianProduct(b, b) with ⟨c, prodB⟩
  pcases exists_cartesianProduct(p, p) with ⟨d, prodP⟩
  pcases exists_cartesianProduct(q, q) with ⟨e, prodQ⟩
  pcases exists_hartogs(b) with ⟨h, hg⟩
  phave gapB := gch(b)[infinite_of_omega_subset(w, b)[hw, wb]]
  phave wp : subset w p := omega_subset_powerset(w, b, p)[hw, wb, pb]
  phave gapP := gch(p)[infinite_of_omega_subset(w, p)[hw, wp]]
  phave sqB := double_powerset_square_injectsInto(a, w, u, b, c)[hw, wa, pa, pu, prodB]
  phave sqP := double_powerset_square_injectsInto(u, w, b, p, d)[hw, wu, pu, pb, prodP]
  phave sqQ := double_powerset_square_injectsInto(b, w, p, q, e)[hw, wb, pb, pp, prodQ]
  phave bh : injectsInto(b, h) := injectsInto_hartogs_of_continuumHypothesisAt(..)[hg, pb, pp,
      gapB, gapP, prodB, sqB, prodP, sqP, prodQ, sqQ]
  phave xa : injectsInto(x, a)
  · papply injectsInto_of_subset(x, a)
    pintro t ht
    pexact and_right[un(t), or_left[ht]]
  phave ab := injectsInto_trans(a, u, b)[injectsInto_powerset(a, u)[pa],
      injectsInto_powerset(u, b)[pu]]
  pexact ⟨h, and_left[hg], injectsInto_trans(x, b, h)[injectsInto_trans(x, a, b)[xa, ab], bh]⟩

/-- In ZF the generalized continuum hypothesis implies the axiom of choice. -/
fol_theorem AC_of_GCH : ZF ⊢ GCH → AC := by
  pintro gch
  pexact AC_of_injectsInto_ordinal[exists_ordinal_injectsInto_of_GCH[gch]]

end ZF

end FOL

end
