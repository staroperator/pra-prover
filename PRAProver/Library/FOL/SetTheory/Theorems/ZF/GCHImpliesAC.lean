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
    (powerset a p) → continuumHypothesisAt(a) → cartesianProduct(p, p, c) →
    injectsInto(c, p) → injectsInto(h, p) → injectsInto(h, a) ∨ injectsInto(p, h) := by
  pintro a p c h power gap product square hp
  phave ap : injectsInto(a, p)
  · papply injectsInto_powerset[a, p]
    pexact power
  pcases ap with ⟨f, first⟩
  pcases hp with ⟨g, second⟩
  phave images : ∃ d, (subset d p) ∧ injectiveGraph(f, a, d) ∧ injectiveGraph(g, h, d) ∧
      ∀ y, y ∈ d → (∃ x, x ∈ a ∧ (valueAt f x y)) ∨ (∃ v, v ∈ h ∧ (valueAt g v y))
  · papply exists_union_of_images[a, h, p, f, g]
    · pexact first
    · pexact second
  pcases images with ⟨d, sub, fd, gd, cover⟩
  phave endpoints : equinumerous(a, d) ∨ equinumerous(d, p)
  · papply gap[p, d]
    · pexact power
    · pexists f
      pexact fd
    · papply injectsInto_of_subset[d, p]
      pexact sub
  pcases endpoints with small | large
  · pleft
    papply injectsInto_trans[h, d, a]
    · pexists g
      pexact gd
    · papply injectsInto_of_equinumerous[d, a]
      papply equinumerous_symm[a, d]
      pexact small
  · pright
    papply powerset_injectsInto_of_cover[a, p, c, d, h, f, g]
    · pexact power
    · pexact product
    · pcases fd with ⟨graph, _⟩
      pexact graph
    · pexact gd
    · pexact cover
    · papply injectsInto_trans[c, p, d]
      · pexact square
      · papply injectsInto_of_equinumerous[p, d]
        papply equinumerous_symm[d, p]
        pexact large

/-- Two applications of the gap compare a set with its Hartogs ordinal. -/
fol_theorem injectsInto_hartogs_of_continuumHypothesisAt : ZF ⊢ ∀ b p q h c d e,
    hartogs(b, h) → (powerset b p) → (powerset p q) →
    continuumHypothesisAt(b) → continuumHypothesisAt(p) →
    cartesianProduct(b, b, c) → injectsInto(c, b) →
    cartesianProduct(p, p, d) → injectsInto(d, p) →
    cartesianProduct(q, q, e) → injectsInto(e, q) → injectsInto(b, h) := by
  pintro b p q h c d e hg pb pp gapB gapP prodB sqB prodP sqP prodQ sqQ
  phave hq : injectsInto(h, q)
  · papply hartogs_injectsInto_double_powerset_of_square[b, h, c, p, q]
    · pexact hg
    · pexact prodB
    · pexact sqB
    · pexact pb
    · pexact pp
  phave upper : injectsInto(h, p) ∨ injectsInto(q, h)
  · papply injectsInto_or_powerset_injectsInto_of_continuumHypothesisAt[p, q, e, h]
    · pexact pp
    · pexact gapP
    · pexact prodQ
    · pexact sqQ
    · pexact hq
  phave bp : injectsInto(b, p)
  · papply injectsInto_powerset[b, p]
    pexact pb
  pcases upper with hp | qh
  · phave lower : injectsInto(h, b) ∨ injectsInto(p, h)
    · papply injectsInto_or_powerset_injectsInto_of_continuumHypothesisAt[b, p, d, h]
      · pexact pb
      · pexact gapB
      · pexact prodP
      · pexact sqP
      · pexact hp
    pcases lower with impossible | ph
    · pexfalso
      papply not_injectsInto_hartogs_domain[b, h]
      · pexact hg
      · pexact impossible
    · papply injectsInto_trans[b, p, h]
      · pexact bp
      · pexact ph
  · papply injectsInto_trans[b, p, h]
    · pexact bp
    · papply injectsInto_trans[p, q, h]
      · papply injectsInto_powerset[p, q]
        pexact pp
      · pexact qh

/-- Every set embeds into an ordinal under GCH. Begin with its union with ω and apply the
two gaps at the double and triple power sets of that union. -/
fol_theorem exists_ordinal_injectsInto_of_GCH : ZF ⊢ GCH → ∀ x, ∃ h, (ordinal h) ∧
    injectsInto(x, h) := by
  pintro gch x
  pcases exists_omega with ⟨w, hw⟩
  pcases union_exists[x, w] with ⟨a, un⟩
  phave wa : (subset w a)
  · pintro t ht
    papply un[t]
    pright
    pexact ht
  pcases ZF.powerSet[a] with ⟨u, pa⟩
  pcases ZF.powerSet[u] with ⟨b, pu⟩
  pcases ZF.powerSet[b] with ⟨p, pb⟩
  pcases ZF.powerSet[p] with ⟨q, pp⟩
  phave wu : (subset w u)
  · papply omega_subset_powerset[w, a, u]
    · pexact hw
    · pexact wa
    · pexact pa
  phave wb : (subset w b)
  · papply omega_subset_powerset[w, u, b]
    · pexact hw
    · pexact wu
    · pexact pu
  pcases exists_cartesianProduct[b, b] with ⟨c, prodB⟩
  pcases exists_cartesianProduct[p, p] with ⟨d, prodP⟩
  pcases exists_cartesianProduct[q, q] with ⟨e, prodQ⟩
  pcases exists_hartogs[b] with ⟨h, hg⟩
  phave bh : injectsInto(b, h)
  · papply injectsInto_hartogs_of_continuumHypothesisAt[b, p, q, h, c, d, e]
    · pexact hg
    · pexact pb
    · pexact pp
    · papply gch[b]
      papply infinite_of_omega_subset[w, b]
      · pexact hw
      · pexact wb
    · papply gch[p]
      papply infinite_of_omega_subset[w, p]
      · pexact hw
      · papply omega_subset_powerset[w, b, p]
        · pexact hw
        · pexact wb
        · pexact pb
    · pexact prodB
    · papply double_powerset_square_injectsInto[a, w, u, b, c]
      · pexact hw
      · pexact wa
      · pexact pa
      · pexact pu
      · pexact prodB
    · pexact prodP
    · papply double_powerset_square_injectsInto[u, w, b, p, d]
      · pexact hw
      · pexact wu
      · pexact pu
      · pexact pb
      · pexact prodP
    · pexact prodQ
    · papply double_powerset_square_injectsInto[b, w, p, q, e]
      · pexact hw
      · pexact wb
      · pexact pb
      · pexact pp
      · pexact prodQ
  pexists h
  pconstructor
  · pcases hg with ⟨oh, _⟩
    pexact oh
  · papply injectsInto_trans[x, b, h]
    · papply injectsInto_trans[x, a, b]
      · papply injectsInto_of_subset[x, a]
        pintro t ht
        papply un[t]
        pleft
        pexact ht
      · papply injectsInto_trans[a, u, b]
        · papply injectsInto_powerset[a, u]
          pexact pa
        · papply injectsInto_powerset[u, b]
          pexact pu
    · pexact bh

/-- In ZF the generalized continuum hypothesis implies the axiom of choice. -/
fol_theorem AC_of_GCH : ZF ⊢ GCH → AC := by
  pintro gch
  papply AC_of_injectsInto_ordinal
  papply exists_ordinal_injectsInto_of_GCH
  pexact gch

end ZF

end FOL

end
