module

public import PRAProver.Library.FOL.SetTheory.Defs.CH
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Omega

/-!
# The continuum hypothesis in ZF

- `ZF.continuumHypothesisAt_of_equinumerous` transports the continuum hypothesis across bijections.
- `ZF.continuumHypothesisAt_of_powerset_bound` derives `continuumHypothesisAt(k)` when `𝒫(k)`
  injects into `k⁺` and sets have cardinal representatives.
- `ZF.GCH_of_cardinals` reduces GCH to infinite cardinals when every infinite set has a cardinal
  representative.
- `ZF.CH_of_GCH` specializes GCH to ω.
-/

pra

namespace FOL

namespace ZF

open SetTheory

/-- The continuum hypothesis at a set holds for every set of the same size. -/
fol_theorem continuumHypothesisAt_of_equinumerous : ZF ⊢ ∀ a b, continuumHypothesisAt(a) →
    equinumerous(a, b) → continuumHypothesisAt(b) := by
  pintro a b atA ab
  pcases ZF.powerSet[a] with ⟨p, hp⟩
  pintro q c hq bc cq
  phave pq : equinumerous(p, q)
  · papply equinumerous_powerset[a, b, p, q]
    · pexact ab
    · pexact hp
    · pexact hq
  phave ac : injectsInto(a, c)
  · papply injectsInto_trans[a, b, c]
    · papply injectsInto_of_equinumerous[a, b]
      pexact ab
    · pexact bc
  phave cp : injectsInto(c, p)
  · papply injectsInto_trans[c, q, p]
    · pexact cq
    · papply injectsInto_of_equinumerous[q, p]
      papply equinumerous_symm[p, q]
      pexact pq
  phave gap : equinumerous(a, c) ∨ equinumerous(c, p)
  · papply atA[p, c]
    · pexact hp
    · pexact ac
    · pexact cp
  pcases gap with first | last
  · pleft
    papply equinumerous_trans[b, a, c]
    · papply equinumerous_symm[a, b]
      pexact ab
    · pexact first
  · pright
    papply equinumerous_trans[c, p, q]
    · pexact last
    · pexact pq

/-- A power-set bound by the successor cardinal rules out intermediate sizes. -/
fol_theorem continuumHypothesisAt_of_powerset_bound : ZF ⊢
    ∀ k s, (∀ a, ∃ j, cardinal(j) ∧ equinumerous(j, a)) →
      successorCardinal(k, s) →
      (∀ p, powerset(k, p) → injectsInto(p, s)) → continuumHypothesisAt(k) := by
  pintro k s representatives next bound p b power kb bp
  phave representative : ∃ j, cardinal(j) ∧ equinumerous(j, b)
  · pexact representatives[b]
  pcases representative with ⟨j, card, jb⟩
  phave ps : injectsInto(p, s)
  · papply bound[p]
    pexact power
  phave kj : injectsInto(k, j)
  · papply injectsInto_trans[k, b, j]
    · pexact kb
    · papply injectsInto_of_equinumerous[b, j]
      papply equinumerous_symm[j, b]
      pexact jb
  phave js : injectsInto(j, s)
  · papply injectsInto_trans[j, b, s]
    · papply injectsInto_of_equinumerous[j, b]
      pexact jb
    · papply injectsInto_trans[b, p, s]
      · pexact bp
      · pexact ps
  phave endpoints : k = j ∨ j = s
  · papply eq_or_eq_of_successorCardinal[k, j, s]
    · pexact next
    · pexact card
    · pexact kj
    · pexact js
  pcases endpoints with small | large
  · pleft
    psubst small
    pexact jb
  · pright
    papply equinumerous_trans[b, s, p]
    · prw [← large]
      papply equinumerous_symm[j, b]
      pexact jb
    · papply equinumerous_powerset_of_successorCardinal[k, s, p]
      · pexact representatives
      · pexact next
      · pexact power
      · pexact ps

/-- For sets with cardinal representatives, the gap statement at infinite cardinals implies GCH. -/
fol_theorem GCH_of_cardinals : ZF ⊢
    (∀ a, infinite(a) → ∃ k, cardinal(k) ∧ equinumerous(k, a)) →
    (∀ k, cardinal(k) → infinite(k) → continuumHypothesisAt(k)) → GCH := by
  pintro representatives ordinalGCH a ha
  phave representative : ∃ k, cardinal(k) ∧ equinumerous(k, a)
  · papply representatives[a]
    pexact ha
  pcases representative with ⟨k, card, ka⟩
  papply continuumHypothesisAt_of_equinumerous[k, a]
  · papply ordinalGCH[k]
    · pexact card
    · papply infinite_of_equinumerous[a, k]
      · pexact ha
      · papply equinumerous_symm[k, a]
        pexact ka
  · pexact ka

/-- Specializing GCH to the infinite set ω gives CH in ZF. -/
fol_theorem CH_of_GCH : ZF ⊢ GCH → CH := by
  pintro gch
  pcases exists_omega with ⟨w, hw⟩
  pexists w
  pconstructor
  · pexact hw
  · papply gch[w]
    papply infinite_omega[w]
    pexact hw

end ZF

end FOL

end
