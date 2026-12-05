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
  pcases ZF.powerSet(a) with ⟨p, hp⟩
  pintro q c hq bc cq
  phave pq : equinumerous(p, q) := equinumerous_powerset(a, b, p, q)[ab, hp, hq]
  phave ac : injectsInto(a, c) := injectsInto_trans(..)[injectsInto_of_equinumerous(..)[ab], bc]
  phave cp : injectsInto(c, p) :=
      injectsInto_trans(..)[cq, injectsInto_of_equinumerous(..)[equinumerous_symm(..)[pq]]]
  pcases atA(p, c)[hp, ac, cp] with first | last
  · pexact or_left[equinumerous_trans(b, a, c)[equinumerous_symm(a, b)[ab], first]]
  · pexact or_right[equinumerous_trans(c, p, q)[last, pq]]

/-- A power-set bound by the successor cardinal rules out intermediate sizes. -/
fol_theorem continuumHypothesisAt_of_powerset_bound : ZF ⊢
    ∀ k s, (∀ a, ∃ j, cardinal(j) ∧ equinumerous(j, a)) →
      successorCardinal(k, s) →
      (∀ p, powerset k p → injectsInto(p, s)) → continuumHypothesisAt(k) := by
  pintro k s representatives next bound p b power kb bp
  phave representative := representatives(b)
  pcases representative with ⟨j, card, jb⟩
  phave ps : injectsInto(p, s) := bound(p)[power]
  phave bj := equinumerous_symm(j, b)[jb]
  phave kj : injectsInto(k, j) := injectsInto_trans(..)[kb, injectsInto_of_equinumerous(..)[bj]]
  phave js : injectsInto(j, s) :=
      injectsInto_trans(..)[injectsInto_of_equinumerous(..)[jb], injectsInto_trans(..)[bp, ps]]
  pcases eq_or_eq_of_successorCardinal(k, j, s)[next, card, kj, js] with small | large
  · psubst small
    pexact or_left[jb]
  · prw [large] at bj
    pexact or_right[equinumerous_trans(b, s, p)[bj,
        equinumerous_powerset_of_successorCardinal(k, s, p)[representatives, next, power, ps]]]

/-- For sets with cardinal representatives, the gap statement at infinite cardinals implies GCH. -/
fol_theorem GCH_of_cardinals : ZF ⊢
    (∀ a, infinite(a) → ∃ k, cardinal(k) ∧ equinumerous(k, a)) →
    (∀ k, cardinal(k) → infinite(k) → continuumHypothesisAt(k)) → GCH := by
  pintro representatives ordinalGCH a ha
  pcases representatives(a)[ha] with ⟨k, card, ka⟩
  phave ik := infinite_of_equinumerous(a, k)[ha, equinumerous_symm(k, a)[ka]]
  pexact continuumHypothesisAt_of_equinumerous(k, a)[ordinalGCH(k)[card, ik], ka]

/-- Specializing GCH to the infinite set ω gives CH in ZF. -/
fol_theorem CH_of_GCH : ZF ⊢ GCH → CH := by
  pintro gch
  pcases exists_omega with ⟨w, hw⟩
  pexact ⟨w, hw, gch(w)[infinite_omega(w)[hw]]⟩

end ZF

end FOL

end
