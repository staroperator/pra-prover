module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Cardinal
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Enumeration

/-!
# Choice functions, Zermelo well-ordering, and cardinal representatives in ZFC

This module derives subset selectors and uniform choice graphs from the Axiom of Choice and
combines them with transfinite enumeration in ZF to well-order every set, assign every set an
initial-ordinal cardinal representative, and construct successor cardinals.
-/

pra

namespace FOL

/-!
## Subset selectors and uniform choice graphs
- `ZFC.exists_subsetChoiceFunction` constructs a selector on the nonempty subsets of any set.
- `ZFC.exists_choice_graph` selects a value in a target set for every input of a total relation.
-/

namespace ZFC

open SetTheory

/-- Choice on the family of nonempty subsets of a supplies a selector on a. -/
fol_theorem exists_subsetChoiceFunction : ZFC ⊢ ∀ a, ∃ f, subsetChoiceFunction(a, f) := by
  pintro a
  pcases ZF.powerSet[a] with ⟨p, power⟩
  pcases (ZF.separate (fun d r => ∃ x, x ∈ r))[p] with ⟨s, hs⟩
  phave choices : ∃ f, choiceFunction(s, f)
  · papply ZFC.AC[s]
    pintro r hr
    phave parts : r ∈ p ∧ ∃ x, x ∈ r
    · papply hs[r]
      pexact hr
    pcases parts with ⟨_, inhabited⟩
    pexact inhabited
  pcases choices with ⟨f, graph, choices⟩
  pexists f
  pintro r subset
  pcases subset with ⟨inhabited, included⟩
  phave hr : r ∈ s
  · papply hs[r]
    pconstructor
    · papply power[r]
      pexact included
    · pexact inhabited
  phave chosen : ∃ x, valueAt(f, r, x) ∧ x ∈ r
  · papply choices[r]
    pexact hr
  pcases chosen with ⟨x, value, member⟩
  pexists x
  pconstructor
  · pexact value
  pconstructor
  · pexact member
  · pintro y hy
    papply ZF.valueAt_unique[f, s, r, y, x]
    · pexact graph
    · pexact hr
    · pexact hy
    · pexact value

/-- Choice gives a function that selects a value of a total relation with values in a set. -/
fol_theorem exists_choice_graph (P : formula of 2) : ZFC ⊢ ∀ d c,
    (∀ b, b ∈ d → ∃ v, v ∈ c ∧ P(b, v)) →
    ∃ f, functionOn(f, d) ∧ ∀ b v, b ∈ d → valueAt(f, b, v) → v ∈ c ∧ P(b, v) := by
  pintro d c total
  pcases exists_subsetChoiceFunction[c] with ⟨g, hg⟩
  phave collection : ∃ f, functionOn(f, d) ∧ ∀ b v,
      valueAt(f, b, v) ↔ ((∃ s,
        (∀ u, u ∈ s ↔ (u ∈ c ∧ P(b, u))) ∧
        valueAt(g, s, v) ∧ v ∈ s) ∧ b ∈ d)
  · papply (ZF.functionGraph_exists (fun b v => ∃ s,
      (∀ u, u ∈ s ↔ (u ∈ c ∧ P(b, u))) ∧
      valueAt(g, s, v) ∧ v ∈ s))[d]
    pintro b hb
    phave fiber : ∃ s, ∀ u, u ∈ s ↔ (u ∈ c ∧ P(b, u))
    · papply (ZF.separate (fun z u => P(b, u)))[c]
    pcases fiber with ⟨s, hs⟩
    phave inhabited : nonempty(s) ∧ subset(s, c)
    · pconstructor
      · phave description : ∃ v, v ∈ c ∧ P(b, v)
        · papply total[b]
          pexact hb
        pcases description with ⟨v, hv⟩
        pexists v
        papply hs[v]
        pexact hv
      · pintro v hv
        phave info : v ∈ c ∧ P(b, v)
        · papply hs[v]
          pexact hv
        pcases info with ⟨inCodes, _⟩
        pexact inCodes
    phave selected : ∃ v, valueAt(g, s, v) ∧ v ∈ s ∧ ∀ u, valueAt(g, s, u) → u = v
    · papply hg[s]
      pexact inhabited
    pcases selected with ⟨v, value, member, unique⟩
    pexists v
    pconstructor
    · pexists s
      pconstructor
      · pexact hs
      · pconstructor
        · pexact value
        · pexact member
    · pintro u other
      pcases other with ⟨r, hr, read, _⟩
      phave same : s = r
      · papply ZF.extensionality[s, r]
        pintro q
        pcases hr[q] with ⟨fromR, intoR⟩
        pcases hs[q] with ⟨fromS, intoS⟩
        pconstructor
        · pintro hq
          papply intoR
          papply fromS
          pexact hq
        · pintro hq
          papply intoS
          papply fromR
          pexact hq
      papply unique[u]
      psubst same
      pexact read
  pcases collection with ⟨f, hf, graph⟩
  phave valid : ∀ b v, b ∈ d → valueAt(f, b, v) → v ∈ c ∧ P(b, v)
  · pintro b v hb value
    phave witnessed : (∃ s,
        (∀ u, u ∈ s ↔ (u ∈ c ∧ P(b, u))) ∧
        valueAt(g, s, v) ∧ v ∈ s) ∧ b ∈ d
    · papply graph[b, v]
      pexact value
    pcases witnessed with ⟨selected, _⟩
    pcases selected with ⟨s, hs, _, member⟩
    papply hs[v]
    pexact member
  pexists f
  pconstructor
  · pexact hf
  · pexact valid

/-!
## Zermelo well-ordering and initial-ordinal representatives
- `ZFC.exists_ordinal_equinumerous` well-orders every set by placing it in bijection with an
  ordinal.
- `ZFC.exists_cardinal_equinumerous` supplies an initial ordinal equinumerous with every set.
- `ZFC.exists_successorCardinal` constructs the successor cardinal `k⁺` of any cardinal `k`.
- `ZFC.equinumerous_powerset_of_successorCardinal` equates a power set bounded by `k⁺` with `k⁺`.
-/

/-- The well-ordering theorem in its ordinal enumeration form. -/
fol_theorem exists_ordinal_equinumerous : ZFC ⊢ ∀ a, ∃ d, ordinal(d) ∧ equinumerous(d, a) := by
  pintro a
  pcases exists_subsetChoiceFunction[a] with ⟨f, select⟩
  papply ZF.exists_ordinal_equinumerous_of_subsetChoiceFunction[a, f]
  pexact select

/-- Every set is in bijection with an initial ordinal. -/
fol_theorem exists_cardinal_equinumerous : ZFC ⊢ ∀ a, ∃ k, cardinal(k) ∧ equinumerous(k, a) := by
  pintro a
  papply ZF.exists_cardinal_equinumerous_of_ordinal[a]
  pexact exists_ordinal_equinumerous[a]

fol_theorem exists_successorCardinal : ZFC ⊢
    ∀ k, cardinal(k) → ∃ s, successorCardinal(k, s) := by
  pintro k card
  papply ZF.exists_successorCardinal[k]
  · pexact exists_cardinal_equinumerous
  · pexact card

fol_theorem equinumerous_powerset_of_successorCardinal : ZFC ⊢
    ∀ k s p, successorCardinal(k, s) → powerset(k, p) → injectsInto(p, s) →
      equinumerous(s, p) := by
  pintro k s p next power bound
  papply ZF.equinumerous_powerset_of_successorCardinal[k, s, p]
  · pexact exists_cardinal_equinumerous
  · pexact next
  · pexact power
  · pexact bound

end ZFC

end FOL

end
