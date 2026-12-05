module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Cardinal
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Enumeration

/-!
# Cardinals under the axiom of choice in ZF

The theorems of this module are proved in `ZF`. Each takes the sentence `AC` as a hypothesis,
placed after the universal quantifiers of the statement.
-/

pra

namespace FOL

namespace ZF

open SetTheory

/-!
## Selectors, choice graphs, and ordinal enumerations
- `exists_subsetChoiceFunction` constructs a selector on the nonempty subsets of any set.
- `exists_choice_graph` selects a value in a target set for every input of a total relation.
- `exists_ordinal_equinumerous` places every set in bijection with an ordinal.
- `exists_cardinal_equinumerous` places every set in bijection with an initial ordinal.
-/

/-- Choice on the family of nonempty subsets of a supplies a selector on a. -/
fol_theorem exists_subsetChoiceFunction : ZF ⊢ ∀ a, AC → ∃ f, subsetChoiceFunction(a, f) := by
  pintro a choice
  pcases ZF.powerSet(a) with ⟨p, power⟩
  pcases (ZF.separate (fun d r => ∃ x, x ∈ r))(p) with ⟨s, hs⟩
  phave choices : ∃ f, choiceFunction(s, f)
  · papply choice(s)
    pintro r hr
    pexact and_right[and_left[hs(r), hr]]
  pcases choices with ⟨f, graph, choices⟩
  pexists f
  pintro r ⟨inhabited, included⟩
  phave hr : r ∈ s := and_right[hs(r), ⟨and_right[power(r), included], inhabited⟩]
  pcases choices(r)[hr] with ⟨x, value, member⟩
  pexists x
  pconstructor
  · pexact value
  pconstructor
  · pexact member
  · pintro y hy
    pexact valueAt_unique(f, s, r, y, x)[graph, hr, hy, value]

/-- Choice gives a function that selects a value of a total relation with values in a set. -/
fol_theorem exists_choice_graph (P : formula of 2) : ZF ⊢ ∀ d c, AC →
    (∀ b, b ∈ d → ∃ v, v ∈ c ∧ P(b, v)) →
    ∃ f, functionOn f d ∧ ∀ b v, b ∈ d → valueAt f b v → v ∈ c ∧ P(b, v) := by
  pintro d c choice total
  pcases exists_subsetChoiceFunction(c)[choice] with ⟨g, hg⟩
  phave collection : ∃ f, functionOn f d ∧ ∀ b v,
      valueAt f b v ↔ (∃ s,
        (∀ u, u ∈ s ↔ u ∈ c ∧ P(b, u)) ∧
        valueAt g s v ∧ v ∈ s) ∧ b ∈ d
  · papply (functionGraph_exists (fun b v => ∃ s,
      (∀ u, u ∈ s ↔ u ∈ c ∧ P(b, u)) ∧
      valueAt g s v ∧ v ∈ s))(d)
    pintro b hb
    pcases (ZF.separate (fun z u => P(b, u)))(c) with ⟨s, hs⟩
    phave inhabited : nonempty(s) ∧ subset s c
    · pconstructor
      · pcases total(b)[hb] with ⟨v, hv⟩
        pexact ⟨v, and_right[hs(v), hv]⟩
      · pintro v hv
        pexact and_left[and_left[hs(v), hv]]
    pcases hg(s)[inhabited] with ⟨v, value, member, unique⟩
    pexists v
    pconstructor
    · pexact ⟨s, hs, value, member⟩
    · pintro u ⟨r, hr, read, _⟩
      phave same : s = r
      · papply ZF.extensionality(s, r)
        pintro q
        pconstructor
        · pintro hq
          pexact and_right[hr(q), and_left[hs(q), hq]]
        · pintro hq
          pexact and_right[hs(q), and_left[hr(q), hq]]
      papply unique(u)
      psubst same
      pexact read
  pcases collection with ⟨f, hf, graph⟩
  pexists f
  pconstructor
  · pexact hf
  · pintro b v hb value
    pcases and_left[and_left[graph(b, v), value]] with ⟨s, hs, _, member⟩
    pexact and_left[hs(v), member]

/-- Under choice, every set is in bijection with an ordinal. -/
fol_theorem exists_ordinal_equinumerous : ZF ⊢ ∀ a, AC →
    ∃ d, ordinal d ∧ equinumerous(d, a) := by
  pintro a choice
  pcases exists_subsetChoiceFunction(a)[choice] with ⟨f, select⟩
  pexact exists_ordinal_equinumerous_of_subsetChoiceFunction(a, f)[select]

/-- Under choice, every set is in bijection with an initial ordinal. -/
fol_theorem exists_cardinal_equinumerous : ZF ⊢ ∀ a, AC →
    ∃ k, cardinal(k) ∧ equinumerous(k, a) := by
  pintro a choice
  pexact exists_cardinal_equinumerous_of_ordinal(a)[exists_ordinal_equinumerous(a)[choice]]

end ZF

end FOL

end
