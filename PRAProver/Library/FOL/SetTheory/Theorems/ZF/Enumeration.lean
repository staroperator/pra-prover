module

public import PRAProver.Library.FOL.SetTheory.Defs.Cardinal
public import PRAProver.Library.FOL.SetTheory.Defs.Choice
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.TransfiniteRecursion

/-!
# Ordinal enumerations from a subset choice function in ZF

Given an explicit selector `subsetChoiceFunction(a, f)` on the nonempty subsets of `a`, this
module constructs a transfinite enumeration of `a` by repeatedly choosing an unused element and
uses Replacement on least-appearance ordinals to show that the enumeration exhausts `a` before
some ordinal `d`, placing `a` in bijection with an ordinal.
-/

pra

/-!
## Recursive enumeration from a subset selector
- `SetTheory.enumerationStep`, `SetTheory.enumerationHistory`, and `SetTheory.enumerationValue`
  define the transfinite enumeration that chooses an unused member of `a` at each stage and
  returns `a` once `a` is exhausted.
-/

namespace FOL

namespace SetTheory

/-- The elements of a omitted by the values of h on i. -/
fol_def enumerationRemainder over SetTheory : formula of 4 := fun a i h r =>
  ∀ x, x ∈ r ↔ x ∈ a ∧ ∀ j, j ∈ i → ¬ valueAt h j x

/-- The enumeration chooses from the remainder using f. After it exhausts a, it returns a. -/
fol_def enumerationStep over SetTheory : formula of 5 := fun a f i h x =>
  ∃ r, enumerationRemainder(a, i, h, r) ∧
    (x ∈ r ∧ valueAt f r x ∨ empty r ∧ x = a)

fol_def enumerationHistory over SetTheory : formula of 4 := fun a f d h =>
  (recursiveHistory (fun i k x => enumerationStep(a, f, i, k, x)))(d, h)

fol_def enumerationValue over SetTheory : formula of 4 := fun a f i x =>
  ∃ h, enumerationHistory(a, f, i, h) ∧ enumerationStep(a, f, i, h, x)

fol_def enumerationCovers over SetTheory : formula of 3 := fun a f d =>
  ∀ x, x ∈ a → ∃ i, i ∈ d ∧ enumerationValue(a, f, i, x)

/-- The chosen member of r belongs to every stage meeting r. -/
fol_def firstStageChoice over SetTheory (B : formula of 2) : formula of 3 := fun k r y =>
  y ∈ r ∧ ∀ i z, i ∈ k → z ∈ r → B(i, z) → B(i, y)

end SetTheory

namespace ZF

open SetTheory

fol_theorem enumerationRemainder_unique : ZF ⊢ ∀ a i h r s,
    enumerationRemainder(a, i, h, r) → enumerationRemainder(a, i, h, s) → r = s := by
  pintro a i h r s hr hs
  papply ZF.extensionality(r, s)
  pintro x
  pconstructor
  · pintro hx
    pexact and_right[hs(x), and_left[hr(x), hx]]
  · pintro hx
    pexact and_right[hr(x), and_left[hs(x), hx]]

fol_theorem enumerationStep_exists_unique : ZF ⊢ ∀ a f i h, subsetChoiceFunction(a, f) →
    ∃ x, enumerationStep(a, f, i, h, x) ∧
      ∀ z, enumerationStep(a, f, i, h, z) → z = x := by
  pintro a f i h select
  pcases (separate (fun d x => ∀ j, j ∈ i → ¬ valueAt h j x))(a) with ⟨r, hr⟩
  phave cases : empty r ∨ ∃ t, t ∈ r
  · pcontradiction
    pintro denied
    papply denied
    pleft
    pintro t ht
    pexact and_right[denied](t)[ht]
  pcases cases with empty | inhabited
  · pexists a
    pconstructor
    · pexact ⟨r, hr, or_right[⟨empty, rfl⟩]⟩
    · pintro z ⟨s, hs, cases⟩
      prw [enumerationRemainder_unique(a, i, h, s, r)[hs, hr]] at cases
      pcases cases with ⟨hz, _⟩ | ⟨_, eq⟩
      · pexact false_elim[empty(z)[hz]]
      · pexact eq
  · phave selected : ∃ x, valueAt f r x ∧ x ∈ r ∧ ∀ z, valueAt f r z → z = x
    · papply select(r)
      pconstructor
      · pexact inhabited
      · pintro z hz
        pexact and_left[and_left[hr(z), hz]]
    pcases selected with ⟨x, value, hx, unique⟩
    pexists x
    pconstructor
    · pexact ⟨r, hr, or_left[⟨hx, value⟩]⟩
    · pintro z ⟨s, hs, cases⟩
      prw [enumerationRemainder_unique(a, i, h, s, r)[hs, hr]] at cases
      pcases cases with ⟨_, hv⟩ | ⟨empty, _⟩
      · pexact unique(z)[hv]
      · pexact false_elim[empty(x)[hx]]

fol_theorem enumerationHistory_exists_unique : ZF ⊢ ∀ a f, subsetChoiceFunction(a, f) →
    ∀ d, ordinal d → ∃ h, enumerationHistory(a, f, d, h) ∧
      ∀ k, enumerationHistory(a, f, d, k) → k = h := by
  pintro a f select
  papply (recursive_history_exists_unique (fun i h x => enumerationStep(a, f, i, h, x)))
  pintro i h oi history
  pexact enumerationStep_exists_unique(a, f, i, h)[select]

fol_theorem enumerationValue_exists_unique : ZF ⊢ ∀ a f i, subsetChoiceFunction(a, f) → (ordinal
    i) →
    ∃ x, enumerationValue(a, f, i, x) ∧ ∀ y, enumerationValue(a, f, i, y) → y = x := by
  pintro a f i select oi
  pcases enumerationHistory_exists_unique(a, f)[select](i)[oi] with ⟨h, hh, uniqueHistory⟩
  pcases enumerationStep_exists_unique(a, f, i, h)[select] with ⟨x, hx, unique⟩
  pexists x
  pconstructor
  · pexact ⟨h, hh, hx⟩
  · pintro y ⟨k, hk, step⟩
    prw [uniqueHistory(k)[hk]] at step
    pexact unique(y)[step]

/-- A history agrees with the class enumeration at every index in its domain. -/
fol_theorem enumerationHistory_value_iff : ZF ⊢ ∀ a f d h, subsetChoiceFunction(a, f) →
    ordinal d → enumerationHistory(a, f, d, h) →
    ∀ i x, i ∈ d → (valueAt h i x ↔ enumerationValue(a, f, i, x)) := by
  pintro a f d h select od history i x hi
  phave forward : ∀ y, valueAt h i y → enumerationValue(a, f, i, y)
  · pintro y hv
    pexact (recursive_value_of_history (fun j k z =>
        enumerationStep(a, f, j, k, z)))(d, h, i, y)[od, history, hi, hv]
  pconstructor
  · pexact forward(x)
  · pintro hx
    pcases enumerationValue_exists_unique(a, f, i)[select, ordinal_of_mem(d, i)[od, hi]]
      with ⟨z, _, only⟩
    pcases history with ⟨⟨_, total⟩, _⟩
    pcases total(i)[hi] with ⟨y, hy, _⟩
    prw [only(y)[forward(y)[hy]]] at hy
    prw [only(x)[hx]]
    pexact hy

/-- Before the enumeration covers a, its next value belongs to a and has never appeared. -/
fol_theorem enumerationValue_of_not_covered : ZF ⊢ ∀ a f i x,
    subsetChoiceFunction(a, f) → ordinal i → enumerationValue(a, f, i, x) →
    ¬ enumerationCovers(a, f, i) → x ∈ a ∧ ∀ j, j ∈ i → ¬ enumerationValue(a, f, j, x) := by
  pintro a f i x select oi ⟨h, history, r, remainder, cases⟩ missing
  phave agree : ∀ j z, j ∈ i → (valueAt h j z ↔ enumerationValue(a, f, j, z)) :=
    enumerationHistory_value_iff(a, f, i, h)[select, oi, history]
  pcases cases with ⟨member, _⟩ | ⟨empty, _⟩
  · pcases and_left[remainder(x), member] with ⟨ha, fresh⟩
    pconstructor
    · pexact ha
    · pintro j hj earlier
      pexact fresh(j)[hj, and_right[agree(j, x)[hj], earlier]]
  · pexfalso
    papply missing
    pintro z hz
    pcontradiction
    pintro omitted
    papply empty(z)
    papply remainder(z)
    pconstructor
    · pexact hz
    · pintro j hj atJ
      pexact omitted[⟨j, hj, and_left[agree(j, z)[hj], atJ]⟩]

/-!
## Covering stage, ordinal bijection, and earliest-stage selection
- `ZF.exists_enumerationCovers` and `ZF.exists_ordinal_equinumerous_of_subsetChoiceFunction` show
  that the enumeration covers `a` before some ordinal and yields a bijection from the least
  covering ordinal onto `a`.
- `ZF.exists_firstStageChoice` and `ZF.enumerationValue_stage_of_available` select from the
  earliest stage of an increasing ordinal cover so that unused elements keep the enumeration
  within earlier stages.
-/

/-- The class enumeration has exhausted the set by some ordinal stage. -/
fol_theorem exists_enumerationCovers : ZF ⊢ ∀ a f, subsetChoiceFunction(a, f) →
    ∃ d, ordinal d ∧ enumerationCovers(a, f, d) := by
  pintro a f select
  pcases (exists_ordinal_bounding_witnesses (fun x i => enumerationValue(a, f, i, x)))(a)
    with ⟨d, od, bounded⟩
  pexists d
  pconstructor
  · pexact od
  · pcontradiction
    pintro missing
    pcases enumerationValue_exists_unique(a, f, d)[select, od] with ⟨x, hx, _⟩
    pcases enumerationValue_of_not_covered(a, f, d, x)[select, od, hx, missing] with ⟨ha, fresh⟩
    pcases bounded(x)[ha, ⟨d, od, hx⟩] with ⟨j, hj, earlier⟩
    pexact fresh(j)[hj, earlier]

/-- Choosing unused elements gives a bijection from the first covering ordinal onto a. -/
fol_theorem exists_ordinal_equinumerous_of_subsetChoiceFunction : ZF ⊢ ∀ a f,
    subsetChoiceFunction(a, f) → ∃ d, ordinal d ∧ equinumerous(d, a) := by
  pintro a f select
  phave minimal : ∃ d, ordinal d ∧ enumerationCovers(a, f, d) ∧
      ∀ i, i ∈ d → ¬ enumerationCovers(a, f, i)
  · papply (exists_least_ordinal (fun i => enumerationCovers(a, f, i)))
    pexact exists_enumerationCovers(a, f)[select]
  pcases minimal with ⟨d, od, cover, before⟩
  pcases enumerationHistory_exists_unique(a, f)[select](d)[od] with ⟨h, hh, _⟩
  phave agree : ∀ i x, i ∈ d → (valueAt h i x ↔ enumerationValue(a, f, i, x)) :=
    enumerationHistory_value_iff(a, f, d, h)[select, od, hh]
  phave fresh : ∀ i x, i ∈ d → valueAt h i x →
      x ∈ a ∧ ∀ j, j ∈ i → ¬ enumerationValue(a, f, j, x)
  · pintro i x hi value
    pexact enumerationValue_of_not_covered(a, f, i, x)[select, ordinal_of_mem(d, i)[od, hi],
        and_left[agree(i, x)[hi], value], before(i)[hi]]
  pexists d
  pconstructor
  · pexact od
  · pexists h
    pconstructor
    · pexact and_left[hh]
    · pconstructor
      · pintro i x hi value
        pexact and_left[fresh(i, x)[hi, value]]
      · pintro x hx
        pcases cover(x)[hx] with ⟨i, hi, atI⟩
        phave value : valueAt h i x := and_right[agree(i, x)[hi], atI]
        pexists i
        pconstructor
        · pexact hi
        pconstructor
        · pexact value
        · pintro j hj atJ
          pcases ordinal_trichotomy(j, i)[ordinal_of_mem(d, j)[od, hj],
              ordinal_of_mem(d, i)[od, hi]] with lt | eq | gt
          · pexact false_elim[and_right[fresh(i, x)[hi, value]](j)[lt, and_left[agree(j, x)[hj],
                atJ]]]
          · pexact eq
          · pexact false_elim[and_right[fresh(j, x)[hj, atJ]](i)[gt, atI]]

fol_theorem exists_firstStageChoice (B : formula of 2) : ZF ⊢ ∀ k r, ordinal k →
    (∀ i j x, i ∈ j → j ∈ k → B(i, x) → B(j, x)) →
    (∀ z, z ∈ r → ∃ i, i ∈ k ∧ B(i, z)) → (∃ z, z ∈ r) →
    ∃ y, (firstStageChoice B)(k, r, y) := by
  pintro k r ok increasing covered ⟨z, hz⟩
  pcases covered(z)[hz] with ⟨i, hi, iz⟩
  phave first : ∃ m, ordinal m ∧ (m ∈ k ∧ ∃ y, y ∈ r ∧ B(m, y)) ∧
      ∀ t, t ∈ m → ¬ (t ∈ k ∧ ∃ u, u ∈ r ∧ B(t, u))
  · papply (exists_least_ordinal (fun t => t ∈ k ∧ ∃ u, u ∈ r ∧ B(t, u)))
    pexact ⟨i, ordinal_of_mem(k, i)[ok, hi], hi, z, hz, iz⟩
  pcases first with ⟨m, om, ⟨hm, y, hy, my⟩, earlier⟩
  pexists y
  pconstructor
  · pexact hy
  · pintro t u ht hu tu
    pcases ordinal_trichotomy(t, m)[ordinal_of_mem(k, t)[ok, ht], om] with lt | eq | gt
    · pexact false_elim[earlier(t)[lt, ⟨ht, u, hu, tu⟩]]
    · prw [eq]
      pexact my
    · pexact increasing(m, t, y)[gt, ht, my]

/-- While z is still available, each value y selected by f belongs to every stage containing z. -/
fol_theorem enumerationValue_stage_of_available (B : formula of 2) : ZF ⊢ ∀ k a f i z t y,
    subsetChoiceFunction(a, f) →
    (∀ r u, nonempty(r) ∧ subset r a → valueAt f r u → (firstStageChoice B)(k, r, u)) →
    i ∈ k → B(i, z) → z ∈ a → ordinal t → (∀ j, j ∈ t → ¬ enumerationValue(a, f, j, z)) →
    enumerationValue(a, f, t, y) → B(i, y) := by
  pintro k a f i z t y select earliest hi stage hz ot available ⟨h, history, r, remainder, cases⟩
  phave agree : ∀ l u, l ∈ t → (valueAt h l u ↔ enumerationValue(a, f, l, u)) :=
    ZF.enumerationHistory_value_iff(a, f, t, h)[select, ot, history]
  phave zr : z ∈ r
  · papply remainder(z)
    pconstructor
    · pexact hz
    · pintro j hj value
      pexact available(j)[hj, and_left[agree(j, z)[hj], value]]
  pcases cases with ⟨_, value⟩ | ⟨empty, _⟩
  · phave chosen : (firstStageChoice B)(k, r, y)
    · papply earliest(r, y)
      · pconstructor
        · pexact ⟨z, zr⟩
        · pintro u hu
          pexact and_left[and_left[remainder(u), hu]]
      · pexact value
    pexact and_right[chosen](i, z)[hi, zr, stage]
  · pexact false_elim[empty(z)[zr]]

end ZF

end FOL

end
