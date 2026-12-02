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
- `ZF.exists_ordinal_bounding_witnesses` uses Replacement on least ordinals to bound witnesses
  for a set of parameters below one ordinal.
-/

namespace FOL

namespace SetTheory

/-- The elements of a omitted by the values of h on i. -/
fol_def enumerationRemainder over SetTheory : formula of 4 := fun a i h r =>
  ∀ x, x ∈ r ↔ (x ∈ a ∧ ∀ j, j ∈ i → ¬ valueAt(h, j, x))

/-- The enumeration chooses from the remainder using f. After it exhausts a, it returns a. -/
fol_def enumerationStep over SetTheory : formula of 5 := fun a f i h x =>
  ∃ r, enumerationRemainder(a, i, h, r) ∧
    ((x ∈ r ∧ valueAt(f, r, x)) ∨ (empty(r) ∧ x = a))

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

/-- For a set of parameters, one ordinal bounds witnesses to all the inhabited ordinal fibers. -/
fol_theorem exists_ordinal_bounding_witnesses (P : formula of 2) : ZF ⊢ ∀ a,
    ∃ d, ordinal(d) ∧ ∀ x, x ∈ a → (∃ i, ordinal(i) ∧ P(x, i)) →
      ∃ i, i ∈ d ∧ P(x, i) := by
  pintro a
  pcases (separate (fun s x => ∃ i, ordinal(i) ∧ P(x, i)))[a] with ⟨s, domain⟩
  phave image : ∃ r, ∀ i, i ∈ r ↔ ∃ x, x ∈ s ∧ (leastOrdinal (fun j => P(x, j)))(i)
  · papply (ZF.replacement (fun t x i => (leastOrdinal (fun j => P(x, j)))(i)))[s]
    pintro x hx
    phave occurs : x ∈ a ∧ ∃ i, ordinal(i) ∧ P(x, i)
    · papply domain[x]
      pexact hx
    pcases occurs with ⟨_, witness⟩
    phave first : ∃ i, (leastOrdinal (fun j => P(x, j)))(i)
    · papply (exists_least_ordinal (fun j => P(x, j)))
      pexact witness
    pcases first with ⟨i, hi⟩
    pexists i
    pconstructor
    · pexact hi
    · pintro j hj
      papply (leastOrdinal_unique (fun k => P(x, k)))[j, i]
      · pexact hj
      · pexact hi
  pcases image with ⟨r, hr⟩
  pcases ZF.unionSet[r] with ⟨u, union⟩
  phave ou : ordinal(u)
  · papply ordinal_sUnion[r, u]
    · pintro i hi
      phave preimage : ∃ x, x ∈ s ∧ (leastOrdinal (fun j => P(x, j)))(i)
      · papply hr[i]
        pexact hi
      pcases preimage with ⟨x, _, oi, _⟩
      pexact oi
    · pexact union
  pcases successor_exists[u] with ⟨d, next⟩
  pexists d
  pconstructor
  · papply ordinal_successor[u, d]
    · pexact ou
    · pexact next
  · pintro x hx witness
    phave first : ∃ i, (leastOrdinal (fun j => P(x, j)))(i)
    · papply (exists_least_ordinal (fun j => P(x, j)))
      pexact witness
    pcases first with ⟨i, least⟩
    phave hi : i ∈ r
    · papply hr[i]
      pexists x
      pconstructor
      · papply domain[x]
        pconstructor
        · pexact hx
        · pexact witness
      · pexact least
    pcases least with ⟨oi, found, _⟩
    phave bound : i = u ∨ i ∈ u
    · papply ordinal_eq_or_mem_of_subset[i, u]
      · pexact oi
      · pexact ou
      · pintro j hj
        papply union[j]
        pexists i
        pconstructor
        · pexact hi
        · pexact hj
    pexists i
    pconstructor
    · papply next[i]
      pcases bound with eq | mem
      · pright
        pexact eq
      · pleft
        pexact mem
    · pexact found

fol_theorem enumerationRemainder_unique : ZF ⊢ ∀ a i h r s,
    enumerationRemainder(a, i, h, r) → enumerationRemainder(a, i, h, s) → r = s := by
  pintro a i h r s hr hs
  papply ZF.extensionality[r, s]
  pintro x
  pconstructor
  · pintro hx
    papply hs[x]
    papply hr[x]
    pexact hx
  · pintro hx
    papply hr[x]
    papply hs[x]
    pexact hx

fol_theorem enumerationStep_exists_unique : ZF ⊢ ∀ a f i h, subsetChoiceFunction(a, f) →
    ∃ x, enumerationStep(a, f, i, h, x) ∧
      ∀ z, enumerationStep(a, f, i, h, z) → z = x := by
  pintro a f i h select
  pcases (separate (fun d x => ∀ j, j ∈ i → ¬ valueAt(h, j, x)))[a] with ⟨r, hr⟩
  phave cases : empty(r) ∨ ∃ t, t ∈ r
  · pcontradiction
    pintro denied
    papply denied
    pleft
    pintro t ht
    papply denied
    pright
    pexists t
    pexact ht
  pcases cases with empty | inhabited
  · pexists a
    pconstructor
    · pexists r
      pconstructor
      · pexact hr
      · pright
        pconstructor
        · pexact empty
        · prefl
    · pintro z hz
      pcases hz with ⟨s, hs, cases⟩
      phave same : s = r
      · papply enumerationRemainder_unique[a, i, h, s, r]
        · pexact hs
        · pexact hr
      prw [same] at cases
      pcases cases with ⟨hz, _⟩ | ⟨_, eq⟩
      · pexfalso
        papply empty[z]
        pexact hz
      · pexact eq
  · phave selected : ∃ x, valueAt(f, r, x) ∧ x ∈ r ∧ ∀ z, valueAt(f, r, z) → z = x
    · papply select[r]
      pconstructor
      · pexact inhabited
      · pintro z hz
        phave parts : z ∈ a ∧ ∀ j, j ∈ i → ¬ valueAt(h, j, z)
        · papply hr[z]
          pexact hz
        pcases parts with ⟨ha, _⟩
        pexact ha
    pcases selected with ⟨x, value, hx, unique⟩
    pexists x
    pconstructor
    · pexists r
      pconstructor
      · pexact hr
      · pleft
        pconstructor
        · pexact hx
        · pexact value
    · pintro z hz
      pcases hz with ⟨s, hs, cases⟩
      phave same : s = r
      · papply enumerationRemainder_unique[a, i, h, s, r]
        · pexact hs
        · pexact hr
      prw [same] at cases
      pcases cases with ⟨_, hv⟩ | ⟨empty, _⟩
      · papply unique[z]
        pexact hv
      · pexfalso
        papply empty[x]
        pexact hx

fol_theorem enumerationHistory_exists_unique : ZF ⊢ ∀ a f, subsetChoiceFunction(a, f) →
    ∀ d, ordinal(d) → ∃ h, enumerationHistory(a, f, d, h) ∧
      ∀ k, enumerationHistory(a, f, d, k) → k = h := by
  pintro a f select
  papply (recursive_history_exists_unique (fun i h x => enumerationStep(a, f, i, h, x)))
  pintro i h oi history
  papply enumerationStep_exists_unique[a, f, i, h]
  pexact select

fol_theorem enumerationValue_exists_unique : ZF ⊢ ∀ a f i, subsetChoiceFunction(a, f) → ordinal(i) →
    ∃ x, enumerationValue(a, f, i, x) ∧ ∀ y, enumerationValue(a, f, i, y) → y = x := by
  pintro a f i select oi
  phave histories : ∀ d, ordinal(d) → ∃ h, enumerationHistory(a, f, d, h) ∧
      ∀ k, enumerationHistory(a, f, d, k) → k = h
  · papply enumerationHistory_exists_unique[a, f]
    pexact select
  phave history : ∃ h, enumerationHistory(a, f, i, h) ∧
      ∀ k, enumerationHistory(a, f, i, k) → k = h
  · papply histories[i]
    pexact oi
  pcases history with ⟨h, hh, uniqueHistory⟩
  phave step : ∃ x, enumerationStep(a, f, i, h, x) ∧
      ∀ z, enumerationStep(a, f, i, h, z) → z = x
  · papply enumerationStep_exists_unique[a, f, i, h]
    pexact select
  pcases step with ⟨x, hx, unique⟩
  pexists x
  pconstructor
  · pexists h
    pconstructor
    · pexact hh
    · pexact hx
  · pintro y hy
    pcases hy with ⟨k, hk, step⟩
    phave same : k = h
    · papply uniqueHistory[k]
      pexact hk
    prw [same] at step
    papply unique[y]
    pexact step

/-- A history agrees with the class enumeration at every index in its domain. -/
fol_theorem enumerationHistory_value_iff : ZF ⊢ ∀ a f d h, subsetChoiceFunction(a, f) →
    ordinal(d) → enumerationHistory(a, f, d, h) →
    ∀ i x, i ∈ d → (valueAt(h, i, x) ↔ enumerationValue(a, f, i, x)) := by
  pintro a f d h select od history i x hi
  phave forward : ∀ y, valueAt(h, i, y) → enumerationValue(a, f, i, y)
  · pintro y hv
    papply (recursive_value_of_history (fun j k z => enumerationStep(a, f, j, k, z)))[d, h, i, y]
    · pexact od
    · pexact history
    · pexact hi
    · pexact hv
  pconstructor
  · pexact forward[x]
  · pintro hx
    phave unique : ∃ z, enumerationValue(a, f, i, z) ∧ ∀ y, enumerationValue(a, f, i, y) → y = z
    · papply enumerationValue_exists_unique[a, f, i]
      · pexact select
      · papply ordinal_of_mem[d, i]
        · pexact od
        · pexact hi
    pcases unique with ⟨z, _, only⟩
    pcases history with ⟨⟨_, total⟩, _⟩
    phave entry : ∃ y, valueAt(h, i, y) ∧ ∀ v, valueAt(h, i, v) → v = y
    · papply total[i]
      pexact hi
    pcases entry with ⟨y, hy, _⟩
    phave eqx : x = z
    · papply only[x]
      pexact hx
    phave eqy : y = z
    · papply only[y]
      papply forward[y]
      pexact hy
    prw [eqy] at hy
    prw [eqx]
    pexact hy

/-- Before the enumeration covers a, its next value belongs to a and has never appeared. -/
fol_theorem enumerationValue_of_not_covered : ZF ⊢ ∀ a f i x,
    subsetChoiceFunction(a, f) → ordinal(i) → enumerationValue(a, f, i, x) →
    ¬ enumerationCovers(a, f, i) → x ∈ a ∧ ∀ j, j ∈ i → ¬ enumerationValue(a, f, j, x) := by
  pintro a f i x select oi hx missing
  pcases hx with ⟨h, history, r, remainder, cases⟩
  phave agree : ∀ j z, j ∈ i → (valueAt(h, j, z) ↔ enumerationValue(a, f, j, z))
  · papply enumerationHistory_value_iff[a, f, i, h]
    · pexact select
    · pexact oi
    · pexact history
  pcases cases with ⟨member, _⟩ | ⟨empty, _⟩
  · phave parts : x ∈ a ∧ ∀ j, j ∈ i → ¬ valueAt(h, j, x)
    · papply remainder[x]
      pexact member
    pcases parts with ⟨ha, fresh⟩
    pconstructor
    · pexact ha
    · pintro j hj earlier
      papply fresh[j]
      · pexact hj
      · papply agree[j, x]
        · pexact hj
        · pexact earlier
  · pexfalso
    papply missing
    pintro z hz
    pcontradiction
    pintro omitted
    papply empty[z]
    papply remainder[z]
    pconstructor
    · pexact hz
    · pintro j hj atJ
      papply omitted
      pexists j
      pconstructor
      · pexact hj
      · papply agree[j, z]
        · pexact hj
        · pexact atJ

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
    ∃ d, ordinal(d) ∧ enumerationCovers(a, f, d) := by
  pintro a f select
  pcases (exists_ordinal_bounding_witnesses (fun x i => enumerationValue(a, f, i, x)))[a]
    with ⟨d, od, bounded⟩
  pexists d
  pconstructor
  · pexact od
  · pcontradiction
    pintro missing
    phave existsValue : ∃ x, enumerationValue(a, f, d, x) ∧
        ∀ y, enumerationValue(a, f, d, y) → y = x
    · papply enumerationValue_exists_unique[a, f, d]
      · pexact select
      · pexact od
    pcases existsValue with ⟨x, hx, _⟩
    phave parts : x ∈ a ∧ ∀ j, j ∈ d → ¬ enumerationValue(a, f, j, x)
    · papply enumerationValue_of_not_covered[a, f, d, x]
      · pexact select
      · pexact od
      · pexact hx
      · pexact missing
    pcases parts with ⟨ha, fresh⟩
    phave earlier : ∃ j, j ∈ d ∧ enumerationValue(a, f, j, x)
    · papply bounded[x]
      · pexact ha
      · pexists d
        pconstructor
        · pexact od
        · pexact hx
    pcases earlier with ⟨j, hj, earlier⟩
    papply fresh[j]
    · pexact hj
    · pexact earlier

/-- Choosing unused elements gives a bijection from the first covering ordinal onto a. -/
fol_theorem exists_ordinal_equinumerous_of_subsetChoiceFunction : ZF ⊢ ∀ a f,
    subsetChoiceFunction(a, f) → ∃ d, ordinal(d) ∧ equinumerous(d, a) := by
  pintro a f select
  phave minimal : ∃ d, ordinal(d) ∧ enumerationCovers(a, f, d) ∧
      ∀ i, i ∈ d → ¬ enumerationCovers(a, f, i)
  · papply (exists_least_ordinal (fun i => enumerationCovers(a, f, i)))
    papply exists_enumerationCovers[a, f]
    pexact select
  pcases minimal with ⟨d, od, cover, before⟩
  phave histories : ∀ i, ordinal(i) → ∃ h, enumerationHistory(a, f, i, h) ∧
      ∀ k, enumerationHistory(a, f, i, k) → k = h
  · papply enumerationHistory_exists_unique[a, f]
    pexact select
  phave history : ∃ h, enumerationHistory(a, f, d, h) ∧
      ∀ k, enumerationHistory(a, f, d, k) → k = h
  · papply histories[d]
    pexact od
  pcases history with ⟨h, hh, _⟩
  phave agree : ∀ i x, i ∈ d → (valueAt(h, i, x) ↔ enumerationValue(a, f, i, x))
  · papply enumerationHistory_value_iff[a, f, d, h]
    · pexact select
    · pexact od
    · pexact hh
  phave fresh : ∀ i x, i ∈ d → valueAt(h, i, x) →
      x ∈ a ∧ ∀ j, j ∈ i → ¬ enumerationValue(a, f, j, x)
  · pintro i x hi value
    papply enumerationValue_of_not_covered[a, f, i, x]
    · pexact select
    · papply ordinal_of_mem[d, i]
      · pexact od
      · pexact hi
    · papply agree[i, x]
      · pexact hi
      · pexact value
    · papply before[i]
      pexact hi
  pexists d
  pconstructor
  · pexact od
  · pexists h
    pconstructor
    · pcases hh with ⟨graph, _⟩
      pexact graph
    · pconstructor
      · pintro i x hi value
        papply fresh[i, x]
        · pexact hi
        · pexact value
      · pintro x hx
        phave occurs : ∃ i, i ∈ d ∧ enumerationValue(a, f, i, x)
        · papply cover[x]
          pexact hx
        pcases occurs with ⟨i, hi, atI⟩
        phave value : valueAt(h, i, x)
        · papply agree[i, x]
          · pexact hi
          · pexact atI
        pexists i
        pconstructor
        · pexact hi
        pconstructor
        · pexact value
        · pintro j hj atJ
          phave cmp : j ∈ i ∨ j = i ∨ i ∈ j
          · papply ordinal_trichotomy[j, i]
            · papply ordinal_of_mem[d, j]
              · pexact od
              · pexact hj
            · papply ordinal_of_mem[d, i]
              · pexact od
              · pexact hi
          pcases cmp with lt | eq | gt
          · pexfalso
            phave first : x ∈ a ∧ ∀ k, k ∈ i → ¬ enumerationValue(a, f, k, x)
            · papply fresh[i, x]
              · pexact hi
              · pexact value
            pcases first with ⟨_, earlier⟩
            papply earlier[j]
            · pexact lt
            · papply agree[j, x]
              · pexact hj
              · pexact atJ
          · pexact eq
          · pexfalso
            phave first : x ∈ a ∧ ∀ k, k ∈ j → ¬ enumerationValue(a, f, k, x)
            · papply fresh[j, x]
              · pexact hj
              · pexact atJ
            pcases first with ⟨_, earlier⟩
            papply earlier[i]
            · pexact gt
            · pexact atI

fol_theorem exists_firstStageChoice (B : formula of 2) : ZF ⊢ ∀ k r, ordinal(k) →
    (∀ i j x, i ∈ j → j ∈ k → B(i, x) → B(j, x)) →
    (∀ z, z ∈ r → ∃ i, i ∈ k ∧ B(i, z)) → (∃ z, z ∈ r) →
    ∃ y, (firstStageChoice B)(k, r, y) := by
  pintro k r ok increasing covered inhabited
  pcases inhabited with ⟨z, hz⟩
  phave witness : ∃ i, i ∈ k ∧ B(i, z)
  · papply covered[z]
    pexact hz
  pcases witness with ⟨i, hi, iz⟩
  phave first : ∃ m, ordinal(m) ∧ (m ∈ k ∧ ∃ y, y ∈ r ∧ B(m, y)) ∧
      ∀ t, t ∈ m → ¬ (t ∈ k ∧ ∃ u, u ∈ r ∧ B(t, u))
  · papply (exists_least_ordinal (fun t => t ∈ k ∧ ∃ u, u ∈ r ∧ B(t, u)))
    pexists i
    pconstructor
    · papply ordinal_of_mem[k, i]
      · pexact ok
      · pexact hi
    pconstructor
    · pexact hi
    · pexists z
      pconstructor
      · pexact hz
      · pexact iz
  pcases first with ⟨m, om, ⟨hm, y, hy, my⟩, earlier⟩
  pexists y
  pconstructor
  · pexact hy
  · pintro t u ht hu tu
    phave cmp : t ∈ m ∨ t = m ∨ m ∈ t
    · papply ordinal_trichotomy[t, m]
      · papply ordinal_of_mem[k, t]
        · pexact ok
        · pexact ht
      · pexact om
    pcases cmp with lt | eq | gt
    · pexfalso
      papply earlier[t]
      · pexact lt
      · pconstructor
        · pexact ht
        · pexists u
          pconstructor
          · pexact hu
          · pexact tu
    · prw [eq]
      pexact my
    · papply increasing[m, t, y]
      · pexact gt
      · pexact ht
      · pexact my

/-- While z is still available, each value y selected by f belongs to every stage containing z. -/
fol_theorem enumerationValue_stage_of_available (B : formula of 2) : ZF ⊢ ∀ k a f i z t y,
    subsetChoiceFunction(a, f) →
    (∀ r u, nonempty(r) ∧ subset(r, a) → valueAt(f, r, u) → (firstStageChoice B)(k, r, u)) →
    i ∈ k → B(i, z) → z ∈ a → ordinal(t) → (∀ j, j ∈ t → ¬ enumerationValue(a, f, j, z)) →
    enumerationValue(a, f, t, y) → B(i, y) := by
  pintro k a f i z t y select earliest hi stage hz ot available vy
  pcases vy with ⟨h, history, r, remainder, cases⟩
  phave zr : z ∈ r
  · papply remainder[z]
    pconstructor
    · pexact hz
    · pintro j hj value
      papply available[j]
      · pexact hj
      · phave agree : ∀ l u, l ∈ t → (valueAt(h, l, u) ↔ enumerationValue(a, f, l, u))
        · papply ZF.enumerationHistory_value_iff[a, f, t, h]
          · pexact select
          · pexact ot
          · pexact history
        papply agree[j, z]
        · pexact hj
        · pexact value
  pcases cases with ⟨_, value⟩ | ⟨empty, _⟩
  · phave chosen : (firstStageChoice B)(k, r, y)
    · papply earliest[r, y]
      · pconstructor
        · pexists z
          pexact zr
        · pintro u hu
          papply remainder[u]
          pexact hu
      · pexact value
    pcases chosen with ⟨_, minimal⟩
    papply minimal[i, z]
    · pexact hi
    · pexact zr
    · pexact stage
  · pexfalso
    papply empty[z]
    pexact zr

end ZF

end FOL

end
