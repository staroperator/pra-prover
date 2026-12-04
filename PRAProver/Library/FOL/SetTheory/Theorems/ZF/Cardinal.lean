module

public import PRAProver.Library.FOL.SetTheory.Defs.Cardinal
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Function

/-!
# Cardinal comparison and successor cardinals in ZF

This module develops cardinal comparisons by injections and bijections in ZF without the Axiom
of Choice, proves Cantor's theorem and the Cantor–Bernstein theorem, and constructs successor
cardinals for sets that admit initial-ordinal representatives.
-/

pra

namespace FOL

/-!
## Injections, bijections, and initial-ordinal representatives
- `ZF.injectsInto_trans` and `ZF.equinumerous_trans` compose injections and bijections, and
  `ZF.equinumerous_symm` inverts a bijection.
- `ZF.equinumerous_powerset` transports bijections to power sets.
- `ZF.exists_cardinal_equinumerous_of_ordinal` selects the least ordinal in bijection with any
  well-orderable set.
- `ZF.injectsInto_of_relation` collects a functional injective relation into an injection.
-/

namespace ZF

open SetTheory

/-- A bijection from a to b supplies an injection from a to b. -/
fol_theorem injectsInto_of_equinumerous : ZF ⊢ ∀ a b, equinumerous(a, b) → injectsInto(a, b) := by
  pintro a b bij
  pcases bij with ⟨f, graph, into, onto⟩
  pexists f
  pconstructor
  · pexact graph
  · pconstructor
    · pexact into
    · pintro x z y hx hz hxy hzy
      phave hy : y ∈ b
      · papply into[x, y]
        · pexact hx
        · pexact hxy
      phave preimage : ∃ w, w ∈ a ∧ (valueAt f w y) ∧
          ∀ u, u ∈ a → (valueAt f u y) → u = w
      · papply onto[y]
        pexact hy
      pcases preimage with ⟨w, _, _, unique⟩
      phave hxw : x = w
      · papply unique[x]
        · pexact hx
        · pexact hxy
      phave hzw : z = w
      · papply unique[z]
        · pexact hz
        · pexact hzy
      psubst hxw
      psymm
      pexact hzw

/-- Every bijection has an inverse bijection. -/
fol_theorem equinumerous_symm : ZF ⊢ ∀ a b, equinumerous(a, b) → equinumerous(b, a) := by
  pintro a b bij
  pcases bij with ⟨f, graph, into, onto⟩
  phave inverse : ∃ g, (functionOn g b) ∧ ∀ y x,
      (valueAt g y x) ↔ (x ∈ a ∧ (valueAt f x y)) ∧ y ∈ b
  · papply (functionGraph_exists (fun y x => x ∈ a ∧ (valueAt f x y)))[b]
    pintro y hy
    phave preimage : ∃ x, x ∈ a ∧ (valueAt f x y) ∧
        ∀ z, z ∈ a → (valueAt f z y) → z = x
    · papply onto[y]
      pexact hy
    pcases preimage with ⟨x, hx, hxy, unique⟩
    pexists x
    pconstructor
    · pconstructor
      · pexact hx
      · pexact hxy
    · pintro z entry
      pcases entry with ⟨hz, hzy⟩
      papply unique[z]
      · pexact hz
      · pexact hzy
  pcases inverse with ⟨g, invGraph, values⟩
  pexists g
  pconstructor
  · pexact invGraph
  · pconstructor
    · pintro y x hy entry
      phave reverse : (x ∈ a ∧ (valueAt f x y)) ∧ y ∈ b
      · papply values[y, x]
        pexact entry
      pcases reverse with ⟨⟨hx, _⟩, _⟩
      pexact hx
    · pintro x hx
      pcases graph with ⟨_, total⟩
      phave entry : ∃ y, (valueAt f x y) ∧ ∀ z, (valueAt f x z) → z = y
      · papply total[x]
        pexact hx
      pcases entry with ⟨y, hxy, unique⟩
      phave hy : y ∈ b
      · papply into[x, y]
        · pexact hx
        · pexact hxy
      pexists y
      pconstructor
      · pexact hy
      · pconstructor
        · papply values[y, x]
          pconstructor
          · pconstructor
            · pexact hx
            · pexact hxy
          · pexact hy
        · pintro z hz hzx
          phave reverse : (x ∈ a ∧ (valueAt f x z)) ∧ z ∈ b
          · papply values[z, x]
            pexact hzx
          pcases reverse with ⟨⟨_, hxz⟩, _⟩
          papply unique[z]
          pexact hxz

/-- The composition of two graphs has the usual values through the intermediate set. -/
fol_theorem functionGraph_comp : ZF ⊢ ∀ a b f g,
    (functionOn f a) → (functionOn g b) →
    (∀ x y, x ∈ a → (valueAt f x y) → y ∈ b) →
    ∃ h, (functionOn h a) ∧ ∀ x z,
      (valueAt h x z) ↔ (∃ y, y ∈ b ∧ (valueAt f x y) ∧ (valueAt g y z)) ∧ x ∈ a := by
  pintro a b f g hf hg into
  papply (functionGraph_exists (fun x z =>
    ∃ y, y ∈ b ∧ (valueAt f x y) ∧ (valueAt g y z)))[a]
  pintro x hx
  pcases hf with ⟨_, tf⟩
  pcases hg with ⟨_, tg⟩
  phave fEntry : ∃ y, (valueAt f x y) ∧ ∀ v, (valueAt f x v) → v = y
  · papply tf[x]
    pexact hx
  pcases fEntry with ⟨y, hxy, fUnique⟩
  phave hy : y ∈ b
  · papply into[x, y]
    · pexact hx
    · pexact hxy
  phave gEntry : ∃ z, (valueAt g y z) ∧ ∀ w, (valueAt g y w) → w = z
  · papply tg[y]
    pexact hy
  pcases gEntry with ⟨z, hyz, gUnique⟩
  pexists z
  pconstructor
  · pexists y
    pconstructor
    · pexact hy
    · pconstructor
      · pexact hxy
      · pexact hyz
  · pintro w hw
    pcases hw with ⟨v, hv, hxv, hvw⟩
    phave same : v = y
    · papply fUnique[v]
      pexact hxv
    papply gUnique[w]
    prw [← same]
    pexact hvw

/-- Injections compose. -/
fol_theorem injectsInto_trans : ZF ⊢ ∀ a b c, injectsInto(a, b) → injectsInto(b, c) →
    injectsInto(a, c) := by
  pintro a b c ab bc
  pcases ab with ⟨f, hf, fInto, fInj⟩
  pcases bc with ⟨g, hg, gInto, gInj⟩
  phave comp : ∃ h, (functionOn h a) ∧ ∀ x z,
      (valueAt h x z) ↔ (∃ y, y ∈ b ∧ (valueAt f x y) ∧ (valueAt g y z)) ∧ x ∈ a
  · papply functionGraph_comp[a, b, f, g]
    · pexact hf
    · pexact hg
    · pexact fInto
  pcases comp with ⟨h, hh, values⟩
  pexists h
  pconstructor
  · pexact hh
  · pconstructor
    · pintro x z hx hxz
      phave entry : (∃ y, y ∈ b ∧ (valueAt f x y) ∧ (valueAt g y z)) ∧ x ∈ a
      · papply values[x, z]
        pexact hxz
      pcases entry with ⟨⟨y, hy, _, hyz⟩, _⟩
      papply gInto[y, z]
      · pexact hy
      · pexact hyz
    · pintro x w z hx hw hxz hwz
      phave xEntry : (∃ y, y ∈ b ∧ (valueAt f x y) ∧ (valueAt g y z)) ∧ x ∈ a
      · papply values[x, z]
        pexact hxz
      phave wEntry : (∃ v, v ∈ b ∧ (valueAt f w v) ∧ (valueAt g v z)) ∧ w ∈ a
      · papply values[w, z]
        pexact hwz
      pcases xEntry with ⟨⟨y, hy, hxy, hyz⟩, _⟩
      pcases wEntry with ⟨⟨v, hv, hwv, hvz⟩, _⟩
      phave same : v = y
      · papply gInj[v, y, z]
        · pexact hv
        · pexact hy
        · pexact hvz
        · pexact hyz
      papply fInj[x, w, y]
      · pexact hx
      · pexact hw
      · pexact hxy
      · prw [← same]
        pexact hwv

/-- Bijections compose. -/
fol_theorem equinumerous_trans : ZF ⊢ ∀ a b c, equinumerous(a, b) → equinumerous(b, c) →
    equinumerous(a, c) := by
  pintro a b c ab bc
  pcases ab with ⟨f, hf, fInto, fOnto⟩
  pcases bc with ⟨g, hg, gInto, gOnto⟩
  phave comp : ∃ h, (functionOn h a) ∧ ∀ x z,
      (valueAt h x z) ↔ (∃ y, y ∈ b ∧ (valueAt f x y) ∧ (valueAt g y z)) ∧ x ∈ a
  · papply functionGraph_comp[a, b, f, g]
    · pexact hf
    · pexact hg
    · pexact fInto
  pcases comp with ⟨h, hh, values⟩
  pexists h
  pconstructor
  · pexact hh
  · pconstructor
    · pintro x z hx hxz
      phave entry : (∃ y, y ∈ b ∧ (valueAt f x y) ∧ (valueAt g y z)) ∧ x ∈ a
      · papply values[x, z]
        pexact hxz
      pcases entry with ⟨⟨y, hy, _, hyz⟩, _⟩
      papply gInto[y, z]
      · pexact hy
      · pexact hyz
    · pintro z hz
      phave gPreimage : ∃ y, y ∈ b ∧ (valueAt g y z) ∧
          ∀ v, v ∈ b → (valueAt g v z) → v = y
      · papply gOnto[z]
        pexact hz
      pcases gPreimage with ⟨y, hy, hyz, gUnique⟩
      phave fPreimage : ∃ x, x ∈ a ∧ (valueAt f x y) ∧
          ∀ w, w ∈ a → (valueAt f w y) → w = x
      · papply fOnto[y]
        pexact hy
      pcases fPreimage with ⟨x, hx, hxy, fUnique⟩
      pexists x
      pconstructor
      · pexact hx
      · pconstructor
        · papply values[x, z]
          pconstructor
          · pexists y
            pconstructor
            · pexact hy
            · pconstructor
              · pexact hxy
              · pexact hyz
          · pexact hx
        · pintro w hw hwz
          phave entry : (∃ v, v ∈ b ∧ (valueAt f w v) ∧ (valueAt g v z)) ∧ w ∈ a
          · papply values[w, z]
            pexact hwz
          pcases entry with ⟨⟨v, hv, hwv, hvz⟩, _⟩
          phave same : v = y
          · papply gUnique[v]
            · pexact hv
            · pexact hvz
          papply fUnique[w]
          · pexact hw
          · prw [← same]
            pexact hwv

/-- A set in bijection with an infinite set is infinite. -/
fol_theorem infinite_of_equinumerous : ZF ⊢ ∀ a b, infinite(a) → equinumerous(a, b) →
    infinite(b) := by
  pintro a b infinite bij finite
  pcases finite with ⟨n, hn, nb⟩
  papply infinite
  pexists n
  pconstructor
  · pexact hn
  · papply equinumerous_trans[n, b, a]
    · pexact nb
    · papply equinumerous_symm[a, b]
      pexact bij

/-- A relation with one preimage in a for each member of b sends each subset of a to a unique
subset of b by membership in those preimages. -/
fol_theorem powerset_match_exists (P : formula of 2) : ZF ⊢ ∀ a b q s, (powerset b q) →
    (∀ y, y ∈ b → ∃ x, x ∈ a ∧ P(x, y) ∧ ∀ z, z ∈ a → P(z, y) → z = x) →
    ∃ t, (t ∈ q ∧ ∀ x y, x ∈ a → y ∈ b → P(x, y) → (x ∈ s ↔ y ∈ t)) ∧
      ∀ u, u ∈ q ∧ (∀ x y, x ∈ a → y ∈ b → P(x, y) → (x ∈ s ↔ y ∈ u)) → u = t := by
  pintro a b q s hq preimage
  pcases (separate (fun d y => ∃ x, x ∈ a ∧ P(x, y) ∧ x ∈ s))[b] with ⟨t, ht⟩
  phave sub : (subset t b)
  · pintro y hy
    phave entry : y ∈ b ∧ ∃ x, x ∈ a ∧ P(x, y) ∧ x ∈ s
    · papply ht[y]
      pexact hy
    pcases entry with ⟨hyb, _⟩
    pexact hyb
  phave membership : ∀ x y, x ∈ a → y ∈ b → P(x, y) → (x ∈ s ↔ y ∈ t)
  · pintro x y hx hy hxy
    pconstructor
    · pintro hxs
      papply ht[y]
      pconstructor
      · pexact hy
      · pexists x
        pconstructor
        · pexact hx
        · pconstructor
          · pexact hxy
          · pexact hxs
    · pintro hyt
      phave entry : y ∈ b ∧ ∃ w, w ∈ a ∧ P(w, y) ∧ w ∈ s
      · papply ht[y]
        pexact hyt
      pcases entry with ⟨_, w, hw, hwy, hws⟩
      phave fiber : ∃ z, z ∈ a ∧ P(z, y) ∧ ∀ v, v ∈ a → P(v, y) → v = z
      · papply preimage[y]
        pexact hy
      pcases fiber with ⟨z, _, _, unique⟩
      phave xz : x = z
      · papply unique[x]
        · pexact hx
        · pexact hxy
      phave wz : w = z
      · papply unique[w]
        · pexact hw
        · pexact hwy
      phave xw : x = w
      · prw [xz, wz]
      psubst xw
      pexact hws
  pexists t
  pconstructor
  · pconstructor
    · papply hq[t]
      pexact sub
    · pexact membership
  · pintro u desc
    pcases desc with ⟨hu, same⟩
    phave usub : (subset u b)
    · papply hq[u]
      pexact hu
    papply ZF.extensionality[u, t]
    pintro y
    pconstructor
    · pintro hy
      phave hyb : y ∈ b
      · papply usub[y]
        pexact hy
      phave has : ∃ x, x ∈ a ∧ P(x, y) ∧ ∀ z, z ∈ a → P(z, y) → z = x
      · papply preimage[y]
        pexact hyb
      pcases has with ⟨x, hx, hxy, _⟩
      phave left : x ∈ s ↔ y ∈ u
      · papply same[x, y]
        · pexact hx
        · pexact hyb
        · pexact hxy
      phave right : x ∈ s ↔ y ∈ t
      · papply membership[x, y]
        · pexact hx
        · pexact hyb
        · pexact hxy
      papply right
      papply left
      pexact hy
    · pintro hy
      phave hyb : y ∈ b
      · papply sub[y]
        pexact hy
      phave has : ∃ x, x ∈ a ∧ P(x, y) ∧ ∀ z, z ∈ a → P(z, y) → z = x
      · papply preimage[y]
        pexact hyb
      pcases has with ⟨x, hx, hxy, _⟩
      phave left : x ∈ s ↔ y ∈ t
      · papply membership[x, y]
        · pexact hx
        · pexact hyb
        · pexact hxy
      phave right : x ∈ s ↔ y ∈ u
      · papply same[x, y]
        · pexact hx
        · pexact hyb
        · pexact hxy
      papply right
      papply left
      pexact hy

/-- The direct images of subsets under a bijection give a bijection of the power sets. -/
fol_theorem equinumerous_powerset : ZF ⊢ ∀ a b p q, equinumerous(a, b) →
    (powerset a p) → (powerset b q) → equinumerous(p, q) := by
  pintro a b p q bij hp hq
  pcases bij with ⟨f, hf, into, onto⟩
  phave image : ∀ s, ∃ t,
      (t ∈ q ∧ ∀ x y, x ∈ a → y ∈ b → (valueAt f x y) → (x ∈ s ↔ y ∈ t)) ∧
      ∀ u, u ∈ q ∧ (∀ x y, x ∈ a → y ∈ b → (valueAt f x y) → (x ∈ s ↔ y ∈ u)) →
        u = t
  · pintro s
    papply (powerset_match_exists (fun x y => (valueAt f x y)))[a, b, q, s]
    · pexact hq
    · pexact onto
  phave preimage : ∀ t, ∃ s,
      (s ∈ p ∧ ∀ y x, y ∈ b → x ∈ a → (valueAt f x y) → (y ∈ t ↔ x ∈ s)) ∧
      ∀ u, u ∈ p ∧ (∀ y x, y ∈ b → x ∈ a → (valueAt f x y) → (y ∈ t ↔ x ∈ u)) →
        u = s
  · pintro t
    papply (powerset_match_exists (fun y x => (valueAt f x y)))[b, a, p, t]
    · pexact hp
    · pintro x hx
      pcases hf with ⟨_, total⟩
      phave entry : ∃ y, (valueAt f x y) ∧ ∀ z, (valueAt f x z) → z = y
      · papply total[x]
        pexact hx
      pcases entry with ⟨y, hxy, funUnique⟩
      pexists y
      pconstructor
      · papply into[x, y]
        · pexact hx
        · pexact hxy
      · pconstructor
        · pexact hxy
        · pintro z hz hxz
          papply funUnique[z]
          pexact hxz
  phave direct : ∃ g, (functionOn g p) ∧ ∀ s t,
      (valueAt g s t) ↔
        (t ∈ q ∧ ∀ x y, x ∈ a → y ∈ b → (valueAt f x y) → (x ∈ s ↔ y ∈ t)) ∧ s ∈ p
  · papply (functionGraph_exists (fun s t =>
      t ∈ q ∧ ∀ x y, x ∈ a → y ∈ b → (valueAt f x y) → (x ∈ s ↔ y ∈ t)))[p]
    pintro s hs
    pexact image[s]
  pcases direct with ⟨g, hg, values⟩
  pexists g
  pconstructor
  · pexact hg
  · pconstructor
    · pintro s t hs hst
      phave entry :
          (t ∈ q ∧ ∀ x y, x ∈ a → y ∈ b → (valueAt f x y) → (x ∈ s ↔ y ∈ t)) ∧ s ∈ p
      · papply values[s, t]
        pexact hst
      pcases entry with ⟨⟨ht, _⟩, _⟩
      pexact ht
    · pintro t ht
      pcases preimage[t] with ⟨s, ⟨hs, correspond⟩, unique⟩
      pexists s
      pconstructor
      · pexact hs
      · pconstructor
        · papply values[s, t]
          pconstructor
          · pconstructor
            · pexact ht
            · pintro x y hx hy hxy
              phave reverse : y ∈ t ↔ x ∈ s
              · papply correspond[y, x]
                · pexact hy
                · pexact hx
                · pexact hxy
              pconstructor
              · pintro hxs
                papply reverse
                pexact hxs
              · pintro hyt
                papply reverse
                pexact hyt
          · pexact hs
        · pintro u hu hut
          phave entry :
              (t ∈ q ∧ ∀ x y, x ∈ a → y ∈ b → (valueAt f x y) → (x ∈ u ↔ y ∈ t)) ∧
                u ∈ p
          · papply values[u, t]
            pexact hut
          pcases entry with ⟨⟨_, forw⟩, _⟩
          papply unique[u]
          pconstructor
          · pexact hu
          · pintro y x hy hx hxy
            phave forward : x ∈ u ↔ y ∈ t
            · papply forw[x, y]
              · pexact hx
              · pexact hy
              · pexact hxy
            pconstructor
            · pintro hyt
              papply forward
              pexact hyt
            · pintro hxu
              papply forward
              pexact hxu

/-- The identity on a subset gives an injection into its ambient set. -/
fol_theorem injectsInto_of_subset : ZF ⊢ ∀ a b, (subset a b) → injectsInto(a, b) := by
  pintro a b sub
  phave idGraph : ∃ f, (functionOn f a) ∧ ∀ x y,
      (valueAt f x y) ↔ y = x ∧ x ∈ a
  · papply (functionGraph_exists (fun x y => y = x))[a]
    pintro x hx
    pexists x
    pconstructor
    · prefl
    · pintro y eq
      pexact eq
  pcases idGraph with ⟨f, graph, values⟩
  pexists f
  pconstructor
  · pexact graph
  · pconstructor
    · pintro x y hx hxy
      phave entry : y = x ∧ x ∈ a
      · papply values[x, y]
        pexact hxy
      pcases entry with ⟨eq, _⟩
      psubst eq
      papply sub[x]
      pexact hx
    · pintro x z y hx hz hxy hzy
      phave first : y = x ∧ x ∈ a
      · papply values[x, y]
        pexact hxy
      phave second : y = z ∧ z ∈ a
      · papply values[z, y]
        pexact hzy
      pcases first with ⟨yx, _⟩
      pcases second with ⟨yz, _⟩
      prw [← yx, ← yz]

/-- A well-orderable set is equinumerous with a cardinal, found by choosing the least
equivalent ordinal. -/
fol_theorem exists_cardinal_equinumerous_of_ordinal : ZF ⊢ ∀ a,
    (∃ i, (ordinal i) ∧ equinumerous(i, a)) →
    ∃ k, cardinal(k) ∧ equinumerous(k, a) := by
  pintro a existsOrdinal
  phave least :
      ∃ k, (ordinal k) ∧ equinumerous(k, a) ∧ ∀ j, j ∈ k → ¬ equinumerous(j, a)
  · papply exists_least_ordinal (fun k => equinumerous(k, a))
    pexact existsOrdinal
  pcases least with ⟨k, ok, ka, minimal⟩
  pexists k
  pconstructor
  · pconstructor
    · pexact ok
    · pintro j hjk jk
      papply minimal[j]
      · pexact hjk
      · papply equinumerous_trans[j, k, a]
        · pexact jk
        · pexact ka
  · pexact ka

/-- Replacement turns a single-valued injective relation on a into an injection to b. -/
fol_theorem injectsInto_of_relation (R : formula of 2) : ZF ⊢ ∀ a b,
    (∀ x, x ∈ a → ∃ y, y ∈ b ∧ R(x, y) ∧ ∀ t, R(x, t) → t = y) →
    (∀ x z y, x ∈ a → z ∈ a → R(x, y) → R(z, y) → x = z) → injectsInto(a, b) := by
  pintro a b total inj
  phave graph : ∃ f, (functionOn f a) ∧ ∀ x y, (valueAt f x y) ↔ R(x, y) ∧ x ∈ a
  · papply (functionGraph_exists R)[a]
    pintro x hx
    phave witness : ∃ y, y ∈ b ∧ R(x, y) ∧ ∀ t, R(x, t) → t = y
    · papply total[x]
      pexact hx
    pcases witness with ⟨y, _, hy, unique⟩
    pexists y
    pconstructor
    · pexact hy
    · pexact unique
  pcases graph with ⟨f, domain, values⟩
  pexists f
  pconstructor
  · pexact domain
  · pconstructor
    · pintro x y hx hv
      phave witness : ∃ t, t ∈ b ∧ R(x, t) ∧ ∀ u, R(x, u) → u = t
      · papply total[x]
        pexact hx
      pcases witness with ⟨t, ht, _, unique⟩
      phave same : y = t
      · papply unique[y]
        papply values[x, y]
        pexact hv
      psubst same
      pexact ht
    · pintro x z y hx hz hxy hzy
      papply inj[x, z, y]
      · pexact hx
      · pexact hz
      · papply values[x, y]
        pexact hxy
      · papply values[z, y]
        pexact hzy

/-- A smaller codomain gives the same injection when it contains every value. -/
fol_theorem injectiveGraph_of_values_mem : ZF ⊢ ∀ f a b d, injectiveGraph(f, a, b) →
    (∀ x y, x ∈ a → (valueAt f x y) → y ∈ d) → injectiveGraph(f, a, d) := by
  pintro f a b d embedding values
  pcases embedding with ⟨graph, _, inj⟩
  pconstructor
  · pexact graph
  · pconstructor
    · pexact values
    · pexact inj

/-- The union of the images of two injections is a common codomain covered by their values. -/
fol_theorem exists_union_of_images : ZF ⊢ ∀ a h p f g, injectiveGraph(f, a, p) →
    injectiveGraph(g, h, p) → ∃ d, (subset d p) ∧ injectiveGraph(f, a, d) ∧
    injectiveGraph(g, h, d) ∧ ∀ y, y ∈ d →
      (∃ x, x ∈ a ∧ (valueAt f x y)) ∨ (∃ v, v ∈ h ∧ (valueAt g v y)) := by
  pintro a h p f g first second
  pcases (separate (fun s y => (∃ x, x ∈ a ∧ (valueAt f x y)) ∨
    (∃ v, v ∈ h ∧ (valueAt g v y))))[p] with ⟨d, members⟩
  phave sub : (subset d p)
  · pintro y hy
    phave entry : y ∈ p ∧ ((∃ x, x ∈ a ∧ (valueAt f x y)) ∨ (∃ v, v ∈ h ∧ (valueAt g v y)))
    · papply members[y]
      pexact hy
    pcases entry with ⟨yp, _⟩
    pexact yp
  pexists d
  pconstructor
  · pexact sub
  · pconstructor
    · papply injectiveGraph_of_values_mem[f, a, p, d]
      · pexact first
      · pintro x y hx xy
        papply members[y]
        pconstructor
        · pcases first with ⟨_, into, _⟩
          papply into[x, y]
          · pexact hx
          · pexact xy
        · pleft
          pexists x
          pconstructor
          · pexact hx
          · pexact xy
    · pconstructor
      · papply injectiveGraph_of_values_mem[g, h, p, d]
        · pexact second
        · pintro v y hv vy
          papply members[y]
          pconstructor
          · pcases second with ⟨_, into, _⟩
            papply into[v, y]
            · pexact hv
            · pexact vy
          · pright
            pexists v
            pconstructor
            · pexact hv
            · pexact vy
      · pintro y hy
        phave entry : y ∈ p ∧ ((∃ x, x ∈ a ∧ (valueAt f x y)) ∨ (∃ v, v ∈ h ∧ (valueAt g v y)))
        · papply members[y]
          pexact hy
        pcases entry with ⟨_, hit⟩
        pexact hit

/-!
## Cantor's theorem and the Cantor–Bernstein theorem
- `ZF.not_equinumerous_powerset` proves by diagonalization that no set is equinumerous with its
  power set.
- `ZF.equinumerous_of_injectsInto` proves the Cantor–Bernstein theorem from mutual injections by
  taking the relational closure of elements lacking preimages under the reverse map.
- `ZF.mem_or_eq_of_cardinal_injectsInto` compares initial ordinals by injection.
-/

/-- A partial single-valued relation on a set omits at least one of its subsets. -/
fol_theorem exists_subset_omitted (R : formula of 2) : ZF ⊢ ∀ a,
    (∀ x u v, x ∈ a → R(x, u) → R(x, v) → u = v) →
    ∃ d, (subset d a) ∧ ∀ x, x ∈ a → ¬ R(x, d) := by
  pintro a unique
  pcases (separate (fun s x => ∃ y, R(x, y) ∧ x ∉ y))[a] with ⟨d, diagonal⟩
  pexists d
  pconstructor
  · pintro x hx
    phave entry : x ∈ a ∧ ∃ y, R(x, y) ∧ x ∉ y
    · papply diagonal[x]
      pexact hx
    pcases entry with ⟨ha, _⟩
    pexact ha
  · pintro x hx found
    phave outside : x ∉ d
    · pintro inside
      phave entry : x ∈ a ∧ ∃ y, R(x, y) ∧ x ∉ y
      · papply diagonal[x]
        pexact inside
      pcases entry with ⟨_, y, hit, missing⟩
      phave eq : y = d
      · papply unique[x, y, d]
        · pexact hx
        · pexact hit
        · pexact found
      papply missing
      prw [eq]
      pexact inside
    papply outside
    papply diagonal[x]
    pconstructor
    · pexact hx
    · pexists d
      pconstructor
      · pexact found
      · pexact outside

/-- The elements outside their own function values form a subset outside the range of f. -/
fol_theorem exists_subset_not_valueAt : ZF ⊢ ∀ a f, (functionOn f a) →
    ∃ d, (subset d a) ∧ ∀ x, x ∈ a → ¬ (valueAt f x d) := by
  pintro a f graph
  papply (exists_subset_omitted (fun x y => (valueAt f x y)))[a]
  pintro x u v hx hu hv
  papply valueAt_unique[f, a, x, u, v]
  · pexact graph
  · pexact hx
  · pexact hu
  · pexact hv

fol_theorem not_equinumerous_powerset : ZF ⊢ ∀ a p,
    (powerset a p) → ¬ equinumerous(a, p) := by
  pintro a p power bijection
  pcases bijection with ⟨f, graph, _, onto⟩
  phave omitted : ∃ d, (subset d a) ∧ ∀ x, x ∈ a → ¬ (valueAt f x d)
  · papply exists_subset_not_valueAt[a, f]
    pexact graph
  pcases omitted with ⟨d, sub, omitted⟩
  phave preimage : ∃ x, x ∈ a ∧ (valueAt f x d) ∧ ∀ z, z ∈ a → (valueAt f z d) → z = x
  · papply onto[d]
    papply power[d]
    pexact sub
  pcases preimage with ⟨x, hx, value, _⟩
  papply omitted[x]
  · pexact hx
  · pexact value

/-- Close the members of a that satisfy S under R within a. Every member of the resulting set
is a seed or follows by one application of R to another member of the set. -/
fol_theorem exists_relation_closure (S : formula of 1) (R : formula of 2) : ZF ⊢ ∀ a,
    ∃ c, (subset c a) ∧ ∀ x, x ∈ a → (x ∈ c ↔ S(x) ∨ ∃ z, z ∈ c ∧ R(z, x)) := by
  pintro a
  pcases (separate (fun d x => ∀ s, (subset s a) →
    (∀ y, y ∈ a → S(y) → y ∈ s) →
    (∀ y z, y ∈ s → z ∈ a → R(y, z) → z ∈ s) → x ∈ s))[a] with ⟨c, hc⟩
  phave subC : (subset c a)
  · pintro x hx
    phave entry : x ∈ a ∧ ∀ s, (subset s a) →
        (∀ y, y ∈ a → S(y) → y ∈ s) →
        (∀ y z, y ∈ s → z ∈ a → R(y, z) → z ∈ s) → x ∈ s
    · papply hc[x]
      pexact hx
    pcases entry with ⟨ha, _⟩
    pexact ha
  phave seedC : ∀ x, x ∈ a → S(x) → x ∈ c
  · pintro x ha seed
    papply hc[x]
    pconstructor
    · pexact ha
    · pintro s subS seedS stepS
      papply seedS[x]
      · pexact ha
      · pexact seed
  phave stepC : ∀ x y, x ∈ c → y ∈ a → R(x, y) → y ∈ c
  · pintro x y hx hy hxy
    phave entry : x ∈ a ∧ ∀ s, (subset s a) →
        (∀ u, u ∈ a → S(u) → u ∈ s) →
        (∀ u v, u ∈ s → v ∈ a → R(u, v) → v ∈ s) → x ∈ s
    · papply hc[x]
      pexact hx
    pcases entry with ⟨_, all⟩
    papply hc[y]
    pconstructor
    · pexact hy
    · pintro s subS seedS stepS
      papply stepS[x, y]
      · papply all[s]
        · pexact subS
        · pexact seedS
        · pexact stepS
      · pexact hy
      · pexact hxy
  pcases (separate (fun d x => S(x) ∨ ∃ z, z ∈ c ∧ R(z, x)))[a] with ⟨e, he⟩
  phave subE : (subset e a)
  · pintro x hx
    phave entry : x ∈ a ∧ (S(x) ∨ ∃ z, z ∈ c ∧ R(z, x))
    · papply he[x]
      pexact hx
    pcases entry with ⟨ha, _⟩
    pexact ha
  phave seedE : ∀ x, x ∈ a → S(x) → x ∈ e
  · pintro x ha root
    papply he[x]
    pconstructor
    · pexact ha
    · pleft
      pexact root
  phave intoC : ∀ x, x ∈ a → (S(x) ∨ ∃ z, z ∈ c ∧ R(z, x)) → x ∈ c
  · pintro x ha split
    pcases split with seed | step
    · papply seedC[x]
      · pexact ha
      · pexact seed
    · pcases step with ⟨z, hz, hzx⟩
      papply stepC[z, x]
      · pexact hz
      · pexact ha
      · pexact hzx
  phave stepE : ∀ x y, x ∈ e → y ∈ a → R(x, y) → y ∈ e
  · pintro x y hx hy hxy
    phave entry : x ∈ a ∧ (S(x) ∨ ∃ z, z ∈ c ∧ R(z, x))
    · papply he[x]
      pexact hx
    pcases entry with ⟨ha, split⟩
    papply he[y]
    pconstructor
    · pexact hy
    · pright
      pexists x
      pconstructor
      · papply intoC[x]
        · pexact ha
        · pexact split
      · pexact hxy
  pexists c
  pconstructor
  · pexact subC
  · pintro x ha
    pconstructor
    · pintro hx
      phave entry : x ∈ a ∧ ∀ s, (subset s a) →
          (∀ y, y ∈ a → S(y) → y ∈ s) →
          (∀ y z, y ∈ s → z ∈ a → R(y, z) → z ∈ s) → x ∈ s
      · papply hc[x]
        pexact hx
      pcases entry with ⟨_, all⟩
      phave eEntry : x ∈ a ∧ (S(x) ∨ ∃ z, z ∈ c ∧ R(z, x))
      · papply he[x]
        papply all[e]
        · pexact subE
        · pexact seedE
        · pexact stepE
      pcases eEntry with ⟨_, split⟩
      pexact split
    · papply intoC[x]
      pexact ha

/-- Injections in both directions yield a bijection. On the closure of the points outside the
range of g under g ∘ f, use f. On the rest of a, use the inverse of g. -/
fol_theorem equinumerous_of_injectsInto : ZF ⊢ ∀ a b,
    injectsInto(a, b) → injectsInto(b, a) → equinumerous(a, b) := by
  pintro a b ab ba
  pcases ab with ⟨f, hf, fInto, fInj⟩
  pcases ba with ⟨g, hg, gInto, gInj⟩
  phave closure : ∃ c, (subset c a) ∧ ∀ x, x ∈ a →
      (x ∈ c ↔ (¬ ∃ y, y ∈ b ∧ (valueAt g y x)) ∨
        ∃ z, z ∈ c ∧ ∃ y, y ∈ b ∧ (valueAt f z y) ∧ (valueAt g y x))
  · pexact (exists_relation_closure
      (fun x => ¬ ∃ y, y ∈ b ∧ (valueAt g y x))
      (fun z x => ∃ y, y ∈ b ∧ (valueAt f z y) ∧ (valueAt g y x)))[a]
  pcases closure with ⟨c, sub, closed⟩
  phave step : ∀ x y z, x ∈ c → y ∈ b → (valueAt f x y) → (valueAt g y z) → z ∈ c
  · pintro x y z hx hy hxy hyz
    papply closed[z]
    · papply gInto[y, z]
      · pexact hy
      · pexact hyz
    · pright
      pexists x
      pconstructor
      · pexact hx
      · pexists y
        pconstructor
        · pexact hy
        · pconstructor
          · pexact hxy
          · pexact hyz
  phave graph : ∃ h, (functionOn h a) ∧ ∀ x y,
      (valueAt h x y) ↔
        (y ∈ b ∧ (x ∈ c ∧ (valueAt f x y) ∨ x ∉ c ∧ (valueAt g y x))) ∧ x ∈ a
  · papply (functionGraph_exists (fun x y =>
      y ∈ b ∧ (x ∈ c ∧ (valueAt f x y) ∨ x ∉ c ∧ (valueAt g y x))))[a]
    pintro x hx
    phave cases : x ∈ c ∨ x ∉ c
    · pcontradiction
      pintro neither
      papply neither
      pright
      pintro hc
      papply neither
      pleft
      pexact hc
    pcases cases with inside | outside
    · pcases hf with ⟨_, fTotal⟩
      phave entry : ∃ y, (valueAt f x y) ∧ ∀ z, (valueAt f x z) → z = y
      · papply fTotal[x]
        pexact hx
      pcases entry with ⟨y, hxy, unique⟩
      pexists y
      pconstructor
      · pconstructor
        · papply fInto[x, y]
          · pexact hx
          · pexact hxy
        · pleft
          pconstructor
          · pexact inside
          · pexact hxy
      · pintro z hz
        pcases hz with ⟨_, branch⟩
        pcases branch with fBranch | gBranch
        · pcases fBranch with ⟨_, hxz⟩
          papply unique[z]
          pexact hxz
        · pcases gBranch with ⟨notIn, _⟩
          pexfalso
          papply notIn
          pexact inside
    · phave previous : ∃ y, y ∈ b ∧ (valueAt g y x)
      · pcontradiction
        pintro root
        papply outside
        papply closed[x]
        · pexact hx
        · pleft
          pexact root
      pcases previous with ⟨y, hy, hyx⟩
      pexists y
      pconstructor
      · pconstructor
        · pexact hy
        · pright
          pconstructor
          · pexact outside
          · pexact hyx
      · pintro z hz
        pcases hz with ⟨hzb, branch⟩
        pcases branch with fBranch | gBranch
        · pcases fBranch with ⟨inC, _⟩
          pexfalso
          papply outside
          pexact inC
        · pcases gBranch with ⟨_, hzx⟩
          papply gInj[z, y, x]
          · pexact hzb
          · pexact hy
          · pexact hzx
          · pexact hyx
  pcases graph with ⟨h, hh, values⟩
  pexists h
  pconstructor
  · pexact hh
  · pconstructor
    · pintro x y hx hxy
      phave entry :
          (y ∈ b ∧ (x ∈ c ∧ (valueAt f x y) ∨ x ∉ c ∧ (valueAt g y x))) ∧ x ∈ a
      · papply values[x, y]
        pexact hxy
      pcases entry with ⟨⟨hy, _⟩, _⟩
      pexact hy
    · pintro y hy
      phave cases : (∃ x, x ∈ c ∧ (valueAt f x y)) ∨ ¬ ∃ x, x ∈ c ∧ (valueAt f x y)
      · pcontradiction
        pintro neither
        papply neither
        pright
        pintro image
        papply neither
        pleft
        pexact image
      pcases cases with image | omitted
      · pcases image with ⟨x, hx, hxy⟩
        phave ha : x ∈ a
        · papply sub[x]
          pexact hx
        pexists x
        pconstructor
        · pexact ha
        · pconstructor
          · papply values[x, y]
            pconstructor
            · pconstructor
              · pexact hy
              · pleft
                pconstructor
                · pexact hx
                · pexact hxy
            · pexact ha
          · pintro z hz hzy
            phave entry :
                (y ∈ b ∧ (z ∈ c ∧ (valueAt f z y) ∨ z ∉ c ∧ (valueAt g y z))) ∧ z ∈ a
            · papply values[z, y]
              pexact hzy
            pcases entry with ⟨⟨_, branch⟩, _⟩
            pcases branch with fBranch | gBranch
            · pcases fBranch with ⟨_, hfzy⟩
              papply fInj[z, x, y]
              · pexact hz
              · pexact ha
              · pexact hfzy
              · pexact hxy
            · pcases gBranch with ⟨outside, hgyz⟩
              pexfalso
              papply outside
              papply step[x, y, z]
              · pexact hx
              · pexact hy
              · pexact hxy
              · pexact hgyz
      · pcases hg with ⟨_, gTotal⟩
        phave entry : ∃ x, (valueAt g y x) ∧ ∀ z, (valueAt g y z) → z = x
        · papply gTotal[y]
          pexact hy
        pcases entry with ⟨x, hyx, unique⟩
        phave ha : x ∈ a
        · papply gInto[y, x]
          · pexact hy
          · pexact hyx
        phave outside : x ∉ c
        · pintro hc
          phave origins : (¬ ∃ v, v ∈ b ∧ (valueAt g v x)) ∨
              ∃ z, z ∈ c ∧ ∃ v, v ∈ b ∧ (valueAt f z v) ∧ (valueAt g v x)
          · papply closed[x]
            · pexact ha
            · pexact hc
          pcases origins with root | previous
          · papply root
            pexists y
            pconstructor
            · pexact hy
            · pexact hyx
          · pcases previous with ⟨z, hz, v, hv, hzv, hvx⟩
            phave eq : y = v
            · papply gInj[y, v, x]
              · pexact hy
              · pexact hv
              · pexact hyx
              · pexact hvx
            papply omitted
            pexists z
            pconstructor
            · pexact hz
            · psubst eq
              pexact hzv
        pexists x
        pconstructor
        · pexact ha
        · pconstructor
          · papply values[x, y]
            pconstructor
            · pconstructor
              · pexact hy
              · pright
                pconstructor
                · pexact outside
                · pexact hyx
            · pexact ha
          · pintro z hz hzy
            phave entry :
                (y ∈ b ∧ (z ∈ c ∧ (valueAt f z y) ∨ z ∉ c ∧ (valueAt g y z))) ∧ z ∈ a
            · papply values[z, y]
              pexact hzy
            pcases entry with ⟨⟨_, branch⟩, _⟩
            pcases branch with fBranch | gBranch
            · pcases fBranch with ⟨hzc, hfzy⟩
              pexfalso
              papply omitted
              pexists z
              pconstructor
              · pexact hzc
              · pexact hfzy
            · pcases gBranch with ⟨_, hgyz⟩
              papply unique[z]
              pexact hgyz

/-- An injection between two initial ordinals puts the source at or below the target. -/
fol_theorem mem_or_eq_of_cardinal_injectsInto : ZF ⊢ ∀ a b,
    cardinal(a) → cardinal(b) → injectsInto(a, b) → a ∈ b ∨ a = b := by
  pintro a b ca cb ab
  pcases ca with ⟨oa, minA⟩
  pcases cb with ⟨ob, _⟩
  phave compare : a ∈ b ∨ a = b ∨ b ∈ a
  · papply ordinal_trichotomy[a, b]
    · pexact oa
    · pexact ob
  pcases compare with lt | eq | gt
  · pleft
    pexact lt
  · pright
    pexact eq
  · pexfalso
    papply minA[b]
    · pexact gt
    · papply equinumerous_of_injectsInto[b, a]
      · papply injectsInto_of_subset[b, a]
        pintro x hx
        papply mem_of_mem_of_ordinal[a, b, x]
        · pexact oa
        · pexact gt
        · pexact hx
      · pexact ab

fol_theorem equinumerous_refl : ZF ⊢ ∀ a, equinumerous(a, a) := by
  pintro a
  phave self : injectsInto(a, a)
  · papply injectsInto_of_subset[a, a]
    pintro x hx
    pexact hx
  papply equinumerous_of_injectsInto[a, a]
  · pexact self
  · pexact self

fol_theorem not_finiteOrdinal_of_infinite : ZF ⊢ ∀ a, infinite(a) → ¬ (finiteOrdinal a) := by
  pintro a inf finite
  papply inf
  pexists a
  pconstructor
  · pexact finite
  · pexact equinumerous_refl[a]

/-- An ordinal strictly below an initial ordinal cannot contain an injection of it. -/
fol_theorem not_injectsInto_of_mem_cardinal : ZF ⊢ ∀ j k,
    cardinal(k) → j ∈ k → ¬ injectsInto(k, j) := by
  pintro j k ck below contrary
  pcases ck with ⟨ok, initial⟩
  papply initial[j]
  · pexact below
  · papply equinumerous_of_injectsInto[j, k]
    · papply injectsInto_of_subset[j, k]
      pintro x hx
      papply mem_of_mem_of_ordinal[k, j, x]
      · pexact ok
      · pexact below
      · pexact hx
    · pexact contrary

/-!
## Successor cardinals
- `ZF.injectsInto_powerset` embeds every set into its power set via singletons.
- `ZF.exists_successorCardinal` constructs the successor cardinal `k⁺` from initial-ordinal
  representatives of the power set.
- `ZF.equinumerous_powerset_of_successorCardinal` equates a power set bounded by `k⁺` with `k⁺`.
- `ZF.ordinal_mem_of_injectsInto_cardinal` places an ordinal strictly below `k⁺` whenever it
  injects into `k`.
-/

/-- Sending each element to its singleton gives an injection into the power set. -/
fol_theorem injectsInto_powerset : ZF ⊢ ∀ a p, (powerset a p) → injectsInto(a, p) := by
  pintro a p hp
  phave singletons : ∃ f, (functionOn f a) ∧ ∀ x s,
      (valueAt f x s) ↔ (unorderedPair x x s) ∧ x ∈ a
  · papply (functionGraph_exists (fun x s => (unorderedPair x x s)))[a]
    pintro x hx
    pcases unorderedPair_exists[x, x] with ⟨s, hs⟩
    pexists s
    pconstructor
    · pexact hs
    · pintro t ht
      papply unorderedPair_unique[x, x, t, s]
      · pexact ht
      · pexact hs
  pcases singletons with ⟨f, hf, values⟩
  pexists f
  pconstructor
  · pexact hf
  · pconstructor
    · pintro x s hx hxs
      phave entry : (unorderedPair x x s) ∧ x ∈ a
      · papply values[x, s]
        pexact hxs
      pcases entry with ⟨singleton, _⟩
      papply hp[s]
      pintro z hz
      phave eq : z = x
      · papply unorderedPair_self_mem[x, s, z]
        · pexact singleton
        · pexact hz
      psubst eq
      pexact hx
    · pintro x y s hx hy hxs hys
      phave sx : (unorderedPair x x s) ∧ x ∈ a
      · papply values[x, s]
        pexact hxs
      phave sy : (unorderedPair y y s) ∧ y ∈ a
      · papply values[y, s]
        pexact hys
      pcases sx with ⟨px, _⟩
      pcases sy with ⟨py, _⟩
      papply unorderedPair_self_mem[y, s, x]
      · pexact py
      · papply unorderedPair_mem_left[x, x, s]
        pexact px

/-- If all sets have cardinal representatives, every cardinal has a successor cardinal.
Cantor's theorem supplies a larger cardinal by taking the representative of the power set. -/
fol_theorem exists_successorCardinal : ZF ⊢
    ∀ k, (∀ a, ∃ j, cardinal(j) ∧ equinumerous(j, a)) →
      cardinal(k) → ∃ s, successorCardinal(k, s) := by
  pintro k representatives card
  pcases ZF.powerSet[k] with ⟨p, power⟩
  pcases representatives[p] with ⟨t, ct, tp⟩
  phave pt : equinumerous(p, t)
  · papply equinumerous_symm[t, p]
    pexact tp
  phave kt : injectsInto(k, t)
  · papply injectsInto_trans[k, p, t]
    · papply injectsInto_powerset[k, p]
      pexact power
    · papply injectsInto_of_equinumerous[p, t]
      pexact pt
  phave order : k ∈ t ∨ k = t
  · papply mem_or_eq_of_cardinal_injectsInto[k, t]
    · pexact card
    · pexact ct
    · pexact kt
  phave larger : ∃ s, (ordinal s) ∧ cardinal(s) ∧ k ∈ s
  · pcases order with lt | eq
    · pexists t
      pconstructor
      · pcases ct with ⟨ot, _⟩
        pexact ot
      · pconstructor
        · pexact ct
        · pexact lt
    · pexfalso
      papply not_equinumerous_powerset[k, p]
      · pexact power
      · psubst eq
        pexact tp
  phave least : ∃ s, (ordinal s) ∧ (cardinal(s) ∧ k ∈ s) ∧
      ∀ j, j ∈ s → ¬ (cardinal(j) ∧ k ∈ j)
  · papply exists_least_ordinal (fun s => cardinal(s) ∧ k ∈ s)
    pexact larger
  pcases least with ⟨s, _, ⟨cs, ks⟩, noMiddle⟩
  pexists s
  pconstructor
  · pexact card
  · pconstructor
    · pexact cs
    · pconstructor
      · pexact ks
      · pintro j js kj cj
        papply noMiddle[j]
        · pexact js
        · pconstructor
          · pexact cj
          · pexact kj

/-- Between a cardinal and its successor, every cardinal equals an endpoint. -/
fol_theorem eq_or_eq_of_successorCardinal : ZF ⊢ ∀ k j s, successorCardinal(k, s) →
    cardinal(j) → injectsInto(k, j) → injectsInto(j, s) → k = j ∨ j = s := by
  pintro k j s next cj kj js
  pcases next with ⟨ck, cs, _, noMiddle⟩
  phave low : k ∈ j ∨ k = j
  · papply mem_or_eq_of_cardinal_injectsInto[k, j]
    · pexact ck
    · pexact cj
    · pexact kj
  phave high : j ∈ s ∨ j = s
  · papply mem_or_eq_of_cardinal_injectsInto[j, s]
    · pexact cj
    · pexact cs
    · pexact js
  pcases low with lt | eq
  · pcases high with mid | eq
    · pexfalso
      papply noMiddle[j]
      · pexact mid
      · pexact lt
      · pexact cj
    · pright
      pexact eq
  · pleft
    pexact eq

/-- If the power set of k embeds into the successor of k, it has exactly that size. -/
fol_theorem equinumerous_powerset_of_successorCardinal : ZF ⊢
    ∀ k s p, (∀ a, ∃ j, cardinal(j) ∧ equinumerous(j, a)) →
      successorCardinal(k, s) → (powerset k p) → injectsInto(p, s) → equinumerous(s, p) := by
  pintro k s p representatives next power ps
  pcases representatives[p] with ⟨j, card, jp⟩
  phave kj : injectsInto(k, j)
  · papply injectsInto_trans[k, p, j]
    · papply injectsInto_powerset[k, p]
      pexact power
    · papply injectsInto_of_equinumerous[p, j]
      papply equinumerous_symm[j, p]
      pexact jp
  phave js : injectsInto(j, s)
  · papply injectsInto_trans[j, p, s]
    · papply injectsInto_of_equinumerous[j, p]
      pexact jp
    · pexact ps
  phave endpoints : k = j ∨ j = s
  · papply eq_or_eq_of_successorCardinal[k, j, s]
    · pexact next
    · pexact card
    · pexact kj
    · pexact js
  pcases endpoints with small | large
  · pexfalso
    papply not_equinumerous_powerset[k, p]
    · pexact power
    · psubst small
      pexact jp
  · prw [← large]
    pexact jp

/-- An ordinal which injects into a smaller cardinal lies below the larger cardinal. -/
fol_theorem ordinal_mem_of_injectsInto_cardinal : ZF ⊢ ∀ i k s,
    (ordinal i) → cardinal(k) → cardinal(s) → k ∈ s → injectsInto(i, k) → i ∈ s := by
  pintro i k s oi ck cs ks ik
  phave os : (ordinal s)
  · pcases cs with ⟨o, _⟩
    pexact o
  phave cmp : i ∈ s ∨ i = s ∨ s ∈ i
  · papply ordinal_trichotomy[i, s]
    · pexact oi
    · pexact os
  pcases cmp with lt | eqOrGt
  · pexact lt
  · phave sk : injectsInto(s, k)
    · pcases eqOrGt with eq | gt
      · prw [← eq]
        pexact ik
      · papply injectsInto_trans[s, i, k]
        · papply injectsInto_of_subset[s, i]
          pintro x hx
          papply mem_of_mem_of_ordinal[i, s, x]
          · pexact oi
          · pexact gt
          · pexact hx
        · pexact ik
    phave bad : s ∈ k ∨ s = k
    · papply mem_or_eq_of_cardinal_injectsInto[s, k]
      · pexact cs
      · pexact ck
      · pexact sk
    pcases bad with cycle | same
    · pexfalso
      papply not_mem_self[s]
      papply mem_of_mem_of_ordinal[s, k, s]
      · pexact os
      · pexact ks
      · pexact cycle
    · pexfalso
      papply not_mem_self[s]
      prw [← same] at ks
      pexact ks

end ZF

end FOL

end
