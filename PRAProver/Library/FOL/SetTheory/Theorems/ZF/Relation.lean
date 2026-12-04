module

public import PRAProver.Library.FOL.SetTheory.Defs.Cardinal
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Function

/-!
# Relations and their ordinal order types

- `exists_subrelation` collects the pairs in a Cartesian product satisfying a given formula.
- `ordinalOrder_unique` shows that a relation has at most one ordinal order type.
- `exists_ordinalOrder_of_injectsInto` transports the order of an ordinal onto its image
  under an injection.
-/

pra

namespace FOL

namespace SetTheory

/-- The values of `f` enumerate `C` in order along `d`. At each index the earlier values
are exactly the predecessors under `R` of the value at that index. -/
fol_def ordinalEnumeration over SetTheory (C : formula of 1) (R : formula of 2) :
    formula of 2 := fun d f =>
  (functionOn f d) ∧ (∀ x, C(x) ↔ ∃ i, i ∈ d ∧ (valueAt f i x)) ∧
    ∀ i x, i ∈ d → (valueAt f i x) → ∀ t, R(t, x) ↔ ∃ j, j ∈ i ∧ (valueAt f j t)

/-- The reflexive pairs in `r` specify the domain, so the relation records isolated points. -/
fol_def ordinalOrder over SetTheory : formula of 2 := fun r d =>
  (ordinal d) ∧ ∃ f, (ordinalEnumeration (fun x => (valueAt r x x))
    (fun x y => (valueAt r x y) ∧ ¬ x = y))(d, f)

end SetTheory

namespace ZF

open SetTheory

fol_theorem exists_subrelation (R : formula of 2) : ZF ⊢ ∀ a b c, cartesianProduct(a, b, c) →
    ∃ r, (subset r c) ∧ ∀ x y, (valueAt r x y) ↔ x ∈ a ∧ y ∈ b ∧ R(x, y) := by
  pintro a b c product
  pcases (separate (fun d p => ∃ x y, (orderedPair x y p) ∧ R(x, y)))[c] with ⟨r, members⟩
  pexists r
  pconstructor
  · pintro p hp
    phave entry : p ∈ c ∧ ∃ x y, (orderedPair x y p) ∧ R(x, y)
    · papply members[p]
      pexact hp
    pcases entry with ⟨inside, _⟩
    pexact inside
  · pintro x y
    pconstructor
    · pintro value
      pcases value with ⟨p, hp, pair⟩
      phave entry : p ∈ c ∧ ∃ u v, (orderedPair u v p) ∧ R(u, v)
      · papply members[p]
        pexact hp
      pcases entry with ⟨inside, u, v, other, rel⟩
      phave eq : x = u ∧ y = v
      · papply orderedPair_inj[x, y, u, v, p]
        · pexact pair
        · pexact other
      pcases eq with ⟨ex, ey⟩
      phave coords : ∃ s t, s ∈ a ∧ t ∈ b ∧ (orderedPair s t p)
      · papply product[p]
        pexact inside
      pcases coords with ⟨s, t, sa, tb, st⟩
      phave coordsEq : x = s ∧ y = t
      · papply orderedPair_inj[x, y, s, t, p]
        · pexact pair
        · pexact st
      pcases coordsEq with ⟨xs, yt⟩
      pconstructor
      · prw [xs]
        pexact sa
      · pconstructor
        · prw [yt]
          pexact tb
        · psubst ex
          psubst ey
          pexact rel
    · pintro entry
      pcases entry with ⟨hx, hy, rel⟩
      pcases orderedPair_exists[x, y] with ⟨p, pair⟩
      pexists p
      pconstructor
      · papply members[p]
        pconstructor
        · papply product[p]
          pexists x
          pexists y
          pconstructor
          · pexact hx
          · pconstructor
            · pexact hy
            · pexact pair
        · pexists x
          pexists y
          pconstructor
          · pexact pair
          · pexact rel
      · pexact pair

/-! ## Uniqueness and construction of ordinal order types -/

/-- An element has the same index in any two ordinal enumerations of the same order. -/
fol_theorem ordinalEnumeration_index_unique (C : formula of 1) (R : formula of 2) :
    ZF ⊢ ∀ d e f g, (ordinal d) → (ordinal e) → (ordinalEnumeration C R)(d, f) →
      (ordinalEnumeration C R)(e, g) → ∀ i, i ∈ d → ∀ j x, j ∈ e →
      (valueAt f i x) → (valueAt g j x) → i = j := by
  pintro d e f g od oe first second
  pcases first with ⟨domF, _, predF⟩
  pcases second with ⟨domG, _, predG⟩
  pcases domF with ⟨_, totalF⟩
  pcases domG with ⟨_, totalG⟩
  papply (ordinal_induction (fun i => ∀ j x, j ∈ e →
    (valueAt f i x) → (valueAt g j x) → i = j))[d]
  · pexact od
  · pintro i hi ih j x hj fx gx
    papply ZF.extensionality[i, j]
    pintro k
    pconstructor
    · pintro ki
      phave kd : k ∈ d
      · papply mem_of_mem_of_ordinal[d, i, k]
        · pexact od
        · pexact hi
        · pexact ki
      phave value : ∃ t, (valueAt f k t) ∧ ∀ v, (valueAt f k v) → v = t
      · papply totalF[k]
        pexact kd
      pcases value with ⟨t, kt, _⟩
      phave left : ∀ u, R(u, x) ↔ ∃ l, l ∈ i ∧ (valueAt f l u)
      · papply predF[i, x]
        · pexact hi
        · pexact fx
      phave right : ∀ u, R(u, x) ↔ ∃ l, l ∈ j ∧ (valueAt g l u)
      · papply predG[j, x]
        · pexact hj
        · pexact gx
      phave before : R(t, x)
      · papply left[t]
        pexists k
        pconstructor
        · pexact ki
        · pexact kt
      phave matchG : ∃ l, l ∈ j ∧ (valueAt g l t)
      · papply right[t]
        pexact before
      pcases matchG with ⟨l, lj, lt⟩
      phave step : ∀ v z, v ∈ e → (valueAt f k z) → (valueAt g v z) → k = v
      · papply ih[k]
        pexact ki
      phave eq : k = l
      · papply step[l, t]
        · papply mem_of_mem_of_ordinal[e, j, l]
          · pexact oe
          · pexact hj
          · pexact lj
        · pexact kt
        · pexact lt
      prw [eq]
      pexact lj
    · pintro kj
      phave ke : k ∈ e
      · papply mem_of_mem_of_ordinal[e, j, k]
        · pexact oe
        · pexact hj
        · pexact kj
      phave value : ∃ t, (valueAt g k t) ∧ ∀ v, (valueAt g k v) → v = t
      · papply totalG[k]
        pexact ke
      pcases value with ⟨t, kt, _⟩
      phave left : ∀ u, R(u, x) ↔ ∃ l, l ∈ i ∧ (valueAt f l u)
      · papply predF[i, x]
        · pexact hi
        · pexact fx
      phave right : ∀ u, R(u, x) ↔ ∃ l, l ∈ j ∧ (valueAt g l u)
      · papply predG[j, x]
        · pexact hj
        · pexact gx
      phave before : R(t, x)
      · papply right[t]
        pexists k
        pconstructor
        · pexact kj
        · pexact kt
      phave matchF : ∃ l, l ∈ i ∧ (valueAt f l t)
      · papply left[t]
        pexact before
      pcases matchF with ⟨l, li, lt⟩
      phave step : ∀ v z, v ∈ e → (valueAt f l z) → (valueAt g v z) → l = v
      · papply ih[l]
        pexact li
      phave eq : l = k
      · papply step[k, t]
        · pexact ke
        · pexact lt
        · pexact kt
      prw [← eq]
      pexact li

fol_theorem ordinalEnumeration_unique (C : formula of 1) (R : formula of 2) :
    ZF ⊢ ∀ d e f g, (ordinal d) → (ordinal e) → (ordinalEnumeration C R)(d, f) →
      (ordinalEnumeration C R)(e, g) → d = e := by
  pintro d e f g od oe first second
  phave agree : ∀ i, i ∈ d → ∀ j x, j ∈ e → (valueAt f i x) → (valueAt g j x) → i = j
  · papply (ordinalEnumeration_index_unique C R)[d, e, f, g]
    · pexact od
    · pexact oe
    · pexact first
    · pexact second
  pcases first with ⟨domF, rangeF, _⟩
  pcases second with ⟨domG, rangeG, _⟩
  pcases domF with ⟨_, totalF⟩
  pcases domG with ⟨_, totalG⟩
  papply ZF.extensionality[d, e]
  pintro i
  pconstructor
  · pintro hi
    phave value : ∃ x, (valueAt f i x) ∧ ∀ v, (valueAt f i v) → v = x
    · papply totalF[i]
      pexact hi
    pcases value with ⟨x, fx, _⟩
    phave cx : C(x)
    · papply rangeF[x]
      pexists i
      pconstructor
      · pexact hi
      · pexact fx
    phave index : ∃ j, j ∈ e ∧ (valueAt g j x)
    · papply rangeG[x]
      pexact cx
    pcases index with ⟨j, hj, gx⟩
    phave atI : ∀ k t, k ∈ e → (valueAt f i t) → (valueAt g k t) → i = k
    · papply agree[i]
      pexact hi
    phave eq : i = j
    · papply atI[j, x]
      · pexact hj
      · pexact fx
      · pexact gx
    prw [eq]
    pexact hj
  · pintro hi
    phave value : ∃ x, (valueAt g i x) ∧ ∀ v, (valueAt g i v) → v = x
    · papply totalG[i]
      pexact hi
    pcases value with ⟨x, gx, _⟩
    phave cx : C(x)
    · papply rangeG[x]
      pexists i
      pconstructor
      · pexact hi
      · pexact gx
    phave index : ∃ j, j ∈ d ∧ (valueAt f j x)
    · papply rangeF[x]
      pexact cx
    pcases index with ⟨j, hj, fx⟩
    phave atJ : ∀ k t, k ∈ e → (valueAt f j t) → (valueAt g k t) → j = k
    · papply agree[j]
      pexact hj
    phave eq : j = i
    · papply atJ[i, x]
      · pexact hi
      · pexact fx
      · pexact gx
    prw [← eq]
    pexact hj

fol_theorem ordinalOrder_unique : ZF ⊢ ∀ r d e, ordinalOrder(r, d) → ordinalOrder(r, e) →
    d = e := by
  pintro r d e first second
  pcases first with ⟨od, f, enumF⟩
  pcases second with ⟨oe, g, enumG⟩
  papply (ordinalEnumeration_unique (fun x => (valueAt r x x))
    (fun x y => (valueAt r x y) ∧ ¬ x = y))[d, e, f, g]
  · pexact od
  · pexact oe
  · pexact enumF
  · pexact enumG

/-- Transport ordinal comparison along a given injection. -/
fol_theorem exists_ordinalOrder_of_injectsInto : ZF ⊢ ∀ d a c, (ordinal d) →
    cartesianProduct(a, a, c) → injectsInto(d, a) → ∃ r, (subset r c) ∧ ordinalOrder(r, d) := by
  pintro d a c od product embedding
  pcases embedding with ⟨f, graph, into, inj⟩
  phave order : ∃ r, (subset r c) ∧ ∀ x y, (valueAt r x y) ↔ x ∈ a ∧ y ∈ a ∧
      ∃ i j, i ∈ d ∧ j ∈ d ∧ (valueAt f i x) ∧ (valueAt f j y) ∧ (i ∈ j ∨ i = j)
  · papply (exists_subrelation (fun x y => ∃ i j, i ∈ d ∧ j ∈ d ∧
      (valueAt f i x) ∧ (valueAt f j y) ∧ (i ∈ j ∨ i = j)))[a, a, c]
    pexact product
  pcases order with ⟨r, bounded, edges⟩
  phave edge : ∀ i j x y, i ∈ d → j ∈ d → (valueAt f i x) →
      (valueAt f j y) → (i ∈ j ∨ i = j) → (valueAt r x y)
  · pintro i j x y hi hj fx fy le
    papply edges[x, y]
    pconstructor
    · papply into[i, x]
      · pexact hi
      · pexact fx
    · pconstructor
      · papply into[j, y]
        · pexact hj
        · pexact fy
      · pexists i
        pexists j
        pconstructor
        · pexact hi
        · pconstructor
          · pexact hj
          · pconstructor
            · pexact fx
            · pconstructor
              · pexact fy
              · pexact le
  pexists r
  pconstructor
  · pexact bounded
  · pconstructor
    · pexact od
    · pexists f
      pconstructor
      · pexact graph
      · pconstructor
        · pintro x
          pconstructor
          · pintro loop
            phave entry : x ∈ a ∧ x ∈ a ∧ ∃ i j, i ∈ d ∧ j ∈ d ∧
                (valueAt f i x) ∧ (valueAt f j x) ∧ (i ∈ j ∨ i = j)
            · papply edges[x, x]
              pexact loop
            pcases entry with ⟨_, _, i, j, hi, _, fx, _⟩
            pexists i
            pconstructor
            · pexact hi
            · pexact fx
          · pintro hit
            pcases hit with ⟨i, hi, fx⟩
            papply edge[i, i, x, x]
            · pexact hi
            · pexact hi
            · pexact fx
            · pexact fx
            · pright
              prefl
        · pintro i x hi fx t
          pconstructor
          · pintro before
            pcases before with ⟨related, ne⟩
            phave entry : t ∈ a ∧ x ∈ a ∧ ∃ j k, j ∈ d ∧ k ∈ d ∧
                (valueAt f j t) ∧ (valueAt f k x) ∧ (j ∈ k ∨ j = k)
            · papply edges[t, x]
              pexact related
            pcases entry with ⟨_, _, j, k, hj, hk, ft, fk, le⟩
            phave eq : k = i
            · papply inj[k, i, x]
              · pexact hk
              · pexact hi
              · pexact fk
              · pexact fx
            pexists j
            pconstructor
            · pcases le with lt | same
              · prw [← eq]
                pexact lt
              · pexfalso
                papply ne
                papply valueAt_unique[f, d, k, t, x]
                · pexact graph
                · pexact hk
                · prw [← same]
                  pexact ft
                · pexact fk
            · pexact ft
          · pintro hit
            pcases hit with ⟨j, ji, ft⟩
            phave hj : j ∈ d
            · papply mem_of_mem_of_ordinal[d, i, j]
              · pexact od
              · pexact hi
              · pexact ji
            pconstructor
            · papply edge[j, i, t, x]
              · pexact hj
              · pexact hi
              · pexact ft
              · pexact fx
              · pleft
                pexact ji
            · pintro eq
              phave same : j = i
              · papply inj[j, i, x]
                · pexact hj
                · pexact hi
                · prw [← eq]
                  pexact ft
                · pexact fx
              papply not_mem_self[i]
              prw [same] at ji
              pexact ji

end ZF

end FOL

end
