module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Cardinal.Choice
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Choice

/-!
# Right inverses of surjections and products of nonempty sets

Two restatements of the axiom of choice in terms of functions, each proved equivalent to it in
`ZF`.

- `AC_iff_surjectionRightInverse`: the axiom of choice holds exactly when every surjection has a
  right inverse.
- `exists_iProduct` shows that the product of an indexed family of sets is a set.
- `AC_iff_productNonempty`: the axiom of choice holds exactly when the product of every indexed
  family of nonempty sets is nonempty.
-/

pra

namespace FOL

namespace ZF

open SetTheory

/-! ## Right inverses of surjections -/

/-- The axiom of choice is equivalent to the statement that every surjection has a right
inverse. Under choice, a right inverse selects a preimage of each point. Conversely, for a
family `a` of nonempty sets, the pairs `(x, v)` with `x ∈ a` and `v ∈ x` project onto `a`, and
a right inverse of this projection gives a member of each `x`. -/
fol_theorem AC_iff_surjectionRightInverse : ZF ⊢ AC ↔ surjectionRightInverse := by
  pconstructor
  · pintro choice f a b surjection
    pcases surjection with ⟨_, _, onto⟩
    phave selection : ∃ g, functionOn g b ∧
        ∀ y x, y ∈ b → valueAt g y x → x ∈ a ∧ valueAt f x y
    · papply (exists_choice_graph (fun y x => valueAt f x y))[b, a]
      · pexact choice
      · pexact onto
    pcases selection with ⟨g, graph, values⟩
    pexists g
    pconstructor
    · pexact graph
    · pintro y x value
      phave parts : x ∈ a ∧ valueAt f x y
      · papply values[y, x]
        · papply mem_of_valueAt[g, b, y, x]
          · pexact graph
          · pexact value
        · pexact value
      pcases parts with ⟨_, back⟩
      pexact back
  · pintro inverse a inhabited
    pcases ZF.unionSet[a] with ⟨u, un⟩
    pcases exists_cartesianProduct[a, u] with ⟨c, product⟩
    pcases (ZF.separate (fun d q => ∃ x v, v ∈ x ∧ orderedPair x v q))[c] with ⟨t, ht⟩
    phave projection : ∃ f, functionOn f t ∧
        ∀ q x, valueAt f q x ↔ (∃ v, orderedPair x v q) ∧ q ∈ t
    · papply (functionGraph_exists (fun q x => ∃ v, orderedPair x v q))[t]
      pintro q qt
      phave parts : q ∈ c ∧ ∃ x v, v ∈ x ∧ orderedPair x v q
      · papply ht[q]
        pexact qt
      pcases parts with ⟨_, x, v, _, pair⟩
      pexists x
      pconstructor
      · pexists v
        pexact pair
      · pintro z other
        pcases other with ⟨l, second⟩
        phave same : z = x ∧ l = v
        · papply orderedPair_inj[z, l, x, v, q]
          · pexact second
          · pexact pair
        pcases same with ⟨zx, _⟩
        pexact zx
    pcases projection with ⟨f, graph, values⟩
    phave rightInverse : ∃ g, functionOn g a ∧ ∀ x q, valueAt g x q → valueAt f q x
    · papply inverse[f, t, a]
      pconstructor
      · pexact graph
      · pconstructor
        · pintro q x qt value
          phave parts : (∃ v, orderedPair x v q) ∧ q ∈ t
          · papply values[q, x]
            pexact value
          pcases parts with ⟨⟨v, pair⟩, _⟩
          phave described : q ∈ c ∧ ∃ x v, v ∈ x ∧ orderedPair x v q
          · papply ht[q]
            pexact qt
          pcases described with ⟨qc, _⟩
          phave coords : ∃ i j, i ∈ a ∧ j ∈ u ∧ orderedPair i j q
          · papply product[q]
            pexact qc
          pcases coords with ⟨i, j, ia, _, second⟩
          phave same : x = i ∧ v = j
          · papply orderedPair_inj[x, v, i, j, q]
            · pexact pair
            · pexact second
          pcases same with ⟨xi, _⟩
          prw [xi]
          pexact ia
        · pintro x xa
          phave member : ∃ v, v ∈ x
          · papply inhabited[x]
            pexact xa
          pcases member with ⟨v, vx⟩
          pcases orderedPair_exists[x, v] with ⟨q, pair⟩
          phave qt : q ∈ t
          · papply ht[q]
            pconstructor
            · papply product[q]
              pexists x
              pexists v
              pconstructor
              · pexact xa
              · pconstructor
                · papply un[v]
                  pexists x
                  pconstructor
                  · pexact xa
                  · pexact vx
                · pexact pair
            · pexists x
              pexists v
              pconstructor
              · pexact vx
              · pexact pair
          pexists q
          pconstructor
          · pexact qt
          · papply values[q, x]
            pconstructor
            · pexists v
              pexact pair
            · pexact qt
    pcases rightInverse with ⟨g, gGraph, back⟩
    papply (choice_function_of_unique_selection
      (fun x v => ∃ q, valueAt g x q ∧ orderedPair x v q))[a]
    pintro x xa
    pcases gGraph with ⟨_, total⟩
    phave entry : ∃ q, valueAt g x q ∧ ∀ z, valueAt g x z → z = q
    · papply total[x]
      pexact xa
    pcases entry with ⟨q, value, unique⟩
    phave image : valueAt f q x
    · papply back[x, q]
      pexact value
    phave parts : (∃ v, orderedPair x v q) ∧ q ∈ t
    · papply values[q, x]
      pexact image
    pcases parts with ⟨⟨v, pair⟩, qt⟩
    phave described : q ∈ c ∧ ∃ i j, j ∈ i ∧ orderedPair i j q
    · papply ht[q]
      pexact qt
    pcases described with ⟨_, i, j, ji, second⟩
    phave same : x = i ∧ v = j
    · papply orderedPair_inj[x, v, i, j, q]
      · pexact pair
      · pexact second
    pcases same with ⟨xi, vj⟩
    pexists v
    pconstructor
    · pexists q
      pconstructor
      · pexact value
      · pexact pair
    · pconstructor
      · prw [xi, vj]
        pexact ji
      · pintro z selected
        pcases selected with ⟨l, atL, pairZ⟩
        phave lq : l = q
        · papply unique[l]
          pexact atL
        prw [lq] at pairZ
        phave coords : x = x ∧ z = v
        · papply orderedPair_inj[x, z, x, v, q]
          · pexact pairZ
          · pexact pair
        pcases coords with ⟨_, zv⟩
        pexact zv

/-! ## Products of indexed families -/

/-- The product of a family `h` indexed by `d` exists: its members are graphs contained in the
Cartesian product of `d` and the union of the family. -/
fol_theorem exists_iProduct : ZF ⊢ ∀ h d, functionOn h d → ∃ p, iProduct(h, d, p) := by
  pintro h d graph
  phave unionExists : ∃ u, iUnion h d u
  · papply iUnion_exists[h, d]
    pexact graph
  pcases unionExists with ⟨u, un⟩
  pcases exists_cartesianProduct[d, u] with ⟨c, product⟩
  pcases ZF.powerSet[c] with ⟨q, power⟩
  pcases (ZF.separate (fun b s => functionOn s d ∧
    ∀ i x, i ∈ d → valueAt h i x → ∃ y, valueAt s i y ∧ y ∈ x))[q] with ⟨p, hp⟩
  pexists p
  pintro s
  pconstructor
  · pintro sp
    phave parts : s ∈ q ∧ (functionOn s d ∧
        ∀ i x, i ∈ d → valueAt h i x → ∃ y, valueAt s i y ∧ y ∈ x)
    · papply hp[s]
      pexact sp
    pcases parts with ⟨_, member⟩
    pexact member
  · pintro member
    papply hp[s]
    pconstructor
    · papply power[s]
      pintro t ts
      pcases member with ⟨sGraph, values⟩
      pcases sGraph with ⟨pairs, total⟩
      phave coords : ∃ i y, i ∈ d ∧ orderedPair i y t
      · papply pairs[t]
        pexact ts
      pcases coords with ⟨i, y, hi, pair⟩
      papply product[t]
      pexists i
      pexists y
      pconstructor
      · pexact hi
      · pconstructor
        · pcases graph with ⟨_, hTotal⟩
          phave entry : ∃ x, valueAt h i x ∧ ∀ z, valueAt h i z → z = x
          · papply hTotal[i]
            pexact hi
          pcases entry with ⟨x, hx, _⟩
          phave chosen : ∃ v, valueAt s i v ∧ v ∈ x
          · papply values[i, x]
            · pexact hi
            · pexact hx
          pcases chosen with ⟨v, sv, vx⟩
          phave sy : valueAt s i y
          · papply valueAt_of_orderedPair[s, i, y, t]
            · pexact ts
            · pexact pair
          phave entryS : ∃ l, valueAt s i l ∧ ∀ z, valueAt s i z → z = l
          · papply total[i]
            pexact hi
          pcases entryS with ⟨l, _, unique⟩
          phave yl : y = l
          · papply unique[y]
            pexact sy
          phave vl : v = l
          · papply unique[v]
            pexact sv
          papply un[y]
          pexists i
          pexists x
          pconstructor
          · pexact hi
          · pconstructor
            · pexact hx
            · prw [yl, ← vl]
              pexact vx
        · pexact pair
    · pexact member

/-- The axiom of choice is equivalent to the statement that the product of every indexed family
of nonempty sets is nonempty. Under choice, a choice graph on the index set is a member of the
product. Conversely, a family `a` of nonempty sets is indexed by itself, and a member of the
product of this family is a choice function on `a`. -/
fol_theorem AC_iff_productNonempty : ZF ⊢ AC ↔ productNonempty := by
  pconstructor
  · pintro choice h d p graph inhabited prod
    phave unionExists : ∃ u, iUnion h d u
    · papply iUnion_exists[h, d]
      pexact graph
    pcases unionExists with ⟨u, un⟩
    phave hTotal : ∀ i, i ∈ d → ∃ x, valueAt h i x ∧ ∀ z, valueAt h i z → z = x
    · pcases graph with ⟨_, total⟩
      pexact total
    phave selection : ∃ s, functionOn s d ∧
        ∀ i y, i ∈ d → valueAt s i y → y ∈ u ∧ ∃ x, valueAt h i x ∧ y ∈ x
    · papply (exists_choice_graph (fun i y => ∃ x, valueAt h i x ∧ y ∈ x))[d, u]
      · pexact choice
      · pintro i hi
        phave entry : ∃ x, valueAt h i x ∧ ∀ z, valueAt h i z → z = x
        · papply hTotal[i]
          pexact hi
        pcases entry with ⟨x, hx, _⟩
        phave member : nonempty(x)
        · papply inhabited[i, x]
          · pexact hi
          · pexact hx
        pcases member with ⟨y, yx⟩
        pexists y
        pconstructor
        · papply un[y]
          pexists i
          pexists x
          pconstructor
          · pexact hi
          · pconstructor
            · pexact hx
            · pexact yx
        · pexists x
          pconstructor
          · pexact hx
          · pexact yx
    pcases selection with ⟨s, sGraph, values⟩
    pexists s
    papply prod[s]
    pconstructor
    · pexact sGraph
    · pintro i x hi hx
      phave entry : ∃ y, valueAt s i y ∧ ∀ z, valueAt s i z → z = y
      · pcases sGraph with ⟨_, total⟩
        papply total[i]
        pexact hi
      pcases entry with ⟨y, sy, _⟩
      phave parts : y ∈ u ∧ ∃ x, valueAt h i x ∧ y ∈ x
      · papply values[i, y]
        · pexact hi
        · pexact sy
      pcases parts with ⟨_, t, ht, yt⟩
      phave same : t = x
      · papply valueAt_unique[h, d, i, t, x]
        · pexact graph
        · pexact hi
        · pexact ht
        · pexact hx
      pexists y
      pconstructor
      · pexact sy
      · prw [← same]
        pexact yt
  · pintro product a inhabited
    phave identity : ∃ h, functionOn h a ∧ ∀ i x, valueAt h i x ↔ x = i ∧ i ∈ a
    · papply (functionGraph_exists (fun i x => x = i))[a]
      pintro i hi
      pexists i
      pconstructor
      · prefl
      · pintro z hz
        pexact hz
    pcases identity with ⟨h, graph, values⟩
    phave productExists : ∃ p, iProduct(h, a, p)
    · papply exists_iProduct[h, a]
      pexact graph
    pcases productExists with ⟨p, hp⟩
    phave member : nonempty(p)
    · papply product[h, a, p]
      · pexact graph
      · pintro i x hi hx
        phave parts : x = i ∧ i ∈ a
        · papply values[i, x]
          pexact hx
        pcases parts with ⟨xi, _⟩
        prw [xi]
        papply inhabited[i]
        pexact hi
      · pexact hp
    pcases member with ⟨s, sp⟩
    phave parts : functionOn s a ∧
        ∀ i x, i ∈ a → valueAt h i x → ∃ y, valueAt s i y ∧ y ∈ x
    · papply hp[s]
      pexact sp
    pcases parts with ⟨sGraph, chosen⟩
    pexists s
    pconstructor
    · pexact sGraph
    · pintro x hx
      papply chosen[x, x]
      · pexact hx
      · papply values[x, x]
        pconstructor
        · prefl
        · pexact hx

end ZF

end FOL

end
