module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Cardinal

/-!
# Injections into power sets

A family of subsets separates its indices when indices with the same members are equal.
`injectsInto_powerset_of_separates` constructs the corresponding injection by Separation.
-/

pra

namespace FOL

namespace ZF

open SetTheory

fol_theorem eq_of_mem_powerset : ZF ⊢ ∀ a p s t, (powerset a p) → s ∈ p → t ∈ p →
    (∀ x, x ∈ a → (x ∈ s ↔ x ∈ t)) → s = t := by
  pintro a p s t power hs ht agree
  phave sa : (subset s a)
  · papply power[s]
    pexact hs
  phave ta : (subset t a)
  · papply power[t]
    pexact ht
  papply ZF.extensionality[s, t]
  pintro x
  pconstructor
  · pintro xs
    papply agree[x]
    · papply sa[x]
      pexact xs
    · pexact xs
  · pintro xt
    papply agree[x]
    · papply ta[x]
      pexact xt
    · pexact xt

fol_theorem injectsInto_powerset_of_separates (R : formula of 2) : ZF ⊢ ∀ a b p,
    (powerset b p) → (∀ x z, x ∈ a → z ∈ a → (∀ t, t ∈ b → (R(x, t) ↔ R(z, t))) →
      x = z) → injectsInto(a, p) := by
  pintro a b p power separates
  papply (injectsInto_of_relation (fun x s => ∀ t, t ∈ s ↔ t ∈ b ∧ R(x, t)))[a, p]
  · pintro x hx
    pcases (separate (fun d t => R(x, t)))[b] with ⟨s, members⟩
    pexists s
    pconstructor
    · papply power[s]
      pintro t ht
      phave entry : t ∈ b ∧ R(x, t)
      · papply members[t]
        pexact ht
      pcases entry with ⟨hb, _⟩
      pexact hb
    · pconstructor
      · pexact members
      · pintro r other
        papply ZF.extensionality[r, s]
        pintro t
        pconstructor
        · pintro ht
          papply members[t]
          papply other[t]
          pexact ht
        · pintro ht
          papply other[t]
          papply members[t]
          pexact ht
  · pintro x z s hx hz left right
    papply separates[x, z]
    · pexact hx
    · pexact hz
    · pintro t ht
      pconstructor
      · pintro hit
        phave ts : t ∈ s
        · papply left[t]
          pconstructor
          · pexact ht
          · pexact hit
        phave entry : t ∈ b ∧ R(z, t)
        · papply right[t]
          pexact ts
        pcases entry with ⟨_, found⟩
        pexact found
      · pintro hit
        phave ts : t ∈ s
        · papply right[t]
          pconstructor
          · pexact ht
          · pexact hit
        phave entry : t ∈ b ∧ R(x, t)
        · papply left[t]
          pexact ts
        pcases entry with ⟨_, found⟩
        pexact found

/-- Taking direct images under an injection gives an injection between the power sets. -/
fol_theorem powerset_injectsInto_of_injectsInto : ZF ⊢ ∀ a b p q,
    (powerset a p) → (powerset b q) → injectsInto(a, b) → injectsInto(p, q) := by
  pintro a b p q pa pb embedding
  pcases embedding with ⟨f, graph, into, inj⟩
  papply (injectsInto_powerset_of_separates (fun s y => ∃ x, x ∈ s ∧ (valueAt f x y)))[p, b, q]
  · pexact pb
  · pintro s t hs ht agree
    phave sa : (subset s a)
    · papply pa[s]
      pexact hs
    phave ta : (subset t a)
    · papply pa[t]
      pexact ht
    pcases graph with ⟨_, total⟩
    papply ZF.extensionality[s, t]
    pintro x
    pconstructor
    · pintro hx
      phave xa : x ∈ a
      · papply sa[x]
        pexact hx
      phave value : ∃ y, (valueAt f x y) ∧ ∀ v, (valueAt f x v) → v = y
      · papply total[x]
        pexact xa
      pcases value with ⟨y, xy, _⟩
      phave yb : y ∈ b
      · papply into[x, y]
        · pexact xa
        · pexact xy
      phave iff : (∃ u, u ∈ s ∧ (valueAt f u y)) ↔ ∃ u, u ∈ t ∧ (valueAt f u y)
      · papply agree[y]
        pexact yb
      phave image : ∃ u, u ∈ t ∧ (valueAt f u y)
      · papply iff
        pexists x
        pconstructor
        · pexact hx
        · pexact xy
      pcases image with ⟨u, hu, uy⟩
      phave eq : x = u
      · papply inj[x, u, y]
        · pexact xa
        · papply ta[u]
          pexact hu
        · pexact xy
        · pexact uy
      prw [eq]
      pexact hu
    · pintro hx
      phave xa : x ∈ a
      · papply ta[x]
        pexact hx
      phave value : ∃ y, (valueAt f x y) ∧ ∀ v, (valueAt f x v) → v = y
      · papply total[x]
        pexact xa
      pcases value with ⟨y, xy, _⟩
      phave yb : y ∈ b
      · papply into[x, y]
        · pexact xa
        · pexact xy
      phave iff : (∃ u, u ∈ s ∧ (valueAt f u y)) ↔ ∃ u, u ∈ t ∧ (valueAt f u y)
      · papply agree[y]
        pexact yb
      phave image : ∃ u, u ∈ s ∧ (valueAt f u y)
      · papply iff
        pexists x
        pconstructor
        · pexact hx
        · pexact xy
      pcases image with ⟨u, hu, uy⟩
      phave eq : x = u
      · papply inj[x, u, y]
        · pexact xa
        · papply sa[u]
          pexact hu
        · pexact xy
        · pexact uy
      prw [eq]
      pexact hu

/-- A family indexed by ordered pairs gives an injection of a product into a power set
when its sections determine both coordinates. -/
fol_theorem product_injectsInto_powerset_of_separates (R : formula of 3) : ZF ⊢ ∀ a b c d p,
    cartesianProduct(a, b, c) → (powerset d p) →
    (∀ x y u v, x ∈ a → y ∈ b → u ∈ a → v ∈ b →
      (∀ t, t ∈ d → (R(x, y, t) ↔ R(u, v, t))) → x = u ∧ y = v) → injectsInto(c, p) := by
  pintro a b c d p product power separates
  papply (injectsInto_powerset_of_separates (fun z t =>
    ∃ x y, (orderedPair x y z) ∧ R(x, y, t)))[c, d, p]
  · pexact power
  · pintro z w hz hw agree
    phave coordsZ : ∃ x y, x ∈ a ∧ y ∈ b ∧ (orderedPair x y z)
    · papply product[z]
      pexact hz
    phave coordsW : ∃ x y, x ∈ a ∧ y ∈ b ∧ (orderedPair x y w)
    · papply product[w]
      pexact hw
    pcases coordsZ with ⟨x, y, hx, hy, xy⟩
    pcases coordsW with ⟨u, v, hu, hv, uv⟩
    phave eq : x = u ∧ y = v
    · papply separates[x, y, u, v]
      · pexact hx
      · pexact hy
      · pexact hu
      · pexact hv
      · pintro t ht
        phave iff : (∃ i j, (orderedPair i j z) ∧ R(i, j, t)) ↔
            ∃ i j, (orderedPair i j w) ∧ R(i, j, t)
        · papply agree[t]
          pexact ht
        pconstructor
        · pintro rel
          phave hit : ∃ i j, (orderedPair i j w) ∧ R(i, j, t)
          · papply iff
            pexists x
            pexists y
            pconstructor
            · pexact xy
            · pexact rel
          pcases hit with ⟨i, j, pair, found⟩
          phave same : i = u ∧ j = v
          · papply orderedPair_inj[i, j, u, v, w]
            · pexact pair
            · pexact uv
          pcases same with ⟨ei, ej⟩
          phave eiSymm : u = i
          · psymm
            pexact ei
          phave ejSymm : v = j
          · psymm
            pexact ej
          psubst eiSymm
          psubst ejSymm
          pexact found
        · pintro rel
          phave hit : ∃ i j, (orderedPair i j z) ∧ R(i, j, t)
          · papply iff
            pexists u
            pexists v
            pconstructor
            · pexact uv
            · pexact rel
          pcases hit with ⟨i, j, pair, found⟩
          phave same : i = x ∧ j = y
          · papply orderedPair_inj[i, j, x, y, z]
            · pexact pair
            · pexact xy
          pcases same with ⟨ei, ej⟩
          phave eiSymm : x = i
          · psymm
            pexact ei
          phave ejSymm : y = j
          · psymm
            pexact ej
          psubst eiSymm
          psubst ejSymm
          pexact found
    pcases eq with ⟨ex, ey⟩
    prw [ex, ey] at xy
    papply orderedPair_unique[u, v, z, w]
    · pexact xy
    · pexact uv

end ZF

end FOL

end
