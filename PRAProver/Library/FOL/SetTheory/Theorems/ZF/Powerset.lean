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

fol_theorem eq_of_mem_powerset : ZF ⊢ ∀ a p s t, powerset a p → s ∈ p → t ∈ p →
    (∀ x, x ∈ a → (x ∈ s ↔ x ∈ t)) → s = t := by
  pintro a p s t power hs ht agree
  phave sa : subset s a := and_left[power(s), hs]
  phave ta : subset t a := and_left[power(t), ht]
  papply ZF.extensionality(s, t)
  pintro x
  pconstructor
  · pintro xs
    pexact and_left[agree(x)[sa(x)[xs]], xs]
  · pintro xt
    pexact and_right[agree(x)[ta(x)[xt]], xt]

fol_theorem injectsInto_powerset_of_separates (R : formula of 2) : ZF ⊢ ∀ a b p,
    powerset b p → (∀ x z, x ∈ a → z ∈ a → (∀ t, t ∈ b → (R(x, t) ↔ R(z, t))) →
      x = z) → injectsInto(a, p) := by
  pintro a b p power separates
  papply (injectsInto_of_relation (fun x s => ∀ t, t ∈ s ↔ t ∈ b ∧ R(x, t)))(a, p)
  · pintro x hx
    pcases (separate (fun d t => R(x, t)))(b) with ⟨s, members⟩
    pexists s
    pconstructor
    · papply power(s)
      pintro t ht
      pexact and_left[and_left[members(t), ht]]
    · pconstructor
      · pexact members
      · pintro r other
        papply ZF.extensionality(r, s)
        pintro t
        pconstructor
        · pintro ht
          pexact and_right[members(t), and_left[other(t), ht]]
        · pintro ht
          pexact and_right[other(t), and_left[members(t), ht]]
  · pintro x z s hx hz left right
    papply separates(x, z)[hx, hz]
    pintro t ht
    pconstructor
    · pintro hit
      pexact and_right[and_left[right(t), and_right[left(t), ⟨ht, hit⟩]]]
    · pintro hit
      pexact and_right[and_left[left(t), and_right[right(t), ⟨ht, hit⟩]]]

/-- Taking direct images under an injection gives an injection between the power sets. -/
fol_theorem powerset_injectsInto_of_injectsInto : ZF ⊢ ∀ a b p q,
    powerset a p → powerset b q → injectsInto(a, b) → injectsInto(p, q) := by
  pintro a b p q pa pb ⟨f, graph, into, inj⟩
  papply (injectsInto_powerset_of_separates (fun s y => ∃ x, x ∈ s ∧ valueAt f x y))(p, b, q)
  · pexact pb
  · pintro s t hs ht agree
    phave sa : subset s a := and_left[pa(s), hs]
    phave ta : subset t a := and_left[pa(t), ht]
    pcases graph with ⟨_, total⟩
    papply ZF.extensionality(s, t)
    pintro x
    pconstructor
    · pintro hx
      phave xa : x ∈ a := sa(x)[hx]
      pcases total(x)[xa] with ⟨y, xy, _⟩
      phave yb : y ∈ b := into(x, y)[xa, xy]
      pcases and_left[agree(y)[yb], ⟨x, hx, xy⟩] with ⟨u, hu, uy⟩
      phave eq : x = u := inj(x, u, y)[xa, ta(u)[hu], xy, uy]
      prw [eq]
      pexact hu
    · pintro hx
      phave xa : x ∈ a := ta(x)[hx]
      pcases total(x)[xa] with ⟨y, xy, _⟩
      phave yb : y ∈ b := into(x, y)[xa, xy]
      pcases and_right[agree(y)[yb], ⟨x, hx, xy⟩] with ⟨u, hu, uy⟩
      phave eq : x = u := inj(x, u, y)[xa, sa(u)[hu], xy, uy]
      prw [eq]
      pexact hu

/-- A family indexed by ordered pairs gives an injection of a product into a power set
when its sections determine both coordinates. -/
fol_theorem product_injectsInto_powerset_of_separates (R : formula of 3) : ZF ⊢ ∀ a b c d p,
    cartesianProduct(a, b, c) → powerset d p →
    (∀ x y u v, x ∈ a → y ∈ b → u ∈ a → v ∈ b →
      (∀ t, t ∈ d → (R(x, y, t) ↔ R(u, v, t))) → x = u ∧ y = v) → injectsInto(c, p) := by
  pintro a b c d p product power separates
  papply (injectsInto_powerset_of_separates (fun z t =>
    ∃ x y, orderedPair x y z ∧ R(x, y, t)))(c, d, p)
  · pexact power
  · pintro z w hz hw agree
    pcases and_left[product(z), hz] with ⟨x, y, hx, hy, xy⟩
    pcases and_left[product(w), hw] with ⟨u, v, hu, hv, uv⟩
    phave eq : x = u ∧ y = v
    · papply separates(x, y, u, v)[hx, hy, hu, hv]
      pintro t ht
      phave iff := agree(t)[ht]
      pconstructor
      · pintro rel
        pcases and_left[iff, ⟨x, y, xy, rel⟩] with ⟨i, j, pair, found⟩
        pcases orderedPair_inj(i, j, u, v, w)[pair, uv] with ⟨ei, ej⟩
        psubst eq_symm[ei]
        psubst eq_symm[ej]
        pexact found
      · pintro rel
        pcases and_right[iff, ⟨u, v, uv, rel⟩] with ⟨i, j, pair, found⟩
        pcases orderedPair_inj(i, j, x, y, z)[pair, xy] with ⟨ei, ej⟩
        psubst eq_symm[ei]
        psubst eq_symm[ej]
        pexact found
    pcases eq with ⟨ex, ey⟩
    prw [ex, ey] at xy
    pexact orderedPair_unique(u, v, z, w)[xy, uv]

end ZF

end FOL

end
