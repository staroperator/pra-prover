module

public import PRAProver.Library.FOL.SetTheory.Defs.Cardinal
public import PRAProver.Library.FOL.SetTheory.Defs.Choice
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Function

/-!
# Choosing least elements in ZF

- `choice_function_of_unique_selection` collects uniquely specified choices into a graph.
- `choiceFunction_of_injectsInto_ordinal` chooses from a family whose union injects into an ordinal.
- `AC_of_injectsInto_ordinal` derives choice when every set injects into an ordinal.
-/

pra

namespace FOL

namespace ZF

open SetTheory

/-- Replacement collects the graph of the choices specified by the formula `P`. -/
fol_theorem choice_function_of_unique_selection (P : formula of 2) : ZF ⊢
    ∀ a, (∀ x, x ∈ a → ∃ y, P(x, y) ∧ y ∈ x ∧ ∀ z, P(x, z) → z = y) →
      ∃ f, choiceFunction(a, f) := by
  pintro a select
  phave graph :
      ∃ f, functionOn f a ∧ ∀ x y, valueAt f x y ↔ P(x, y) ∧ x ∈ a
  · papply (functionGraph_exists (fun x y => P(x, y)))(a)
    pintro x hx
    pcases select(x)[hx] with ⟨y, hy, _, unique⟩
    pexact ⟨y, hy, unique⟩
  pcases graph with ⟨f, domain, values⟩
  pexists f
  pconstructor
  · pexact domain
  · pintro x hx
    pcases select(x)[hx] with ⟨y, hy, member, _⟩
    pexact ⟨y, and_right[values(x, y), ⟨hy, hx⟩], member⟩

/-- Choose the element with least ordinal image in each member of the family. -/
fol_theorem choiceFunction_of_injectsInto_ordinal : ZF ⊢ ∀ a u d, sUnion a u →
    ordinal d → injectsInto(u, d) → (∀ x, x ∈ a → nonempty(x)) → ∃ f, choiceFunction(a, f) := by
  pintro a u d un od injection inhabited
  pcases injection with ⟨g, domain, into, inj⟩
  papply (choice_function_of_unique_selection (fun x y => y ∈ x ∧ ∃ i, valueAt g y i ∧
    (leastOrdinal (fun j => ∃ t, t ∈ x ∧ valueAt g t j))(i)))(a)
  pintro x hx
  phave sub : subset x u
  · pintro t ht
    pexact and_right[un(t), ⟨x, hx, ht⟩]
  pcases inhabited(x)[hx] with ⟨t, ht⟩
  phave tu : t ∈ u := sub(t)[ht]
  pcases domain with ⟨pairs, total⟩
  pcases total(t)[tu] with ⟨v, gv, _⟩
  phave least : ∃ i, (leastOrdinal (fun j => ∃ b, b ∈ x ∧ valueAt g b j))(i)
  · papply (exists_least_ordinal (fun j => ∃ b, b ∈ x ∧ valueAt g b j))
    pexact ⟨v, ordinal_of_mem(d, v)[od, into(t, v)[tu, gv]], t, ht, gv⟩
  pcases least with ⟨i, first⟩
  pcases and_left[and_right[first]] with ⟨y, hy, gy⟩
  pexists y
  pconstructor
  · pexact ⟨hy, i, gy, first⟩
  pconstructor
  · pexact hy
  pintro z ⟨zx, j, gz, other⟩
  phave eq : j = i :=
      (leastOrdinal_unique (fun k => ∃ b, b ∈ x ∧ valueAt g b k))(j, i)[other, first]
  prw [eq] at gz
  pexact inj(z, y, i)[sub(z)[zx], sub(y)[hy], gz, gy]

/-- A family of nonempty sets admits a choice function if every set embeds into an ordinal. -/
fol_theorem AC_of_injectsInto_ordinal : ZF ⊢
    (∀ u, ∃ d, ordinal d ∧ injectsInto(u, d)) → AC := by
  pintro embed a inhabited
  pcases ZF.unionSet(a) with ⟨u, un⟩
  pcases embed(u) with ⟨d, od, ud⟩
  pexact choiceFunction_of_injectsInto_ordinal(a, u, d)[un, od, ud, inhabited]

end ZF

end FOL

end
