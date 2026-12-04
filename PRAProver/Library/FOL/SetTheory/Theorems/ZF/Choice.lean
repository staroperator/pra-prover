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
      ∃ f, (functionOn f a) ∧ ∀ x y, (valueAt f x y) ↔ P(x, y) ∧ x ∈ a
  · papply (functionGraph_exists (fun x y => P(x, y)))[a]
    pintro x hx
    phave selected : ∃ y, P(x, y) ∧ y ∈ x ∧ ∀ z, P(x, z) → z = y
    · papply select[x]
      pexact hx
    pcases selected with ⟨y, hy, member, unique⟩
    pexists y
    pconstructor
    · pexact hy
    · pexact unique
  pcases graph with ⟨f, domain, values⟩
  pexists f
  pconstructor
  · pexact domain
  · pintro x hx
    phave selected : ∃ y, P(x, y) ∧ y ∈ x ∧ ∀ z, P(x, z) → z = y
    · papply select[x]
      pexact hx
    pcases selected with ⟨y, hy, member, unique⟩
    pexists y
    pconstructor
    · papply values[x, y]
      pconstructor
      · pexact hy
      · pexact hx
    · pexact member

/-- Choose the element with least ordinal image in each member of the family. -/
fol_theorem choiceFunction_of_injectsInto_ordinal : ZF ⊢ ∀ a u d, (sUnion a u) →
    (ordinal d) → injectsInto(u, d) → (∀ x, x ∈ a → nonempty(x)) → ∃ f, choiceFunction(a, f) := by
  pintro a u d un od injection inhabited
  pcases injection with ⟨g, domain, into, inj⟩
  papply (choice_function_of_unique_selection (fun x y => y ∈ x ∧ ∃ i, (valueAt g y i) ∧
    (leastOrdinal (fun j => ∃ t, t ∈ x ∧ (valueAt g t j)))(i)))[a]
  pintro x hx
  phave sub : (subset x u)
  · pintro t ht
    papply un[t]
    pexists x
    pconstructor
    · pexact hx
    · pexact ht
  phave member : nonempty(x)
  · papply inhabited[x]
    pexact hx
  pcases member with ⟨t, ht⟩
  phave tu : t ∈ u
  · papply sub[t]
    pexact ht
  pcases domain with ⟨pairs, total⟩
  phave value : ∃ i, (valueAt g t i) ∧ ∀ j, (valueAt g t j) → j = i
  · papply total[t]
    pexact tu
  pcases value with ⟨v, gv, _⟩
  phave least : ∃ i, (leastOrdinal (fun j => ∃ b, b ∈ x ∧ (valueAt g b j)))(i)
  · papply (exists_least_ordinal (fun j => ∃ b, b ∈ x ∧ (valueAt g b j)))
    pexists v
    pconstructor
    · papply ordinal_of_mem[d, v]
      · pexact od
      · papply into[t, v]
        · pexact tu
        · pexact gv
    · pexists t
      pconstructor
      · pexact ht
      · pexact gv
  pcases least with ⟨i, first⟩
  phave attained : ∃ y, y ∈ x ∧ (valueAt g y i)
  · pcases first with ⟨_, occurs, _⟩
    pexact occurs
  pcases attained with ⟨y, hy, gy⟩
  pexists y
  pconstructor
  · pconstructor
    · pexact hy
    · pexists i
      pconstructor
      · pexact gy
      · pexact first
  · pconstructor
    · pexact hy
    · pintro z hz
      pcases hz with ⟨zx, j, gz, other⟩
      phave eq : j = i
      · papply (leastOrdinal_unique (fun k => ∃ b, b ∈ x ∧ (valueAt g b k)))[j, i]
        · pexact other
        · pexact first
      papply inj[z, y, i]
      · papply sub[z]
        pexact zx
      · papply sub[y]
        pexact hy
      · prw [← eq]
        pexact gz
      · pexact gy

/-- A family of nonempty sets admits a choice function if every set embeds into an ordinal. -/
fol_theorem AC_of_injectsInto_ordinal : ZF ⊢
    (∀ u, ∃ d, (ordinal d) ∧ injectsInto(u, d)) → AC := by
  pintro embed a inhabited
  pcases ZF.unionSet[a] with ⟨u, un⟩
  pcases embed[u] with ⟨d, od, ud⟩
  papply choiceFunction_of_injectsInto_ordinal[a, u, d]
  · pexact un
  · pexact od
  · pexact ud
  · pexact inhabited

end ZF

end FOL

end
