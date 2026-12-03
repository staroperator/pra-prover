module

public import PRAProver.Library.FOL.DSL.Tactic

/-!
# Numeral notation

A language with a constant `zero` and a unary function `succ` writes its numerals as `0`, `1`,
`2`, and so on. The numeral `n` stands for `succ` applied `n` times to `zero`, and a term of
that shape is shown as a numeral.
-/

namespace FOL

public meta section

open Lean Elab Command PRAProver.Surface

open PRAProver.Library.FOL.DSL

syntax:max num : folTerm

macro_rules
  | `(folTerm| $n:num) => do
    let mut term ← `(folTerm| zero())
    for _ in [:n.getNat] do term ← `(folTerm| succ($term))
    return term

/-- Display `succ` applied `n` times to `zero` as the numeral `n`. -/
@[fol_term_display zero, fol_term_display succ]
def displayNumeral : TermDisplay := fun L _ t => do
  let mut t := t
  let mut n := 0
  repeat
    match t with
    | .app i [a] =>
      if L.functions[i]? == some (`succ, 1) then
        n := n + 1
        t := a
      else return none
    | .constant i =>
      if L.constants[i]? == some `zero then
        return some (1024, ← `(folTerm| $(Syntax.mkNumLit (toString n)):num))
      else return none
    | _ => return none
  return none

end

end FOL
