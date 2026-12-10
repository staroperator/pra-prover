# FOL declarations and proofs

Modules in `PRAProver/Library/FOL/DSL` provide a domain-specific language and interactive tactic
framework for declaring first-order languages, theories, definitions, and proofs inside the PRA
language. Each declaration and tactic script elaborates to ordinary numerical syntax codes and
checked PRA proofs of `FOL.Provable`.

Import `PRAProver.Library.FOL.DSL.Tactic` for the first-order proof tactics. Theory modules
that re-export it also make those tactics available.

Inside a `pra` block, the `linter.fol.redundantParens` warning marks the opening parenthesis
when the FOL parser already gives an operator, a quantifier, or an application the intended
scope. For example, write `p ↔ q ∧ r` and `isTotal p ∧ q`. Keep the parentheses in
`(p ↔ q) ∧ r` and around an application that is an argument of another application.

## Module organization

| Module | Responsibility |
| --- | --- |
| `Declaration`, `Schema`, `Theory` | Language metadata, parameterized axiom schemas, and theory declarations. |
| `Syntax`, `Quotation`, `Expression` | Command and quotation syntax, variable binding, and theorem elaboration. |
| `Linter` | Warnings for redundant grouping in first-order terms and formulas. |
| `Definition` | `fol_def` declarations and automatic generation of substitution theorems. |
| `Substitution`, `Reduction`, `Decoding` | Symbolic substitutions, proof-producing syntax calculation, and formula decoding. |
| `Display` | Sequent and formula formatting for goals, hypotheses, and diagnostics. |
| `Proof/Derivation`, `Proof/Logic`, `Proof/Emission`, `Proof/Contextual` | Hilbert derivation graphs, logical rules, and checked PRA proof emission under local assumptions. |
| `Tactic/Context` | Goal decoding, local assumption management, definition opening, and rule resolution. |
| `Tactic/ProofTerm` | Proof terms: instantiation of quantifiers, discharge of premises by modus ponens, and introductions. |
| `Tactic/Basic` | Introductions, exact proofs, backward application, case splits, and propositional and quantifier steps. |
| `Tactic/Rewrite` | Object-level equality proofs by reflexivity, symmetry, transitivity, congruence, and rewriting. |
| `Tactic/Substitution` | Variable replacement across formulas using object-level equations (`psubst`). |
| `Tactic/Induction` | First-order ordinary and strong induction from declared axiom schemas. |

## Languages and theories

`fol_language` and `fol_theory` declare first-order signatures and axiom sets:

```lean
fol_language Arith where
  constant zero
  function succ of 1
  function add of 2

fol_theory Base over Arith where
  axiom add_zero := ∀ x, add(x, zero) = x
  axiom add_succ := ∀ x y, add(x, succ(y)) = succ(add(x, y))

fol_theory AddTheory over Arith extends Base where
  axiom induction (p : formula of 1) :=
    p(zero) → (∀ x, p(x) → p(succ(x))) → ∀ x, p(x)
```

- `constant c` declares a constant symbol. `function f of n` and `relation R of n` declare function
  and relation symbols of arity `n` (relations require `n ≥ 1`). Elaboration produces the
  numerical language definition `Arith.language`.
- `d (k : Nat) : constant` declares a family of constants. Write `(d k)` for member `k`.
- `f (k : Nat) : function of n` and `R (k : Nat) : relation of n` (with `n ≥ 1`) declare
  indexed function and relation families. Write `(f k)(t₁, ..., tₙ)` or `(R k)(t₁, ..., tₙ)` to
  apply member `k`. This is the application form that definitions use: a numerical PRA
  expression after the name selects the member, and an expression that is not a name or a
  numeral is written in parentheses, as in `(f (a + 1))(x)`. Object-variable substitution
  leaves the member indices unchanged.
- A family may take multiple index parameters, such as `f (a b : Nat) : function of 3`,
  applied as `(f a b)(x, y, z)`. Multiple indices are packed in declaration order using the
  fixed-length tuple encoding (for example, the indices `a` and `b` are packed as `pair a b`,
  while a single index `k` is `k` itself).
- Elaboration also defines the number of every symbol under the name of the language:
  `Arith.language.zero`, `Arith.language.succ`, and `Arith.language.add` are the numbers of the
  three symbols above, and a family `f (k : Nat)` gets a function `L.language.f k` that
  returns the number of member `k`. Terms and formulas refer to a symbol through this
  definition, so the code of `add(x, y)` reads
  `Term.app Arith.language Arith.language.add (pair x y)`. The theorems about a symbol
  (`isFunction_add`, `add_arity`, and so on) are stated with the same definition. In
  first-order syntax over a language, a name that the language declares always denotes its
  symbol; a first-order definition with the same name cannot be referred to there.
- The numerical language code is the right-nested tuple `(c, fs, rs, C, F, R)`. The counts `c`
  and `C` give the number of ordinary constants and constant families. The sequences `fs`, `rs`,
  `F`, and `R` store arities minus one for ordinary functions and relations and their families.
  Member `k` of constant family `b` has symbol index `c + C * k + b`. All constant families
  share one residue class in the term encoding when `C > 0`. With `C = 0`, term and formula
  codes are unchanged. Function and relation family applications pair the member number with
  the argument tuple.
- `fol_theory T over L` generates `T.isAxiomOf A w`. The witness `w` specifies an axiom and its
  arguments. The result is `1` when those arguments satisfy the axiom's guard, if present, and the
  resulting formula has code `A`. The Σ₁ predicate `∃ w, T.isAxiomOf A w = 1` expresses axiom
  membership. Each axiom `ax` with parameters `ps` and guard `r` also produces the theorem
  `T.ax : ∀ ps, r → T ⊢ A`.
- A witness pairs the axiom's declaration index (starting at zero) with a payload encoding its
  arguments. An axiom with no parameters uses payload `0`, a single parameter uses the argument
  itself as the payload, and two or more parameters use right-nested pairs. Changing any argument
  gives a different proof leaf, even when both instances have the same conclusion.
- With `extends Parent`, inherited axioms keep their indices. The checked theorem
  `T.isAxiomOf_of_parent : ∀ A w, Parent.isAxiomOf A w = 1 → T.isAxiomOf A w = 1` lets an
  extending theory use a parent proof directly.
- Schemas can take numbers, terms, and formulas as parameters. For example, in
  `∀ x, (f (a + 1))(x) = (f a)(x)`, the witness checker reads `a` from the witness and computes
  both family indices from `a`. A parameter can also appear only in a guard or be absent from the
  formula. Universal generalization proves any universal closure of the declared instance.
- An `assuming` clause restricts the parameters by an equality of numerical PRA expressions.
  For example,
  `assuming FOL.Formula.isQuantifierFree Arith.language p = 1` permits induction on a
  quantifier-free formula. The witness checker applies the test to the formula code supplied by the
  witness. A restriction `test = 1` is checked as written; any other equality `a = b` is checked as
  `eqb a b = 1`. The theorem `T.ax` takes a proof of the restriction as a PRA antecedent.

To generate a formula-only decider, import `FOL.DSL.AxiomDecider` and run
`derive_fol_axiom_decider T`. When every schema argument can be recovered from a known position in
the formula, this command defines `T.isAxiom : Nat → Nat` and proves
`T.decidedBy_isAxiom : PredDecidedBy (FOL.IsAxiom T.isAxiomOf) T.isAxiom`. For an extending theory,
first derive or import the parent theory's decider and its `decidedBy_isAxiom` theorem. When a
parameter appears inside a constructor application in a family index,
`registerAxiomIndexProjection` registers a checked projection equation `∀ a b, project (build a b) = a`
so the decider can recover that argument. The arithmetic, PRA, and set-theory `AxiomDecider`
modules provide these deciders and proofs for the standard theories.

### Adding axioms to a statement

Write `T + A₁ + … + Aₙ ⊢ B` to use additional axioms in one statement. Each identifier after
`+` names a formula of arity zero in the language of `T`. A theorem parameter declared with
`: formula` can supply an axiom.

```lean
fol_theorem first_axiom (p q : formula) : Base + p + q ⊢ p := by
  pexact p
```

The notation adds axioms from left to right. For example, `T + A + B` uses the axiom test
`FOL.withAxiom (FOL.withAxiom T.isAxiomOf A) B`. The same notation works with `⊢ free x | …`.
A goal in `T + A + B` can use proofs from `T + A` and from any named subtheory of `T`.
When the source proof uses added axioms, its base theory must match and its axiom list must
be a prefix of the goal's list.

## Syntax parameters, definitions, and quotations

`axiom`, `fol_def`, and `fol_theorem` share syntax parameter types alongside ordinary PRA
parameters (`Nat`, `Nat → Nat`, and predicates):

- `term` (or `term of 0`) and `formula` (or `formula of 0`) represent a term or formula code in the
  surrounding variable context.
- `term of n` and `formula of n` represent one code with `n` places. The places are the
  variables of index `0` to `n - 1` of the code: the last place has index `0`, the one before
  it index `1`, and so on. The variables from index `n` on belong to the surrounding context.

### First-order definitions (`fol_def`)

`fol_def` defines a term or formula code over a declared language, possibly with parameters:

```lean
fol_def double over Arith : term of 1 := fun x => add(x, x)

fol_def le over Arith : formula of 2 := fun x y => ∃ z, add(z, x) = y

fol_def diagonal over Arith (p : formula of 2) : formula of 1 := fun x => ∀ y, p(x, y)

fol_def above over Arith (w : term) : formula of 1 := fun x =>
  (diagonal (fun u v => add(u, v) = w))(x)
```

The header binders are the parameters of the definition. `of n` in the result type is the number
of places of the result, and the lambda after `:=` names them inside the body. The definition
is one number for each choice of parameters: `le : Nat` is a code with two places, and
`diagonal p : Nat` is a code with one place. In a quotation, the application form
`(D a₁ … aₘ)` supplies the parameters in declaration order, and the slot list `(t₁, …, tₙ)`
fills the places: `le(x, y)`, `(diagonal p)(x)`, `(above w)(x)`. A definition without
parameters is written without the application form, and one without places without the slot
list.

A use with a slot list is the substitution that fills the places and maps each variable of the
context to itself:

```lean
le(x, y)          -- Formula.subst (consSubst y (consSubst x (shiftSubst L 0))) L le
(diagonal p)(x)   -- Formula.subst (consSubst x (shiftSubst L 0)) L (diagonal p)
```

When a definition without syntax parameters has its places filled by the variables `0` to
`n - 1` in order, the use is the code itself. So `∀ x y, le(x, y)` is
`Formula.all (Formula.all le)`, and `le` alone is the value passed to a `formula of 2`
parameter.

A syntax parameter applied to all the surrounding binders in order likewise uses its original
code. For example, if `p : formula of 2`, then `∀ x y, p(x, y)` adds two universal quantifiers
to `p`. The free variables of `p` beyond its two places keep their indices. In
`∀ x y, p(y, x)` the application swaps the two places.

The parameters of a definition are read in the context around its places. First-order
application binds tighter than PRA application: `D(…)` follows
the name without a space. The application form without a slot list may drop its parentheses
where the position accepts a term or formula of any precedence, as in `isTotal p ∧ q` or
`x + num n`; with a slot list, or as an argument of another application form, it keeps them,
since each argument of an application form is atomic. Each argument is parsed as an atomic
first-order term, as an atomic first-order formula, and as an atomic PRA expression, and the
declared type of the parameter selects the reading. A `term of n` parameter takes the term
reading and a `formula of n` parameter the formula reading: a name, an application such as
`R(u, v)`, a parenthesized term or formula, a lambda `(fun u v => …)`, a numeral when the
language has a constant `zero` and a function `succ`, or an injected code `${code}`. A `Nat`
parameter, or any other PRA parameter, takes the PRA reading: a name, a numeral, a hole `_`,
or a parenthesized PRA expression such as `(a * k)` or `(f a b)`. So `(a * k)` is the symbol
application `mul(a, k)` for a term parameter and the PRA product for a `Nat` parameter. A
braced splice `${expr}` is needed only where the text has no reading of the wanted kind, such
as a bare PRA name holding a code where a formula parameter is expected. A named argument
`(x := a)` fills an implicit binder `{x : …}`.

A body may also be written without the lambda:

```lean
fol_def equation over Arith : formula of 2 := fun x y => x = y

fol_def equationAlias over Arith : formula of 2 := equation

fol_def numeral over Arith (n : Nat) : term :=
  ${primrec (fol_term[Arith | zero]) (fun _ t => fol_term[Arith | succ(${t})]) n}
```

Without the lambda, the body is a value of the result type: another definition, a partial
application, or a spliced code whose places are the variables `0` to `n - 1`. Write
`equation(x, y)` to fill its places, or pass `equation` to a `formula of 2` parameter. A computed
term such as `(numeral n)` can likewise be used directly in FOL syntax.

Inputs in the declaration header become PRA declaration parameters. Arrow domains become
ordinary PRA arguments. Both support syntax inputs, and ordinary inputs may mix `Nat`,
`term of n`, and `formula of n` in any order. Each becomes a numerical argument to the
generated PRA function. Header parameters and ordinary arguments each keep their source order.
The body lambda names the ordinary arguments first, then the places of the result.

A definition typed with arrows is a PRA function of its arguments. With `term` inputs it is a
function of term codes:

```lean
fol_def atMost over Arith : term → term → formula := fun x y => ∃ z, add(z, x) = y
```

Here `atMost a b` is the formula code computed from the term codes `a` and `b`, and a
quotation writes the application form `atMost x y`. Hand-written PRA proofs that compute with
the code of a definition, by applying it to term codes or by unfolding it, use this form.

`derive_primrec` can compile an ordinary input as part of the program's runtime input.

```lean
fol_def numeralFunction over Arith : Nat → term := fun n =>
  ${primrec (fol_term[Arith | zero]) (fun _ t => fol_term[Arith | succ(${t})]) n}

derive_primrec numeralFunction

fol_def specialize over Arith (t : term) (p : formula of 1) :
    formula of 1 → formula of 1 := fun q x => p(x) → q(t)
```

Write `numeralFunction n` in a PRA expression and `(numeralFunction n)` in a quotation. In a
quotation, `(specialize u R S)(v)` supplies `u` for `t`, `R` for `p`, `S` for `q`, and `v` for
the place `x`. The returned formula is `R(v) → S(u)`.

The entire body may be `${...}`. The author of the PRA expression then supplies the layout of
the code: the last place is variable zero, and the variables of the context follow the places.
The annotation records how callers use the result; it does not check the injected code's
free-variable bound or prove that it has the declared syntax shape.

A `${e}` expression holds a code from outside. It is shifted past every bound variable at the
place where it is written: the quantifiers around it, the places of a `fol_def`, and the
variables a proof has introduced with tactics such as `pintro` and `pcases`. A parameter
written as `${p}` therefore names the same code in a statement and at every step of its proof.
A bound variable has no name inside `${e}`; a term or formula that mentions one is written in
FOL syntax.

When a term or formula definition `D` has a body whose substitutions can be proved automatically,
`fol_def` generates a theorem `D.subst` for `Term.subst` or `Formula.subst`, respectively. This
pushes substitutions directly into the arguments of `D` without unfolding its body. For a
definition with `n` places the theorem is stated for a substitution lifted past the places,
`Formula.subst (liftSubst f L n) L (D ps) = D ps'`: the substitution acts on the context, the
places stay, and `ps'` are the parameters moved by `f`. If a substitution needs the body of
a definition without this theorem, it uses a registered equation or unfolds the definition.

The definitions and their constructor equations are in
[Common/Substitution.lean](../Common/Substitution.lean).
`Term.subst f L t` replaces each variable of index `i` in the term `t` by `f i`.
`Formula.subst f L A` lifts `f` beneath quantifiers to avoid capture. Its underlying operation,
`Formula.substWithDepth f L A d`, passes the current binder depth and variable index to `f`,
which determines the replacement term.

### Docstrings of definitions and axioms

A docstring before `fol_def`, or before an `axiom` in a theory, describes the meaning of the
declaration. The command adds a sentence in italics and a code block that shows the declaration
as it is written in the source file:

```lean
/-- `le(x, y)` says that `x` is at most `y`. -/
fol_def le over Arith : formula of 2 := fun x y =>
  ∃ z, add(z, x) = y
```

The docstring of `le` is then

> `le(x, y)` says that `x` is at most `y`.
>
> *The first-order syntax of `le` is:*
>
> ```lean
> fol_def le over Arith : formula of 2 := fun x y =>
>   ∃ z, add(z, x) = y
> ```

The code block starts at the first word of the declaration, after the docstring, and keeps the
line breaks of the source. An axiom is indented inside its theory; the code block shows it
starting at the left margin, with the following lines moved left by the same amount.

Editor hovers and the generated documentation pages show this text beside the numerical PRA
definition, so a reader can compare the two. A docstring therefore has no need to repeat the
formula. A declaration without a docstring gets the added sentence and code block as its
documentation.

The docstring of a definition belongs to the PRA function of the same name. The docstring of an
axiom `ax` in a theory `T` belongs to its theorem `T.ax` and, when `ax` has a compound template, to
its formula constructor `T.ax.formula`. An axiom defined as a named sentence uses that sentence's
PRA definition for its formula code, so the axiom docstring attaches to `T.ax`. Inherited axioms
keep the declarations from their defining theory.

### Quotations and splices

First-order terms and formulas can be quoted as numerical codes inside ordinary PRA expressions, or
spliced from PRA expressions into FOL syntax:

| Notation | Meaning |
| --- | --- |
| `fol_term[L \| t]` | Numerical code of the first-order term `t` in language `L`. |
| `fol_formula[L \| A]` | Numerical code of the first-order formula `A` in language `L`. |
| `T ⊢ A` | PRA proposition `FOL.Provable L.language T.isAxiomOf fol_formula[L \| A]`. |
| `T ⊢ free x y \| A` | Provability of `A` with free object variables `x`, `y` bound to variable codes `0`, `1`, ... |
| `${e}` | Splice a numerical PRA expression `e` as a term or formula code, shifted past every bound variable in scope. |
| `${p}(t₁, ..., tₙ)` | Fill the `n` places of a formula code `p` with the terms `t₁, ..., tₙ` (with `tₙ` at index `0`). |

```lean
def reflFormula (t : Nat) : Nat :=
  fol_formula[Arith | ${t} = ${t}]

fol_def boundedAll over Arith (b : term) (p : Nat) : formula :=
  ∀ x, le(x, b) → ${p}(x)
```

A formula quotation gives `⊥`, `⊤`, `→`, `∧`, `∨`, `∀`, and `∃` their own constructor codes.
Negation `¬ A` quotes as `A → ⊥`, and equivalence `A ↔ B` quotes as `(A → B) ∧ (B → A)`.

In a quotation, `#0` names the first free object variable and `#1` the next. Under a quantifier,
these still refer to the variables outside the quotation’s binders. For example, in
`fol_formula[L | ∀ x, x = #0]`, `x` has index zero and the free variable has index one.

Inside term quotations, a constant `c` can also be written `c()` to distinguish it from a bound
variable of the same name. Language modules can define custom syntax macros for terms and formulas
and register `@[fol_term_display symbol]` handlers to format goals and diagnostics using that
notation.

## Theorems and local contexts

`fol_theorem` declares a checked PRA theorem whose conclusion is `FOL.Provable`:

```lean
fol_theorem id_imp (n : Nat) (p : formula of 1) : AddTheory ⊢ ∀ x, p(x) → p(x) :=
  ...

fol_theorem open_id_imp : AddTheory ⊢ free x | zero = x → zero = x :=
  ...
```

`free x₁ x₂ ... |` pre-introduces free object variables at the start of the statement and proof.
FOL proofs run inside the standard PRA `by` block, so ordinary PRA tactics (`have`, `let`, `rw`,
`exact`, `induction`, `sigma_induction`) and combinators (`·`, `<;>`, `first`, `try`, `repeat`) can
be freely combined with FOL tactics.

### Sequent display and local assumptions

Inside a proof, a goal with local object assumptions `h₁ : A₁, h₂ : A₂` and conclusion `C`
is represented as `FOL.Sequent L T Γ C`, which unfolds to `FOL.Provable L T` of the iterated
implication from the assumption list `Γ` to `C`. Goals with local assumptions are displayed in
sequent notation with one assumption per line, the oldest first:

```text
T;
h₁ : A₁
h₂ : A₂
⊢ C
```

A proof from the environment or a local PRA hypothesis can have an empty list of object
assumptions or the same list as the goal. Tactics can use a theorem of another theory when a
chain of inclusions connects it to the goal theory. Each `extends` declaration records its parent.
Inside a `pra` block, `register_fol_subtheory h` adds a direct inclusion to the registry using
a checked PRA theorem `h : Subtheory L S.isAxiomOf T.isAxiomOf`. To use a proof from S in T,
the resolver searches backwards from T through parent links and registered inclusions.
It applies the proofs along a shortest chain from S to T.

## Logical and structural tactics

`pexact`, `papply`, `pcases`, `phave … :=`, `psubst`, and each rule of `prw` take a proof term.
A proof term states one formula. It starts with an atom, and groups may follow the atom
without a space. Each group applies to the statement that the groups before it leave.

| Proof term | Meaning |
| --- | --- |
| `h` | An object assumption, an axiom, a theorem, or a local PRA hypothesis. |
| `thm a₁ … aₘ` | The theorem `thm` applied to PRA arguments, which follow after spaces. This selects the statement and adds no step to the object derivation. |
| `${e}` | Any PRA proof expression `e`. |
| `p(t₁, …, tₙ)` | `p` with its leading universal quantifiers instantiated at the object terms `t₁, …, tₙ`. An item `_` stands for a term that the tactic finds, and a last item `..` for `_` at every remaining leading quantifier. |
| `p[q₁, …, qₙ]` | `p` with its leading premises discharged by the proofs `q₁, …, qₙ`, by modus ponens. |
| `and_left[p]`, `and_right[p]` | The left and the right side of the conjunction that `p` proves. For `A ∧ B ∧ C`, `and_left[and_right[p]]` proves `B`. For an equivalence `A ↔ B` the sides are its directions `A → B` and `B → A`. |
| `or_left[p]`, `or_right[p]` | A proof of `A ∨ B` from a proof `p` of `A`, or of `B`. |
| `false_elim[p]` | A proof of any statement from a proof `p` of `⊥`. |
| `lem` | A proof of `A ∨ ¬ A` by excluded middle, with `A` read from the expected statement. |
| `eq_symm[p]` | `b = a` from a proof `p` of `a = b`. |
| `rfl` | A proof of `t = t`. |
| `⟨a₁, …, aₙ⟩` | A proof of a conjunction from proofs of its parts, or of an existential statement from a witness term and a proof. A longer list associates to the right. |
| `(p)` | Grouping. An applied theorem that takes a group is written `(thm a₁ … aₘ)(x)`. |

For a theorem `trans : T ⊢ ∀ x y z, le(x, y) → le(y, z) → le(x, z)`, the proof term
`trans(a, b, c)[hab, hbc]` proves `le(a, c)` from `hab : le(a, b)` and `hbc : le(b, c)`.

The groups follow the statement from left to right. A parenthesis group needs a statement that
starts with a universal quantifier, and a bracket group needs one that starts with a premise:
for `h : ∀ x, P(x) → ∀ y, Q(x, y)`, the instance at `a` and `b` is `h(a)[hp](b)`. Adjacent
groups of one kind can be merged, so `h(a)(b)` is `h(a, b)`. A group opens the definition at the
head of the statement when it needs the body. A proof inside brackets may state its premise
with definitions opened or closed.

A bracket group discharges an implication premise. For `h : A ∨ B` and `hn : ¬ A`,
`h[hn]` proves `B` by disjunction elimination. To use both branches, write
`pcases h with ha | hb`. A side of a conjunction or a direction of an equivalence is taken
with `and_left` or `and_right` before its premise is discharged: for `iff : ∀ x, P(x) ↔ Q(x)`, the proof term `and_left[iff(a), hp]`
proves `Q(a)` from `hp : P(a)`. An existential statement is taken apart with `pcases`.

The rules `and_left`, `and_right`, `or_left`, `or_right`, `false_elim`, `eq_symm`, and `rfl`
have the names of the PRA proof rules for `∧`, `∨`, `False`, and `=`, and do for first-order
statements what those do for PRA statements. PRA applies a rule by juxtaposition, as in
`and_left (iff a) hp`; a first-order rule takes the same proofs in brackets, because its
arguments are first-order proofs. The formulas of a rule are never written.

- `and_left[p]`, `and_right[p]`, and `eq_symm[p]` read the proof `p` on its own, so the terms
  of `p` are written or determined inside `p`. They open the definition at the head of its
  statement when needed. Further items and groups apply to the result: `and_left[p][q]` is
  `and_left[p, q]`.
- `or_left[p]`, `or_right[p]`, `false_elim[p]`, and `rfl` prove the statement that their
  position expects, like an introduction, and nothing follows them.

A term is supplied only at a quantifier that stands at the front of the statement. For
`h : P → ∀ x, Q(x)`, the proof of `P` comes first, as in `h[hp](t)`, and `h(t)` is an error
that shows the premise.

An item `_` in parentheses stands for a term that the tactic finds, and `..` as the last item
stands for `_` at every remaining leading quantifier: `trans(..)[hab, hbc]`. The terms are
found by matching each premise against the statement of the proof supplied for it, and the
resulting statement against the statement that the position expects: the goal of `pexact` and
`papply`, the stated formula of `phave h : A := p`, or the premise that a bracket item
discharges. The statements matched against are complete, so the terms are determined, and the
proof is then checked exactly as if the terms were written. A term that these statements do not
determine is an error, and the term has to be written. In `pcases p with pat` and
`phave h := p` no statement is expected, so the supplied proofs must determine every term.

An introduction `⟨a₁, …, aₙ⟩` is read against the statement that its position requires: the
goal of `pexact`, the stated formula of `phave h : A := ⟨…⟩`, or the premise that a bracket
item discharges. Each item is a term where that statement is existential and a proof where it
is a conjunction.

`rfl`, `or_left[p]`, `or_right[p]`, and `false_elim[p]` are read against the required
statement in the same way, so they stand where an introduction can stand. Together with the
groups, a proof term can express every introduction and elimination rule of the connectives
that binds no variable and no assumption. The rules that bind one are tactics: `pintro` for
`→` and `∀`, and `pcases` for `∨` and `∃`.

An item that is read against its premise says nothing about a term left out with `_` or `..`:
in `h(_)[rfl]` the term is found from the other proofs and from the expected statement, and
`rfl` is read afterwards.

Each PRA argument of `thm a₁ … aₘ` is read by the declared type of the parameter it
fills, exactly as for a definition: the term reading for a term parameter, the formula
reading for a formula parameter, and the PRA reading for any other parameter. The parameters
of a theorem are its declaration parameters followed by the universal quantifiers at the front
of its statement. A local PRA hypothesis applied to arguments, such as `h n`, takes PRA
arguments.
Names in a proof term resolve like PRA names, through the current namespace and the open
scopes: an axiom is the theorem `T.ax` that the theory declaration proved, so it is written
`T.ax`, or `ax` inside `namespace T` or after `open T`. A theorem of a parent theory is used the
same way; its proof is carried to the goal's theory.

A proof whose statement has PRA antecedents, such as the restriction of an axiom schema, can be
applied to proofs of them as further arguments. Each antecedent that is left out is discharged
from a local PRA hypothesis that states it or by calculation: for an equation `test = 1`, a
hypothesis `a = b` proves the test `eqb a b`, a conjunction `band a b` needs both parts, a
disjunction `bor a b` needs one part, and a test that calculates to `1` is closed. Otherwise the
tactic reports the required equation.

| Tactic | Action |
| --- | --- |
| `pintro x₁ x₂ ...` | Introduce object universal variables (shifting assumptions in `Γ` and binding `xᵢ` at index `0`) or move implication premises into `Γ`. An item may be a pattern of `pcases`, which takes the introduced premise apart at once: `pintro x ⟨y, hy⟩ (h \| k)`. |
| `passumption` | Close the goal using a matching object assumption (or an implication premise in the goal). |
| `pexact p` | Close the goal with the proof term `p`. |
| `pexact ax a₁ … aₘ h` | Close the goal with an axiom schema or a theorem `ax` applied to its parameters, and also to a PRA proof `h` of a PRA antecedent of `ax`, such as the restriction of a schema. |
| `papply p` | Apply the proof term `p` backward, projecting through conjunctions if needed and leaving its remaining premises as subgoals. |
| `pcases p with pat` | Eliminate the statement of the proof term `p` and name its components using a pattern. |
| `pconstructor` | Prove `⊤`, or split `A ∧ B` or `A ↔ B` into two goals. |
| `pleft`, `pright` | Reduce a disjunction goal `A ∨ B` to `A` or `B`. |
| `pexists t₁, …, tₙ` | Provide the object terms `t₁, …, tₙ` as witnesses for an existential goal `∃ x₁ … xₙ, A`. |
| `phave h : A` | Open a subgoal to prove `A`, then add `h : A` to the local assumptions of the main goal. |
| `phave h : A := p` | Add `h : A` to the local assumptions, proved by the proof term `p`. |
| `phave h := p` | Add the statement of the proof term `p` to the local assumptions under the name `h`. |
| `pexfalso` | Replace the current object goal with `⊥`. |
| `pcontradiction` | When the goal is `⊥`, close it by modus ponens among local assumptions; otherwise replace the goal `A` with `¬¬ A`. |

`pcases p with pat` combines elimination and introductions:

- `⟨x, hx⟩` names an existential witness and its property.
- `⟨ha, hb⟩` names the two parts of a conjunction or equivalence.
- `ha | hb` names the assumption in each of two disjunction branches.
- Patterns nest: `⟨x, ⟨ha, hb⟩ | hc⟩` opens an existential and then a disjunction whose first
  branch contains a conjunction. A longer tuple such as `⟨x, ha, hb⟩` associates to the right.
- `_` ignores a component.

When `p` is a local hypothesis, alone or followed by parenthesis groups, the hypothesis is
removed from the resulting branches, so its name can be reused in the pattern. Patterns affect
only the current goal; other pending goals keep their order. Every `pcases` invocation supplies
a `with` pattern.

When `pcontradiction` is used on a goal `A` other than `⊥`, it applies classical
double-negation elimination and leaves `¬ A → ⊥`; follow with `pintro hn` to assume `hn : ¬ A`
with target `⊥`.

```lean
fol_theorem and_symm (p q : formula) : AddTheory ⊢ p ∧ q → q ∧ p := by
  pintro hpq
  pcases hpq with ⟨hp, hq⟩
  pconstructor
  · passumption
  · passumption
```

## Equality and substitution tactics

| Tactic | Action |
| --- | --- |
| `prefl` | Close an equation `t = t` by reflexivity (also discharging any leading implication premises). |
| `psymm` | Replace an equality goal `t = u` with `u = t`. |
| `ptrans u` | Split an equality goal `t = v` into two goals `t = u` and `u = v`. |
| `pcongr` | Reduce `f(t₁, ..., tₙ) = f(u₁, ..., uₙ)` to subgoals `t₁ = u₁`, ..., `tₙ = uₙ`. |
| `prw [r₁, r₂, ...]` | On an equality goal, close it by rewriting both sides with the equations `rᵢ` and comparing the results. On any other goal, rewrite the goal with each rule in turn: an equation rewrites the terms it matches, an equivalence `A ↔ B` rewrites the subformulas it matches. `← r` uses a rule from right to left. |
| `prw [r₁, r₂, ...] at h` | Rewrite the local assumption `h` with each rule in turn, as on a goal that is not an equation. `h` keeps its name and its place among the assumptions, and a rule may use any assumption, including ones introduced after `h`. |
| `prw [D]`, `prw [D] at h` | Open the term or formula definition `D` in the goal or in `h`. |
| `psubst h` | Given an equality proof or assumption `h` of `x = t` for an object variable `x`, replace `x` with `t` throughout the goal formula. |

```lean
fol_theorem le_trans : AddTheory ⊢ ∀ x y z, le(x, y) → le(y, z) → le(x, z) := by
  pintro x y z hxy hyz
  pcases hxy with ⟨a, ha⟩
  pcases hyz with ⟨b, hb⟩
  pexists add(b, a)
  prw [add_assoc, ha, hb]

fol_theorem le_of_eq : AddTheory ⊢ ∀ x y, x = y → le(x, y) := by
  pintro x y h
  psubst h
  pexact le_refl(y)
```

In `prw [r₁, r₂, ...]`, each rule `rᵢ` is a proof term for an equation or an equivalence,
possibly universally quantified, from the theory, local assumptions, or PRA environment. On an
equality goal, universal variables in a rule are matched against subterms from the inside out,
earlier rules normalize later rules in the list, and both sides of the target equation are
rewritten to a common term. On any other goal, each rule rewrites once, in the order written:
an equation replaces every occurrence of the first term it matches, inside relations, equations,
implications, and quantifiers, and an equivalence replaces every subformula it matches, under
binary connectives and quantifiers. A term in the arguments of a definition
that stays closed is rewritten in place, and the definition stays closed. `psubst` replaces an
object variable by a term throughout the goal in one step.

### Opening definitions in proofs

Formula and term definitions stay closed in proof goals until a tactic needs to inspect their
body. A use of a definition with places keeps in front the substitution that fills the places;
a substitution applied to the goal changes the terms at the places and the parameters. A goal
therefore keeps the
names it was written with, and the goal display shows the same code the tactics hold:

- Connective-directed tactics (`pintro`, `pconstructor`, `pleft`, `pright`, `pexists`, `pcases`,
  `papply`, `ptrans`, `psymm`, and `pcongr`) open definitions at the head of the formula they
  inspect while keeping inner definitions closed.
- Matching tactics (`passumption`, `pexact`, and `papply`) reconcile formulas that agree after
  opening definitions, unfolding only at the positions where the two formulas differ.
- `prw [D]` explicitly unfolds `D` in the goal, and `prw [D] at h` unfolds `D` in the local
  assumption `h`.

A proof that needs the body of a definition opens it with `prw [D]`. When a tactic fails with
definitions closed, it runs again with every definition opened, and that run is kept only when it
closes the goal without leaving new goals. For example, `prw [h]` closes an equation whose sides
agree only once a definition is opened, and no opened goal is shown. Setting
`set_option fol.openDefinitions true` opens all definitions eagerly in every step.

## Induction

### First-order induction (`pinduction`)

`pinduction x₁ … xₖ using thm(t₁, …)` applies an induction theorem `thm` to the goal and leaves
the premises of `thm` as goals. `thm` is the theorem of an induction axiom schema or any proved
induction theorem.

```lean
fol_theorem zero_add : AddTheory ⊢ ∀ x, add(zero, x) = x := by
  pintro x
  pinduction x
  · prw [add_zero]
  · pintro k ih
    prw [add_succ, ih]
```

Here `AddTheory.induction` states `p(zero) → (∀ x, p(x) → p(succ(x))) → ∀ x, p(x)`. Its two
premises are the two goals: the base case `add(zero, zero) = zero`, and the step case
`∀ x, add(zero, x) = x → add(zero, succ(x)) = succ(x)`, which starts with `pintro k ih`.

A proved theorem is applied in the same way:

```lean
fol_theorem finiteOrdinal_induction (P : formula of 1) : ZF ⊢
    (∀ z, empty z → P(z)) →
    (∀ j k, finiteOrdinal j → successor j k → P(j) → P(k)) →
    ∀ n, finiteOrdinal n → P(n) := ...

fol_theorem mem_of_finiteOrdinal_of_inductiveSet : ZF ⊢ ∀ a, inductiveSet a →
    ∀ n, finiteOrdinal n → n ∈ a := by
  pintro a ha n fn
  pinduction n using finiteOrdinal_induction
  · pintro z hz
    ...
  · pintro j k fj step ih
    ...
  · pexact fn
```

- Each `xᵢ` must be an introduced object variable. Introduce the induction variable and its side
  condition with `pintro` first, as `n` and `fn` above.
- `using thm` names the induction theorem. It is optional when the axioms of the theory and its
  parents contain a single induction schema, of the form `p(b) → (∀ x, p(x) → p(t)) → ∀ x, p(x)`
  or of the strong form `(∀ x, H(x) → p(x)) → ∀ x, p(x)`; the tactic then applies that schema.
- `thm` has one parameter, a formula with `k` places. The tactic fills it with the current goal,
  read as a formula in `x₁, …, xₖ`, so the proof never writes that formula.
- The universal quantifiers in front of the conclusion of `thm` are instantiated in order. The
  last `k` take the induction variables. Each quantifier before them takes a term from the
  parentheses, and the parentheses are left out when there is no such quantifier. For
  `ordinal_induction : ∀ d, ordinal d → … → ∀ i, i ∈ d → P(i)`, write
  `pinduction i using ordinal_induction(d)`.
- Every first-order premise of `thm` becomes a goal, in the order of the statement: the cases of
  the induction, and any side condition such as `finiteOrdinal n`. Each goal is the premise as
  the theorem states it, so a case that introduces a variable and an induction hypothesis starts
  with `pintro`.
- Every term and every side condition is written in the proof. The tactic takes the terms from
  the parentheses and the variable list only, and each side condition is closed by its own bullet.
- A restriction that a schema declares with `assuming` is a PRA antecedent of its theorem. It is
  discharged like any PRA antecedent: from a local PRA hypothesis or by calculation. A restriction
  on quantifier-freeness holds for a formula `${P}(x)` whenever
  `FOL.Formula.isQuantifierFree L P = 1` is a hypothesis, because substitution preserves
  quantifier-freeness.
- Surrounding local assumptions remain fixed in the context across all goals. If an assumption
  depends on an induction variable, leave it as an implication in the goal before calling
  `pinduction` so that it is part of the formula of the induction.

### Meta-level family induction (`sigma_induction`)

Because `FOL.Provable L T A` is an existential statement (`∃ p, Proof L T p A`) with a
quantifier-free matrix, families of theorems parameterized by a PRA number `n : Nat` can be proved
using `sigma_induction`:

```lean
fol_theorem iter_succ_refl (n : Nat) :
    AddTheory ⊢
      ${iter (FOL.Term.app Arith.language 0) n (FOL.Term.const Arith.language 0)} =
      ${iter (FOL.Term.app Arith.language 0) n (FOL.Term.const Arith.language 0)} := by
  sigma_induction n with k ih
  · prefl
  · rw [iter_succ (FOL.Term.app Arith.language 0)]
    pcongr
    exact ih
```

In the `succ k ih` branch, `ih` is a PRA hypothesis proving the `k` instance, which can be passed to
`exact`, `pexact`, or `papply`. The witness compiler extracts a primitive-recursive derivation
constructor and checks its validity proof in the PRA core checker.

## Symbolic calculation hooks

Proof steps frequently compare formula codes after substitution or definition unfolding. The
symbolic evaluator in `Reduction` proves these code equations automatically and provides three
registration hooks for custom syntax builders:

- `registerClosedTerm symbol thm`: register a theorem
  `thm (f : Nat → Nat) : ∀ xs, FOL.Term.subst f L (symbol xs) = symbol xs` so that `symbol xs`
  is treated as a closed term with no free object variables.
- `registerCalculation thm`: register a quantifier-free numerical equation `∀ xs, lhs = rhs`
  without proof premises as a reduction rule during symbolic syntax calculation.
- `registerFormulaBuilder symbol thm`: register a substitution theorem (for `FOL.Formula.subst`
  or `FOL.Formula.substWithDepth`) for a custom numerical formula constructor `symbol` so the
  frontend tracks its term arguments across substitutions while keeping `symbol` closed.
