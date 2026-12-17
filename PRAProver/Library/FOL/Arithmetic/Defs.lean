module

public import PRAProver.Library.FOL.DSL.Numeral

/-!
# The first-order theories of arithmetic

- `Arithmetic` has zero (`0`), successor (`succ`), addition (`+`), multiplication (`*`), and `<`.
- `Arithmetic.hasHierarchy p l` checks if formula `p` is in arithmetic hierarchy level `l`.
- `ArithmeticBase` has the successor axioms, defining equations for `+` and `*`, and the additive
  axiom for `<`. `Q` adds the predecessor axiom, `ISigma₁` adds Σ₁ induction, and `PA` adds full
  first-order induction. Induction allows free parameters.
- `ArithmeticBase.le_iff_exists_add` proves that `x ≤ y` holds exactly when some `z` satisfies
  `z + x = y`.
-/

namespace FOL

public meta section

open Lean Elab Command PRAProver.Surface

open PRAProver.Library.FOL.DSL

syntax:65 folTerm:65 " + " folTerm:66 : folTerm
syntax:70 folTerm:70 " * " folTerm:71 : folTerm
syntax:50 folTerm " ≤ " folTerm : folFormula
syntax:50 folTerm " < " folTerm : folFormula

macro_rules
  | `(folTerm| $a:folTerm + $b:folTerm) => `(folTerm| add($a, $b))
  | `(folTerm| $a:folTerm * $b:folTerm) => `(folTerm| mul($a, $b))
  | `(folFormula| $a:folTerm ≤ $b:folTerm) =>
    `(folFormula| lt($a, succ($b)))
  | `(folFormula| $a:folTerm < $b:folTerm) =>
    `(folFormula| lt($a, $b))

/-- Display `add` and `mul` as `+` and `*`. -/
@[fol_term_display add, fol_term_display mul]
def displayArithmeticTerm : TermDisplay := fun L term t => do
  let .app i args := t | return none
  match L.functions[i]?, args with
  | some (`add, 2), [a, b] =>
    return some (65, ← `(folTerm| $(← term a 65):folTerm + $(← term b 66):folTerm))
  | some (`mul, 2), [a, b] =>
    return some (70, ← `(folTerm| $(← term a 70):folTerm * $(← term b 71):folTerm))
  | _, _ => return none

end

pra

/-! ## Language of arithmetic -/

/-- The language of arithmetic, with `zero` (`0`), `succ`, `add` (`+`), `mul` (`*`), and `lt`
(`<`). -/
fol_language Arithmetic where
  constant zero
  function succ of 1
  function add of 2
  function mul of 2
  relation lt of 2

namespace Arithmetic

theorem constants_pos : 0 < Language.constants language := by
  rw [constants_language]
  exact lt_succ_self 0

/-- `lt x y` is the atomic formula `x < y`. -/
fol_def lt over Arithmetic : term → term → formula := fun x y => lt(x, y)

/-- `le x y` is the formula `x ≤ y`, defined as `x < succ(y)`. -/
fol_def le over Arithmetic : term → term → formula := fun x y => x < succ(y)

/-!
## Arithmetic hierarchy

Arithmetic hierarchy levels are encoded as natural numbers. For an arithmetic hierarchy level `l`,
`l = 0` is for Δ₀, `l = 2n - 1` is for Σₙ, and `l = 2n` is for Πₙ (`n > 0`).
-/

namespace Hierarchy

/-- Check if a hierarchy level is Σₙ with positive `n`. -/
def isSigma : Nat → Nat := fun l => iter isZero l 0

/-- `Hierarchy.dual` maps hierarchy level Σₙ to Πₙ, Πₙ to Σₙ, and fixes Δ₀. -/
def dual : Nat → Nat := fun l => ite l (ite (isSigma l) (S l) (pred l)) 0

/-- For an unbounded `∀ x, A` at level `l`, return the level at which to check `A`.
Return `0` if `l` excludes unbounded universal quantifiers. -/
def allBodyLevelCode : Nat → Nat := fun l => ite (isSigma l) (pred l) l

/-- For an unbounded `∃ x, A` at level `l`, return the level at which to check `A`.
Return `0` if `l` excludes unbounded existential quantifiers. -/
def exBodyLevelCode : Nat → Nat := fun l => ite (isSigma l) l (l - 3)

/-- Check if a formula has the form `#0 < t` where `#0` does not occur in `t`. -/
def isBound : Nat → Nat := fun p =>
  let args := Formula.arg language p;
  let occursZero := Term.rec isZero (fun _ => 0) (fun j xs =>
    ite (eqb j language.succ) xs (bor (unpairLeft xs) (unpairRight xs))) language;
  band (eqb (Formula.head language p) 6)
    (band (eqb (unpairLeft args) (Term.var language 0))
      (isZero (occursZero (unpairRight args))))

/-- Check if `A` has the form `(#0 < t) → B` where `#0` does not occur in `t`. -/
def isBoundedAll : Nat → Nat := fun A =>
  band (eqb (Formula.head language A) 1) (isBound (unpairLeft (Formula.arg language A)))

/-- Check if `A` is a conjunction in which either side has the form `#0 < t` where `#0` does not
occur in `t`. -/
def isBoundedEx : Nat → Nat := fun A =>
  let args := Formula.arg language A;
  band (eqb (Formula.head language A) 2)
    (bor (isBound (unpairLeft args)) (isBound (unpairRight args)))

end Hierarchy

open Hierarchy

/-- `hasHierarchy p l` checks whether the arithmetic formula `p` belongs to level `l`.

- Atomic formulas, `⊥`, and `⊤` belong to every level. For `A ∧ B` and `A ∨ B`, check both
  formulas at level `l`. For `A → B`, check `A` at `dual l` and `B` at `l`.
- A bounded quantifier leaves the level of its body unchanged. The bound has the form `#0 < t`,
  where `#0` is the quantified variable and does not occur in `t`. For `∀`, the bound is the
  premise of an implication. For `∃`, it can be either side of a conjunction.
- Δ₀ allows only bounded quantifiers. At Σₙ an unbounded `∃` keeps the body at Σₙ, and at Πₙ an
  unbounded `∀` keeps it at Πₙ. For `n > 1`, an unbounded `∀` at Σₙ requires a Πₙ₋₁ body, and
  an unbounded `∃` at Πₙ requires a Σₙ₋₁ body. Σ₁ excludes unbounded `∀` and Π₁ excludes
  unbounded `∃`.
-/
def hasHierarchy : Nat → Nat → Nat := fun p l =>
  let head := Formula.head language;
  let args := Formula.arg language;
  let left := fun q => unpairLeft (args q);
  let right := fun q => unpairRight (args q);
  covrec (fun i history =>
    let q := unpairLeft i;
    let k := unpairRight i;
    let check := fun a c => Sequence.rget history (pair a c);
    let body := args q;
    let checkQuantifierBody := fun bounded c => ite bounded (check body k) (band c (check body c));
    let tag := head q;
    ite (eqb tag 1) (band (check (left q) (dual k)) (check (right q) k))           -- →
      (ite (bor (eqb tag 2) (eqb tag 3)) (band (check (left q) k) (check (right q) k)) -- ∧, ∨
        (ite (eqb tag 4) (checkQuantifierBody (isBoundedAll body) (allBodyLevelCode k))
          (ite (eqb tag 5) (checkQuantifierBody (isBoundedEx body) (exBodyLevelCode k)) 1))))
    (pair p l)

/-- Check if formula `p` is in hierarchy level Σ₁. -/
def isSigma₁ : Nat → Nat := fun p => hasHierarchy p 1

end Arithmetic

/-! ## Theories of arithmetic -/

/-- The base theory of arithmetic, with successor axioms, defining equations for `+` and `*`, and
the additive characterization of `<`. -/
fol_theory ArithmeticBase over Arithmetic where
  /-- Zero is never a successor. -/
  axiom succ_ne_zero := ∀ x, succ(x) ≠ 0
  /-- Successor is injective. -/
  axiom succ_injective := ∀ x y, succ(x) = succ(y) → x = y
  /-- Defining equation of addition at `0`. -/
  axiom add_zero := ∀ x, x + 0 = x
  /-- Defining equation of addition at `succ(y)`. -/
  axiom add_succ := ∀ x y, x + succ(y) = succ(x + y)
  /-- Defining equation of multiplication at `0`. -/
  axiom mul_zero := ∀ x, x * 0 = 0
  /-- Defining equation of multiplication at `succ(y)`. -/
  axiom mul_succ := ∀ x y, x * succ(y) = x * y + x
  /-- Strict order `x < y` holds if and only if `z + succ(x) = y` for some `z`. -/
  axiom lt_iff_exists_add := ∀ x y, x < y ↔ ∃ z, z + succ(x) = y

/-- The first-order theory of Robinson arithmetic `Q`. -/
fol_theory Q over Arithmetic extends ArithmeticBase where
  /-- Every number is either zero or a successor. -/
  axiom zero_or_succ := ∀ x, x = 0 ∨ ∃ y, x = succ(y)

/-- The first-order theory `ISigma₁` (IΣ₁), extending `ArithmeticBase` with induction for Σ₁
formulas. -/
fol_theory ISigma₁ over Arithmetic extends ArithmeticBase where
  /-- First-order induction schema for Σ₁ formulas, allowing free parameters. -/
  axiom sigma₁_induction (p : formula of 1) assuming Arithmetic.hasHierarchy p 1 = 1 :=
    p(0) → (∀ x, p(x) → p(succ(x))) → ∀ x, p(x)

/-- The first-order theory of Peano arithmetic `PA`, extending `ArithmeticBase` with full
first-order induction. -/
fol_theory PA over Arithmetic extends ArithmeticBase where
  /-- Full first-order induction schema. -/
  axiom induction (p : formula of 1) :=
    p(0) → (∀ x, p(x) → p(succ(x))) → ∀ x, p(x)

namespace ArithmeticBase

/-- Non-strict order `x ≤ y` holds if and only if `z + x = y` for some `z`. -/
fol_theorem le_iff_exists_add : ArithmeticBase ⊢ ∀ x y, x ≤ y ↔ ∃ z, z + x = y := by
  pintro x y
  pconstructor
  · pintro h
    pcases and_left[lt_iff_exists_add(x, succ(y)), h] with ⟨z, hz⟩
    prw [add_succ] at hz
    pexact ⟨z, succ_injective(z + x, y)[hz]⟩
  · pintro ⟨z, hz⟩
    papply and_right[lt_iff_exists_add(x, succ(y))]
    pexists z
    prw [add_succ, hz]

fol_theorem exists_add_of_le : ArithmeticBase ⊢ ∀ x y, x ≤ y → ∃ z, z + x = y := by
  pintro x y
  pexact and_left[le_iff_exists_add(x, y)]

fol_theorem exists_add_of_lt : ArithmeticBase ⊢ ∀ x y, x < y → ∃ z, z + succ(x) = y := by
  pintro x y
  pexact and_left[lt_iff_exists_add(x, y)]

end ArithmeticBase

extract_witness FOL.ArithmeticBase.add_succ FOL.ArithmeticBase.add_zero
  FOL.ArithmeticBase.mul_succ FOL.ArithmeticBase.mul_zero FOL.ArithmeticBase.succ_ne_zero

end

end FOL
