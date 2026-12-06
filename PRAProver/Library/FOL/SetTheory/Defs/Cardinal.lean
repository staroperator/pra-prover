module

public import PRAProver.Library.FOL.SetTheory.Defs.Function
public import PRAProver.Library.FOL.SetTheory.Defs.Ordinal

/-!
# Cardinal comparisons and initial ordinals

- `injectsInto(a, b)` and `equinumerous(a, b)` compare sets by injections and bijections.
- `strictlyInjectsInto(a, b)` says that `a` is strictly smaller than `b`.
- `cardinal(k)` and `successorCardinal(k, s)` describe initial ordinals and their successors.
- `cofinalMap(f, b, a)`, `cofinality(a, c)`, and `regularCardinal(k)` describe cofinal maps
  between ordinals, the cofinality of an ordinal, and regular cardinals.
- `hartogs(a, h)` says that the members of h are the ordinals that inject into a.
- `aleph(i, k)` says that `k` is the infinite initial ordinal with index `i`, written `ℵ_i`.
- `infinite(a)` says that no finite ordinal is equinumerous with `a`.
- `countable(a)` says that `a` injects into the set of finite ordinals.
- `dedekindInfinite(a)` says that `a` is equinumerous with a proper subset of itself.
-/

pra

namespace FOL

namespace SetTheory

fol_def injectsInto over SetTheory : formula of 2 := fun a b =>
  ∃ f, injectiveGraph(f, a, b)

fol_def equinumerous over SetTheory : formula of 2 := fun a b =>
  ∃ f, bijectiveGraph(f, a, b)

/-- The set `a` injects into `b`, and `b` does not inject into `a`. By the
Cantor–Schröder–Bernstein theorem, this says that `a` injects into `b` and the two sets are not
equinumerous. -/
fol_def strictlyInjectsInto over SetTheory : formula of 2 := fun a b =>
  injectsInto(a, b) ∧ ¬ injectsInto(b, a)

fol_def cardinal over SetTheory : formula of 1 := fun k =>
  ordinal k ∧ ∀ j, j ∈ k → ¬ equinumerous(j, k)

fol_def successorCardinal over SetTheory : formula of 2 := fun k s =>
  cardinal(k) ∧ cardinal(s) ∧ k ∈ s ∧ ∀ j, j ∈ s → k ∈ j → ¬ cardinal(j)

/-- The graph `f` maps the ordinal `b` into the ordinal `a`, and every member of `a` is below
or equal to some value of `f`. -/
fol_def cofinalMap over SetTheory : formula of 3 := fun f b a =>
  functionOn f b ∧ (∀ i y, i ∈ b → valueAt f i y → y ∈ a) ∧
    ∀ x, x ∈ a → ∃ i y, i ∈ b ∧ valueAt f i y ∧ (x ∈ y ∨ x = y)

/-- The cofinality `c` of the ordinal `a` is the least ordinal with a cofinal map into `a`. -/
fol_def cofinality over SetTheory : formula of 2 := fun a c =>
  (leastOrdinal (fun b => ∃ f, cofinalMap(f, b, a)))(c)

fol_def infinite over SetTheory : formula of 1 := fun a =>
  ¬ ∃ n, finiteOrdinal n ∧ equinumerous(n, a)

/-- A regular cardinal is an infinite initial ordinal that is its own cofinality. -/
fol_def regularCardinal over SetTheory : formula of 1 := fun k =>
  cardinal(k) ∧ infinite(k) ∧ cofinality(k, k)

/-- The set `a` injects into the set `w` of finite ordinals. A finite set is countable in this
sense. -/
fol_def countable over SetTheory : formula of 1 := fun a =>
  ∃ w, omega(w) ∧ injectsInto(a, w)

/-- The set `a` is Dedekind-infinite: it is equinumerous with a subset `b` of itself other than
`a`. -/
fol_def dedekindInfinite over SetTheory : formula of 1 := fun a =>
  ∃ b, subset b a ∧ ¬ b = a ∧ equinumerous(a, b)

/-- The members of the Hartogs ordinal of `a` are the ordinals that inject into `a`. -/
fol_def hartogs over SetTheory : formula of 2 := fun a h =>
  ordinal h ∧ ∀ i, i ∈ h ↔ ordinal i ∧ injectsInto(i, a)

/-- `k` is the infinite initial ordinal with index `i`, written `ℵ_i`: some function `f` on the
ordinal `i` lists the infinite initial ordinals below `k` in increasing order. So `ℵ_0` is ω,
and `ℵ_i` is the least infinite initial ordinal above every `ℵ_j` with `j` in `i`. -/
fol_def aleph over SetTheory : formula of 2 := fun i k =>
  ordinal i ∧ cardinal(k) ∧ infinite(k) ∧ ∃ f, functionOn f i ∧
    (∀ j y, j ∈ i → valueAt f j y → cardinal(y) ∧ infinite(y) ∧ y ∈ k) ∧
    (∀ j l y z, l ∈ i → j ∈ l → valueAt f j y → valueAt f l z → y ∈ z) ∧
    ∀ y, y ∈ k → cardinal(y) → infinite(y) → ∃ j, j ∈ i ∧ valueAt f j y

end SetTheory

end FOL

end
