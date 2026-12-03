module

public import PRAProver.Library.FOL.SetTheory.Defs.Nat.Arithmetic

/-!
# Numerical formula constructors in the language of set theory

There are no function symbols, so every term is a variable and its code is its de Bruijn
index. The code for falsity is the empty ordinal. The other constructors use the numerical
encoding of `Formula.equal`, `Formula.rel`, `Formula.imp` and `Formula.all` specialized
to the single binary relation of membership.
-/

pra

namespace FOL

namespace SetTheory

/-- `equalCode i j e` builds the equality code 6 · pair(i, j) + 1. -/
fol_def equalCode over SetTheory : term → term → term → formula := fun i j e =>
  ∃ p six n, (natPair i j p) ∧ (natNum 6 six) ∧ (natMul six p n) ∧ (successor n e)

/-- `memCode i j e` builds the membership code 6 · pair(i, j) + 4. -/
fol_def memCode over SetTheory : term → term → term → formula := fun i j e =>
  ∃ p six n three k,
    (natPair i j p) ∧ (natNum 6 six) ∧ (natMul six p n) ∧ (natNum 3 three) ∧
      (natAdd n three k) ∧ (successor k e)

/-- `impCode p q e` builds the implication code 3 · pair(p, q) + 2. -/
fol_def impCode over SetTheory : term → term → term → formula := fun p q e =>
  ∃ r three n k, (natPair p q r) ∧ (natNum 3 three) ∧ (natMul three r n) ∧
    (successor n k) ∧ (successor k e)

/-- `allCode p e` builds the universal-quantifier code 3 · p + 3. -/
fol_def allCode over SetTheory : term → term → formula := fun p e =>
  ∃ three n, (natNum 3 three) ∧ (natMul three p n) ∧ (natAdd n three e)

end SetTheory

end FOL

end
