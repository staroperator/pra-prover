module

public import PRAProver.Library.FOL.SetTheory.Defs.Nat.Arithmetic

/-!
# Numerical formula constructors in the language of set theory

There are no function symbols, so every term is a variable and its code is its de Bruijn
index. The code for falsity is the empty ordinal. The other constructors use the numerical
formula codes of the shared syntax specialized to the single binary relation of membership.
-/

pra

namespace FOL

namespace SetTheory

/-- The value of `k * p + j` on finite ordinals. -/
fol_def mulAddCode over SetTheory (k j : Nat) : term → term → formula := fun p e =>
  ∃ stride tag n, natNum k stride ∧ natNum j tag ∧ natMul stride p n ∧ natAdd n tag e

/-- The outer code is one successor above the multiple of six plus its positive offset. -/
fol_def formulaNodeCode over SetTheory (j : Nat) : term → term → formula := fun p e =>
  ∃ n, mulAddCode 6 j p n ∧ successor n e

/-- The code for truth is the finite ordinal one. -/
fol_def verumCode over SetTheory : term → formula := fun e => natNum 1 e

/-- Equality and membership have outer offset one. The atom payload is even for equality
and odd for membership. -/
fol_def atomCode over SetTheory (j : Nat) : term → term → term → formula := fun i l e =>
  ∃ p q, natPair i l p ∧ mulAddCode 2 j p q ∧ formulaNodeCode 1 q e

fol_def equalCode over SetTheory : term → term → term → formula := fun i j e => atomCode 0 i j e

fol_def memCode over SetTheory : term → term → term → formula := fun i j e => atomCode 1 i j e

fol_def binaryCode over SetTheory (j : Nat) : term → term → term → formula := fun p q e =>
  ∃ r, natPair p q r ∧ formulaNodeCode j r e

fol_def impCode over SetTheory : term → term → term → formula := fun p q e => binaryCode 2 p q e

fol_def conjCode over SetTheory : term → term → term → formula := fun p q e => binaryCode 3 p q e

fol_def disjCode over SetTheory : term → term → term → formula := fun p q e => binaryCode 4 p q e

fol_def allCode over SetTheory : term → term → formula := fun p e => formulaNodeCode 5 p e

fol_def exCode over SetTheory : term → term → formula := fun p e => formulaNodeCode 6 p e

end SetTheory

end FOL

end
