module

public import PRAProver.Library.FOL.SetTheory.Defs.FOL.Syntax
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Nat.Arithmetic

/-!
# Numerical formula codes and finite ordinal arithmetic

This module relates external PRA formula codes in the membership language to internal finite
ordinals in ZF. Finite ordinal arithmetic gives codes for the syntax constructors and shows
that each subformula code lies strictly below the code of its compound formula, which gives a
membership bound for induction on formula codes.
-/

@[expose] public section

pra

/-!
## External formula code equations
The equations below give the exact codes of the two constants, the two kinds of atom, the three
binary connectives, and the two quantifiers in the membership language.
-/

namespace FOL.SetTheory

theorem falsum_code : Formula.falsum = 0 := rfl

theorem verum_code : Formula.verum = 1 := rfl

theorem equal_code : ∀ i j, Formula.equal language i j = 12 * pair i j + 2 := by
  intro i j
  rw [Formula.equal, relationCount_language, relationFamilyCount_language, add_zero,
    ← mul_assoc 6 2 (pair i j)]
  rfl

theorem mem_code : ∀ i j, Formula.rel language language.mem (pair i j) = 12 * pair i j + 8 := by
  intro i j
  rw [Formula.rel, relationCount_language, relationFamilyCount_language]
  change S (S (6 * (2 * pair i j + 1))) = 12 * pair i j + 8
  rw [mul_add_left_distrib, ← mul_assoc 6 2 (pair i j)]
  rfl

theorem imp_code : ∀ p q, Formula.imp p q = 6 * pair p q + 3 := fun p q => rfl

theorem conj_code : ∀ p q, Formula.conj p q = 6 * pair p q + 4 := fun p q => rfl

theorem disj_code : ∀ p q, Formula.disj p q = 6 * pair p q + 5 := fun p q => rfl

theorem all_code : ∀ p, Formula.all p = 6 * p + 6 := fun p => rfl

theorem ex_code : ∀ p, Formula.ex p = 6 * p + 7 := fun p => rfl

/-- The left variable index comes first, as shown for the index pairs (0, 1) and (1, 0). -/
theorem mem_codes_zero_one :
    Formula.rel language language.mem (pair 0 1) = 20 ∧ Formula.rel language language.mem
      (pair 1 0) = 32 := by
  exact ⟨mem_code 0 1, mem_code 1 0⟩

end FOL.SetTheory

namespace FOL

namespace ZF

open SetTheory

fol_theorem natNumStep_unique (P : formula of 1) : ZF ⊢
    (∀ m l, P(m) → P(l) → m = l) →
    ∀ x y, natNumStep P x → natNumStep P y → x = y := by
  pintro unique x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
  phave same := unique(a, b)[ha, hb]
  prw [← same] at hy
  pexact successor_unique(a, x, y)[hx, hy]

fol_theorem natNum_unique (k : Nat) : ZF ⊢ ∀ x y, natNum k x → natNum k y → x = y := by
  sigma_induction k with i ih
  · pexact natZero_unique
  · papply (natNumStep_unique (fun n => (natNum i n)))
    exact ih

fol_theorem exists_natNum_zero : ZF ⊢ ∃ z, finiteOrdinal z ∧ natNum 0 z := by
  pcases ZF.emptySet with ⟨z, hz⟩
  pexact ⟨z, finiteOrdinal_empty(z)[hz], hz⟩

fol_theorem exists_natNumStep (P : formula of 1) : ZF ⊢
    (∃ m, finiteOrdinal m ∧ P(m)) →
    ∃ n, finiteOrdinal n ∧ natNumStep P n := by
  pintro ⟨m, hm, hp⟩
  pcases exists_finiteOrdinal_successor(m)[hm] with ⟨n, hn, succ⟩
  pexact ⟨n, hn, m, hp, succ⟩

fol_theorem exists_natNum (k : Nat) : ZF ⊢ ∃ n, finiteOrdinal n ∧ natNum k n := by
  sigma_induction k with i ih
  · pexact exists_natNum_zero
  · papply (exists_natNumStep (fun n => (natNum i n)))
    exact ih

fol_theorem natNum_three_unique : ZF ⊢ ∀ x y, natNum 3 x → natNum 3 y → x = y := by
  pexact (natNum_unique 3)

fol_theorem exists_natNum_three : ZF ⊢ ∃ n, finiteOrdinal n ∧ natNum 3 n := by
  pexact (exists_natNum 3)

fol_theorem natNum_six_unique : ZF ⊢ ∀ x y, natNum 6 x → natNum 6 y → x = y := by
  pexact (natNum_unique 6)

fol_theorem exists_natNum_six : ZF ⊢ ∃ n, finiteOrdinal n ∧ natNum 6 n := by
  pexact (exists_natNum 6)

fol_theorem mulAddCode_unique (k j : Nat) : ZF ⊢
    ∀ p x y, mulAddCode k j p x → mulAddCode k j p y → x = y := by
  pintro p x y ⟨a, t, n, ha, ht, hn, hx⟩ ⟨b, u, m, hb, hu, hm, hy⟩
  phave stride := (natNum_unique k)(a, b)[ha, hb]
  phave tag := (natNum_unique j)(t, u)[ht, hu]
  prw [← stride] at hm
  phave product := natMul_unique(a, p, n, m)[hn, hm]
  prw [← product, ← tag] at hy
  pexact natAdd_unique(n, t, x, y)[hx, hy]

fol_theorem exists_mulAddCode (k j : Nat) : ZF ⊢ ∀ p, finiteOrdinal p →
    ∃ e, finiteOrdinal e ∧ mulAddCode k j p e := by
  pintro p hp
  pcases (exists_natNum k) with ⟨a, fa, ha⟩
  pcases (exists_natNum j) with ⟨t, ft, ht⟩
  pcases exists_natMul(a, p)[fa, hp] with ⟨n, fn, mul⟩
  pcases exists_natAdd(n, t)[fn, ft] with ⟨e, fe, add⟩
  pexact ⟨e, fe, a, t, n, ha, ht, mul, add⟩

fol_theorem formulaNodeCode_unique (j : Nat) : ZF ⊢
    ∀ p x y, formulaNodeCode j p x → formulaNodeCode j p y → x = y := by
  pintro p x y ⟨n, hn, hx⟩ ⟨m, hm, hy⟩
  phave same := (mulAddCode_unique 6 j)(p, n, m)[hn, hm]
  prw [← same] at hy
  pexact successor_unique(n, x, y)[hx, hy]

fol_theorem exists_formulaNodeCode (j : Nat) : ZF ⊢ ∀ p, finiteOrdinal p →
    ∃ e, finiteOrdinal e ∧ formulaNodeCode j p e := by
  pintro p hp
  pcases (exists_mulAddCode 6 j)(p)[hp] with ⟨n, fn, hn⟩
  pcases exists_finiteOrdinal_successor(n)[fn] with ⟨e, fe, next⟩
  pexact ⟨e, fe, n, hn, next⟩

fol_theorem finiteOrdinal_of_formulaNodeCode (j : Nat) : ZF ⊢
    ∀ p e, formulaNodeCode j p e → finiteOrdinal e := by
  pintro p e ⟨m, ⟨a, t, n, _, _, _, add⟩, next⟩
  pexact finiteOrdinal_successor(m, e)[finiteOrdinal_of_natAdd_result(n, t, m)[add], next]

fol_theorem formulaNodeCode_child_mem (j : Nat) : ZF ⊢
    ∀ p e, formulaNodeCode j p e → p ∈ e := by
  pintro p e ⟨m, ⟨a, t, n, ⟨b, _, succ⟩, _, mul, add⟩, next⟩
  phave pn := natMul_right_mem_or_eq(a, p, n, b)[mul, successor_mem_self(b, a)[succ]]
  phave nm := and_left[natAdd_left_mem_or_eq(n, t, m)[add]]
  phave fm := finiteOrdinal_of_natAdd_result(n, t, m)[add]
  pexact and_right[next(p), mem_or_eq_trans_of_ordinal(p, n, m)[and_left[fm], pn, nm]]

fol_theorem binaryCode_unique (j : Nat) : ZF ⊢
    ∀ p q x y, binaryCode j p q x → binaryCode j p q y → x = y := by
  pintro p q x y ⟨r, hr, hx⟩ ⟨s, hs, hy⟩
  phave same := natPair_unique(p, q, r, s)[hr, hs]
  prw [← same] at hy
  pexact (formulaNodeCode_unique j)(r, x, y)[hx, hy]

fol_theorem exists_binaryCode (j : Nat) : ZF ⊢ ∀ p q, finiteOrdinal p → finiteOrdinal q →
    ∃ e, finiteOrdinal e ∧ binaryCode j p q e := by
  pintro p q hp hq
  pcases exists_natPair(p, q)[hp, hq] with ⟨r, fr, pair⟩
  pcases (exists_formulaNodeCode j)(r)[fr] with ⟨e, fe, node⟩
  pexact ⟨e, fe, r, pair, node⟩

fol_theorem finiteOrdinal_of_binaryCode (j : Nat) : ZF ⊢
    ∀ p q e, binaryCode j p q e → finiteOrdinal e := by
  pintro p q e ⟨r, _, node⟩
  pexact (finiteOrdinal_of_formulaNodeCode j)(r, e)[node]

fol_theorem binaryCode_children_mem (j : Nat) : ZF ⊢
    ∀ p q e, binaryCode j p q e → p ∈ e ∧ q ∈ e := by
  pintro p q e ⟨r, pair, node⟩
  phave re := (formulaNodeCode_child_mem j)(r, e)[node]
  phave fe := (finiteOrdinal_of_formulaNodeCode j)(r, e)[node]
  pcases natPair_arguments_mem_or_eq(p, q, r)[pair] with ⟨pr, qr⟩
  phave before : ∀ x, x ∈ r ∨ x = r → x ∈ e
  · pintro x h
    pcases h with member | same
    · pexact mem_of_mem_of_ordinal(e, r, x)[and_left[fe], re, member]
    · psubst same
      pexact re
  pexact ⟨before(p)[pr], before(q)[qr]⟩

fol_theorem atomCode_unique (j : Nat) : ZF ⊢
    ∀ a b x y, atomCode j a b x → atomCode j a b y → x = y := by
  pintro a b x y ⟨p, q, hp, hq, hx⟩ ⟨r, s, hr, hs, hy⟩
  phave pair := natPair_unique(a, b, p, r)[hp, hr]
  prw [← pair] at hs
  phave same := (mulAddCode_unique 2 j)(p, q, s)[hq, hs]
  prw [← same] at hy
  pexact (formulaNodeCode_unique 1)(q, x, y)[hx, hy]

fol_theorem exists_atomCode (j : Nat) : ZF ⊢ ∀ a b, finiteOrdinal a → finiteOrdinal b →
    ∃ e, finiteOrdinal e ∧ atomCode j a b e := by
  pintro a b ha hb
  pcases exists_natPair(a, b)[ha, hb] with ⟨p, fp, pair⟩
  pcases (exists_mulAddCode 2 j)(p)[fp] with ⟨q, fq, tag⟩
  pcases (exists_formulaNodeCode 1)(q)[fq] with ⟨e, fe, node⟩
  pexact ⟨e, fe, p, q, pair, tag, node⟩

fol_theorem finiteOrdinal_of_atomCode (j : Nat) : ZF ⊢
    ∀ a b e, atomCode j a b e → finiteOrdinal e := by
  pintro a b e ⟨p, q, _, _, node⟩
  pexact (finiteOrdinal_of_formulaNodeCode 1)(q, e)[node]

fol_theorem equalCode_unique : ZF ⊢ ∀ p q x y, equalCode p q x → equalCode p q y → x = y := by
  pexact (atomCode_unique 0)

fol_theorem exists_equalCode : ZF ⊢ ∀ p q, finiteOrdinal p → finiteOrdinal q →
    ∃ e, finiteOrdinal e ∧ equalCode p q e := by
  pexact (exists_atomCode 0)

fol_theorem finiteOrdinal_of_equalCode : ZF ⊢ ∀ p q e, equalCode p q e → finiteOrdinal e := by
  pexact (finiteOrdinal_of_atomCode 0)

fol_theorem memCode_unique : ZF ⊢ ∀ p q x y, memCode p q x → memCode p q y → x = y := by
  pexact (atomCode_unique 1)

fol_theorem exists_memCode : ZF ⊢ ∀ p q, finiteOrdinal p → finiteOrdinal q →
    ∃ e, finiteOrdinal e ∧ memCode p q e := by
  pexact (exists_atomCode 1)

fol_theorem finiteOrdinal_of_memCode : ZF ⊢ ∀ p q e, memCode p q e → finiteOrdinal e := by
  pexact (finiteOrdinal_of_atomCode 1)

fol_theorem impCode_unique : ZF ⊢ ∀ p q x y, impCode p q x → impCode p q y → x = y := by
  pexact (binaryCode_unique 2)

fol_theorem exists_impCode : ZF ⊢ ∀ p q, finiteOrdinal p → finiteOrdinal q →
    ∃ e, finiteOrdinal e ∧ impCode p q e := by
  pexact (exists_binaryCode 2)

fol_theorem finiteOrdinal_of_impCode : ZF ⊢ ∀ p q e, impCode p q e → finiteOrdinal e := by
  pexact (finiteOrdinal_of_binaryCode 2)

fol_theorem impCode_children_mem : ZF ⊢ ∀ p q e, impCode p q e → p ∈ e ∧ q ∈ e := by
  pexact (binaryCode_children_mem 2)

fol_theorem conjCode_unique : ZF ⊢ ∀ p q x y, conjCode p q x → conjCode p q y → x = y := by
  pexact (binaryCode_unique 3)

fol_theorem exists_conjCode : ZF ⊢ ∀ p q, finiteOrdinal p → finiteOrdinal q →
    ∃ e, finiteOrdinal e ∧ conjCode p q e := by
  pexact (exists_binaryCode 3)

fol_theorem finiteOrdinal_of_conjCode : ZF ⊢ ∀ p q e, conjCode p q e → finiteOrdinal e := by
  pexact (finiteOrdinal_of_binaryCode 3)

fol_theorem conjCode_children_mem : ZF ⊢ ∀ p q e, conjCode p q e → p ∈ e ∧ q ∈ e := by
  pexact (binaryCode_children_mem 3)

fol_theorem disjCode_unique : ZF ⊢ ∀ p q x y, disjCode p q x → disjCode p q y → x = y := by
  pexact (binaryCode_unique 4)

fol_theorem exists_disjCode : ZF ⊢ ∀ p q, finiteOrdinal p → finiteOrdinal q →
    ∃ e, finiteOrdinal e ∧ disjCode p q e := by
  pexact (exists_binaryCode 4)

fol_theorem finiteOrdinal_of_disjCode : ZF ⊢ ∀ p q e, disjCode p q e → finiteOrdinal e := by
  pexact (finiteOrdinal_of_binaryCode 4)

fol_theorem disjCode_children_mem : ZF ⊢ ∀ p q e, disjCode p q e → p ∈ e ∧ q ∈ e := by
  pexact (binaryCode_children_mem 4)

fol_theorem allCode_unique : ZF ⊢ ∀ p x y, allCode p x → allCode p y → x = y := by
  pexact (formulaNodeCode_unique 5)

fol_theorem exists_allCode : ZF ⊢ ∀ p, finiteOrdinal p →
    ∃ e, finiteOrdinal e ∧ allCode p e := by
  pexact (exists_formulaNodeCode 5)

fol_theorem finiteOrdinal_of_allCode : ZF ⊢ ∀ p e, allCode p e → finiteOrdinal e := by
  pexact (finiteOrdinal_of_formulaNodeCode 5)

fol_theorem allCode_child_mem : ZF ⊢ ∀ p e, allCode p e → p ∈ e := by
  pexact (formulaNodeCode_child_mem 5)

fol_theorem exCode_unique : ZF ⊢ ∀ p x y, exCode p x → exCode p y → x = y := by
  pexact (formulaNodeCode_unique 6)

fol_theorem exists_exCode : ZF ⊢ ∀ p, finiteOrdinal p →
    ∃ e, finiteOrdinal e ∧ exCode p e := by
  pexact (exists_formulaNodeCode 6)

fol_theorem finiteOrdinal_of_exCode : ZF ⊢ ∀ p e, exCode p e → finiteOrdinal e := by
  pexact (finiteOrdinal_of_formulaNodeCode 6)

fol_theorem exCode_child_mem : ZF ⊢ ∀ p e, exCode p e → p ∈ e := by
  pexact (formulaNodeCode_child_mem 6)

fol_theorem exists_mem_of_natNum_three : ZF ⊢
    ∀ three, natNum 3 three → ∃ two, two ∈ three := by
  pintro three ⟨two, _, next⟩
  pexact ⟨two, successor_mem_self(two, three)[next]⟩

end ZF

end FOL

end
