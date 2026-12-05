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
- `SetTheory.falsum_code`, `SetTheory.equal_code`, `SetTheory.mem_code`, `SetTheory.imp_code`,
  and `SetTheory.all_code` record the numerical encodings of membership-language formulas.
- `ZF.equalCode_unique`, `ZF.memCode_unique`, `ZF.impCode_unique`, and `ZF.allCode_unique` show
  that the components of a formula determine its internal code uniquely.
-/

namespace FOL.SetTheory

theorem falsum_code : Formula.falsum = 0 := rfl

theorem equal_code : ∀ i j, Formula.equal language i j = 6 * pair i j + 1 := by
  intro i j
  rw [Formula.equal, relationCount_language, relationFamilyCount_language, add_zero,
    ← mul_assoc 3 2 (pair i j)]
  rfl

theorem mem_code : ∀ i j, Formula.rel language language.mem (pair i j) = 6 * pair i j + 4 := by
  intro i j
  rw [Formula.rel, relationCount_language, relationFamilyCount_language]
  change S (3 * (2 * pair i j + 1)) = 6 * pair i j + 4
  rw [mul_add_left_distrib, ← mul_assoc 3 2 (pair i j)]
  rfl

theorem imp_code : ∀ p q, Formula.imp p q = 3 * pair p q + 2 := fun p q => rfl

theorem all_code : ∀ p, Formula.all p = 3 * p + 3 := fun p => rfl

/-- The left variable index comes first, as shown for the index pairs (0, 1) and (1, 0). -/
theorem mem_codes_zero_one :
    Formula.rel language language.mem (pair 0 1) = 10 ∧ Formula.rel language language.mem
      (pair 1 0) = 16 := by
  constructor
  · rw [mem_code]
    rfl
  · rw [mem_code]
    rfl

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

fol_theorem natNum_three_unique : ZF ⊢ ∀ x y, natNum 3 x → natNum 3 y → x = y := by
  papply (natNumStep_unique (fun n => (natNum 2 n)))
  papply (natNumStep_unique (fun n => (natNum 1 n)))
  papply (natNumStep_unique (fun n => (natNum 0 n)))
  pexact natZero_unique

fol_theorem natNum_six_unique : ZF ⊢ ∀ x y, natNum 6 x → natNum 6 y → x = y := by
  papply (natNumStep_unique (fun n => (natNum 5 n)))
  papply (natNumStep_unique (fun n => (natNum 4 n)))
  papply (natNumStep_unique (fun n => (natNum 3 n)))
  pexact natNum_three_unique

fol_theorem equalCode_unique : ZF ⊢
    ∀ i j x y, equalCode i j x → equalCode i j y → x = y := by
  pintro i j x y ⟨p, a, n, hp, ha, hn, hx⟩ ⟨q, b, m, hq, hb, hm, hy⟩
  phave paired := natPair_unique(i, j, p, q)[hp, hq]
  phave tag := natNum_six_unique(a, b)[ha, hb]
  prw [← paired, ← tag] at hm
  phave product := natMul_unique(a, p, n, m)[hn, hm]
  prw [← product] at hy
  pexact successor_unique(n, x, y)[hx, hy]

fol_theorem memCode_unique : ZF ⊢
    ∀ i j x y, memCode i j x → memCode i j y → x = y := by
  pintro i j x y hx hy
  pcases hx with ⟨p, a, n, c, k, hp, ha, hn, hc, hk, hx⟩
  pcases hy with ⟨q, b, m, d, l, hq, hb, hm, hd, hl, hy⟩
  phave paired := natPair_unique(i, j, p, q)[hp, hq]
  phave tag := natNum_six_unique(a, b)[ha, hb]
  prw [← paired, ← tag] at hm
  phave product := natMul_unique(a, p, n, m)[hn, hm]
  phave three := natNum_three_unique(c, d)[hc, hd]
  prw [← product, ← three] at hl
  phave shifted := natAdd_unique(n, c, k, l)[hk, hl]
  prw [← shifted] at hy
  pexact successor_unique(k, x, y)[hx, hy]

fol_theorem impCode_unique : ZF ⊢
    ∀ i j x y, impCode i j x → impCode i j y → x = y := by
  pintro i j x y ⟨p, a, n, k, hp, ha, hn, hk, hx⟩ ⟨q, b, m, l, hq, hb, hm, hl, hy⟩
  phave paired := natPair_unique(i, j, p, q)[hp, hq]
  phave tag := natNum_three_unique(a, b)[ha, hb]
  prw [← paired, ← tag] at hm
  phave product := natMul_unique(a, p, n, m)[hn, hm]
  prw [← product] at hl
  phave shifted := successor_unique(n, k, l)[hk, hl]
  prw [← shifted] at hy
  pexact successor_unique(k, x, y)[hx, hy]

fol_theorem allCode_unique : ZF ⊢ ∀ p x y, allCode p x → allCode p y → x = y := by
  pintro p x y ⟨a, n, ha, hn, hx⟩ ⟨b, m, hb, hm, hy⟩
  phave tag := natNum_three_unique(a, b)[ha, hb]
  prw [← tag] at hm
  phave product := natMul_unique(a, p, n, m)[hn, hm]
  prw [← product, ← tag] at hy
  pexact natAdd_unique(n, a, x, y)[hx, hy]

/-!
## Existence of numerical syntax codes in ZF
`ZF.exists_equalCode`, `ZF.exists_memCode`, `ZF.exists_impCode`, and `ZF.exists_allCode`
construct the internal formula codes from finite ordinal components.
-/

fol_theorem exists_natNum_zero : ZF ⊢ ∃ z, finiteOrdinal z ∧ natNum 0 z := by
  pcases ZF.emptySet with ⟨z, hz⟩
  pexact ⟨z, finiteOrdinal_empty(z)[hz], hz⟩

fol_theorem exists_natNumStep (P : formula of 1) : ZF ⊢
    (∃ m, finiteOrdinal m ∧ P(m)) →
    ∃ n, finiteOrdinal n ∧ natNumStep P n := by
  pintro ⟨m, hm, hp⟩
  pcases exists_finiteOrdinal_successor(m)[hm] with ⟨n, hn, succ⟩
  pexact ⟨n, hn, m, hp, succ⟩

fol_theorem exists_natNum_three : ZF ⊢ ∃ three, finiteOrdinal three ∧ natNum 3 three := by
  papply (exists_natNumStep (fun n => (natNum 2 n)))
  papply (exists_natNumStep (fun n => (natNum 1 n)))
  papply (exists_natNumStep (fun n => (natNum 0 n)))
  pexact exists_natNum_zero

fol_theorem exists_natNum_six : ZF ⊢ ∃ six, finiteOrdinal six ∧ natNum 6 six := by
  papply (exists_natNumStep (fun n => (natNum 5 n)))
  papply (exists_natNumStep (fun n => (natNum 4 n)))
  papply (exists_natNumStep (fun n => (natNum 3 n)))
  pexact exists_natNum_three

fol_theorem exists_equalCode : ZF ⊢ ∀ i j, finiteOrdinal i → finiteOrdinal j →
    ∃ e, finiteOrdinal e ∧ equalCode i j e := by
  pintro i j hi hj
  pcases exists_natPair(i, j)[hi, hj] with ⟨p, hp, paired⟩
  pcases exists_natNum_six with ⟨six, hs, sixCode⟩
  pcases exists_natMul(six, p)[hs, hp] with ⟨n, hn, mul⟩
  pcases exists_finiteOrdinal_successor(n)[hn] with ⟨e, he, succ⟩
  pexact ⟨e, he, p, six, n, paired, sixCode, mul, succ⟩

fol_theorem exists_memCode : ZF ⊢ ∀ i j, finiteOrdinal i → finiteOrdinal j →
    ∃ e, finiteOrdinal e ∧ memCode i j e := by
  pintro i j hi hj
  pcases exists_natPair(i, j)[hi, hj] with ⟨p, hp, paired⟩
  pcases exists_natNum_six with ⟨six, hs, sixCode⟩
  pcases exists_natMul(six, p)[hs, hp] with ⟨n, hn, mul⟩
  pcases exists_natNum_three with ⟨three, ht, threeCode⟩
  pcases exists_natAdd(n, three)[hn, ht] with ⟨k, hk, add⟩
  pcases exists_finiteOrdinal_successor(k)[hk] with ⟨e, he, succ⟩
  pexact ⟨e, he, p, six, n, three, k, paired, sixCode, mul, threeCode, add, succ⟩

fol_theorem exists_impCode : ZF ⊢ ∀ p q, finiteOrdinal p → finiteOrdinal q →
    ∃ e, finiteOrdinal e ∧ impCode p q e := by
  pintro p q hp hq
  pcases exists_natPair(p, q)[hp, hq] with ⟨r, hr, paired⟩
  pcases exists_natNum_three with ⟨three, ht, threeCode⟩
  pcases exists_natMul(three, r)[ht, hr] with ⟨n, hn, mul⟩
  pcases exists_finiteOrdinal_successor(n)[hn] with ⟨k, hk, firstSucc⟩
  pcases exists_finiteOrdinal_successor(k)[hk] with ⟨e, he, succ⟩
  pexact ⟨e, he, r, three, n, k, paired, threeCode, mul, firstSucc, succ⟩

fol_theorem exists_allCode : ZF ⊢ ∀ p, finiteOrdinal p →
    ∃ e, finiteOrdinal e ∧ allCode p e := by
  pintro p hp
  pcases exists_natNum_three with ⟨three, ht, threeCode⟩
  pcases exists_natMul(three, p)[ht, hp] with ⟨n, hn, mul⟩
  pcases exists_natAdd(n, three)[hn, ht] with ⟨e, he, add⟩
  pexact ⟨e, he, three, n, threeCode, mul, add⟩

end ZF

end FOL

/-!
## Ordinal bounds for formula constructors
`ZF.impCode_children_mem` and `ZF.allCode_child_mem` show that direct subformulas belong to
the ordinal code of a compound formula.
-/

namespace FOL.ZF

open SetTheory

fol_theorem finiteOrdinal_of_equalCode : ZF ⊢
    ∀ i j e, equalCode i j e → finiteOrdinal e := by
  pintro i j e ⟨p, six, n, _, _, mul, next⟩
  pexact finiteOrdinal_successor(n, e)[finiteOrdinal_of_natMul_result(six, p, n)[mul], next]

fol_theorem finiteOrdinal_of_memCode : ZF ⊢ ∀ i j e, memCode i j e → finiteOrdinal e := by
  pintro i j e ⟨p, six, n, three, k, _, _, _, _, add, next⟩
  pexact finiteOrdinal_successor(k, e)[finiteOrdinal_of_natAdd_result(n, three, k)[add], next]

fol_theorem finiteOrdinal_of_impCode : ZF ⊢ ∀ p q e, impCode p q e → finiteOrdinal e := by
  pintro p q e ⟨r, three, n, k, _, _, mul, nextK, nextE⟩
  phave fn := finiteOrdinal_of_natMul_result(three, r, n)[mul]
  pexact finiteOrdinal_successor(k, e)[finiteOrdinal_successor(n, k)[fn, nextK], nextE]

fol_theorem finiteOrdinal_of_allCode : ZF ⊢ ∀ p e, allCode p e → finiteOrdinal e := by
  pintro p e ⟨three, n, _, _, add⟩
  pexact finiteOrdinal_of_natAdd_result(n, three, e)[add]

fol_theorem exists_mem_of_natNum_three : ZF ⊢
    ∀ three, natNum 3 three → ∃ two, two ∈ three := by
  pintro three ⟨two, _, next⟩
  pexact ⟨two, successor_mem_self(two, three)[next]⟩

/-- Both immediate subformulas of an implication have smaller numerical codes. -/
fol_theorem impCode_children_mem : ZF ⊢ ∀ p q e, impCode p q e → p ∈ e ∧ q ∈ e := by
  pintro p q e ⟨r, three, n, k, pair, hThree, mul, nextK, nextE⟩
  pcases exists_mem_of_natNum_three(three)[hThree] with ⟨two, ht⟩
  phave rn := natMul_right_mem_or_eq(three, r, n, two)[mul, ht]
  phave fn := finiteOrdinal_of_natMul_result(three, r, n)[mul]
  pcases natPair_arguments_mem_or_eq(p, q, r)[pair] with ⟨beforeP, beforeQ⟩
  phave advance : ∀ x, x ∈ r ∨ x = r → x ∈ e
  · pintro x before
    phave xn : x ∈ n ∨ x = n := mem_or_eq_trans_of_ordinal(x, r, n)[and_left[fn], before, rn]
    pexact and_right[nextE(x), or_left[and_right[nextK(x), xn]]]
  pexact ⟨advance(p)[beforeP], advance(q)[beforeQ]⟩

/-- The immediate subformula of a universal quantifier has a smaller numerical code. -/
fol_theorem allCode_child_mem : ZF ⊢ ∀ p e, allCode p e → p ∈ e := by
  pintro p e ⟨three, n, hThree, mul, add⟩
  pcases exists_mem_of_natNum_three(three)[hThree] with ⟨two, ht⟩
  phave pn := natMul_right_mem_or_eq(three, p, n, two)[mul, ht]
  phave ne : n ∈ e := and_right[natAdd_left_mem_or_eq(n, three, e)[add]](two)[ht]
  pcases pn with member | same
  · phave fe := finiteOrdinal_of_natAdd_result(n, three, e)[add]
    pexact mem_of_mem_of_ordinal(e, n, p)[and_left[fe], ne, member]
  · psubst same
    pexact ne

end FOL.ZF

end
