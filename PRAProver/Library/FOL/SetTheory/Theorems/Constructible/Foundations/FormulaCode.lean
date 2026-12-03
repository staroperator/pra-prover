module

public import PRAProver.Library.FOL.SetTheory.Defs.FOL.Syntax
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Nat.Arithmetic

/-!
# Numerical formula codes and finite ordinal arithmetic

This module relates external PRA formula codes in the membership language to internal finite
ordinals in ZF. Finite ordinal arithmetic gives codes for the syntax constructors and shows
that each subformula code lies strictly below the code of its compound formula.

- `FOL.SetTheory.falsum_code`, `equal_code`, `mem_code`, `imp_code`, and `all_code` record the
  numerical encodings of membership-language formulas.
- `ZF.exists_equalCode`, `ZF.exists_memCode`, `ZF.exists_impCode`, and `ZF.exists_allCode`
  construct the internal formula codes and prove uniqueness of their arithmetic steps.
- `ZF.impCode_children_mem` and `ZF.allCode_child_mem` show that direct subformulas belong to
  the ordinal code of a compound formula, supporting structural induction on formula codes.
-/

@[expose] public section

pra

/-! ## External formula code equations -/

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
    ∀ x y, (natNumStep P)(x) → (natNumStep P)(y) → x = y := by
  pintro unique x y hx hy
  pcases hx with ⟨a, ha, hx⟩
  pcases hy with ⟨b, hb, hy⟩
  phave same : a = b
  · papply unique[a, b]
    · pexact ha
    · pexact hb
  papply successor_unique[a, x, y]
  · pexact hx
  · psubst same
    pexact hy

fol_theorem natNum_three_unique : ZF ⊢ ∀ x y, (natNum 3)(x) → (natNum 3)(y) → x = y := by
  papply (natNumStep_unique (fun n => (natNum 2)(n)))
  papply (natNumStep_unique (fun n => (natNum 1)(n)))
  papply (natNumStep_unique (fun n => (natNum 0)(n)))
  pexact natZero_unique

fol_theorem natNum_six_unique : ZF ⊢ ∀ x y, (natNum 6)(x) → (natNum 6)(y) → x = y := by
  papply (natNumStep_unique (fun n => (natNum 5)(n)))
  papply (natNumStep_unique (fun n => (natNum 4)(n)))
  papply (natNumStep_unique (fun n => (natNum 3)(n)))
  pexact natNum_three_unique

fol_theorem equalCode_unique : ZF ⊢
    ∀ i j x y, equalCode(i, j, x) → equalCode(i, j, y) → x = y := by
  pintro i j x y hx hy
  pcases hx with ⟨p, a, n, hp, ha, hn, hx⟩
  pcases hy with ⟨q, b, m, hq, hb, hm, hy⟩
  phave paired : p = q
  · papply natPair_unique[i, j, p, q]
    · pexact hp
    · pexact hq
  phave tag : a = b
  · papply natNum_six_unique[a, b]
    · pexact ha
    · pexact hb
  phave product : n = m
  · papply natMul_unique[a, p, n, m]
    · pexact hn
    · psubst paired
      psubst tag
      pexact hm
  papply successor_unique[n, x, y]
  · pexact hx
  · psubst product
    pexact hy

fol_theorem memCode_unique : ZF ⊢
    ∀ i j x y, memCode(i, j, x) → memCode(i, j, y) → x = y := by
  pintro i j x y hx hy
  pcases hx with ⟨p, a, n, c, k, hp, ha, hn, hc, hk, hx⟩
  pcases hy with ⟨q, b, m, d, l, hq, hb, hm, hd, hl, hy⟩
  phave paired : p = q
  · papply natPair_unique[i, j, p, q]
    · pexact hp
    · pexact hq
  phave tag : a = b
  · papply natNum_six_unique[a, b]
    · pexact ha
    · pexact hb
  phave product : n = m
  · papply natMul_unique[a, p, n, m]
    · pexact hn
    · psubst paired
      psubst tag
      pexact hm
  phave three : c = d
  · papply natNum_three_unique[c, d]
    · pexact hc
    · pexact hd
  phave shifted : k = l
  · papply natAdd_unique[n, c, k, l]
    · pexact hk
    · psubst product
      psubst three
      pexact hl
  papply successor_unique[k, x, y]
  · pexact hx
  · psubst shifted
    pexact hy

fol_theorem impCode_unique : ZF ⊢
    ∀ i j x y, impCode(i, j, x) → impCode(i, j, y) → x = y := by
  pintro i j x y hx hy
  pcases hx with ⟨p, a, n, k, hp, ha, hn, hk, hx⟩
  pcases hy with ⟨q, b, m, l, hq, hb, hm, hl, hy⟩
  phave paired : p = q
  · papply natPair_unique[i, j, p, q]
    · pexact hp
    · pexact hq
  phave tag : a = b
  · papply natNum_three_unique[a, b]
    · pexact ha
    · pexact hb
  phave product : n = m
  · papply natMul_unique[a, p, n, m]
    · pexact hn
    · psubst paired
      psubst tag
      pexact hm
  phave shifted : k = l
  · papply successor_unique[n, k, l]
    · pexact hk
    · psubst product
      pexact hl
  papply successor_unique[k, x, y]
  · pexact hx
  · psubst shifted
    pexact hy

fol_theorem allCode_unique : ZF ⊢ ∀ p x y, allCode(p, x) → allCode(p, y) → x = y := by
  pintro p x y hx hy
  pcases hx with ⟨a, n, ha, hn, hx⟩
  pcases hy with ⟨b, m, hb, hm, hy⟩
  phave tag : a = b
  · papply natNum_three_unique[a, b]
    · pexact ha
    · pexact hb
  phave product : n = m
  · papply natMul_unique[a, p, n, m]
    · pexact hn
    · psubst tag
      pexact hm
  papply natAdd_unique[n, a, x, y]
  · pexact hx
  · psubst product
    psubst tag
    pexact hy

/-! ## Existence of numerical syntax codes in ZF -/

fol_theorem exists_natNum_zero : ZF ⊢ ∃ z, finiteOrdinal(z) ∧ (natNum 0)(z) := by
  pcases ZF.emptySet with ⟨z, hz⟩
  pexists z
  pconstructor
  · papply finiteOrdinal_empty[z]
    pexact hz
  · pexact hz

fol_theorem exists_natNumStep (P : formula of 1) : ZF ⊢
    (∃ m, finiteOrdinal(m) ∧ P(m)) →
    ∃ n, finiteOrdinal(n) ∧ (natNumStep P)(n) := by
  pintro prev
  pcases prev with ⟨m, hm, hp⟩
  phave next : ∃ n, finiteOrdinal(n) ∧ successor(m, n)
  · papply exists_finiteOrdinal_successor[m]
    pexact hm
  pcases next with ⟨n, hn, succ⟩
  pexists n
  pconstructor
  · pexact hn
  · pexists m
    pconstructor
    · pexact hp
    · pexact succ

fol_theorem exists_natNum_three : ZF ⊢ ∃ three, finiteOrdinal(three) ∧ (natNum 3)(three) := by
  papply (exists_natNumStep (fun n => (natNum 2)(n)))
  papply (exists_natNumStep (fun n => (natNum 1)(n)))
  papply (exists_natNumStep (fun n => (natNum 0)(n)))
  pexact exists_natNum_zero

fol_theorem exists_natNum_six : ZF ⊢ ∃ six, finiteOrdinal(six) ∧ (natNum 6)(six) := by
  papply (exists_natNumStep (fun n => (natNum 5)(n)))
  papply (exists_natNumStep (fun n => (natNum 4)(n)))
  papply (exists_natNumStep (fun n => (natNum 3)(n)))
  pexact exists_natNum_three

fol_theorem exists_equalCode : ZF ⊢ ∀ i j, finiteOrdinal(i) → finiteOrdinal(j) →
    ∃ e, finiteOrdinal(e) ∧ equalCode(i, j, e) := by
  pintro i j hi hj
  phave paired : ∃ p, finiteOrdinal(p) ∧ natPair(i, j, p)
  · papply exists_natPair[i, j]
    · pexact hi
    · pexact hj
  pcases paired with ⟨p, hp, paired⟩
  pcases exists_natNum_six with ⟨six, hs, sixCode⟩
  phave scaled : ∃ n, finiteOrdinal(n) ∧ natMul(six, p, n)
  · papply exists_natMul[six, p]
    · pexact hs
    · pexact hp
  pcases scaled with ⟨n, hn, mul⟩
  phave final : ∃ e, finiteOrdinal(e) ∧ successor(n, e)
  · papply exists_finiteOrdinal_successor[n]
    pexact hn
  pcases final with ⟨e, he, succ⟩
  pexists e
  pconstructor
  · pexact he
  · pexists p
    pexists six
    pexists n
    pconstructor
    · pexact paired
    pconstructor
    · pexact sixCode
    pconstructor
    · pexact mul
    · pexact succ

fol_theorem exists_memCode : ZF ⊢ ∀ i j, finiteOrdinal(i) → finiteOrdinal(j) →
    ∃ e, finiteOrdinal(e) ∧ memCode(i, j, e) := by
  pintro i j hi hj
  phave paired : ∃ p, finiteOrdinal(p) ∧ natPair(i, j, p)
  · papply exists_natPair[i, j]
    · pexact hi
    · pexact hj
  pcases paired with ⟨p, hp, paired⟩
  pcases exists_natNum_six with ⟨six, hs, sixCode⟩
  phave scaled : ∃ n, finiteOrdinal(n) ∧ natMul(six, p, n)
  · papply exists_natMul[six, p]
    · pexact hs
    · pexact hp
  pcases scaled with ⟨n, hn, mul⟩
  pcases exists_natNum_three with ⟨three, ht, threeCode⟩
  phave shifted : ∃ k, finiteOrdinal(k) ∧ natAdd(n, three, k)
  · papply exists_natAdd[n, three]
    · pexact hn
    · pexact ht
  pcases shifted with ⟨k, hk, add⟩
  phave final : ∃ e, finiteOrdinal(e) ∧ successor(k, e)
  · papply exists_finiteOrdinal_successor[k]
    pexact hk
  pcases final with ⟨e, he, succ⟩
  pexists e
  pconstructor
  · pexact he
  · pexists p
    pexists six
    pexists n
    pexists three
    pexists k
    pconstructor
    · pexact paired
    pconstructor
    · pexact sixCode
    pconstructor
    · pexact mul
    pconstructor
    · pexact threeCode
    pconstructor
    · pexact add
    · pexact succ

fol_theorem exists_impCode : ZF ⊢ ∀ p q, finiteOrdinal(p) → finiteOrdinal(q) →
    ∃ e, finiteOrdinal(e) ∧ impCode(p, q, e) := by
  pintro p q hp hq
  phave paired : ∃ r, finiteOrdinal(r) ∧ natPair(p, q, r)
  · papply exists_natPair[p, q]
    · pexact hp
    · pexact hq
  pcases paired with ⟨r, hr, paired⟩
  pcases exists_natNum_three with ⟨three, ht, threeCode⟩
  phave scaled : ∃ n, finiteOrdinal(n) ∧ natMul(three, r, n)
  · papply exists_natMul[three, r]
    · pexact ht
    · pexact hr
  pcases scaled with ⟨n, hn, mul⟩
  phave shifted : ∃ k, finiteOrdinal(k) ∧ successor(n, k)
  · papply exists_finiteOrdinal_successor[n]
    pexact hn
  pcases shifted with ⟨k, hk, firstSucc⟩
  phave final : ∃ e, finiteOrdinal(e) ∧ successor(k, e)
  · papply exists_finiteOrdinal_successor[k]
    pexact hk
  pcases final with ⟨e, he, succ⟩
  pexists e
  pconstructor
  · pexact he
  · pexists r
    pexists three
    pexists n
    pexists k
    pconstructor
    · pexact paired
    pconstructor
    · pexact threeCode
    pconstructor
    · pexact mul
    pconstructor
    · pexact firstSucc
    · pexact succ

fol_theorem exists_allCode : ZF ⊢ ∀ p, finiteOrdinal(p) →
    ∃ e, finiteOrdinal(e) ∧ allCode(p, e) := by
  pintro p hp
  pcases exists_natNum_three with ⟨three, ht, threeCode⟩
  phave scaled : ∃ n, finiteOrdinal(n) ∧ natMul(three, p, n)
  · papply exists_natMul[three, p]
    · pexact ht
    · pexact hp
  pcases scaled with ⟨n, hn, mul⟩
  phave shifted : ∃ e, finiteOrdinal(e) ∧ natAdd(n, three, e)
  · papply exists_natAdd[n, three]
    · pexact hn
    · pexact ht
  pcases shifted with ⟨e, he, add⟩
  pexists e
  pconstructor
  · pexact he
  · pexists three
    pexists n
    pconstructor
    · pexact threeCode
    pconstructor
    · pexact mul
    · pexact add

end ZF

end FOL

/-! ## Ordinal bounds for formula constructors -/

namespace FOL.ZF

open SetTheory

fol_theorem finiteOrdinal_of_equalCode : ZF ⊢
    ∀ i j e, equalCode(i, j, e) → finiteOrdinal(e) := by
  pintro i j e code
  pcases code with ⟨p, six, n, _, _, mul, next⟩
  papply finiteOrdinal_successor[n, e]
  · papply finiteOrdinal_of_natMul_result[six, p, n]
    pexact mul
  · pexact next

fol_theorem finiteOrdinal_of_memCode : ZF ⊢ ∀ i j e, memCode(i, j, e) → finiteOrdinal(e) := by
  pintro i j e code
  pcases code with ⟨p, six, n, three, k, _, _, _, _, add, next⟩
  papply finiteOrdinal_successor[k, e]
  · papply finiteOrdinal_of_natAdd_result[n, three, k]
    pexact add
  · pexact next

fol_theorem finiteOrdinal_of_impCode : ZF ⊢ ∀ p q e, impCode(p, q, e) → finiteOrdinal(e) := by
  pintro p q e code
  pcases code with ⟨r, three, n, k, _, _, mul, nextK, nextE⟩
  papply finiteOrdinal_successor[k, e]
  · papply finiteOrdinal_successor[n, k]
    · papply finiteOrdinal_of_natMul_result[three, r, n]
      pexact mul
    · pexact nextK
  · pexact nextE

fol_theorem finiteOrdinal_of_allCode : ZF ⊢ ∀ p e, allCode(p, e) → finiteOrdinal(e) := by
  pintro p e code
  pcases code with ⟨three, n, _, _, add⟩
  papply finiteOrdinal_of_natAdd_result[n, three, e]
  pexact add

fol_theorem exists_mem_of_natNum_three : ZF ⊢
    ∀ three, (natNum 3)(three) → ∃ two, two ∈ three := by
  pintro three code
  pcases code with ⟨two, _, next⟩
  pexists two
  papply successor_mem_self[two, three]
  pexact next

/-- Both immediate subformulas of an implication have smaller numerical codes. -/
fol_theorem impCode_children_mem : ZF ⊢ ∀ p q e, impCode(p, q, e) → p ∈ e ∧ q ∈ e := by
  pintro p q e code
  pcases code with ⟨r, three, n, k, pair, hThree, mul, nextK, nextE⟩
  phave positive : ∃ two, two ∈ three
  · papply exists_mem_of_natNum_three[three]
    pexact hThree
  pcases positive with ⟨two, ht⟩
  phave rn : r ∈ n ∨ r = n
  · papply natMul_right_mem_or_eq[three, r, n, two]
    · pexact mul
    · pexact ht
  phave fn : finiteOrdinal(n)
  · papply finiteOrdinal_of_natMul_result[three, r, n]
    pexact mul
  pcases fn with ⟨on, _⟩
  phave bounds : (p ∈ r ∨ p = r) ∧ (q ∈ r ∨ q = r)
  · papply natPair_arguments_mem_or_eq[p, q, r]
    pexact pair
  pcases bounds with ⟨beforeP, beforeQ⟩
  phave advance : ∀ x, x ∈ r ∨ x = r → x ∈ e
  · pintro x before
    papply nextE[x]
    pleft
    papply nextK[x]
    papply mem_or_eq_trans_of_ordinal[x, r, n]
    · pexact on
    · pexact before
    · pexact rn
  pconstructor
  · papply advance[p]
    pexact beforeP
  · papply advance[q]
    pexact beforeQ

/-- The immediate subformula of a universal quantifier has a smaller numerical code. -/
fol_theorem allCode_child_mem : ZF ⊢ ∀ p e, allCode(p, e) → p ∈ e := by
  pintro p e code
  pcases code with ⟨three, n, hThree, mul, add⟩
  phave positive : ∃ two, two ∈ three
  · papply exists_mem_of_natNum_three[three]
    pexact hThree
  pcases positive with ⟨two, ht⟩
  phave pn : p ∈ n ∨ p = n
  · papply natMul_right_mem_or_eq[three, p, n, two]
    · pexact mul
    · pexact ht
  phave ne : n ∈ e
  · phave bounded : (n ∈ e ∨ n = e) ∧ ∀ k, k ∈ three → n ∈ e
    · papply natAdd_left_mem_or_eq[n, three, e]
      pexact add
    pcases bounded with ⟨_, strict⟩
    papply strict[two]
    pexact ht
  pcases pn with member | same
  · papply mem_of_mem_of_ordinal[e, n, p]
    · phave finite : finiteOrdinal(e)
      · papply finiteOrdinal_of_natAdd_result[n, three, e]
        pexact add
      pcases finite with ⟨ord, _⟩
      pexact ord
    · pexact ne
    · pexact member
  · psubst same
    pexact ne

end FOL.ZF

end
