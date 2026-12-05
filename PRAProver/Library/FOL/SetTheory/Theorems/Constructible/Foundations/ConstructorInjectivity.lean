module

public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.Foundations.FormulaCode
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Nat.Pairing

/-!
# Injectivity and disjointness of internal formula constructors

This module proves that the five internal formula constructors (`falsum`, equality,
membership, implication, and universal quantification) have pairwise disjoint ranges and
injective arguments on finite ordinals in ZF.

The code of `falsum` is `0`, equality and membership have codes `6p + 1` and `6p + 4`,
implication has code `3p + 2`, and universal quantification has code `3i + 3`, where `p` is the
Cantor pair of the two component codes and `i` is the code of the quantified formula. The proofs
write each code as a multiple of three or six plus a positive offset and compare the offsets.
Ten disequality theorems, from `ZF.empty_not_equalCode` to `ZF.impCode_not_allCode`, show that
no two constructors share a code, and `ZF.equalCode_injective`, `ZF.memCode_injective`,
`ZF.impCode_injective`, and `ZF.allCode_injective` recover the immediate components of each
compound code.
-/

pra

/-!
## Consecutive multiples of a finite ordinal
- `ZF.natMul_successor_iff` gives the step between consecutive multiples.
- `ZF.natMul_next_le` bounds this step by any later multiple.
-/

namespace FOL.ZF

open SetTheory

fol_theorem natMul_successor_iff : ZF ⊢ ∀ a i j v, finiteOrdinal a → finiteOrdinal i →
    successor i j →
    (natMul a j v ↔ ∃ u, natMul a i u ∧ natAdd u a v) := by
  pintro a i j v fa fi next
  phave build : ∀ u w, natMul a i u → natAdd u a w → natMul a j w
  · pintro u w ⟨_, z, zero, history⟩ add
    phave fw := finiteOrdinal_of_natAdd_result(u, a, w)[add]
    phave step := (finiteRecursion_successor (fun i u v => (natAdd u a v)))(z, i, j, u, w)[fi,
        next, fw, history, add]
    pexact ⟨fa, z, zero, step⟩
  pconstructor
  · pintro mul
    pcases exists_natMul(a, i)[fa, fi] with ⟨u, fu, product⟩
    pcases exists_natAdd(u, a)[fu, fa] with ⟨w, _, add⟩
    phave same : v = w := natMul_unique(a, j, v, w)[mul, build(u, w)[product, add]]
    psubst same
    pexact ⟨u, product, add⟩
  · pintro ⟨u, product, add⟩
    pexact build(u, v)[product, add]

fol_theorem natMul_zero : ZF ⊢ ∀ k z, finiteOrdinal k → natZero z → natMul k z z := by
  pintro k z fk zero
  phave history := (finiteRecursion_zero (fun i u v => (natAdd u k v)))(z, z)[zero,
      finiteOrdinal_empty(z)[zero]]
  pexact ⟨fk, z, zero, history⟩

/-- The next multiple after index i is at most the multiple at any index above i. -/
fol_theorem natMul_next_le : ZF ⊢ ∀ k j, finiteOrdinal k → finiteOrdinal j →
    ∀ i a b c, i ∈ j → natMul k i a → natAdd a k b → natMul k j c →
      b ∈ c ∨ b = c := by
  pintro k j fk fj
  pinduction j using finiteOrdinal_induction
  · pintro j empty i a b c less first step last
    pexact false_elim[empty(i)[less]]
  · pintro l j fl next previous i a b c less first step last
    pcases and_left[next(i), less] with earlier | same
    · pcases and_left[natMul_successor_iff(k, l, j, c)[fk, fl, next], last] with ⟨d, product, add⟩
      phave bd : b ∈ d ∨ b = d := previous(i, a, b, d)[earlier, first, step, product]
      pcases natAdd_left_mem_or_eq(d, k, c)[add] with ⟨dc, _⟩
      pcases finiteOrdinal_of_natAdd_result(d, k, c)[add] with ⟨oc, _⟩
      pexact mem_or_eq_trans_of_ordinal(b, d, c)[oc, bd, dc]
    · prw [same] at first
      phave atJ : natMul k j b :=
          and_right[natMul_successor_iff(k, l, j, b)[fk, fl, next], ⟨a, first, step⟩]
      pexact or_right[natMul_unique(k, j, b, c)[atJ, last]]
  · pexact fj

end FOL.ZF

/-!
## Multiples of six as multiples of three
- `ZF.natAdd_step` gives the successor step of addition.
- `ZF.natAdd_associate` combines two consecutive additions.
- `ZF.natMul_six_of_three` expresses each multiplication step by six as two steps by three.
-/

namespace FOL.ZF

open SetTheory

fol_theorem natAdd_step : ZF ⊢ ∀ a i j u v, successor i j → natAdd a i u →
    successor u v → natAdd a j v := by
  pintro a i j u v next add finish
  phave fi : finiteOrdinal i := and_left[add]
  phave fv := finiteOrdinal_successor(u, v)[finiteOrdinal_of_natAdd_result(a, i, u)[add], finish]
  pexact (finiteRecursion_successor (fun k x y => (successor x y)))(a, i, j, u, v)[fi, next, fv,
      add, finish]

fol_theorem natAdd_associate : ZF ⊢ ∀ c, finiteOrdinal c →
    ∀ a b ab bc v, natAdd a b ab → natAdd b c bc → natAdd ab c v →
      natAdd a bc v := by
  pintro c fc
  pinduction c using finiteOrdinal_induction
  · pintro c empty a b ab bc v hab hbc hv
    phave sameB : b = bc := natAdd_at_zero(b, c, bc)[empty, hbc]
    phave sameV : ab = v := natAdd_at_zero(ab, c, v)[empty, hv]
    prw [sameB, sameV] at hab
    pexact hab
  · pintro c d fc next earlier a b ab bd v hab hbd hv
    pcases natAdd_at_successor(b, c, d, bd)[next, hbd] with ⟨bc, hbc, afterBC⟩
    pcases natAdd_at_successor(ab, c, d, v)[next, hv] with ⟨u, hu, afterU⟩
    pexact natAdd_step(a, bc, bd, u, v)[afterBC, earlier(a, b, ab, bc, u)[hab, hbc, hu], afterU]
  · pexact fc

fol_theorem finiteOrdinal_of_natNum_three : ZF ⊢ ∀ t, natNum 3 t → finiteOrdinal t := by
  pintro t ⟨two, ⟨one, ⟨zero, empty, next1⟩, next2⟩, next3⟩
  phave fOne := finiteOrdinal_successor(zero, one)[finiteOrdinal_empty(zero)[empty], next1]
  pexact finiteOrdinal_successor(two, t)[finiteOrdinal_successor(one, two)[fOne, next2], next3]

/-- Every multiple of six is a multiple of three. -/
fol_theorem natMul_six_of_three : ZF ⊢ ∀ three six p v, natNum 3 three →
    natAdd three three six → natMul six p v → ∃ q, natMul three q v := by
  pintro three six p v threeCode sixCode product
  phave ft := finiteOrdinal_of_natNum_three(three)[threeCode]
  phave fs := finiteOrdinal_of_natAdd_result(three, three, six)[sixCode]
  phave fp : finiteOrdinal p
  · pcases product with ⟨_, _, _, finite, _⟩
    pexact finite
  phave atIndex : ∀ v, natMul six p v → ∃ q, natMul three q v
  · pinduction p using finiteOrdinal_induction
    · pintro z empty v product
      phave same : v = z := natMul_unique(six, z, v, z)[product, natMul_zero(six, z)[fs, empty]]
      psubst same
      pexact ⟨z, natMul_zero(three, z)[ft, empty]⟩
    · pintro i j fi next earlier v product
      pcases and_left[natMul_successor_iff(six, i, j, v)[fs, fi, next], product]
          with ⟨u, smaller, last⟩
      pcases earlier(u)[smaller] with ⟨q, threeMul⟩
      pcases exists_natAdd(u, three)[finiteOrdinal_of_natAdd_left(u, six, v)[last], ft]
          with ⟨x, fx, addX⟩
      pcases exists_natAdd(x, three)[fx, ft] with ⟨y, _, addY⟩
      phave addSix := natAdd_associate(three)[ft](u, three, x, six, y)[addX, sixCode, addY]
      phave same : y = v := natAdd_unique(u, six, y, v)[addSix, last]
      phave fq : finiteOrdinal q
      · pcases threeMul with ⟨_, _, _, finite, _⟩
        pexact finite
      pcases exists_finiteOrdinal_successor(q)[fq] with ⟨r, fr, nextR⟩
      pcases exists_finiteOrdinal_successor(r)[fr] with ⟨s, _, nextS⟩
      prw [same] at addY
      phave atR : natMul three r x :=
          and_right[natMul_successor_iff(three, q, r, x)[ft, fq, nextR], ⟨u, threeMul, addX⟩]
      pexact ⟨s, and_right[natMul_successor_iff(three, r, s, v)[ft, fr, nextS], ⟨x, atR, addY⟩]⟩
    · pexact fp
  pexact atIndex(v)[product]

end FOL.ZF

/-!
## Disjointness and injectivity of formula constructors
`ZF.natMul_add_positive_compare` separates multiples with bounded offsets: for finite ordinals
with `i ∈ j`, `t ∈ k ∨ t = k`, and `s` nonempty, `k·i + t` differs from `k·j + s`.
-/

namespace FOL.ZF

open SetTheory

fol_theorem natMul_add_positive_compare : ZF ⊢ ∀ k i j a b d t s e,
    finiteOrdinal k → i ∈ j →
    natMul k i a → natMul k j b → natAdd a k d →
    t ∈ k ∨ t = k → natAdd a t e → (∃ z, z ∈ s) → natAdd b s e → ⊥ := by
  pintro k i j a b d t s e fk earlier first second next within firstOffset positive secondOffset
  phave fj : finiteOrdinal j
  · pcases second with ⟨_, _, _, finite, _⟩
    pexact finite
  phave dj : d ∈ b ∨ d = b :=
      natMul_next_le(k, j)[fk, fj](i, a, d, b)[earlier, first, next, second]
  phave ed : e ∈ d ∨ e = d
  · pcases within with small | same
    · pexact or_left[natAdd_mem_right(a, t, k, e, d)[small, firstOffset, next]]
    · prw [same] at firstOffset
      pexact or_right[natAdd_unique(a, k, e, d)[firstOffset, next]]
  pcases finiteOrdinal_of_natAdd_result(b, s, e)[secondOffset] with ⟨oe, _⟩
  pcases positive with ⟨z, hz⟩
  phave be : b ∈ e := and_right[natAdd_left_mem_or_eq(b, s, e)[secondOffset]](z)[hz]
  phave eb : e ∈ b ∨ e = b :=
      mem_or_eq_trans_of_ordinal(e, d, b)[ordinal_of_mem(e, b)[oe, be], ed, dj]
  papply not_mem_self(e)
  pcases eb with inside | same
  · pexact mem_of_mem_of_ordinal(e, b, e)[oe, be, inside]
  · prw [same] at be
    prw [same]
    pexact be

/-- In the interval from one multiple to the next, the index and positive offset are unique.
The lower endpoint is excluded and the upper endpoint is included. -/
fol_theorem natMul_add_positive_injective : ZF ⊢ ∀ k i j a b t s e,
    natMul k i a → natMul k j b →
    t ∈ k ∨ t = k → s ∈ k ∨ s = k → (∃ z, z ∈ t) → (∃ z, z ∈ s) →
    natAdd a t e → natAdd b s e → i = j ∧ t = s := by
  pintro k i j a b t s e first second tBound sBound tPos sPos atT atS
  phave fk : finiteOrdinal k := and_left[first]
  phave oi : ordinal i
  · pcases first with ⟨_, _, _, ⟨ord, _⟩, _⟩
    pexact ord
  phave oj : ordinal j
  · pcases second with ⟨_, _, _, ⟨ord, _⟩, _⟩
    pexact ord
  pcases ordinal_trichotomy(i, j)[oi, oj] with earlier | same | later
  · pexfalso
    pcases exists_natAdd(a, k)[finiteOrdinal_of_natMul_result(k, i, a)[first], fk]
        with ⟨d, _, step⟩
    pexact natMul_add_positive_compare(k, i, j, a, b, d, t, s, e)[fk, earlier, first, second,
        step, tBound, atT, sPos, atS]
  · prw [← same] at second
    phave product : a = b := natMul_unique(k, i, a, b)[first, second]
    prw [← product] at atS
    pexact ⟨same, natAdd_left_cancel(a, t, s, e)[atT, atS]⟩
  · pexfalso
    pcases exists_natAdd(b, k)[finiteOrdinal_of_natMul_result(k, j, b)[second], fk]
        with ⟨d, _, step⟩
    pexact natMul_add_positive_compare(k, j, i, b, a, d, s, t, e)[fk, later, second, first,
        step, sBound, atS, tPos, atT]

fol_theorem natAdd_offset_one : ZF ⊢ ∀ a b z one, finiteOrdinal a →
    natZero z → successor z one → successor a b → natAdd a one b := by
  pintro a b z one fa empty first next
  pexact natAdd_step(a, z, one, a, b)[first,
      (finiteRecursion_zero (fun i u v => (successor u v)))(z, a)[empty, fa], next]

fol_theorem equalCode_offset : ZF ⊢ ∀ i j e six z one, equalCode i j e →
    natNum 6 six → natZero z → successor z one →
    ∃ p a, natPair i j p ∧ natMul six p a ∧ natAdd a one e := by
  pintro i j e six z one ⟨p, k, a, pair, kCode, product, next⟩ sixCode empty first
  prw [natNum_six_unique(k, six)[kCode, sixCode]] at product
  phave fa := finiteOrdinal_of_natMul_result(six, p, a)[product]
  pexact ⟨p, a, pair, product, natAdd_offset_one(a, e, z, one)[fa, empty, first, next]⟩

fol_theorem memCode_offset : ZF ⊢ ∀ i j e six three four, memCode i j e →
    natNum 6 six → natNum 3 three → successor three four →
    ∃ p a, natPair i j p ∧ natMul six p a ∧ natAdd a four e := by
  pintro i j e six three four code sixCode threeCode afterThree
  pcases code with ⟨p, k, a, l, b, pair, kCode, product, lCode, add, next⟩
  prw [natNum_six_unique(k, six)[kCode, sixCode]] at product
  prw [natNum_three_unique(l, three)[lCode, threeCode]] at add
  pexact ⟨p, a, pair, product, natAdd_step(a, three, four, b, e)[afterThree, add, next]⟩

fol_theorem impCode_offset : ZF ⊢ ∀ i j e three z one two, impCode i j e →
    natNum 3 three → natZero z → successor z one → successor one two →
    ∃ p a, natPair i j p ∧ natMul three p a ∧ natAdd a two e := by
  pintro i j e three z one two code threeCode empty first second
  pcases code with ⟨p, k, a, b, pair, kCode, product, nextB, nextE⟩
  prw [natNum_three_unique(k, three)[kCode, threeCode]] at product
  phave fa := finiteOrdinal_of_natMul_result(three, p, a)[product]
  phave addOne := natAdd_offset_one(a, b, z, one)[fa, empty, first, nextB]
  pexact ⟨p, a, pair, product, natAdd_step(a, one, two, b, e)[second, addOne, nextE]⟩

fol_theorem allCode_offset : ZF ⊢ ∀ p e three, allCode p e → natNum 3 three →
    ∃ a, natMul three p a ∧ natAdd a three e := by
  pintro p e three ⟨k, a, kCode, product, add⟩ threeCode
  phave same : k = three := natNum_three_unique(k, three)[kCode, threeCode]
  prw [same] at product
  prw [same] at add
  pexact ⟨a, product, add⟩

fol_theorem natAdd_not_empty_of_positive : ZF ⊢ ∀ a t e,
    (∃ z, z ∈ t) → natAdd a t e → ¬ empty e := by
  pintro a t e ⟨z, hz⟩ add empty
  pexact empty(a)[and_right[natAdd_left_mem_or_eq(a, t, e)[add]](z)[hz]]

fol_theorem natMul_residue_reduce : ZF ⊢ ∀ three six i a e,
    natNum 3 three → natAdd three three six → natMul six i a →
    natAdd a three e → ∃ j, natMul three j e := by
  pintro three six i a e threeCode stride product add
  pcases natMul_six_of_three(three, six, i, a)[threeCode, stride, product] with ⟨j, smaller⟩
  phave fj : finiteOrdinal j
  · pcases smaller with ⟨_, _, _, finite, _⟩
    pexact finite
  pcases successor_exists(j) with ⟨k, after⟩
  phave ft := finiteOrdinal_of_natNum_three(three)[threeCode]
  pexact ⟨k, and_right[natMul_successor_iff(three, j, k, e)[ft, fj, after], ⟨a, smaller, add⟩]⟩

fol_theorem empty_not_equalCode_of_offset : ZF ⊢
    ∀ one six,
    (∃ z, z ∈ one) →
    (∀ i j e, equalCode i j e →
      ∃ p a, natPair i j p ∧ natMul six p a ∧ natAdd a one e) →
    ∀ e equal0 equal1, empty e → equalCode equal0 equal1 e → ⊥ := by
  pintro one six
  pintro onePositive equalOffset
  pintro e iA jA emptyCode codeA
  pcases equalOffset(iA, jA, e)[codeA] with ⟨_, aA, _, _, addA⟩
  pexact natAdd_not_empty_of_positive(aA, one, e)[onePositive, addA, emptyCode]

fol_theorem empty_not_memCode_of_offset : ZF ⊢
    ∀ four six,
    (∃ z, z ∈ four) →
    (∀ i j e, memCode i j e →
      ∃ p a, natPair i j p ∧ natMul six p a ∧ natAdd a four e) →
    ∀ e member0 member1, empty e → memCode member0 member1 e → ⊥ := by
  pintro four six
  pintro fourPositive memOffset
  pintro e iA jA emptyCode codeA
  pcases memOffset(iA, jA, e)[codeA] with ⟨_, aA, _, _, addA⟩
  pexact natAdd_not_empty_of_positive(aA, four, e)[fourPositive, addA, emptyCode]

fol_theorem empty_not_impCode_of_offset : ZF ⊢
    ∀ two three,
    (∃ z, z ∈ two) →
    (∀ i j e, impCode i j e →
      ∃ p a, natPair i j p ∧ natMul three p a ∧ natAdd a two e) →
    ∀ e imp0 imp1, empty e → impCode imp0 imp1 e → ⊥ := by
  pintro two three
  pintro twoPositive impOffset
  pintro e iA jA emptyCode codeA
  pcases impOffset(iA, jA, e)[codeA] with ⟨_, aA, _, _, addA⟩
  pexact natAdd_not_empty_of_positive(aA, two, e)[twoPositive, addA, emptyCode]

fol_theorem empty_not_allCode_of_offset : ZF ⊢
    ∀ three,
    (∃ z, z ∈ three) →
    (∀ i e, allCode i e →
      ∃ a, natMul three i a ∧ natAdd a three e) →
    ∀ e all0, empty e → allCode all0 e → ⊥ := by
  pintro three
  pintro threePositive allOffset
  pintro e iA emptyCode codeA
  pcases allOffset(iA, e)[codeA] with ⟨aA, _, addA⟩
  pexact natAdd_not_empty_of_positive(aA, three, e)[threePositive, addA, emptyCode]

fol_theorem equalCode_not_memCode_of_offsets : ZF ⊢
    ∀ one four six,
    one ∈ four →
    one ∈ six →
    four ∈ six →
    (∃ z, z ∈ one) →
    (∃ z, z ∈ four) →
    (∀ i j e, equalCode i j e →
      ∃ p a, natPair i j p ∧ natMul six p a ∧ natAdd a one e) →
    (∀ i j e, memCode i j e →
      ∃ p a, natPair i j p ∧ natMul six p a ∧ natAdd a four e) →
    ∀ e i j k l, equalCode i j e → memCode k l e → ⊥ := by
  pintro one four six
  pintro oneBeforeFour oneBeforeSix fourBeforeSix onePositive fourPositive equalOffset memOffset
  pintro e iA jA iB jB codeA codeB
  pcases equalOffset(iA, jA, e)[codeA] with ⟨pA, aA, _, mulA, addA⟩
  pcases memOffset(iB, jB, e)[codeB] with ⟨pB, aB, _, mulB, addB⟩
  phave impossible : one = four :=
      and_right[natMul_add_positive_injective(six, pA, pB, aA, aB, one, four, e)[mulA, mulB,
        or_left[oneBeforeSix], or_left[fourBeforeSix], onePositive, fourPositive, addA, addB]]
  prw [impossible] at oneBeforeFour
  pexact not_mem_self(four)[oneBeforeFour]

fol_theorem equalCode_not_impCode_of_offsets : ZF ⊢
    ∀ one two three,
    one ∈ three →
    two ∈ three →
    (∃ z, z ∈ one) →
    (∃ z, z ∈ two) →
    (∀ i j e, impCode i j e →
      ∃ p a, natPair i j p ∧ natMul three p a ∧ natAdd a two e) →
    (∀ i j e, equalCode i j e →
      ∃ p a, natMul three p a ∧ natAdd a one e) →
    one ∈ two →
    ∀ e i j p q, equalCode i j e → impCode p q e → ⊥ := by
  pintro one two three
  pintro oneBeforeThree twoBeforeThree onePositive twoPositive impOffset equalModThree oneBeforeTwo
  pintro e iA jA iB jB codeA codeB
  pcases equalModThree(iA, jA, e)[codeA] with ⟨pA, aA, mulA, addA⟩
  pcases impOffset(iB, jB, e)[codeB] with ⟨pB, aB, _, mulB, addB⟩
  phave impossible : one = two :=
      and_right[natMul_add_positive_injective(three, pA, pB, aA, aB, one, two, e)[mulA, mulB,
        or_left[oneBeforeThree], or_left[twoBeforeThree], onePositive, twoPositive, addA, addB]]
  prw [impossible] at oneBeforeTwo
  pexact not_mem_self(two)[oneBeforeTwo]

fol_theorem equalCode_not_allCode_of_offsets : ZF ⊢
    ∀ one three,
    one ∈ three →
    (∃ z, z ∈ one) →
    (∃ z, z ∈ three) →
    (∀ i e, allCode i e →
      ∃ a, natMul three i a ∧ natAdd a three e) →
    (∀ i j e, equalCode i j e →
      ∃ p a, natMul three p a ∧ natAdd a one e) →
    ∀ e equal0 equal1 all0, equalCode equal0 equal1 e → allCode all0 e → ⊥ := by
  pintro one three
  pintro oneBeforeThree onePositive threePositive allOffset equalModThree
  pintro e iA jA iB codeA codeB
  pcases equalModThree(iA, jA, e)[codeA] with ⟨pA, aA, mulA, addA⟩
  pcases allOffset(iB, e)[codeB] with ⟨aB, mulB, addB⟩
  phave impossible : one = three :=
      and_right[natMul_add_positive_injective(three, pA, iB, aA, aB, one, three, e)[mulA, mulB,
        or_left[oneBeforeThree], or_right[rfl], onePositive, threePositive, addA, addB]]
  prw [impossible] at oneBeforeThree
  pexact not_mem_self(three)[oneBeforeThree]

fol_theorem memCode_not_impCode_of_offsets : ZF ⊢
    ∀ one two three,
    one ∈ three →
    two ∈ three →
    (∃ z, z ∈ one) →
    (∃ z, z ∈ two) →
    (∀ i j e, impCode i j e →
      ∃ p a, natPair i j p ∧ natMul three p a ∧ natAdd a two e) →
    (∀ i j e, memCode i j e →
      ∃ p a, natMul three p a ∧ natAdd a one e) →
    one ∈ two →
    ∀ e i j p q, memCode i j e → impCode p q e → ⊥ := by
  pintro one two three
  pintro oneBeforeThree twoBeforeThree onePositive twoPositive impOffset memModThree oneBeforeTwo
  pintro e iA jA iB jB codeA codeB
  pcases memModThree(iA, jA, e)[codeA] with ⟨pA, aA, mulA, addA⟩
  pcases impOffset(iB, jB, e)[codeB] with ⟨pB, aB, _, mulB, addB⟩
  phave impossible : one = two :=
      and_right[natMul_add_positive_injective(three, pA, pB, aA, aB, one, two, e)[mulA, mulB,
        or_left[oneBeforeThree], or_left[twoBeforeThree], onePositive, twoPositive, addA, addB]]
  prw [impossible] at oneBeforeTwo
  pexact not_mem_self(two)[oneBeforeTwo]

fol_theorem memCode_not_allCode_of_offsets : ZF ⊢
    ∀ one three,
    one ∈ three →
    (∃ z, z ∈ one) →
    (∃ z, z ∈ three) →
    (∀ i e, allCode i e →
      ∃ a, natMul three i a ∧ natAdd a three e) →
    (∀ i j e, memCode i j e →
      ∃ p a, natMul three p a ∧ natAdd a one e) →
    ∀ e member0 member1 all0, memCode member0 member1 e → allCode all0 e → ⊥ := by
  pintro one three
  pintro oneBeforeThree onePositive threePositive allOffset memModThree
  pintro e iA jA iB codeA codeB
  pcases memModThree(iA, jA, e)[codeA] with ⟨pA, aA, mulA, addA⟩
  pcases allOffset(iB, e)[codeB] with ⟨aB, mulB, addB⟩
  phave impossible : one = three :=
      and_right[natMul_add_positive_injective(three, pA, iB, aA, aB, one, three, e)[mulA, mulB,
        or_left[oneBeforeThree], or_right[rfl], onePositive, threePositive, addA, addB]]
  prw [impossible] at oneBeforeThree
  pexact not_mem_self(three)[oneBeforeThree]

fol_theorem impCode_not_allCode_of_offsets : ZF ⊢
    ∀ two three,
    two ∈ three →
    (∃ z, z ∈ two) →
    (∃ z, z ∈ three) →
    (∀ i j e, impCode i j e →
      ∃ p a, natPair i j p ∧ natMul three p a ∧ natAdd a two e) →
    (∀ i e, allCode i e →
      ∃ a, natMul three i a ∧ natAdd a three e) →
    ∀ e imp0 imp1 all0, impCode imp0 imp1 e → allCode all0 e → ⊥ := by
  pintro two three
  pintro twoBeforeThree twoPositive threePositive impOffset allOffset
  pintro e iA jA iB codeA codeB
  pcases impOffset(iA, jA, e)[codeA] with ⟨pA, aA, _, mulA, addA⟩
  pcases allOffset(iB, e)[codeB] with ⟨aB, mulB, addB⟩
  phave impossible : two = three :=
      and_right[natMul_add_positive_injective(three, pA, iB, aA, aB, two, three, e)[mulA, mulB,
        or_left[twoBeforeThree], or_right[rfl], twoPositive, threePositive, addA, addB]]
  prw [impossible] at twoBeforeThree
  pexact not_mem_self(three)[twoBeforeThree]

fol_theorem equalCode_injective_of_offset : ZF ⊢
    ∀ one six,
    one ∈ six →
    (∃ z, z ∈ one) →
    (∀ i j e, equalCode i j e →
      ∃ p a, natPair i j p ∧ natMul six p a ∧ natAdd a one e) →
    ∀ e i j i' j', equalCode i j e → equalCode i' j' e → i = i' ∧ j = j' := by
  pintro one six
  pintro oneBeforeSix onePositive equalOffset
  pintro e iA jA iB jB codeA codeB
  pcases equalOffset(iA, jA, e)[codeA] with ⟨pA, aA, pairA, mulA, addA⟩
  pcases equalOffset(iB, jB, e)[codeB] with ⟨pB, aB, pairB, mulB, addB⟩
  phave index : pA = pB :=
      and_left[natMul_add_positive_injective(six, pA, pB, aA, aB, one, one, e)[mulA, mulB,
        or_left[oneBeforeSix], or_left[oneBeforeSix], onePositive, onePositive, addA, addB]]
  prw [index] at pairA
  pexact natPair_injective(iA, jA, iB, jB, pB)[pairA, pairB]

fol_theorem memCode_injective_of_offset : ZF ⊢
    ∀ four six,
    four ∈ six →
    (∃ z, z ∈ four) →
    (∀ i j e, memCode i j e →
      ∃ p a, natPair i j p ∧ natMul six p a ∧ natAdd a four e) →
    ∀ e i j i' j', memCode i j e → memCode i' j' e → i = i' ∧ j = j' := by
  pintro four six
  pintro fourBeforeSix fourPositive memOffset
  pintro e iA jA iB jB codeA codeB
  pcases memOffset(iA, jA, e)[codeA] with ⟨pA, aA, pairA, mulA, addA⟩
  pcases memOffset(iB, jB, e)[codeB] with ⟨pB, aB, pairB, mulB, addB⟩
  phave index : pA = pB :=
      and_left[natMul_add_positive_injective(six, pA, pB, aA, aB, four, four, e)[mulA, mulB,
        or_left[fourBeforeSix], or_left[fourBeforeSix], fourPositive, fourPositive, addA, addB]]
  prw [index] at pairA
  pexact natPair_injective(iA, jA, iB, jB, pB)[pairA, pairB]

fol_theorem impCode_injective_of_offset : ZF ⊢
    ∀ two three,
    two ∈ three →
    (∃ z, z ∈ two) →
    (∀ i j e, impCode i j e →
      ∃ p a, natPair i j p ∧ natMul three p a ∧ natAdd a two e) →
    ∀ e p q p' q', impCode p q e → impCode p' q' e → p = p' ∧ q = q' := by
  pintro two three
  pintro twoBeforeThree twoPositive impOffset
  pintro e iA jA iB jB codeA codeB
  pcases impOffset(iA, jA, e)[codeA] with ⟨pA, aA, pairA, mulA, addA⟩
  pcases impOffset(iB, jB, e)[codeB] with ⟨pB, aB, pairB, mulB, addB⟩
  phave index : pA = pB :=
      and_left[natMul_add_positive_injective(three, pA, pB, aA, aB, two, two, e)[mulA, mulB,
        or_left[twoBeforeThree], or_left[twoBeforeThree], twoPositive, twoPositive, addA, addB]]
  prw [index] at pairA
  pexact natPair_injective(iA, jA, iB, jB, pB)[pairA, pairB]

fol_theorem allCode_injective_of_offset : ZF ⊢
    ∀ three,
    (∃ z, z ∈ three) →
    (∀ i e, allCode i e →
      ∃ a, natMul three i a ∧ natAdd a three e) →
    ∀ e p p', allCode p e → allCode p' e → p = p' := by
  pintro three
  pintro threePositive allOffset
  pintro e iA iB codeA codeB
  pcases allOffset(iA, e)[codeA] with ⟨aA, mulA, addA⟩
  pcases allOffset(iB, e)[codeB] with ⟨aB, mulB, addB⟩
  pexact and_left[natMul_add_positive_injective(three, iA, iB, aA, aB, three, three, e)[mulA, mulB,
      or_right[rfl], or_right[rfl], threePositive, threePositive, addA, addB]]

/-- Finite ordinals used as offsets and strides, with their ordering and arithmetic facts. -/
fol_theorem constructor_numerals_exist : ZF ⊢
    ∃ zero one two three four six,
      natZero zero ∧
      successor zero one ∧
      successor one two ∧
      successor three four ∧
      natNum 3 three ∧
      natNum 6 six ∧
      natAdd three three six ∧
      one ∈ three ∧
      one ∈ four ∧
      one ∈ six ∧
      two ∈ three ∧
      four ∈ six ∧
      (∃ z, z ∈ one) ∧
      (∃ z, z ∈ two) ∧
      (∃ z, z ∈ three) ∧
      (∃ z, z ∈ four) ∧
      one ∈ two := by
  pcases ZF.emptySet with ⟨zero, empty⟩
  pcases exists_finiteOrdinal_successor(zero)[finiteOrdinal_empty(zero)[empty]]
      with ⟨one, fOne, afterOne⟩
  pcases exists_finiteOrdinal_successor(one)[fOne] with ⟨two, fTwo, afterTwo⟩
  pcases exists_finiteOrdinal_successor(two)[fTwo] with ⟨three, fThree, afterThree⟩
  pcases exists_finiteOrdinal_successor(three)[fThree] with ⟨four, fFour, afterFour⟩
  pcases exists_finiteOrdinal_successor(four)[fFour] with ⟨five, fFive, afterFive⟩
  pcases exists_finiteOrdinal_successor(five)[fFive] with ⟨six, fSix, afterSix⟩
  phave threeCode : natNum 3 three := ⟨two, ⟨one, ⟨zero, empty, afterOne⟩, afterTwo⟩, afterThree⟩
  phave oneAdd := natAdd_offset_one(three, four, zero, one)[fThree, empty, afterOne, afterFour]
  phave twoAdd := natAdd_step(three, one, two, four, five)[afterTwo, oneAdd, afterFive]
  phave stride := natAdd_step(three, two, three, five, six)[afterThree, twoAdd, afterSix]
  phave sixCode : natNum 6 six := ⟨five, ⟨four, ⟨three, threeCode, afterFour⟩, afterFive⟩, afterSix⟩
  phave oneBeforeTwo := successor_mem_self(one, two)[afterTwo]
  phave twoBeforeThree := successor_mem_self(two, three)[afterThree]
  phave threeBeforeFour := successor_mem_self(three, four)[afterFour]
  phave fourBeforeFive := successor_mem_self(four, five)[afterFive]
  phave fiveBeforeSix := successor_mem_self(five, six)[afterSix]
  phave oneBeforeThree := mem_of_mem_of_ordinal(..)[and_left[fThree], twoBeforeThree, oneBeforeTwo]
  phave oneBeforeFour := mem_of_mem_of_ordinal(..)[and_left[fFour], threeBeforeFour, oneBeforeThree]
  phave oneBeforeFive := mem_of_mem_of_ordinal(..)[and_left[fFive], fourBeforeFive, oneBeforeFour]
  phave oneBeforeSix := mem_of_mem_of_ordinal(..)[and_left[fSix], fiveBeforeSix, oneBeforeFive]
  phave fourBeforeSix := mem_of_mem_of_ordinal(..)[and_left[fSix], fiveBeforeSix, fourBeforeFive]
  phave onePositive : ∃ z, z ∈ one := ⟨zero, successor_mem_self(zero, one)[afterOne]⟩
  phave twoPositive : ∃ z, z ∈ two := ⟨one, oneBeforeTwo⟩
  phave threePositive : ∃ z, z ∈ three := ⟨two, twoBeforeThree⟩
  phave fourPositive : ∃ z, z ∈ four := ⟨three, threeBeforeFour⟩
  pexact ⟨zero, one, two, three, four, six, empty, afterOne, afterTwo, afterFour, threeCode,
      sixCode, stride, oneBeforeThree, oneBeforeFour, oneBeforeSix, twoBeforeThree,
      fourBeforeSix, onePositive, twoPositive, threePositive, fourPositive, oneBeforeTwo⟩

fol_theorem empty_not_equalCode : ZF ⊢
    ∀ e equal0 equal1, empty e → equalCode equal0 equal1 e → ⊥ := by
  pcases constructor_numerals_exist with
    ⟨zero, one, _, _, _, six, empty, afterOne, _,
      _, _, sixCode, _, _, _, _, _, _, onePositive, _, _, _, _⟩
  phave equalOffset : ∀ i j e, equalCode i j e →
      ∃ p a, natPair i j p ∧ natMul six p a ∧ natAdd a one e
  · pintro i j e code
    pexact equalCode_offset(i, j, e, six, zero, one)[code, sixCode, empty, afterOne]
  pexact empty_not_equalCode_of_offset(one, six)[onePositive, equalOffset]

fol_theorem empty_not_memCode : ZF ⊢
    ∀ e member0 member1, empty e → memCode member0 member1 e → ⊥ := by
  pcases constructor_numerals_exist with
    ⟨_, _, _, three, four, six, _, _, _,
      afterFour, threeCode, sixCode, _, _, _, _, _, _, _, _, _, fourPositive, _⟩
  phave memOffset : ∀ i j e, memCode i j e →
      ∃ p a, natPair i j p ∧ natMul six p a ∧ natAdd a four e
  · pintro i j e code
    pexact memCode_offset(i, j, e, six, three, four)[code, sixCode, threeCode, afterFour]
  pexact empty_not_memCode_of_offset(four, six)[fourPositive, memOffset]

fol_theorem empty_not_impCode : ZF ⊢
    ∀ e imp0 imp1, empty e → impCode imp0 imp1 e → ⊥ := by
  pcases constructor_numerals_exist with
    ⟨zero, one, two, three, _, _, empty, afterOne, afterTwo,
      _, threeCode, _, _, _, _, _, _, _, _, twoPositive, _, _, _⟩
  phave impOffset : ∀ i j e, impCode i j e →
      ∃ p a, natPair i j p ∧ natMul three p a ∧ natAdd a two e
  · pintro i j e code
    pexact impCode_offset(..)[code, threeCode, empty, afterOne, afterTwo]
  pexact empty_not_impCode_of_offset(two, three)[twoPositive, impOffset]

fol_theorem empty_not_allCode : ZF ⊢
    ∀ e all0, empty e → allCode all0 e → ⊥ := by
  pcases constructor_numerals_exist with
    ⟨_, _, _, three, _, _, _, _, _,
      _, threeCode, _, _, _, _, _, _, _, _, _, threePositive, _, _⟩
  phave allOffset : ∀ i e, allCode i e →
      ∃ a, natMul three i a ∧ natAdd a three e
  · pintro i e code
    pexact allCode_offset(i, e, three)[code, threeCode]
  pexact empty_not_allCode_of_offset(three)[threePositive, allOffset]

fol_theorem equalCode_not_memCode : ZF ⊢
    ∀ e i j k l, equalCode i j e → memCode k l e → ⊥ := by
  pcases constructor_numerals_exist with
    ⟨zero, one, _, three, four, six, empty, afterOne, _,
      afterFour, threeCode, sixCode, _, _, oneBeforeFour, oneBeforeSix, _, fourBeforeSix,
      onePositive, _, _, fourPositive, _⟩
  phave equalOffset : ∀ i j e, equalCode i j e →
      ∃ p a, natPair i j p ∧ natMul six p a ∧ natAdd a one e
  · pintro i j e code
    pexact equalCode_offset(i, j, e, six, zero, one)[code, sixCode, empty, afterOne]
  phave memOffset : ∀ i j e, memCode i j e →
      ∃ p a, natPair i j p ∧ natMul six p a ∧ natAdd a four e
  · pintro i j e code
    pexact memCode_offset(i, j, e, six, three, four)[code, sixCode, threeCode, afterFour]
  pexact equalCode_not_memCode_of_offsets(one, four, six)[oneBeforeFour, oneBeforeSix,
      fourBeforeSix, onePositive, fourPositive, equalOffset, memOffset]

fol_theorem equalCode_not_impCode : ZF ⊢
    ∀ e i j p q, equalCode i j e → impCode p q e → ⊥ := by
  pcases constructor_numerals_exist with
    ⟨zero, one, two, three, _, six, empty, afterOne, afterTwo,
      _, threeCode, sixCode, stride, oneBeforeThree, _, _, twoBeforeThree, _, onePositive,
      twoPositive, _, _, oneBeforeTwo⟩
  phave equalOffset : ∀ i j e, equalCode i j e →
      ∃ p a, natPair i j p ∧ natMul six p a ∧ natAdd a one e
  · pintro i j e code
    pexact equalCode_offset(i, j, e, six, zero, one)[code, sixCode, empty, afterOne]
  phave impOffset : ∀ i j e, impCode i j e →
      ∃ p a, natPair i j p ∧ natMul three p a ∧ natAdd a two e
  · pintro i j e code
    pexact impCode_offset(..)[code, threeCode, empty, afterOne, afterTwo]
  phave equalModThree : ∀ i j e, equalCode i j e →
      ∃ p a, natMul three p a ∧ natAdd a one e
  · pintro i j e code
    pcases equalOffset(i, j, e)[code] with ⟨p, a, _, product, last⟩
    pcases natMul_six_of_three(three, six, p, a)[threeCode, stride, product] with ⟨q, mul⟩
    pexact ⟨q, a, mul, last⟩
  pexact equalCode_not_impCode_of_offsets(one, two, three)[oneBeforeThree, twoBeforeThree,
      onePositive, twoPositive, impOffset, equalModThree, oneBeforeTwo]

fol_theorem equalCode_not_allCode : ZF ⊢
    ∀ e equal0 equal1 all0, equalCode equal0 equal1 e → allCode all0 e → ⊥ := by
  pcases constructor_numerals_exist with
    ⟨zero, one, _, three, _, six, empty, afterOne, _,
      _, threeCode, sixCode, stride, oneBeforeThree, _, _, _, _, onePositive, _,
      threePositive, _, _⟩
  phave equalOffset : ∀ i j e, equalCode i j e →
      ∃ p a, natPair i j p ∧ natMul six p a ∧ natAdd a one e
  · pintro i j e code
    pexact equalCode_offset(i, j, e, six, zero, one)[code, sixCode, empty, afterOne]
  phave allOffset : ∀ i e, allCode i e →
      ∃ a, natMul three i a ∧ natAdd a three e
  · pintro i e code
    pexact allCode_offset(i, e, three)[code, threeCode]
  phave equalModThree : ∀ i j e, equalCode i j e →
      ∃ p a, natMul three p a ∧ natAdd a one e
  · pintro i j e code
    pcases equalOffset(i, j, e)[code] with ⟨p, a, _, product, last⟩
    pcases natMul_six_of_three(three, six, p, a)[threeCode, stride, product] with ⟨q, mul⟩
    pexact ⟨q, a, mul, last⟩
  pexact equalCode_not_allCode_of_offsets(one, three)[oneBeforeThree, onePositive, threePositive,
      allOffset, equalModThree]

fol_theorem memCode_not_impCode : ZF ⊢
    ∀ e i j p q, memCode i j e → impCode p q e → ⊥ := by
  pcases constructor_numerals_exist with
    ⟨zero, one, two, three, _, six, empty, afterOne, afterTwo,
      _, threeCode, sixCode, stride, oneBeforeThree, _, _, twoBeforeThree, _, onePositive,
      twoPositive, _, _, oneBeforeTwo⟩
  phave impOffset : ∀ i j e, impCode i j e →
      ∃ p a, natPair i j p ∧ natMul three p a ∧ natAdd a two e
  · pintro i j e code
    pexact impCode_offset(..)[code, threeCode, empty, afterOne, afterTwo]
  phave memModThree : ∀ i j e, memCode i j e →
      ∃ p a, natMul three p a ∧ natAdd a one e
  · pintro i j e code
    pcases code with ⟨p, k, a, d, b, _, kCode, product, dCode, add, next⟩
    prw [natNum_six_unique(k, six)[kCode, sixCode]] at product
    prw [natNum_three_unique(d, three)[dCode, threeCode]] at add
    pcases natMul_residue_reduce(three, six, p, a, b)[threeCode, stride, product, add]
        with ⟨q, mul⟩
    phave fb := finiteOrdinal_of_natAdd_result(a, three, b)[add]
    pexact ⟨q, b, mul, natAdd_offset_one(b, e, zero, one)[fb, empty, afterOne, next]⟩
  pexact memCode_not_impCode_of_offsets(one, two, three)[oneBeforeThree, twoBeforeThree,
      onePositive, twoPositive, impOffset, memModThree, oneBeforeTwo]

fol_theorem memCode_not_allCode : ZF ⊢
    ∀ e member0 member1 all0, memCode member0 member1 e → allCode all0 e → ⊥ := by
  pcases constructor_numerals_exist with
    ⟨zero, one, _, three, _, six, empty, afterOne, _,
      _, threeCode, sixCode, stride, oneBeforeThree, _, _, _, _, onePositive, _,
      threePositive, _, _⟩
  phave allOffset : ∀ i e, allCode i e →
      ∃ a, natMul three i a ∧ natAdd a three e
  · pintro i e code
    pexact allCode_offset(i, e, three)[code, threeCode]
  phave memModThree : ∀ i j e, memCode i j e →
      ∃ p a, natMul three p a ∧ natAdd a one e
  · pintro i j e code
    pcases code with ⟨p, k, a, d, b, _, kCode, product, dCode, add, next⟩
    prw [natNum_six_unique(k, six)[kCode, sixCode]] at product
    prw [natNum_three_unique(d, three)[dCode, threeCode]] at add
    pcases natMul_residue_reduce(three, six, p, a, b)[threeCode, stride, product, add]
        with ⟨q, mul⟩
    phave fb := finiteOrdinal_of_natAdd_result(a, three, b)[add]
    pexact ⟨q, b, mul, natAdd_offset_one(b, e, zero, one)[fb, empty, afterOne, next]⟩
  pexact memCode_not_allCode_of_offsets(one, three)[oneBeforeThree, onePositive, threePositive,
      allOffset, memModThree]

fol_theorem impCode_not_allCode : ZF ⊢
    ∀ e imp0 imp1 all0, impCode imp0 imp1 e → allCode all0 e → ⊥ := by
  pcases constructor_numerals_exist with
    ⟨zero, one, two, three, _, _, empty, afterOne, afterTwo,
      _, threeCode, _, _, _, _, _, twoBeforeThree, _, _, twoPositive, threePositive, _, _⟩
  phave impOffset : ∀ i j e, impCode i j e →
      ∃ p a, natPair i j p ∧ natMul three p a ∧ natAdd a two e
  · pintro i j e code
    pexact impCode_offset(..)[code, threeCode, empty, afterOne, afterTwo]
  phave allOffset : ∀ i e, allCode i e →
      ∃ a, natMul three i a ∧ natAdd a three e
  · pintro i e code
    pexact allCode_offset(i, e, three)[code, threeCode]
  pexact impCode_not_allCode_of_offsets(two, three)[twoBeforeThree, twoPositive, threePositive,
      impOffset, allOffset]

fol_theorem equalCode_injective : ZF ⊢
    ∀ e i j i' j', equalCode i j e → equalCode i' j' e → i = i' ∧ j = j' := by
  pcases constructor_numerals_exist with
    ⟨zero, one, _, _, _, six, empty, afterOne, _,
      _, _, sixCode, _, _, _, oneBeforeSix, _, _, onePositive, _, _, _, _⟩
  phave equalOffset : ∀ i j e, equalCode i j e →
      ∃ p a, natPair i j p ∧ natMul six p a ∧ natAdd a one e
  · pintro i j e code
    pexact equalCode_offset(i, j, e, six, zero, one)[code, sixCode, empty, afterOne]
  pexact equalCode_injective_of_offset(one, six)[oneBeforeSix, onePositive, equalOffset]

fol_theorem memCode_injective : ZF ⊢
    ∀ e i j i' j', memCode i j e → memCode i' j' e → i = i' ∧ j = j' := by
  pcases constructor_numerals_exist with
    ⟨_, _, _, three, four, six, _, _, _,
      afterFour, threeCode, sixCode, _, _, _, _, _, fourBeforeSix, _, _, _, fourPositive, _⟩
  phave memOffset : ∀ i j e, memCode i j e →
      ∃ p a, natPair i j p ∧ natMul six p a ∧ natAdd a four e
  · pintro i j e code
    pexact memCode_offset(i, j, e, six, three, four)[code, sixCode, threeCode, afterFour]
  pexact memCode_injective_of_offset(four, six)[fourBeforeSix, fourPositive, memOffset]

fol_theorem impCode_injective : ZF ⊢
    ∀ e p q p' q', impCode p q e → impCode p' q' e → p = p' ∧ q = q' := by
  pcases constructor_numerals_exist with
    ⟨zero, one, two, three, _, _, empty, afterOne, afterTwo,
      _, threeCode, _, _, _, _, _, twoBeforeThree, _, _, twoPositive, _, _, _⟩
  phave impOffset : ∀ i j e, impCode i j e →
      ∃ p a, natPair i j p ∧ natMul three p a ∧ natAdd a two e
  · pintro i j e code
    pexact impCode_offset(..)[code, threeCode, empty, afterOne, afterTwo]
  pexact impCode_injective_of_offset(two, three)[twoBeforeThree, twoPositive, impOffset]

fol_theorem allCode_injective : ZF ⊢
    ∀ e p p', allCode p e → allCode p' e → p = p' := by
  pcases constructor_numerals_exist with
    ⟨_, _, _, three, _, _, _, _, _,
      _, threeCode, _, _, _, _, _, _, _, _, _, threePositive, _, _⟩
  phave allOffset : ∀ i e, allCode i e →
      ∃ a, natMul three i a ∧ natAdd a three e
  · pintro i e code
    pexact allCode_offset(i, e, three)[code, threeCode]
  pexact allCode_injective_of_offset(three)[threePositive, allOffset]

end FOL.ZF

end
