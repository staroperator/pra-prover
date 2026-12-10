module

public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.Foundations.FormulaCode
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Nat.Pairing

/-!
# Injectivity and disjointness of internal formula constructors

A nonconstant formula code has a payload and one of six offsets. Comparing the offsets
distinguishes the logical constructors. The atom payload has its own parity tag to
distinguish equality from membership. Cantor pairing recovers the two arguments of an atom
or binary connective.

- `natMul_add_positive_injective` proves uniqueness of a quotient and positive offset.
- `formulaNodeCode_compare` applies that result to the outer formula code.
- `atomCode_compare` compares the parity tags inside an atomic formula code.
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

/-- The numeral for the successor of an index names the successor ordinal. -/
fol_theorem natNum_mem_succ (i : Nat) : ZF ⊢
    ∀ x y, natNum i x → natNum (S i) y → x ∈ y := by
  pintro x y hx ⟨z, hz, next⟩
  phave same := (natNum_unique i)(x, z)[hx, hz]
  prw [same]
  pexact successor_mem_self(z, y)[next]

fol_theorem natNum_mem (i d : Nat) : ZF ⊢
    ∀ x y, natNum i x → natNum (S (i + d)) y → x ∈ y := by
  sigma_induction d with d ih
  · rw [add_zero]
    pexact (natNum_mem_succ i)
  · rw [add_succ]
    pintro x y hx ⟨z, hz, next⟩
    pexact and_right[next(x), or_left[ih(x, z)[hx, hz]]]

fol_theorem natNum_le (i d : Nat) : ZF ⊢
    ∀ x y, natNum i x → natNum (i + d) y → x ∈ y ∨ x = y := by
  sigma_induction d with d ih
  · rw [add_zero]
    pintro x y hx hy
    pexact or_right[(natNum_unique i)(x, y)[hx, hy]]
  · rw [add_succ]
    pintro x y hx hy
    pexact or_left[(natNum_mem i d)(x, y)[hx, hy]]

fol_theorem natNum_positive (i : Nat) : ZF ⊢ ∀ t, natNum (S i) t → ∃ z, z ∈ t := by
  pintro t ⟨z, _, next⟩
  pexact ⟨z, successor_mem_self(z, t)[next]⟩

fol_theorem mulAddCode_compare (k i j : Nat) : ZF ⊢
    (∀ t a, natNum i t → natNum k a → t ∈ a ∨ t = a) →
    (∀ t a, natNum j t → natNum k a → t ∈ a ∨ t = a) →
    (∀ t, natNum i t → ∃ z, z ∈ t) → (∀ t, natNum j t → ∃ z, z ∈ t) →
    ∀ p q e, mulAddCode k i p e → mulAddCode k j q e →
      p = q ∧ ∃ t, natNum i t ∧ natNum j t := by
  pintro bi bj pi pj p q e ⟨a, t, n, ha, ht, hn, he⟩ ⟨b, u, m, hb, hu, hm, hf⟩
  phave stride := (natNum_unique k)(a, b)[ha, hb]
  prw [← stride] at hm
  pcases natMul_add_positive_injective(a, p, q, n, m, t, u, e)[hn, hm, bi(t, a)[ht, ha],
      bj(u, a)[hu, ha], pi(t)[ht], pj(u)[hu], he, hf] with ⟨pair, tag⟩
  prw [← tag] at hu
  pexact ⟨pair, t, ht, hu⟩

fol_theorem formulaNodeCode_compare (i j : Nat) : ZF ⊢
    (∀ t a, natNum (S i) t → natNum 6 a → t ∈ a ∨ t = a) →
    (∀ t a, natNum (S j) t → natNum 6 a → t ∈ a ∨ t = a) →
    ∀ p q e, formulaNodeCode (S i) p e → formulaNodeCode (S j) q e →
      p = q ∧ ∃ t, natNum (S i) t ∧ natNum (S j) t := by
  pintro bi bj p q e ⟨n, hn, next⟩ ⟨m, hm, next'⟩
  phave same := successor_inj(n, m, e)[next, next']
  prw [← same] at hm
  pexact (mulAddCode_compare 6 (S i) (S j))[bi, bj, (natNum_positive i),
      (natNum_positive j)](p, q, n)[hn, hm]

fol_theorem mulAddCode_succ (k j : Nat) : ZF ⊢
    ∀ p q r, mulAddCode k j p q → successor q r → mulAddCode k (S j) p r := by
  pintro p q r ⟨a, t, n, ha, ht, mul, add⟩ next
  pcases (exists_natNum j) with ⟨s, fs, hs⟩
  phave same := (natNum_unique j)(s, t)[hs, ht]
  prw [same] at fs
  pcases exists_finiteOrdinal_successor(t)[fs] with ⟨u, _, succ⟩
  pexact ⟨a, u, n, ha, ⟨t, ht, succ⟩, mul, natAdd_step(n, t, u, q, r)[succ, add, next]⟩

fol_theorem atomCode_compare (i j : Nat) : ZF ⊢
    (∀ t a, natNum (S i) t → natNum 2 a → t ∈ a ∨ t = a) →
    (∀ t a, natNum (S j) t → natNum 2 a → t ∈ a ∨ t = a) →
    ∀ a b c d e, atomCode i a b e → atomCode j c d e →
      (a = c ∧ b = d) ∧ ∃ t, natNum (S i) t ∧ natNum (S j) t := by
  pintro bi bj a b c d e ⟨p, n, hp, hn, node⟩ ⟨q, m, hq, hm, node'⟩
  phave same := and_left[(formulaNodeCode_compare 0 0)[(natNum_le 1 5),
      (natNum_le 1 5)](n, m, e)[node, node']]
  prw [← same] at hm
  phave finite : finiteOrdinal n
  · pcases hn with ⟨stride, t, v, _, _, _, add⟩
    pexact finiteOrdinal_of_natAdd_result(v, t, n)[add]
  pcases exists_finiteOrdinal_successor(n)[finite] with ⟨r, _, next⟩
  pcases (mulAddCode_compare 2 (S i) (S j))[bi, bj, (natNum_positive i),
      (natNum_positive j)](p, q, r)[(mulAddCode_succ 2 i)(p, n, r)[hn, next],
      (mulAddCode_succ 2 j)(q, n, r)[hm, next]] with ⟨paired, tags⟩
  prw [← paired] at hq
  pexact ⟨natPair_injective(a, b, c, d, p)[hp, hq], tags⟩

fol_theorem empty_not_formulaNodeCode (j : Nat) : ZF ⊢
    ∀ e p, empty e → formulaNodeCode j p e → ⊥ := by
  pintro e p empty ⟨n, _, next⟩
  pexact empty(n)[successor_mem_self(n, e)[next]]

fol_theorem verumCode_not_formulaNodeCode (j : Nat) : ZF ⊢
    ∀ e p, verumCode e → formulaNodeCode (S j) p e → ⊥ := by
  pintro e p ⟨z, empty, first⟩ ⟨n, ⟨a, t, m, _, ht, _, add⟩, next⟩
  phave same := successor_inj(z, n, e)[first, next]
  prw [same] at empty
  pcases (natNum_positive j)(t)[ht] with ⟨x, hx⟩
  pcases natAdd_right_mem_or_eq(m, t, n)[add] with member | eq
  · pexact empty(t)[member]
  · prw [eq] at hx
    pexact empty(x)[hx]

fol_theorem empty_not_verumCode : ZF ⊢ ∀ e, empty e → verumCode e → ⊥ := by
  pintro e h ⟨z, _, next⟩
  pexact h(z)[successor_mem_self(z, e)[next]]

fol_theorem empty_not_equalCode : ZF ⊢ ∀ e a b, empty e → equalCode a b e → ⊥ := by
  pintro e a b h ⟨_, p, _, _, node⟩
  pexact (empty_not_formulaNodeCode 1)(e, p)[h, node]

fol_theorem verumCode_not_equalCode : ZF ⊢ ∀ e a b, verumCode e → equalCode a b e → ⊥ := by
  pintro e a b h ⟨_, p, _, _, node⟩
  pexact (verumCode_not_formulaNodeCode 0)(e, p)[h, node]

fol_theorem equalCode_injective : ZF ⊢ ∀ e a b c d,
    equalCode a b e → equalCode c d e → a = c ∧ b = d := by
  pintro e a b c d h g
  pexact and_left[(atomCode_compare 0 0)[(natNum_le 1 1), (natNum_le 1 1)](a, b, c, d, e)[h, g]]

fol_theorem empty_not_memCode : ZF ⊢ ∀ e a b, empty e → memCode a b e → ⊥ := by
  pintro e a b h ⟨_, p, _, _, node⟩
  pexact (empty_not_formulaNodeCode 1)(e, p)[h, node]

fol_theorem verumCode_not_memCode : ZF ⊢ ∀ e a b, verumCode e → memCode a b e → ⊥ := by
  pintro e a b h ⟨_, p, _, _, node⟩
  pexact (verumCode_not_formulaNodeCode 0)(e, p)[h, node]

fol_theorem memCode_injective : ZF ⊢ ∀ e a b c d,
    memCode a b e → memCode c d e → a = c ∧ b = d := by
  pintro e a b c d h g
  pexact and_left[(atomCode_compare 1 1)[(natNum_le 2 0), (natNum_le 2 0)](a, b, c, d, e)[h, g]]

fol_theorem empty_not_impCode : ZF ⊢ ∀ e a b, empty e → impCode a b e → ⊥ := by
  pintro e a b h ⟨p, _, node⟩
  pexact (empty_not_formulaNodeCode 2)(e, p)[h, node]

fol_theorem verumCode_not_impCode : ZF ⊢ ∀ e a b, verumCode e → impCode a b e → ⊥ := by
  pintro e a b h ⟨p, _, node⟩
  pexact (verumCode_not_formulaNodeCode 1)(e, p)[h, node]

fol_theorem impCode_injective : ZF ⊢ ∀ e a b c d,
    impCode a b e → impCode c d e → a = c ∧ b = d := by
  pintro e a b c d ⟨p, hp, h⟩ ⟨q, hq, g⟩
  phave same := and_left[(formulaNodeCode_compare 1 1)[(natNum_le 2 4),
      (natNum_le 2 4)](p, q, e)[h, g]]
  prw [← same] at hq
  pexact natPair_injective(a, b, c, d, p)[hp, hq]

fol_theorem empty_not_conjCode : ZF ⊢ ∀ e a b, empty e → conjCode a b e → ⊥ := by
  pintro e a b h ⟨p, _, node⟩
  pexact (empty_not_formulaNodeCode 3)(e, p)[h, node]

fol_theorem verumCode_not_conjCode : ZF ⊢ ∀ e a b, verumCode e → conjCode a b e → ⊥ := by
  pintro e a b h ⟨p, _, node⟩
  pexact (verumCode_not_formulaNodeCode 2)(e, p)[h, node]

fol_theorem conjCode_injective : ZF ⊢ ∀ e a b c d,
    conjCode a b e → conjCode c d e → a = c ∧ b = d := by
  pintro e a b c d ⟨p, hp, h⟩ ⟨q, hq, g⟩
  phave same := and_left[(formulaNodeCode_compare 2 2)[(natNum_le 3 3),
      (natNum_le 3 3)](p, q, e)[h, g]]
  prw [← same] at hq
  pexact natPair_injective(a, b, c, d, p)[hp, hq]

fol_theorem empty_not_disjCode : ZF ⊢ ∀ e a b, empty e → disjCode a b e → ⊥ := by
  pintro e a b h ⟨p, _, node⟩
  pexact (empty_not_formulaNodeCode 4)(e, p)[h, node]

fol_theorem verumCode_not_disjCode : ZF ⊢ ∀ e a b, verumCode e → disjCode a b e → ⊥ := by
  pintro e a b h ⟨p, _, node⟩
  pexact (verumCode_not_formulaNodeCode 3)(e, p)[h, node]

fol_theorem disjCode_injective : ZF ⊢ ∀ e a b c d,
    disjCode a b e → disjCode c d e → a = c ∧ b = d := by
  pintro e a b c d ⟨p, hp, h⟩ ⟨q, hq, g⟩
  phave same := and_left[(formulaNodeCode_compare 3 3)[(natNum_le 4 2),
      (natNum_le 4 2)](p, q, e)[h, g]]
  prw [← same] at hq
  pexact natPair_injective(a, b, c, d, p)[hp, hq]

fol_theorem empty_not_allCode : ZF ⊢ ∀ e a, empty e → allCode a e → ⊥ := by
  pintro e a h node
  pexact (empty_not_formulaNodeCode 5)(e, a)[h, node]

fol_theorem verumCode_not_allCode : ZF ⊢ ∀ e a, verumCode e → allCode a e → ⊥ := by
  pintro e a h node
  pexact (verumCode_not_formulaNodeCode 4)(e, a)[h, node]

fol_theorem allCode_injective : ZF ⊢ ∀ e a c,
    allCode a e → allCode c e → a = c := by
  pintro e a c h g
  pexact and_left[(formulaNodeCode_compare 4 4)[(natNum_le 5 1),
      (natNum_le 5 1)](a, c, e)[h, g]]

fol_theorem empty_not_exCode : ZF ⊢ ∀ e a, empty e → exCode a e → ⊥ := by
  pintro e a h node
  pexact (empty_not_formulaNodeCode 6)(e, a)[h, node]

fol_theorem verumCode_not_exCode : ZF ⊢ ∀ e a, verumCode e → exCode a e → ⊥ := by
  pintro e a h node
  pexact (verumCode_not_formulaNodeCode 5)(e, a)[h, node]

fol_theorem exCode_injective : ZF ⊢ ∀ e a c,
    exCode a e → exCode c e → a = c := by
  pintro e a c h g
  pexact and_left[(formulaNodeCode_compare 5 5)[(natNum_le 6 0),
      (natNum_le 6 0)](a, c, e)[h, g]]

fol_theorem equalCode_not_memCode : ZF ⊢ ∀ e a b c d,
    equalCode a b e → memCode c d e → ⊥ := by
  pintro e a b c d h g
  pcases and_right[(atomCode_compare 0 1)[(natNum_le 1 1),
      (natNum_le 2 0)](a, b, c, d, e)[h, g]] with ⟨t, ht, hu⟩
  pexact not_mem_self(t)[(natNum_mem 1 0)(t, t)[ht, hu]]

fol_theorem equalCode_not_impCode : ZF ⊢ ∀ e a b c d,
    equalCode a b e → impCode c d e → ⊥ := by
  pintro e a b c d ⟨_, p, _, _, h⟩ ⟨q, _, g⟩
  pcases and_right[(formulaNodeCode_compare 0 1)[(natNum_le 1 5),
      (natNum_le 2 4)](p, q, e)[h, g]] with ⟨t, ht, hu⟩
  pexact not_mem_self(t)[(natNum_mem 1 0)(t, t)[ht, hu]]

fol_theorem equalCode_not_allCode : ZF ⊢ ∀ e a b c,
    equalCode a b e → allCode c e → ⊥ := by
  pintro e a b c ⟨_, p, _, _, h⟩ g
  pcases and_right[(formulaNodeCode_compare 0 4)[(natNum_le 1 5),
      (natNum_le 5 1)](p, c, e)[h, g]] with ⟨t, ht, hu⟩
  pexact not_mem_self(t)[(natNum_mem 1 3)(t, t)[ht, hu]]

fol_theorem equalCode_not_conjCode : ZF ⊢ ∀ e a b c d,
    equalCode a b e → conjCode c d e → ⊥ := by
  pintro e a b c d ⟨_, p, _, _, h⟩ ⟨q, _, g⟩
  pcases and_right[(formulaNodeCode_compare 0 2)[(natNum_le 1 5),
      (natNum_le 3 3)](p, q, e)[h, g]] with ⟨t, ht, hu⟩
  pexact not_mem_self(t)[(natNum_mem 1 1)(t, t)[ht, hu]]

fol_theorem equalCode_not_disjCode : ZF ⊢ ∀ e a b c d,
    equalCode a b e → disjCode c d e → ⊥ := by
  pintro e a b c d ⟨_, p, _, _, h⟩ ⟨q, _, g⟩
  pcases and_right[(formulaNodeCode_compare 0 3)[(natNum_le 1 5),
      (natNum_le 4 2)](p, q, e)[h, g]] with ⟨t, ht, hu⟩
  pexact not_mem_self(t)[(natNum_mem 1 2)(t, t)[ht, hu]]

fol_theorem equalCode_not_exCode : ZF ⊢ ∀ e a b c,
    equalCode a b e → exCode c e → ⊥ := by
  pintro e a b c ⟨_, p, _, _, h⟩ g
  pcases and_right[(formulaNodeCode_compare 0 5)[(natNum_le 1 5),
      (natNum_le 6 0)](p, c, e)[h, g]] with ⟨t, ht, hu⟩
  pexact not_mem_self(t)[(natNum_mem 1 4)(t, t)[ht, hu]]

fol_theorem memCode_not_impCode : ZF ⊢ ∀ e a b c d,
    memCode a b e → impCode c d e → ⊥ := by
  pintro e a b c d ⟨_, p, _, _, h⟩ ⟨q, _, g⟩
  pcases and_right[(formulaNodeCode_compare 0 1)[(natNum_le 1 5),
      (natNum_le 2 4)](p, q, e)[h, g]] with ⟨t, ht, hu⟩
  pexact not_mem_self(t)[(natNum_mem 1 0)(t, t)[ht, hu]]

fol_theorem memCode_not_allCode : ZF ⊢ ∀ e a b c,
    memCode a b e → allCode c e → ⊥ := by
  pintro e a b c ⟨_, p, _, _, h⟩ g
  pcases and_right[(formulaNodeCode_compare 0 4)[(natNum_le 1 5),
      (natNum_le 5 1)](p, c, e)[h, g]] with ⟨t, ht, hu⟩
  pexact not_mem_self(t)[(natNum_mem 1 3)(t, t)[ht, hu]]

fol_theorem memCode_not_conjCode : ZF ⊢ ∀ e a b c d,
    memCode a b e → conjCode c d e → ⊥ := by
  pintro e a b c d ⟨_, p, _, _, h⟩ ⟨q, _, g⟩
  pcases and_right[(formulaNodeCode_compare 0 2)[(natNum_le 1 5),
      (natNum_le 3 3)](p, q, e)[h, g]] with ⟨t, ht, hu⟩
  pexact not_mem_self(t)[(natNum_mem 1 1)(t, t)[ht, hu]]

fol_theorem memCode_not_disjCode : ZF ⊢ ∀ e a b c d,
    memCode a b e → disjCode c d e → ⊥ := by
  pintro e a b c d ⟨_, p, _, _, h⟩ ⟨q, _, g⟩
  pcases and_right[(formulaNodeCode_compare 0 3)[(natNum_le 1 5),
      (natNum_le 4 2)](p, q, e)[h, g]] with ⟨t, ht, hu⟩
  pexact not_mem_self(t)[(natNum_mem 1 2)(t, t)[ht, hu]]

fol_theorem memCode_not_exCode : ZF ⊢ ∀ e a b c,
    memCode a b e → exCode c e → ⊥ := by
  pintro e a b c ⟨_, p, _, _, h⟩ g
  pcases and_right[(formulaNodeCode_compare 0 5)[(natNum_le 1 5),
      (natNum_le 6 0)](p, c, e)[h, g]] with ⟨t, ht, hu⟩
  pexact not_mem_self(t)[(natNum_mem 1 4)(t, t)[ht, hu]]

fol_theorem impCode_not_allCode : ZF ⊢ ∀ e a b c,
    impCode a b e → allCode c e → ⊥ := by
  pintro e a b c ⟨p, _, h⟩ g
  pcases and_right[(formulaNodeCode_compare 1 4)[(natNum_le 2 4),
      (natNum_le 5 1)](p, c, e)[h, g]] with ⟨t, ht, hu⟩
  pexact not_mem_self(t)[(natNum_mem 2 2)(t, t)[ht, hu]]

fol_theorem impCode_not_conjCode : ZF ⊢ ∀ e a b c d,
    impCode a b e → conjCode c d e → ⊥ := by
  pintro e a b c d ⟨p, _, h⟩ ⟨q, _, g⟩
  pcases and_right[(formulaNodeCode_compare 1 2)[(natNum_le 2 4),
      (natNum_le 3 3)](p, q, e)[h, g]] with ⟨t, ht, hu⟩
  pexact not_mem_self(t)[(natNum_mem 2 0)(t, t)[ht, hu]]

fol_theorem impCode_not_disjCode : ZF ⊢ ∀ e a b c d,
    impCode a b e → disjCode c d e → ⊥ := by
  pintro e a b c d ⟨p, _, h⟩ ⟨q, _, g⟩
  pcases and_right[(formulaNodeCode_compare 1 3)[(natNum_le 2 4),
      (natNum_le 4 2)](p, q, e)[h, g]] with ⟨t, ht, hu⟩
  pexact not_mem_self(t)[(natNum_mem 2 1)(t, t)[ht, hu]]

fol_theorem impCode_not_exCode : ZF ⊢ ∀ e a b c,
    impCode a b e → exCode c e → ⊥ := by
  pintro e a b c ⟨p, _, h⟩ g
  pcases and_right[(formulaNodeCode_compare 1 5)[(natNum_le 2 4),
      (natNum_le 6 0)](p, c, e)[h, g]] with ⟨t, ht, hu⟩
  pexact not_mem_self(t)[(natNum_mem 2 3)(t, t)[ht, hu]]

fol_theorem allCode_not_conjCode : ZF ⊢ ∀ e a c d,
    allCode a e → conjCode c d e → ⊥ := by
  pintro e a c d h ⟨q, _, g⟩
  pcases and_right[(formulaNodeCode_compare 4 2)[(natNum_le 5 1),
      (natNum_le 3 3)](a, q, e)[h, g]] with ⟨t, ht, hu⟩
  pexact not_mem_self(t)[(natNum_mem 3 1)(t, t)[hu, ht]]

fol_theorem allCode_not_disjCode : ZF ⊢ ∀ e a c d,
    allCode a e → disjCode c d e → ⊥ := by
  pintro e a c d h ⟨q, _, g⟩
  pcases and_right[(formulaNodeCode_compare 4 3)[(natNum_le 5 1),
      (natNum_le 4 2)](a, q, e)[h, g]] with ⟨t, ht, hu⟩
  pexact not_mem_self(t)[(natNum_mem 4 0)(t, t)[hu, ht]]

fol_theorem allCode_not_exCode : ZF ⊢ ∀ e a c,
    allCode a e → exCode c e → ⊥ := by
  pintro e a c h g
  pcases and_right[(formulaNodeCode_compare 4 5)[(natNum_le 5 1),
      (natNum_le 6 0)](a, c, e)[h, g]] with ⟨t, ht, hu⟩
  pexact not_mem_self(t)[(natNum_mem 5 0)(t, t)[ht, hu]]

fol_theorem conjCode_not_disjCode : ZF ⊢ ∀ e a b c d,
    conjCode a b e → disjCode c d e → ⊥ := by
  pintro e a b c d ⟨p, _, h⟩ ⟨q, _, g⟩
  pcases and_right[(formulaNodeCode_compare 2 3)[(natNum_le 3 3),
      (natNum_le 4 2)](p, q, e)[h, g]] with ⟨t, ht, hu⟩
  pexact not_mem_self(t)[(natNum_mem 3 0)(t, t)[ht, hu]]

fol_theorem conjCode_not_exCode : ZF ⊢ ∀ e a b c,
    conjCode a b e → exCode c e → ⊥ := by
  pintro e a b c ⟨p, _, h⟩ g
  pcases and_right[(formulaNodeCode_compare 2 5)[(natNum_le 3 3),
      (natNum_le 6 0)](p, c, e)[h, g]] with ⟨t, ht, hu⟩
  pexact not_mem_self(t)[(natNum_mem 3 2)(t, t)[ht, hu]]

fol_theorem disjCode_not_exCode : ZF ⊢ ∀ e a b c,
    disjCode a b e → exCode c e → ⊥ := by
  pintro e a b c ⟨p, _, h⟩ g
  pcases and_right[(formulaNodeCode_compare 3 5)[(natNum_le 4 2),
      (natNum_le 6 0)](p, c, e)[h, g]] with ⟨t, ht, hu⟩
  pexact not_mem_self(t)[(natNum_mem 4 1)(t, t)[ht, hu]]

end FOL.ZF

end
