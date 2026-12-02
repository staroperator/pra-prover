module

public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.Foundations.FormulaCode
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Nat.Pairing

/-!
# Injectivity and disjointness of internal formula constructors

This module proves that the five internal formula constructors (`falsum`, equality,
membership, implication, and universal quantification) have pairwise disjoint ranges and
injective arguments on finite ordinals in ZF.

- `ZF.natMul_six_of_three` and `ZF.natMul_add_positive_compare` relate multiples of three and
  six with bounded remainders so constructor tags can be separated.
- `ZF.equalCode_ne_memCode`, `ZF.equalCode_ne_impCode`, `ZF.impCode_ne_allCode`, and companion
  disequalities prove pairwise disjointness of all five constructor tags.
- `ZF.equalCode_injective`, `ZF.memCode_injective`, `ZF.impCode_injective`, and
  `ZF.allCode_injective` recover unique immediate components from each compound code.
-/

pra

/-!
## Consecutive multiples of a finite ordinal
- `ZF.natMul_successor_iff` gives the step between consecutive multiples.
- `ZF.natMul_next_le` bounds this step by any later multiple.
-/

namespace FOL.ZF

open SetTheory

fol_theorem natMul_successor_iff : ZF ⊢ ∀ a i j v, finiteOrdinal(a) → finiteOrdinal(i) →
    successor(i, j) →
    (natMul(a, j, v) ↔ ∃ u, natMul(a, i, u) ∧ natAdd(u, a, v)) := by
  pintro a i j v fa fi next
  phave build : ∀ u w, natMul(a, i, u) → natAdd(u, a, w) → natMul(a, j, w)
  · pintro u w mul add
    pcases mul with ⟨_, z, zero, history⟩
    pconstructor
    · pexact fa
    pexists z
    pconstructor
    · pexact zero
    papply (finiteRecursion_successor (fun i u v => natAdd(u, a, v)))[z, i, j, u, w]
    · pexact fi
    · pexact next
    · papply finiteOrdinal_of_natAdd_result[u, a, w]
      pexact add
    · pexact history
    · pexact add
  pconstructor
  · pintro mul
    phave existsU : ∃ u, finiteOrdinal(u) ∧ natMul(a, i, u)
    · papply exists_natMul[a, i]
      · pexact fa
      · pexact fi
    pcases existsU with ⟨u, fu, product⟩
    phave existsW : ∃ w, finiteOrdinal(w) ∧ natAdd(u, a, w)
    · papply exists_natAdd[u, a]
      · pexact fu
      · pexact fa
    pcases existsW with ⟨w, _, add⟩
    phave same : v = w
    · papply natMul_unique[a, j, v, w]
      · pexact mul
      · papply build[u, w]
        · pexact product
        · pexact add
    pexists u
    pconstructor
    · pexact product
    · psubst same
      pexact add
  · pintro witnesses
    pcases witnesses with ⟨u, product, add⟩
    papply build[u, v]
    · pexact product
    · pexact add

fol_theorem natMul_zero : ZF ⊢ ∀ k z, finiteOrdinal(k) → natZero(z) → natMul(k, z, z) := by
  pintro k z fk zero
  pconstructor
  · pexact fk
  pexists z
  pconstructor
  · pexact zero
  papply (finiteRecursion_zero (fun i u v => natAdd(u, k, v)))[z, z]
  · pexact zero
  · papply finiteOrdinal_empty[z]
    pexact zero

/-- The next multiple after index i is at most the multiple at any index above i. -/
fol_theorem natMul_next_le : ZF ⊢ ∀ k j, finiteOrdinal(k) → finiteOrdinal(j) →
    ∀ i a b c, i ∈ j → natMul(k, i, a) → natAdd(a, k, b) → natMul(k, j, c) →
      (b ∈ c ∨ b = c) := by
  pintro k j fk fj
  papply (finiteOrdinal_induction (fun j => ∀ i a b c,
    i ∈ j → natMul(k, i, a) → natAdd(a, k, b) → natMul(k, j, c) →
      (b ∈ c ∨ b = c)))[j]
  · pintro j empty i a b c less first step last
    pexfalso
    papply empty[i]
    pexact less
  · pintro l j fl next previous i a b c less first step last
    phave cases : i ∈ l ∨ i = l
    · papply next[i]
      pexact less
    pcases cases with earlier | same
    · phave existsD : ∃ d, natMul(k, l, d) ∧ natAdd(d, k, c)
      · papply natMul_successor_iff[k, l, j, c]
        · pexact fk
        · pexact fl
        · pexact next
        · pexact last
      pcases existsD with ⟨d, product, add⟩
      phave bd : b ∈ d ∨ b = d
      · papply previous[i, a, b, d]
        · pexact earlier
        · pexact first
        · pexact step
        · pexact product
      phave dc : (d ∈ c ∨ d = c) ∧ (∀ t, t ∈ k → d ∈ c)
      · papply natAdd_left_mem_or_eq[d, k, c]
        pexact add
      pcases dc with ⟨dc, _⟩
      papply mem_or_eq_trans_of_ordinal[b, d, c]
      · phave fc : finiteOrdinal(c)
        · papply finiteOrdinal_of_natAdd_result[d, k, c]
          pexact add
        pcases fc with ⟨oc, _⟩
        pexact oc
      · pexact bd
      · pexact dc
    · phave atJ : natMul(k, j, b)
      · papply natMul_successor_iff[k, l, j, b]
        · pexact fk
        · pexact fl
        · pexact next
        · pexists a
          pconstructor
          · prw [same] at first
            pexact first
          · pexact step
      pright
      papply natMul_unique[k, j, b, c]
      · pexact atJ
      · pexact last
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

fol_theorem natAdd_step : ZF ⊢ ∀ a i j u v, successor(i, j) → natAdd(a, i, u) →
    successor(u, v) → natAdd(a, j, v) := by
  pintro a i j u v next add finish
  phave fi : finiteOrdinal(i)
  · pcases add with ⟨fi, _⟩
    pexact fi
  papply (finiteRecursion_successor (fun k x y => successor(x, y)))[a, i, j, u, v]
  · pexact fi
  · pexact next
  · papply finiteOrdinal_successor[u, v]
    · papply finiteOrdinal_of_natAdd_result[a, i, u]
      pexact add
    · pexact finish
  · pexact add
  · pexact finish

fol_theorem natAdd_associate : ZF ⊢ ∀ c, finiteOrdinal(c) →
    ∀ a b ab bc v, natAdd(a, b, ab) → natAdd(b, c, bc) → natAdd(ab, c, v) →
      natAdd(a, bc, v) := by
  pintro c fc
  papply (finiteOrdinal_induction (fun c => ∀ a b ab bc v, natAdd(a, b, ab) →
    natAdd(b, c, bc) → natAdd(ab, c, v) → natAdd(a, bc, v)))[c]
  · pintro c empty a b ab bc v hab hbc hv
    phave sameB : b = bc
    · papply natAdd_at_zero[b, c, bc]
      · pexact empty
      · pexact hbc
    phave sameV : ab = v
    · papply natAdd_at_zero[ab, c, v]
      · pexact empty
      · pexact hv
    prw [sameB, sameV] at hab
    pexact hab
  · pintro c d fc next earlier a b ab bd v hab hbd hv
    phave atC : ∃ bc, natAdd(b, c, bc) ∧ successor(bc, bd)
    · papply natAdd_at_successor[b, c, d, bd]
      · pexact next
      · pexact hbd
    phave atV : ∃ u, natAdd(ab, c, u) ∧ successor(u, v)
    · papply natAdd_at_successor[ab, c, d, v]
      · pexact next
      · pexact hv
    pcases atC with ⟨bc, hbc, afterBC⟩
    pcases atV with ⟨u, hu, afterU⟩
    papply natAdd_step[a, bc, bd, u, v]
    · pexact afterBC
    · papply earlier[a, b, ab, bc, u]
      · pexact hab
      · pexact hbc
      · pexact hu
    · pexact afterU
  · pexact fc

fol_theorem finiteOrdinal_of_natNum_three : ZF ⊢ ∀ t, (natNum 3)(t) → finiteOrdinal(t) := by
  pintro t code
  pcases code with ⟨two, twoCode, next3⟩
  pcases twoCode with ⟨one, oneCode, next2⟩
  pcases oneCode with ⟨zero, empty, next1⟩
  papply finiteOrdinal_successor[two, t]
  · papply finiteOrdinal_successor[one, two]
    · papply finiteOrdinal_successor[zero, one]
      · papply finiteOrdinal_empty[zero]
        pexact empty
      · pexact next1
    · pexact next2
  · pexact next3

/-- Every multiple of six is a multiple of three. -/
fol_theorem natMul_six_of_three : ZF ⊢ ∀ three six p v, (natNum 3)(three) →
    natAdd(three, three, six) → natMul(six, p, v) → ∃ q, natMul(three, q, v) := by
  pintro three six p v threeCode sixCode product
  phave ft : finiteOrdinal(three)
  · papply finiteOrdinal_of_natNum_three[three]
    pexact threeCode
  phave fs : finiteOrdinal(six)
  · papply finiteOrdinal_of_natAdd_result[three, three, six]
    pexact sixCode
  phave fp : finiteOrdinal(p)
  · pcases product with ⟨_, _, _, finite, _⟩
    pexact finite
  phave atIndex : ∀ v, natMul(six, p, v) → ∃ q, natMul(three, q, v)
  · papply (finiteOrdinal_induction (fun p => ∀ v, natMul(six, p, v) →
      ∃ q, natMul(three, q, v)))[p]
    · pintro z empty v product
      phave same : v = z
      · papply natMul_unique[six, z, v, z]
        · pexact product
        · papply natMul_zero[six, z]
          · pexact fs
          · pexact empty
      pexists z
      psubst same
      papply natMul_zero[three, z]
      · pexact ft
      · pexact empty
    · pintro i j fi next earlier v product
      phave previous : ∃ u, natMul(six, i, u) ∧ natAdd(u, six, v)
      · papply natMul_successor_iff[six, i, j, v]
        · pexact fs
        · pexact fi
        · pexact next
        · pexact product
      pcases previous with ⟨u, smaller, last⟩
      phave previousThree : ∃ q, natMul(three, q, u)
      · papply earlier[u]
        pexact smaller
      pcases previousThree with ⟨q, threeMul⟩
      phave existsX : ∃ x, finiteOrdinal(x) ∧ natAdd(u, three, x)
      · papply exists_natAdd[u, three]
        · papply finiteOrdinal_of_natAdd_left[u, six, v]
          pexact last
        · pexact ft
      pcases existsX with ⟨x, fx, addX⟩
      phave existsY : ∃ y, finiteOrdinal(y) ∧ natAdd(x, three, y)
      · papply exists_natAdd[x, three]
        · pexact fx
        · pexact ft
      pcases existsY with ⟨y, _, addY⟩
      phave combine : ∀ a b ab bc v, natAdd(a, b, ab) → natAdd(b, three, bc) →
          natAdd(ab, three, v) → natAdd(a, bc, v)
      · papply natAdd_associate[three]
        pexact ft
      phave same : y = v
      · papply natAdd_unique[u, six, y, v]
        · papply combine[u, three, x, six, y]
          · pexact addX
          · pexact sixCode
          · pexact addY
        · pexact last
      phave fq : finiteOrdinal(q)
      · pcases threeMul with ⟨_, _, _, finite, _⟩
        pexact finite
      phave existsR : ∃ r, finiteOrdinal(r) ∧ successor(q, r)
      · papply exists_finiteOrdinal_successor[q]
        pexact fq
      pcases existsR with ⟨r, fr, nextR⟩
      phave existsS : ∃ s, finiteOrdinal(s) ∧ successor(r, s)
      · papply exists_finiteOrdinal_successor[r]
        pexact fr
      pcases existsS with ⟨s, _, nextS⟩
      pexists s
      prw [same] at addY
      papply natMul_successor_iff[three, r, s, v]
      · pexact ft
      · pexact fr
      · pexact nextS
      · pexists x
        pconstructor
        · papply natMul_successor_iff[three, q, r, x]
          · pexact ft
          · pexact fq
          · pexact nextR
          · pexists u
            pconstructor
            · pexact threeMul
            · pexact addX
        · pexact addY
    · pexact fp
  papply atIndex[v]
  pexact product

end FOL.ZF

/-! ## Disjointness and injectivity of formula constructors -/

namespace FOL.ZF

open SetTheory

fol_theorem natMul_add_positive_compare : ZF ⊢ ∀ k i j a b d t s e,
    finiteOrdinal(k) → i ∈ j →
    natMul(k, i, a) → natMul(k, j, b) → natAdd(a, k, d) →
    (t ∈ k ∨ t = k) → natAdd(a, t, e) → (∃ z, z ∈ s) → natAdd(b, s, e) → ⊥ := by
  pintro k i j a b d t s e fk earlier first second next within firstOffset positive secondOffset
  phave bound : ∀ l x y z, l ∈ j → natMul(k, l, x) → natAdd(x, k, y) → natMul(k, j, z) →
      (y ∈ z ∨ y = z)
  · papply natMul_next_le[k, j]
    · pexact fk
    · pcases second with ⟨_, _, _, finite, _⟩
      pexact finite
  phave dj : d ∈ b ∨ d = b
  · papply bound[i, a, d, b]
    · pexact earlier
    · pexact first
    · pexact next
    · pexact second
  phave ed : e ∈ d ∨ e = d
  · pcases within with small | same
    · pleft
      papply natAdd_mem_right[a, t, k, e, d]
      · pexact small
      · pexact firstOffset
      · pexact next
    · pright
      papply natAdd_unique[a, k, e, d]
      · prw [same] at firstOffset
        pexact firstOffset
      · pexact next
  phave oe : ordinal(e)
  · phave fe : finiteOrdinal(e)
    · papply finiteOrdinal_of_natAdd_result[b, s, e]
      pexact secondOffset
    pcases fe with ⟨ord, _⟩
    pexact ord
  phave be : b ∈ e
  · phave growth : (b ∈ e ∨ b = e) ∧ ∀ z, z ∈ s → b ∈ e
    · papply natAdd_left_mem_or_eq[b, s, e]
      pexact secondOffset
    pcases growth with ⟨_, strict⟩
    pcases positive with ⟨z, hz⟩
    papply strict[z]
    pexact hz
  phave eb : e ∈ b ∨ e = b
  · papply mem_or_eq_trans_of_ordinal[e, d, b]
    · papply ordinal_of_mem[e, b]
      · pexact oe
      · pexact be
    · pexact ed
    · pexact dj
  papply not_mem_self[e]
  pcases eb with inside | same
  · papply mem_of_mem_of_ordinal[e, b, e]
    · pexact oe
    · pexact be
    · pexact inside
  · prw [same] at be
    prw [same]
    pexact be

/-- In the interval from one multiple to the next, the index and positive offset are unique.
The lower endpoint is excluded and the upper endpoint is included. -/
fol_theorem natMul_add_positive_injective : ZF ⊢ ∀ k i j a b t s e,
    natMul(k, i, a) → natMul(k, j, b) →
    (t ∈ k ∨ t = k) → (s ∈ k ∨ s = k) → (∃ z, z ∈ t) → (∃ z, z ∈ s) →
    natAdd(a, t, e) → natAdd(b, s, e) → i = j ∧ t = s := by
  pintro k i j a b t s e first second tBound sBound tPos sPos atT atS
  phave fk : finiteOrdinal(k)
  · pcases first with ⟨finite, _⟩
    pexact finite
  phave oi : ordinal(i)
  · pcases first with ⟨_, _, _, finite, _⟩
    pcases finite with ⟨ord, _⟩
    pexact ord
  phave oj : ordinal(j)
  · pcases second with ⟨_, _, _, finite, _⟩
    pcases finite with ⟨ord, _⟩
    pexact ord
  phave trichotomy : i ∈ j ∨ i = j ∨ j ∈ i
  · papply ordinal_trichotomy[i, j]
    · pexact oi
    · pexact oj
  pcases trichotomy with earlier | same | later
  · pexfalso
    phave next : ∃ d, finiteOrdinal(d) ∧ natAdd(a, k, d)
    · papply exists_natAdd[a, k]
      · papply finiteOrdinal_of_natMul_result[k, i, a]
        pexact first
      · pexact fk
    pcases next with ⟨d, _, step⟩
    papply natMul_add_positive_compare[k, i, j, a, b, d, t, s, e]
    · pexact fk
    · pexact earlier
    · pexact first
    · pexact second
    · pexact step
    · pexact tBound
    · pexact atT
    · pexact sPos
    · pexact atS
  · phave product : a = b
    · papply natMul_unique[k, i, a, b]
      · pexact first
      · psubst same
        pexact second
    pconstructor
    · pexact same
    · papply natAdd_left_cancel[a, t, s, e]
      · pexact atT
      · psubst product
        pexact atS
  · pexfalso
    phave next : ∃ d, finiteOrdinal(d) ∧ natAdd(b, k, d)
    · papply exists_natAdd[b, k]
      · papply finiteOrdinal_of_natMul_result[k, j, b]
        pexact second
      · pexact fk
    pcases next with ⟨d, _, step⟩
    papply natMul_add_positive_compare[k, j, i, b, a, d, s, t, e]
    · pexact fk
    · pexact later
    · pexact second
    · pexact first
    · pexact step
    · pexact sBound
    · pexact atS
    · pexact tPos
    · pexact atT

fol_theorem natAdd_offset_one : ZF ⊢ ∀ a b z one, finiteOrdinal(a) →
    natZero(z) → successor(z, one) → successor(a, b) → natAdd(a, one, b) := by
  pintro a b z one fa empty first next
  papply natAdd_step[a, z, one, a, b]
  · pexact first
  · papply (finiteRecursion_zero (fun i u v => successor(u, v)))[z, a]
    · pexact empty
    · pexact fa
  · pexact next

fol_theorem equalCode_offset : ZF ⊢ ∀ i j e six z one, equalCode(i, j, e) →
    (natNum 6)(six) → natZero(z) → successor(z, one) →
    ∃ p a, natPair(i, j, p) ∧ natMul(six, p, a) ∧ natAdd(a, one, e) := by
  pintro i j e six z one code sixCode empty first
  pcases code with ⟨p, k, a, pair, kCode, product, next⟩
  phave same : k = six
  · papply natNum_six_unique[k, six]
    · pexact kCode
    · pexact sixCode
  prw [same] at product
  pexists p
  pexists a
  pconstructor
  · pexact pair
  pconstructor
  · pexact product
  · papply natAdd_offset_one[a, e, z, one]
    · papply finiteOrdinal_of_natMul_result[six, p, a]
      pexact product
    · pexact empty
    · pexact first
    · pexact next

fol_theorem memCode_offset : ZF ⊢ ∀ i j e six three four, memCode(i, j, e) →
    (natNum 6)(six) → (natNum 3)(three) → successor(three, four) →
    ∃ p a, natPair(i, j, p) ∧ natMul(six, p, a) ∧ natAdd(a, four, e) := by
  pintro i j e six three four code sixCode threeCode afterThree
  pcases code with ⟨p, k, a, l, b, pair, kCode, product, lCode, add, next⟩
  phave sameK : k = six
  · papply natNum_six_unique[k, six]
    · pexact kCode
    · pexact sixCode
  phave sameL : l = three
  · papply natNum_three_unique[l, three]
    · pexact lCode
    · pexact threeCode
  prw [sameK] at product
  prw [sameL] at add
  pexists p
  pexists a
  pconstructor
  · pexact pair
  pconstructor
  · pexact product
  · papply natAdd_step[a, three, four, b, e]
    · pexact afterThree
    · pexact add
    · pexact next

fol_theorem impCode_offset : ZF ⊢ ∀ i j e three z one two, impCode(i, j, e) →
    (natNum 3)(three) → natZero(z) → successor(z, one) → successor(one, two) →
    ∃ p a, natPair(i, j, p) ∧ natMul(three, p, a) ∧ natAdd(a, two, e) := by
  pintro i j e three z one two code threeCode empty first second
  pcases code with ⟨p, k, a, b, pair, kCode, product, nextB, nextE⟩
  phave same : k = three
  · papply natNum_three_unique[k, three]
    · pexact kCode
    · pexact threeCode
  prw [same] at product
  pexists p
  pexists a
  pconstructor
  · pexact pair
  pconstructor
  · pexact product
  · papply natAdd_step[a, one, two, b, e]
    · pexact second
    · papply natAdd_offset_one[a, b, z, one]
      · papply finiteOrdinal_of_natMul_result[three, p, a]
        pexact product
      · pexact empty
      · pexact first
      · pexact nextB
    · pexact nextE

fol_theorem allCode_offset : ZF ⊢ ∀ p e three, allCode(p, e) → (natNum 3)(three) →
    ∃ a, natMul(three, p, a) ∧ natAdd(a, three, e) := by
  pintro p e three code threeCode
  pcases code with ⟨k, a, kCode, product, add⟩
  phave same : k = three
  · papply natNum_three_unique[k, three]
    · pexact kCode
    · pexact threeCode
  prw [same] at product
  prw [same] at add
  pexists a
  pconstructor
  · pexact product
  · pexact add

fol_theorem natAdd_not_empty_of_positive : ZF ⊢ ∀ a t e,
    (∃ z, z ∈ t) → natAdd(a, t, e) → ¬ empty(e) := by
  pintro a t e positive add empty
  phave increase : (a ∈ e ∨ a = e) ∧ ∀ z, z ∈ t → a ∈ e
  · papply natAdd_left_mem_or_eq[a, t, e]
    pexact add
  pcases increase with ⟨_, strict⟩
  pcases positive with ⟨z, hz⟩
  papply empty[a]
  papply strict[z]
  pexact hz

fol_theorem natMul_residue_reduce : ZF ⊢ ∀ three six i a e,
    (natNum 3)(three) → natAdd(three, three, six) → natMul(six, i, a) →
    natAdd(a, three, e) → ∃ j, natMul(three, j, e) := by
  pintro three six i a e threeCode stride product add
  phave reduce : ∃ j, natMul(three, j, a)
  · papply natMul_six_of_three[three, six, i, a]
    · pexact threeCode
    · pexact stride
    · pexact product
  pcases reduce with ⟨j, smaller⟩
  phave fj : finiteOrdinal(j)
  · pcases smaller with ⟨_, _, _, finite, _⟩
    pexact finite
  phave next : ∃ k, successor(j, k)
  · papply successor_exists[j]
  pcases next with ⟨k, after⟩
  pexists k
  papply natMul_successor_iff[three, j, k, e]
  · papply finiteOrdinal_of_natNum_three[three]
    pexact threeCode
  · pexact fj
  · pexact after
  · pexists a
    pconstructor
    · pexact smaller
    · pexact add

fol_theorem empty_not_equalCode_of_offset : ZF ⊢
    ∀ one six,
    (∃ z, z ∈ one) →
    (∀ i j e, equalCode(i, j, e) →
      ∃ p a, natPair(i, j, p) ∧ natMul(six, p, a) ∧ natAdd(a, one, e)) →
    ∀ e equal0 equal1, empty(e) → equalCode(equal0, equal1, e) → ⊥ := by
  pintro one six
  pintro onePositive equalOffset
  pintro e iA jA emptyCode codeA
  phave viewA : ∃ p a, natPair(iA, jA, p) ∧ natMul(six, p, a) ∧ natAdd(a, one, e)
  · papply equalOffset[iA, jA, e]
    pexact codeA
  pcases viewA with ⟨_, aA, _, _, addA⟩
  papply natAdd_not_empty_of_positive[aA, one, e]
  · pexact onePositive
  · pexact addA
  · pexact emptyCode

fol_theorem empty_not_memCode_of_offset : ZF ⊢
    ∀ four six,
    (∃ z, z ∈ four) →
    (∀ i j e, memCode(i, j, e) →
      ∃ p a, natPair(i, j, p) ∧ natMul(six, p, a) ∧ natAdd(a, four, e)) →
    ∀ e member0 member1, empty(e) → memCode(member0, member1, e) → ⊥ := by
  pintro four six
  pintro fourPositive memOffset
  pintro e iA jA emptyCode codeA
  phave viewA : ∃ p a, natPair(iA, jA, p) ∧ natMul(six, p, a) ∧ natAdd(a, four, e)
  · papply memOffset[iA, jA, e]
    pexact codeA
  pcases viewA with ⟨_, aA, _, _, addA⟩
  papply natAdd_not_empty_of_positive[aA, four, e]
  · pexact fourPositive
  · pexact addA
  · pexact emptyCode

fol_theorem empty_not_impCode_of_offset : ZF ⊢
    ∀ two three,
    (∃ z, z ∈ two) →
    (∀ i j e, impCode(i, j, e) →
      ∃ p a, natPair(i, j, p) ∧ natMul(three, p, a) ∧ natAdd(a, two, e)) →
    ∀ e imp0 imp1, empty(e) → impCode(imp0, imp1, e) → ⊥ := by
  pintro two three
  pintro twoPositive impOffset
  pintro e iA jA emptyCode codeA
  phave viewA : ∃ p a, natPair(iA, jA, p) ∧ natMul(three, p, a) ∧ natAdd(a, two, e)
  · papply impOffset[iA, jA, e]
    pexact codeA
  pcases viewA with ⟨_, aA, _, _, addA⟩
  papply natAdd_not_empty_of_positive[aA, two, e]
  · pexact twoPositive
  · pexact addA
  · pexact emptyCode

fol_theorem empty_not_allCode_of_offset : ZF ⊢
    ∀ three,
    (∃ z, z ∈ three) →
    (∀ i e, allCode(i, e) →
      ∃ a, natMul(three, i, a) ∧ natAdd(a, three, e)) →
    ∀ e all0, empty(e) → allCode(all0, e) → ⊥ := by
  pintro three
  pintro threePositive allOffset
  pintro e iA emptyCode codeA
  phave viewA : ∃ a, natMul(three, iA, a) ∧ natAdd(a, three, e)
  · papply allOffset[iA, e]
    pexact codeA
  pcases viewA with ⟨aA, _, addA⟩
  papply natAdd_not_empty_of_positive[aA, three, e]
  · pexact threePositive
  · pexact addA
  · pexact emptyCode

fol_theorem equalCode_not_memCode_of_offsets : ZF ⊢
    ∀ one four six,
    (one ∈ four) →
    (one ∈ six) →
    (four ∈ six) →
    (∃ z, z ∈ one) →
    (∃ z, z ∈ four) →
    (∀ i j e, equalCode(i, j, e) →
      ∃ p a, natPair(i, j, p) ∧ natMul(six, p, a) ∧ natAdd(a, one, e)) →
    (∀ i j e, memCode(i, j, e) →
      ∃ p a, natPair(i, j, p) ∧ natMul(six, p, a) ∧ natAdd(a, four, e)) →
    ∀ e i j k l, equalCode(i, j, e) → memCode(k, l, e) → ⊥ := by
  pintro one four six
  pintro oneBeforeFour oneBeforeSix fourBeforeSix onePositive fourPositive equalOffset memOffset
  pintro e iA jA iB jB codeA codeB
  phave viewA : ∃ p a, natPair(iA, jA, p) ∧ natMul(six, p, a) ∧ natAdd(a, one, e)
  · papply equalOffset[iA, jA, e]
    pexact codeA
  pcases viewA with ⟨pA, aA, _, mulA, addA⟩
  phave viewB : ∃ p a, natPair(iB, jB, p) ∧ natMul(six, p, a) ∧ natAdd(a, four, e)
  · papply memOffset[iB, jB, e]
    pexact codeB
  pcases viewB with ⟨pB, aB, _, mulB, addB⟩
  phave same : pA = pB ∧ one = four
  · papply natMul_add_positive_injective[six, pA, pB, aA, aB, one, four, e]
    · pexact mulA
    · pexact mulB
    · pleft
      pexact oneBeforeSix
    · pleft
      pexact fourBeforeSix
    · pexact onePositive
    · pexact fourPositive
    · pexact addA
    · pexact addB
  pcases same with ⟨_, impossible⟩
  papply not_mem_self[four]
  phave smaller : one ∈ four
  · pexact oneBeforeFour
  prw [impossible] at smaller
  pexact smaller

fol_theorem equalCode_not_impCode_of_offsets : ZF ⊢
    ∀ one two three,
    (one ∈ three) →
    (two ∈ three) →
    (∃ z, z ∈ one) →
    (∃ z, z ∈ two) →
    (∀ i j e, impCode(i, j, e) →
      ∃ p a, natPair(i, j, p) ∧ natMul(three, p, a) ∧ natAdd(a, two, e)) →
    (∀ i j e, equalCode(i, j, e) →
      ∃ p a, natMul(three, p, a) ∧ natAdd(a, one, e)) →
    (one ∈ two) →
    ∀ e i j p q, equalCode(i, j, e) → impCode(p, q, e) → ⊥ := by
  pintro one two three
  pintro oneBeforeThree twoBeforeThree onePositive twoPositive impOffset equalModThree oneBeforeTwo
  pintro e iA jA iB jB codeA codeB
  phave viewA : ∃ p a, natMul(three, p, a) ∧ natAdd(a, one, e)
  · papply equalModThree[iA, jA, e]
    pexact codeA
  pcases viewA with ⟨pA, aA, mulA, addA⟩
  phave viewB : ∃ p a, natPair(iB, jB, p) ∧ natMul(three, p, a) ∧ natAdd(a, two, e)
  · papply impOffset[iB, jB, e]
    pexact codeB
  pcases viewB with ⟨pB, aB, _, mulB, addB⟩
  phave same : pA = pB ∧ one = two
  · papply natMul_add_positive_injective[three, pA, pB, aA, aB, one, two, e]
    · pexact mulA
    · pexact mulB
    · pleft
      pexact oneBeforeThree
    · pleft
      pexact twoBeforeThree
    · pexact onePositive
    · pexact twoPositive
    · pexact addA
    · pexact addB
  pcases same with ⟨_, impossible⟩
  papply not_mem_self[two]
  phave smaller : one ∈ two
  · pexact oneBeforeTwo
  prw [impossible] at smaller
  pexact smaller

fol_theorem equalCode_not_allCode_of_offsets : ZF ⊢
    ∀ one three,
    (one ∈ three) →
    (∃ z, z ∈ one) →
    (∃ z, z ∈ three) →
    (∀ i e, allCode(i, e) →
      ∃ a, natMul(three, i, a) ∧ natAdd(a, three, e)) →
    (∀ i j e, equalCode(i, j, e) →
      ∃ p a, natMul(three, p, a) ∧ natAdd(a, one, e)) →
    ∀ e equal0 equal1 all0, equalCode(equal0, equal1, e) → allCode(all0, e) → ⊥ := by
  pintro one three
  pintro oneBeforeThree onePositive threePositive allOffset equalModThree
  pintro e iA jA iB codeA codeB
  phave viewA : ∃ p a, natMul(three, p, a) ∧ natAdd(a, one, e)
  · papply equalModThree[iA, jA, e]
    pexact codeA
  pcases viewA with ⟨pA, aA, mulA, addA⟩
  phave viewB : ∃ a, natMul(three, iB, a) ∧ natAdd(a, three, e)
  · papply allOffset[iB, e]
    pexact codeB
  pcases viewB with ⟨aB, mulB, addB⟩
  phave same : pA = iB ∧ one = three
  · papply natMul_add_positive_injective[three, pA, iB, aA, aB, one, three, e]
    · pexact mulA
    · pexact mulB
    · pleft
      pexact oneBeforeThree
    · pright
      prefl
    · pexact onePositive
    · pexact threePositive
    · pexact addA
    · pexact addB
  pcases same with ⟨_, impossible⟩
  papply not_mem_self[three]
  phave smaller : one ∈ three
  · pexact oneBeforeThree
  prw [impossible] at smaller
  pexact smaller

fol_theorem memCode_not_impCode_of_offsets : ZF ⊢
    ∀ one two three,
    (one ∈ three) →
    (two ∈ three) →
    (∃ z, z ∈ one) →
    (∃ z, z ∈ two) →
    (∀ i j e, impCode(i, j, e) →
      ∃ p a, natPair(i, j, p) ∧ natMul(three, p, a) ∧ natAdd(a, two, e)) →
    (∀ i j e, memCode(i, j, e) →
      ∃ p a, natMul(three, p, a) ∧ natAdd(a, one, e)) →
    (one ∈ two) →
    ∀ e i j p q, memCode(i, j, e) → impCode(p, q, e) → ⊥ := by
  pintro one two three
  pintro oneBeforeThree twoBeforeThree onePositive twoPositive impOffset memModThree oneBeforeTwo
  pintro e iA jA iB jB codeA codeB
  phave viewA : ∃ p a, natMul(three, p, a) ∧ natAdd(a, one, e)
  · papply memModThree[iA, jA, e]
    pexact codeA
  pcases viewA with ⟨pA, aA, mulA, addA⟩
  phave viewB : ∃ p a, natPair(iB, jB, p) ∧ natMul(three, p, a) ∧ natAdd(a, two, e)
  · papply impOffset[iB, jB, e]
    pexact codeB
  pcases viewB with ⟨pB, aB, _, mulB, addB⟩
  phave same : pA = pB ∧ one = two
  · papply natMul_add_positive_injective[three, pA, pB, aA, aB, one, two, e]
    · pexact mulA
    · pexact mulB
    · pleft
      pexact oneBeforeThree
    · pleft
      pexact twoBeforeThree
    · pexact onePositive
    · pexact twoPositive
    · pexact addA
    · pexact addB
  pcases same with ⟨_, impossible⟩
  papply not_mem_self[two]
  phave smaller : one ∈ two
  · pexact oneBeforeTwo
  prw [impossible] at smaller
  pexact smaller

fol_theorem memCode_not_allCode_of_offsets : ZF ⊢
    ∀ one three,
    (one ∈ three) →
    (∃ z, z ∈ one) →
    (∃ z, z ∈ three) →
    (∀ i e, allCode(i, e) →
      ∃ a, natMul(three, i, a) ∧ natAdd(a, three, e)) →
    (∀ i j e, memCode(i, j, e) →
      ∃ p a, natMul(three, p, a) ∧ natAdd(a, one, e)) →
    ∀ e member0 member1 all0, memCode(member0, member1, e) → allCode(all0, e) → ⊥ := by
  pintro one three
  pintro oneBeforeThree onePositive threePositive allOffset memModThree
  pintro e iA jA iB codeA codeB
  phave viewA : ∃ p a, natMul(three, p, a) ∧ natAdd(a, one, e)
  · papply memModThree[iA, jA, e]
    pexact codeA
  pcases viewA with ⟨pA, aA, mulA, addA⟩
  phave viewB : ∃ a, natMul(three, iB, a) ∧ natAdd(a, three, e)
  · papply allOffset[iB, e]
    pexact codeB
  pcases viewB with ⟨aB, mulB, addB⟩
  phave same : pA = iB ∧ one = three
  · papply natMul_add_positive_injective[three, pA, iB, aA, aB, one, three, e]
    · pexact mulA
    · pexact mulB
    · pleft
      pexact oneBeforeThree
    · pright
      prefl
    · pexact onePositive
    · pexact threePositive
    · pexact addA
    · pexact addB
  pcases same with ⟨_, impossible⟩
  papply not_mem_self[three]
  phave smaller : one ∈ three
  · pexact oneBeforeThree
  prw [impossible] at smaller
  pexact smaller

fol_theorem impCode_not_allCode_of_offsets : ZF ⊢
    ∀ two three,
    (two ∈ three) →
    (∃ z, z ∈ two) →
    (∃ z, z ∈ three) →
    (∀ i j e, impCode(i, j, e) →
      ∃ p a, natPair(i, j, p) ∧ natMul(three, p, a) ∧ natAdd(a, two, e)) →
    (∀ i e, allCode(i, e) →
      ∃ a, natMul(three, i, a) ∧ natAdd(a, three, e)) →
    ∀ e imp0 imp1 all0, impCode(imp0, imp1, e) → allCode(all0, e) → ⊥ := by
  pintro two three
  pintro twoBeforeThree twoPositive threePositive impOffset allOffset
  pintro e iA jA iB codeA codeB
  phave viewA : ∃ p a, natPair(iA, jA, p) ∧ natMul(three, p, a) ∧ natAdd(a, two, e)
  · papply impOffset[iA, jA, e]
    pexact codeA
  pcases viewA with ⟨pA, aA, _, mulA, addA⟩
  phave viewB : ∃ a, natMul(three, iB, a) ∧ natAdd(a, three, e)
  · papply allOffset[iB, e]
    pexact codeB
  pcases viewB with ⟨aB, mulB, addB⟩
  phave same : pA = iB ∧ two = three
  · papply natMul_add_positive_injective[three, pA, iB, aA, aB, two, three, e]
    · pexact mulA
    · pexact mulB
    · pleft
      pexact twoBeforeThree
    · pright
      prefl
    · pexact twoPositive
    · pexact threePositive
    · pexact addA
    · pexact addB
  pcases same with ⟨_, impossible⟩
  papply not_mem_self[three]
  phave smaller : two ∈ three
  · pexact twoBeforeThree
  prw [impossible] at smaller
  pexact smaller

fol_theorem equalCode_injective_of_offset : ZF ⊢
    ∀ one six,
    (one ∈ six) →
    (∃ z, z ∈ one) →
    (∀ i j e, equalCode(i, j, e) →
      ∃ p a, natPair(i, j, p) ∧ natMul(six, p, a) ∧ natAdd(a, one, e)) →
    ∀ e i j i' j', equalCode(i, j, e) → equalCode(i', j', e) → i = i' ∧ j = j' := by
  pintro one six
  pintro oneBeforeSix onePositive equalOffset
  pintro e iA jA iB jB codeA codeB
  phave viewA : ∃ p a, natPair(iA, jA, p) ∧ natMul(six, p, a) ∧ natAdd(a, one, e)
  · papply equalOffset[iA, jA, e]
    pexact codeA
  pcases viewA with ⟨pA, aA, pairA, mulA, addA⟩
  phave viewB : ∃ p a, natPair(iB, jB, p) ∧ natMul(six, p, a) ∧ natAdd(a, one, e)
  · papply equalOffset[iB, jB, e]
    pexact codeB
  pcases viewB with ⟨pB, aB, pairB, mulB, addB⟩
  phave same : pA = pB ∧ one = one
  · papply natMul_add_positive_injective[six, pA, pB, aA, aB, one, one, e]
    · pexact mulA
    · pexact mulB
    · pleft
      pexact oneBeforeSix
    · pleft
      pexact oneBeforeSix
    · pexact onePositive
    · pexact onePositive
    · pexact addA
    · pexact addB
  pcases same with ⟨index, _⟩
  prw [index] at pairA
  papply natPair_injective[iA, jA, iB, jB, pB]
  · pexact pairA
  · pexact pairB

fol_theorem memCode_injective_of_offset : ZF ⊢
    ∀ four six,
    (four ∈ six) →
    (∃ z, z ∈ four) →
    (∀ i j e, memCode(i, j, e) →
      ∃ p a, natPair(i, j, p) ∧ natMul(six, p, a) ∧ natAdd(a, four, e)) →
    ∀ e i j i' j', memCode(i, j, e) → memCode(i', j', e) → i = i' ∧ j = j' := by
  pintro four six
  pintro fourBeforeSix fourPositive memOffset
  pintro e iA jA iB jB codeA codeB
  phave viewA : ∃ p a, natPair(iA, jA, p) ∧ natMul(six, p, a) ∧ natAdd(a, four, e)
  · papply memOffset[iA, jA, e]
    pexact codeA
  pcases viewA with ⟨pA, aA, pairA, mulA, addA⟩
  phave viewB : ∃ p a, natPair(iB, jB, p) ∧ natMul(six, p, a) ∧ natAdd(a, four, e)
  · papply memOffset[iB, jB, e]
    pexact codeB
  pcases viewB with ⟨pB, aB, pairB, mulB, addB⟩
  phave same : pA = pB ∧ four = four
  · papply natMul_add_positive_injective[six, pA, pB, aA, aB, four, four, e]
    · pexact mulA
    · pexact mulB
    · pleft
      pexact fourBeforeSix
    · pleft
      pexact fourBeforeSix
    · pexact fourPositive
    · pexact fourPositive
    · pexact addA
    · pexact addB
  pcases same with ⟨index, _⟩
  prw [index] at pairA
  papply natPair_injective[iA, jA, iB, jB, pB]
  · pexact pairA
  · pexact pairB

fol_theorem impCode_injective_of_offset : ZF ⊢
    ∀ two three,
    (two ∈ three) →
    (∃ z, z ∈ two) →
    (∀ i j e, impCode(i, j, e) →
      ∃ p a, natPair(i, j, p) ∧ natMul(three, p, a) ∧ natAdd(a, two, e)) →
    ∀ e p q p' q', impCode(p, q, e) → impCode(p', q', e) → p = p' ∧ q = q' := by
  pintro two three
  pintro twoBeforeThree twoPositive impOffset
  pintro e iA jA iB jB codeA codeB
  phave viewA : ∃ p a, natPair(iA, jA, p) ∧ natMul(three, p, a) ∧ natAdd(a, two, e)
  · papply impOffset[iA, jA, e]
    pexact codeA
  pcases viewA with ⟨pA, aA, pairA, mulA, addA⟩
  phave viewB : ∃ p a, natPair(iB, jB, p) ∧ natMul(three, p, a) ∧ natAdd(a, two, e)
  · papply impOffset[iB, jB, e]
    pexact codeB
  pcases viewB with ⟨pB, aB, pairB, mulB, addB⟩
  phave same : pA = pB ∧ two = two
  · papply natMul_add_positive_injective[three, pA, pB, aA, aB, two, two, e]
    · pexact mulA
    · pexact mulB
    · pleft
      pexact twoBeforeThree
    · pleft
      pexact twoBeforeThree
    · pexact twoPositive
    · pexact twoPositive
    · pexact addA
    · pexact addB
  pcases same with ⟨index, _⟩
  prw [index] at pairA
  papply natPair_injective[iA, jA, iB, jB, pB]
  · pexact pairA
  · pexact pairB

fol_theorem allCode_injective_of_offset : ZF ⊢
    ∀ three,
    (∃ z, z ∈ three) →
    (∀ i e, allCode(i, e) →
      ∃ a, natMul(three, i, a) ∧ natAdd(a, three, e)) →
    ∀ e p p', allCode(p, e) → allCode(p', e) → p = p' := by
  pintro three
  pintro threePositive allOffset
  pintro e iA iB codeA codeB
  phave viewA : ∃ a, natMul(three, iA, a) ∧ natAdd(a, three, e)
  · papply allOffset[iA, e]
    pexact codeA
  pcases viewA with ⟨aA, mulA, addA⟩
  phave viewB : ∃ a, natMul(three, iB, a) ∧ natAdd(a, three, e)
  · papply allOffset[iB, e]
    pexact codeB
  pcases viewB with ⟨aB, mulB, addB⟩
  phave same : iA = iB ∧ three = three
  · papply natMul_add_positive_injective[three, iA, iB, aA, aB, three, three, e]
    · pexact mulA
    · pexact mulB
    · pright
      prefl
    · pright
      prefl
    · pexact threePositive
    · pexact threePositive
    · pexact addA
    · pexact addB
  pcases same with ⟨index, _⟩
  pexact index

/-- Finite ordinals used as offsets and strides, with their ordering and arithmetic facts. -/
fol_theorem constructor_numerals_exist : ZF ⊢
    ∃ zero one two three four six,
      natZero(zero) ∧
      successor(zero, one) ∧
      successor(one, two) ∧
      successor(three, four) ∧
      (natNum 3)(three) ∧
      (natNum 6)(six) ∧
      natAdd(three, three, six) ∧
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
  phave fz : finiteOrdinal(zero)
  · papply finiteOrdinal_empty[zero]
    pexact empty
  phave oneExists : ∃ one, finiteOrdinal(one) ∧ successor(zero, one)
  · papply exists_finiteOrdinal_successor[zero]
    pexact fz
  pcases oneExists with ⟨one, fOne, afterOne⟩
  phave twoExists : ∃ two, finiteOrdinal(two) ∧ successor(one, two)
  · papply exists_finiteOrdinal_successor[one]
    pexact fOne
  pcases twoExists with ⟨two, fTwo, afterTwo⟩
  phave threeExists : ∃ three, finiteOrdinal(three) ∧ successor(two, three)
  · papply exists_finiteOrdinal_successor[two]
    pexact fTwo
  pcases threeExists with ⟨three, fThree, afterThree⟩
  phave fourExists : ∃ four, finiteOrdinal(four) ∧ successor(three, four)
  · papply exists_finiteOrdinal_successor[three]
    pexact fThree
  pcases fourExists with ⟨four, fFour, afterFour⟩
  phave fiveExists : ∃ five, finiteOrdinal(five) ∧ successor(four, five)
  · papply exists_finiteOrdinal_successor[four]
    pexact fFour
  pcases fiveExists with ⟨five, fFive, afterFive⟩
  phave sixExists : ∃ six, finiteOrdinal(six) ∧ successor(five, six)
  · papply exists_finiteOrdinal_successor[five]
    pexact fFive
  pcases sixExists with ⟨six, fSix, afterSix⟩
  phave threeCode : (natNum 3)(three)
  · pexists two
    pconstructor
    · pexists one
      pconstructor
      · pexists zero
        pconstructor
        · pexact empty
        · pexact afterOne
      · pexact afterTwo
    · pexact afterThree
  phave oneAdd : natAdd(three, one, four)
  · papply natAdd_offset_one[three, four, zero, one]
    · pexact fThree
    · pexact empty
    · pexact afterOne
    · pexact afterFour
  phave twoAdd : natAdd(three, two, five)
  · papply natAdd_step[three, one, two, four, five]
    · pexact afterTwo
    · pexact oneAdd
    · pexact afterFive
  phave stride : natAdd(three, three, six)
  · papply natAdd_step[three, two, three, five, six]
    · pexact afterThree
    · pexact twoAdd
    · pexact afterSix
  phave sixCode : (natNum 6)(six)
  · pexists five
    pconstructor
    · pexists four
      pconstructor
      · pexists three
        pconstructor
        · pexact threeCode
        · pexact afterFour
      · pexact afterFive
    · pexact afterSix
  phave oneBeforeThree : one ∈ three
  · papply mem_of_mem_of_ordinal[three, two, one]
    · pcases fThree with ⟨ord, _⟩
      pexact ord
    · papply successor_mem_self[two, three]
      pexact afterThree
    · papply successor_mem_self[one, two]
      pexact afterTwo
  phave oneBeforeFour : one ∈ four
  · papply mem_of_mem_of_ordinal[four, three, one]
    · pcases fFour with ⟨ord, _⟩
      pexact ord
    · papply successor_mem_self[three, four]
      pexact afterFour
    · pexact oneBeforeThree
  phave oneBeforeFive : one ∈ five
  · papply mem_of_mem_of_ordinal[five, four, one]
    · pcases fFive with ⟨ord, _⟩
      pexact ord
    · papply successor_mem_self[four, five]
      pexact afterFive
    · pexact oneBeforeFour
  phave oneBeforeSix : one ∈ six
  · papply mem_of_mem_of_ordinal[six, five, one]
    · pcases fSix with ⟨ord, _⟩
      pexact ord
    · papply successor_mem_self[five, six]
      pexact afterSix
    · pexact oneBeforeFive
  phave twoBeforeThree : two ∈ three
  · papply successor_mem_self[two, three]
    pexact afterThree
  phave fourBeforeFive : four ∈ five
  · papply successor_mem_self[four, five]
    pexact afterFive
  phave fourBeforeSix : four ∈ six
  · papply mem_of_mem_of_ordinal[six, five, four]
    · pcases fSix with ⟨ord, _⟩
      pexact ord
    · papply successor_mem_self[five, six]
      pexact afterSix
    · pexact fourBeforeFive
  phave onePositive : ∃ z, z ∈ one
  · pexists zero
    papply successor_mem_self[zero, one]
    pexact afterOne
  phave twoPositive : ∃ z, z ∈ two
  · pexists one
    papply successor_mem_self[one, two]
    pexact afterTwo
  phave threePositive : ∃ z, z ∈ three
  · pexists two
    papply successor_mem_self[two, three]
    pexact afterThree
  phave fourPositive : ∃ z, z ∈ four
  · pexists three
    papply successor_mem_self[three, four]
    pexact afterFour
  phave oneBeforeTwo : one ∈ two
  · papply successor_mem_self[one, two]
    pexact afterTwo
  pexists zero
  pexists one
  pexists two
  pexists three
  pexists four
  pexists six
  pconstructor
  · pexact empty
  pconstructor
  · pexact afterOne
  pconstructor
  · pexact afterTwo
  pconstructor
  · pexact afterFour
  pconstructor
  · pexact threeCode
  pconstructor
  · pexact sixCode
  pconstructor
  · pexact stride
  pconstructor
  · pexact oneBeforeThree
  pconstructor
  · pexact oneBeforeFour
  pconstructor
  · pexact oneBeforeSix
  pconstructor
  · pexact twoBeforeThree
  pconstructor
  · pexact fourBeforeSix
  pconstructor
  · pexact onePositive
  pconstructor
  · pexact twoPositive
  pconstructor
  · pexact threePositive
  pconstructor
  · pexact fourPositive
  pexact oneBeforeTwo

fol_theorem empty_not_equalCode : ZF ⊢
    ∀ e equal0 equal1, empty(e) → equalCode(equal0, equal1, e) → ⊥ := by
  pcases constructor_numerals_exist with
    ⟨zero, one, _, _, _, six, empty, afterOne, _,
      _, _, sixCode, _, _, _, _, _, _, onePositive, _, _, _, _⟩
  phave equalOffset : ∀ i j e, equalCode(i, j, e) →
      ∃ p a, natPair(i, j, p) ∧ natMul(six, p, a) ∧ natAdd(a, one, e)
  · pintro i j e code
    papply equalCode_offset[i, j, e, six, zero, one]
    · pexact code
    · pexact sixCode
    · pexact empty
    · pexact afterOne
  papply empty_not_equalCode_of_offset[one, six]
  · pexact onePositive
  · pexact equalOffset

fol_theorem empty_not_memCode : ZF ⊢
    ∀ e member0 member1, empty(e) → memCode(member0, member1, e) → ⊥ := by
  pcases constructor_numerals_exist with
    ⟨_, _, _, three, four, six, _, _, _,
      afterFour, threeCode, sixCode, _, _, _, _, _, _, _, _, _, fourPositive, _⟩
  phave memOffset : ∀ i j e, memCode(i, j, e) →
      ∃ p a, natPair(i, j, p) ∧ natMul(six, p, a) ∧ natAdd(a, four, e)
  · pintro i j e code
    papply memCode_offset[i, j, e, six, three, four]
    · pexact code
    · pexact sixCode
    · pexact threeCode
    · pexact afterFour
  papply empty_not_memCode_of_offset[four, six]
  · pexact fourPositive
  · pexact memOffset

fol_theorem empty_not_impCode : ZF ⊢
    ∀ e imp0 imp1, empty(e) → impCode(imp0, imp1, e) → ⊥ := by
  pcases constructor_numerals_exist with
    ⟨zero, one, two, three, _, _, empty, afterOne, afterTwo,
      _, threeCode, _, _, _, _, _, _, _, _, twoPositive, _, _, _⟩
  phave impOffset : ∀ i j e, impCode(i, j, e) →
      ∃ p a, natPair(i, j, p) ∧ natMul(three, p, a) ∧ natAdd(a, two, e)
  · pintro i j e code
    papply impCode_offset[i, j, e, three, zero, one, two]
    · pexact code
    · pexact threeCode
    · pexact empty
    · pexact afterOne
    · pexact afterTwo
  papply empty_not_impCode_of_offset[two, three]
  · pexact twoPositive
  · pexact impOffset

fol_theorem empty_not_allCode : ZF ⊢
    ∀ e all0, empty(e) → allCode(all0, e) → ⊥ := by
  pcases constructor_numerals_exist with
    ⟨_, _, _, three, _, _, _, _, _,
      _, threeCode, _, _, _, _, _, _, _, _, _, threePositive, _, _⟩
  phave allOffset : ∀ i e, allCode(i, e) →
      ∃ a, natMul(three, i, a) ∧ natAdd(a, three, e)
  · pintro i e code
    papply allCode_offset[i, e, three]
    · pexact code
    · pexact threeCode
  papply empty_not_allCode_of_offset[three]
  · pexact threePositive
  · pexact allOffset

fol_theorem equalCode_not_memCode : ZF ⊢
    ∀ e i j k l, equalCode(i, j, e) → memCode(k, l, e) → ⊥ := by
  pcases constructor_numerals_exist with
    ⟨zero, one, _, three, four, six, empty, afterOne, _,
      afterFour, threeCode, sixCode, _, _, oneBeforeFour, oneBeforeSix, _, fourBeforeSix,
      onePositive, _, _, fourPositive, _⟩
  phave equalOffset : ∀ i j e, equalCode(i, j, e) →
      ∃ p a, natPair(i, j, p) ∧ natMul(six, p, a) ∧ natAdd(a, one, e)
  · pintro i j e code
    papply equalCode_offset[i, j, e, six, zero, one]
    · pexact code
    · pexact sixCode
    · pexact empty
    · pexact afterOne
  phave memOffset : ∀ i j e, memCode(i, j, e) →
      ∃ p a, natPair(i, j, p) ∧ natMul(six, p, a) ∧ natAdd(a, four, e)
  · pintro i j e code
    papply memCode_offset[i, j, e, six, three, four]
    · pexact code
    · pexact sixCode
    · pexact threeCode
    · pexact afterFour
  papply equalCode_not_memCode_of_offsets[one, four, six]
  · pexact oneBeforeFour
  · pexact oneBeforeSix
  · pexact fourBeforeSix
  · pexact onePositive
  · pexact fourPositive
  · pexact equalOffset
  · pexact memOffset

fol_theorem equalCode_not_impCode : ZF ⊢
    ∀ e i j p q, equalCode(i, j, e) → impCode(p, q, e) → ⊥ := by
  pcases constructor_numerals_exist with
    ⟨zero, one, two, three, _, six, empty, afterOne, afterTwo,
      _, threeCode, sixCode, stride, oneBeforeThree, _, _, twoBeforeThree, _, onePositive,
      twoPositive, _, _, oneBeforeTwo⟩
  phave equalOffset : ∀ i j e, equalCode(i, j, e) →
      ∃ p a, natPair(i, j, p) ∧ natMul(six, p, a) ∧ natAdd(a, one, e)
  · pintro i j e code
    papply equalCode_offset[i, j, e, six, zero, one]
    · pexact code
    · pexact sixCode
    · pexact empty
    · pexact afterOne
  phave impOffset : ∀ i j e, impCode(i, j, e) →
      ∃ p a, natPair(i, j, p) ∧ natMul(three, p, a) ∧ natAdd(a, two, e)
  · pintro i j e code
    papply impCode_offset[i, j, e, three, zero, one, two]
    · pexact code
    · pexact threeCode
    · pexact empty
    · pexact afterOne
    · pexact afterTwo
  phave equalModThree : ∀ i j e, equalCode(i, j, e) →
      ∃ p a, natMul(three, p, a) ∧ natAdd(a, one, e)
  · pintro i j e code
    phave offset : ∃ p a, natPair(i, j, p) ∧ natMul(six, p, a) ∧ natAdd(a, one, e)
    · papply equalOffset[i, j, e]
      pexact code
    pcases offset with ⟨p, a, _, product, last⟩
    phave converted : ∃ q, natMul(three, q, a)
    · papply natMul_six_of_three[three, six, p, a]
      · pexact threeCode
      · pexact stride
      · pexact product
    pcases converted with ⟨q, mul⟩
    pexists q
    pexists a
    pconstructor
    · pexact mul
    · pexact last
  papply equalCode_not_impCode_of_offsets[one, two, three]
  · pexact oneBeforeThree
  · pexact twoBeforeThree
  · pexact onePositive
  · pexact twoPositive
  · pexact impOffset
  · pexact equalModThree
  · pexact oneBeforeTwo

fol_theorem equalCode_not_allCode : ZF ⊢
    ∀ e equal0 equal1 all0, equalCode(equal0, equal1, e) → allCode(all0, e) → ⊥ := by
  pcases constructor_numerals_exist with
    ⟨zero, one, _, three, _, six, empty, afterOne, _,
      _, threeCode, sixCode, stride, oneBeforeThree, _, _, _, _, onePositive, _,
      threePositive, _, _⟩
  phave equalOffset : ∀ i j e, equalCode(i, j, e) →
      ∃ p a, natPair(i, j, p) ∧ natMul(six, p, a) ∧ natAdd(a, one, e)
  · pintro i j e code
    papply equalCode_offset[i, j, e, six, zero, one]
    · pexact code
    · pexact sixCode
    · pexact empty
    · pexact afterOne
  phave allOffset : ∀ i e, allCode(i, e) →
      ∃ a, natMul(three, i, a) ∧ natAdd(a, three, e)
  · pintro i e code
    papply allCode_offset[i, e, three]
    · pexact code
    · pexact threeCode
  phave equalModThree : ∀ i j e, equalCode(i, j, e) →
      ∃ p a, natMul(three, p, a) ∧ natAdd(a, one, e)
  · pintro i j e code
    phave offset : ∃ p a, natPair(i, j, p) ∧ natMul(six, p, a) ∧ natAdd(a, one, e)
    · papply equalOffset[i, j, e]
      pexact code
    pcases offset with ⟨p, a, _, product, last⟩
    phave converted : ∃ q, natMul(three, q, a)
    · papply natMul_six_of_three[three, six, p, a]
      · pexact threeCode
      · pexact stride
      · pexact product
    pcases converted with ⟨q, mul⟩
    pexists q
    pexists a
    pconstructor
    · pexact mul
    · pexact last
  papply equalCode_not_allCode_of_offsets[one, three]
  · pexact oneBeforeThree
  · pexact onePositive
  · pexact threePositive
  · pexact allOffset
  · pexact equalModThree

fol_theorem memCode_not_impCode : ZF ⊢
    ∀ e i j p q, memCode(i, j, e) → impCode(p, q, e) → ⊥ := by
  pcases constructor_numerals_exist with
    ⟨zero, one, two, three, _, six, empty, afterOne, afterTwo,
      _, threeCode, sixCode, stride, oneBeforeThree, _, _, twoBeforeThree, _, onePositive,
      twoPositive, _, _, oneBeforeTwo⟩
  phave impOffset : ∀ i j e, impCode(i, j, e) →
      ∃ p a, natPair(i, j, p) ∧ natMul(three, p, a) ∧ natAdd(a, two, e)
  · pintro i j e code
    papply impCode_offset[i, j, e, three, zero, one, two]
    · pexact code
    · pexact threeCode
    · pexact empty
    · pexact afterOne
    · pexact afterTwo
  phave memModThree : ∀ i j e, memCode(i, j, e) →
      ∃ p a, natMul(three, p, a) ∧ natAdd(a, one, e)
  · pintro i j e code
    pcases code with ⟨p, k, a, d, b, _, kCode, product, dCode, add, next⟩
    phave sameK : k = six
    · papply natNum_six_unique[k, six]
      · pexact kCode
      · pexact sixCode
    phave sameD : d = three
    · papply natNum_three_unique[d, three]
      · pexact dCode
      · pexact threeCode
    prw [sameK] at product
    prw [sameD] at add
    phave reduced : ∃ q, natMul(three, q, b)
    · papply natMul_residue_reduce[three, six, p, a, b]
      · pexact threeCode
      · pexact stride
      · pexact product
      · pexact add
    pcases reduced with ⟨q, mul⟩
    pexists q
    pexists b
    pconstructor
    · pexact mul
    · papply natAdd_offset_one[b, e, zero, one]
      · papply finiteOrdinal_of_natAdd_result[a, three, b]
        pexact add
      · pexact empty
      · pexact afterOne
      · pexact next
  papply memCode_not_impCode_of_offsets[one, two, three]
  · pexact oneBeforeThree
  · pexact twoBeforeThree
  · pexact onePositive
  · pexact twoPositive
  · pexact impOffset
  · pexact memModThree
  · pexact oneBeforeTwo

fol_theorem memCode_not_allCode : ZF ⊢
    ∀ e member0 member1 all0, memCode(member0, member1, e) → allCode(all0, e) → ⊥ := by
  pcases constructor_numerals_exist with
    ⟨zero, one, _, three, _, six, empty, afterOne, _,
      _, threeCode, sixCode, stride, oneBeforeThree, _, _, _, _, onePositive, _,
      threePositive, _, _⟩
  phave allOffset : ∀ i e, allCode(i, e) →
      ∃ a, natMul(three, i, a) ∧ natAdd(a, three, e)
  · pintro i e code
    papply allCode_offset[i, e, three]
    · pexact code
    · pexact threeCode
  phave memModThree : ∀ i j e, memCode(i, j, e) →
      ∃ p a, natMul(three, p, a) ∧ natAdd(a, one, e)
  · pintro i j e code
    pcases code with ⟨p, k, a, d, b, _, kCode, product, dCode, add, next⟩
    phave sameK : k = six
    · papply natNum_six_unique[k, six]
      · pexact kCode
      · pexact sixCode
    phave sameD : d = three
    · papply natNum_three_unique[d, three]
      · pexact dCode
      · pexact threeCode
    prw [sameK] at product
    prw [sameD] at add
    phave reduced : ∃ q, natMul(three, q, b)
    · papply natMul_residue_reduce[three, six, p, a, b]
      · pexact threeCode
      · pexact stride
      · pexact product
      · pexact add
    pcases reduced with ⟨q, mul⟩
    pexists q
    pexists b
    pconstructor
    · pexact mul
    · papply natAdd_offset_one[b, e, zero, one]
      · papply finiteOrdinal_of_natAdd_result[a, three, b]
        pexact add
      · pexact empty
      · pexact afterOne
      · pexact next
  papply memCode_not_allCode_of_offsets[one, three]
  · pexact oneBeforeThree
  · pexact onePositive
  · pexact threePositive
  · pexact allOffset
  · pexact memModThree

fol_theorem impCode_not_allCode : ZF ⊢
    ∀ e imp0 imp1 all0, impCode(imp0, imp1, e) → allCode(all0, e) → ⊥ := by
  pcases constructor_numerals_exist with
    ⟨zero, one, two, three, _, _, empty, afterOne, afterTwo,
      _, threeCode, _, _, _, _, _, twoBeforeThree, _, _, twoPositive, threePositive, _, _⟩
  phave impOffset : ∀ i j e, impCode(i, j, e) →
      ∃ p a, natPair(i, j, p) ∧ natMul(three, p, a) ∧ natAdd(a, two, e)
  · pintro i j e code
    papply impCode_offset[i, j, e, three, zero, one, two]
    · pexact code
    · pexact threeCode
    · pexact empty
    · pexact afterOne
    · pexact afterTwo
  phave allOffset : ∀ i e, allCode(i, e) →
      ∃ a, natMul(three, i, a) ∧ natAdd(a, three, e)
  · pintro i e code
    papply allCode_offset[i, e, three]
    · pexact code
    · pexact threeCode
  papply impCode_not_allCode_of_offsets[two, three]
  · pexact twoBeforeThree
  · pexact twoPositive
  · pexact threePositive
  · pexact impOffset
  · pexact allOffset

fol_theorem equalCode_injective : ZF ⊢
    ∀ e i j i' j', equalCode(i, j, e) → equalCode(i', j', e) → i = i' ∧ j = j' := by
  pcases constructor_numerals_exist with
    ⟨zero, one, _, _, _, six, empty, afterOne, _,
      _, _, sixCode, _, _, _, oneBeforeSix, _, _, onePositive, _, _, _, _⟩
  phave equalOffset : ∀ i j e, equalCode(i, j, e) →
      ∃ p a, natPair(i, j, p) ∧ natMul(six, p, a) ∧ natAdd(a, one, e)
  · pintro i j e code
    papply equalCode_offset[i, j, e, six, zero, one]
    · pexact code
    · pexact sixCode
    · pexact empty
    · pexact afterOne
  papply equalCode_injective_of_offset[one, six]
  · pexact oneBeforeSix
  · pexact onePositive
  · pexact equalOffset

fol_theorem memCode_injective : ZF ⊢
    ∀ e i j i' j', memCode(i, j, e) → memCode(i', j', e) → i = i' ∧ j = j' := by
  pcases constructor_numerals_exist with
    ⟨_, _, _, three, four, six, _, _, _,
      afterFour, threeCode, sixCode, _, _, _, _, _, fourBeforeSix, _, _, _, fourPositive, _⟩
  phave memOffset : ∀ i j e, memCode(i, j, e) →
      ∃ p a, natPair(i, j, p) ∧ natMul(six, p, a) ∧ natAdd(a, four, e)
  · pintro i j e code
    papply memCode_offset[i, j, e, six, three, four]
    · pexact code
    · pexact sixCode
    · pexact threeCode
    · pexact afterFour
  papply memCode_injective_of_offset[four, six]
  · pexact fourBeforeSix
  · pexact fourPositive
  · pexact memOffset

fol_theorem impCode_injective : ZF ⊢
    ∀ e p q p' q', impCode(p, q, e) → impCode(p', q', e) → p = p' ∧ q = q' := by
  pcases constructor_numerals_exist with
    ⟨zero, one, two, three, _, _, empty, afterOne, afterTwo,
      _, threeCode, _, _, _, _, _, twoBeforeThree, _, _, twoPositive, _, _, _⟩
  phave impOffset : ∀ i j e, impCode(i, j, e) →
      ∃ p a, natPair(i, j, p) ∧ natMul(three, p, a) ∧ natAdd(a, two, e)
  · pintro i j e code
    papply impCode_offset[i, j, e, three, zero, one, two]
    · pexact code
    · pexact threeCode
    · pexact empty
    · pexact afterOne
    · pexact afterTwo
  papply impCode_injective_of_offset[two, three]
  · pexact twoBeforeThree
  · pexact twoPositive
  · pexact impOffset

fol_theorem allCode_injective : ZF ⊢
    ∀ e p p', allCode(p, e) → allCode(p', e) → p = p' := by
  pcases constructor_numerals_exist with
    ⟨_, _, _, three, _, _, _, _, _,
      _, threeCode, _, _, _, _, _, _, _, _, _, threePositive, _, _⟩
  phave allOffset : ∀ i e, allCode(i, e) →
      ∃ a, natMul(three, i, a) ∧ natAdd(a, three, e)
  · pintro i e code
    papply allCode_offset[i, e, three]
    · pexact code
    · pexact threeCode
  papply allCode_injective_of_offset[three]
  · pexact threePositive
  · pexact allOffset

end FOL.ZF

end
