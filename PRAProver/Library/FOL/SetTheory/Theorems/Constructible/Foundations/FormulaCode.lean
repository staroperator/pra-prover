module

public import PRAProver.Library.FOL.SetTheory.Defs.FOL.Syntax
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Function

/-!
# Numerical formula codes and finite ordinal arithmetic

This module relates external PRA formula codes in the membership language to internal finite
ordinals in ZF. It develops recursion, addition, multiplication, and Cantor pairing on finite
ordinals, constructs the internal syntax constructors, and proves that subformula codes lie
strictly below compound formula codes.

- `FOL.SetTheory.falsum_code`, `equal_code`, `mem_code`, `imp_code`, and `all_code` record the
  numerical encodings of membership-language formulas.
- `ZF.exists_finiteRecursion` and `ZF.finiteRecursion_unique` establish existence and
  uniqueness of recursion over finite ordinals in ZF.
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

theorem mem_code : ∀ i j, Formula.rel language 0 (pair i j) = 6 * pair i j + 4 := by
  intro i j
  rw [Formula.rel, relationCount_language, relationFamilyCount_language]
  change S (3 * (2 * pair i j + 1)) = 6 * pair i j + 4
  rw [mul_add_left_distrib, ← mul_assoc 3 2 (pair i j)]
  rfl

theorem imp_code : ∀ p q, Formula.imp p q = 3 * pair p q + 2 := fun p q => rfl

theorem all_code : ∀ p, Formula.all p = 3 * p + 3 := fun p => rfl

/-- The left variable index comes first, as shown for the index pairs (0, 1) and (1, 0). -/
theorem mem_codes_zero_one :
    Formula.rel language 0 (pair 0 1) = 10 ∧ Formula.rel language 0 (pair 1 0) = 16 := by
  constructor
  · rw [mem_code]
    rfl
  · rw [mem_code]
    rfl

end FOL.SetTheory

namespace FOL

namespace ZF

open SetTheory

/-! ## Uniqueness for finite recursion -/

fol_theorem natZero_unique : ZF ⊢ ∀ z w, natZero(z) → natZero(w) → z = w := by
  pintro z w hz hw
  papply ZF.extensionality[z, w]
  pintro x
  pconstructor
  · pintro h
    pexfalso
    papply hz[x]
    pexact h
  · pintro h
    pexfalso
    papply hw[x]
    pexact h

/-- Histories that start at the same value and follow a deterministic step agree at the end. -/
fol_theorem finiteRecursion_unique_of_base_eq (step : formula of 3) : ZF ⊢
    ∀ b a n y z, (∀ i u v w, step(i, u, v) → step(i, u, w) → v = w) → b = a →
    (finiteRecursion (fun i u v => step(i, u, v)))(b, n, y) →
    (finiteRecursion (fun i u v => step(i, u, v)))(a, n, z) → y = z := by
  pintro b a n y z deterministic baseEq leftHistory rightHistory
  pcases leftHistory with ⟨finite, e, d, h, leftTrace, leftStep⟩
  pcases rightHistory with ⟨_, f, c, g, rightTrace, rightStep⟩
  pcases leftTrace with ⟨zeroE, nextD, leftGraph, _, leftBase, leftLast, _⟩
  pcases rightTrace with ⟨zeroF, nextC, rightGraph, fMem, rightBase, rightLast, _⟩
  phave domains : c = d
  · papply successor_unique[n, c, d]
    · pexact nextC
    · pexact nextD
  phave ordinalD : ordinal(d)
  · papply ordinal_successor[n, d]
    · pcases finite with ⟨ord, _⟩
      pexact ord
    · pexact nextD
  pcases ordinalD with ⟨trans, _⟩
  phave agreement : ∀ j, finiteOrdinal(j) →
      ∀ u v, j ∈ d → valueAt(h, j, u) → valueAt(g, j, v) → u = v
  · papply (finiteOrdinal_induction (fun j =>
      ∀ u v, j ∈ d → valueAt(h, j, u) → valueAt(g, j, v) → u = v))
    · pintro j empty u v hj leftVal rightVal
      phave je : j = e
      · papply natZero_unique[j, e]
        · pexact empty
        · pexact zeroE
      phave jf : j = f
      · papply natZero_unique[j, f]
        · pexact empty
        · pexact zeroF
      phave ub : u = b
      · papply valueAt_unique[h, d, j, u, b]
        · pexact leftGraph
        · pexact hj
        · pexact leftVal
        · psubst je
          pexact leftBase
      phave vb : v = a
      · papply valueAt_unique[g, c, j, v, a]
        · pexact rightGraph
        · psubst jf
          pexact fMem
        · pexact rightVal
        · psubst jf
          pexact rightBase
      psubst ub
      psubst vb
      pexact baseEq
    · pintro i j finiteI next agree u v hj leftVal rightVal
      phave hi : i ∈ d
      · papply trans[j, i]
        · pexact hj
        · papply successor_mem_self[i, j]
          pexact next
      phave jc : j ∈ c
      · psubst domains
        pexact hj
      phave ic : i ∈ c
      · psubst domains
        pexact hi
      pcases leftGraph with ⟨_, leftTotal⟩
      pcases rightGraph with ⟨_, rightTotal⟩
      phave leftInput : ∃ x, valueAt(h, i, x) ∧ ∀ w, valueAt(h, i, w) → w = x
      · papply leftTotal[i]
        pexact hi
      phave rightInput : ∃ x, valueAt(g, i, x) ∧ ∀ w, valueAt(g, i, w) → w = x
      · papply rightTotal[i]
        pexact ic
      pcases leftInput with ⟨x, hx, _⟩
      pcases rightInput with ⟨w, hw, _⟩
      phave same : x = w
      · papply agree[x, w]
        · pexact hi
        · pexact hx
        · pexact hw
      papply deterministic[i, x, u, v]
      · papply leftStep[i, j, x, u]
        · pexact hj
        · pexact next
        · pexact hx
        · pexact leftVal
      · papply rightStep[i, j, x, v]
        · pexact jc
        · pexact next
        · psubst same
          pexact hw
        · pexact rightVal
  papply agreement[n, y, z]
  · pexact finite
  · papply successor_mem_self[n, d]
    pexact nextD
  · pexact leftLast
  · pexact rightLast

fol_theorem finiteRecursion_unique (step : formula of 3) : ZF ⊢
    ∀ b n y z, (∀ i u v w, step(i, u, v) → step(i, u, w) → v = w) →
    (finiteRecursion (fun i u v => step(i, u, v)))(b, n, y) →
    (finiteRecursion (fun i u v => step(i, u, v)))(b, n, z) → y = z := by
  pintro b n y z deterministic leftHistory rightHistory
  papply (finiteRecursion_unique_of_base_eq
    (fun i u v => step(i, u, v)))[b, b, n, y, z]
  · pexact deterministic
  · prefl
  · pexact leftHistory
  · pexact rightHistory

/-! ## Finite recursion in ZF -/

fol_theorem finiteRecursion_zero (step : formula of 3) : ZF ⊢
    ∀ z b, isEmpty(z) → finiteOrdinal(b) →
      (finiteRecursion (fun i u v => step(i, u, v)))(b, z, b) := by
  pintro z b hz hb
  pcases successor_exists[z] with ⟨d, hd⟩
  phave history : ∃ h, functionOn(h, d) ∧ valueAt(h, z, b)
  · papply functionOn_successor_empty[z, d, b]
    · pexact hz
    · pexact hd
  pcases history with ⟨h, hh, initial⟩
  pconstructor
  · papply finiteOrdinal_empty[z]
    pexact hz
  pexists z
  pexists d
  pexists h
  pconstructor
  · pconstructor
    · pexact hz
    pconstructor
    · pexact hd
    pconstructor
    · pexact hh
    pconstructor
    · papply successor_mem_self[z, d]
      pexact hd
    pconstructor
    · pexact initial
    pconstructor
    · pexact initial
    pintro i u hi hu
    phave eq : i = z
    · papply empty_successor_mem[z, d, i]
      · pexact hz
      · pexact hd
      · pexact hi
    · psubst eq
      phave valueEq : u = b
      · papply valueAt_unique[h, d, z, u, b]
        · pexact hh
        · papply successor_mem_self[z, d]
          pexact hd
        · phave reverse : z = i
          · psymm
            pexact eq
          · psubst reverse
            pexact hu
        · pexact initial
      · psubst valueEq
        pexact hb
  · pintro i j u v hj succ hu hv
    phave eq : j = z
    · papply empty_successor_mem[z, d, j]
      · pexact hz
      · pexact hd
      · pexact hj
    · psubst eq
      pexfalso
      papply empty_not_successor[z, i]
      · pexact hz
      · phave reverse : z = j
        · psymm
          pexact eq
        · psubst reverse
          pexact succ

fol_theorem finiteRecursion_successor (step : formula of 3) : ZF ⊢
    ∀ b n d u v, finiteOrdinal(n) → successor(n, d) → finiteOrdinal(v) →
      (finiteRecursion (fun i u v => step(i, u, v)))(b, n, u) → step(n, u, v) →
      (finiteRecursion (fun i u v => step(i, u, v)))(b, d, v) := by
  pintro b n d u v hn hd hv history next
  phave ord : ordinal(n)
  · pcases hn with ⟨ord, _⟩
    pexact ord
  pcases history with ⟨_, history⟩
  pcases history with ⟨z, s, h, history, steps⟩
  pcases history with ⟨hz, hs, hh, zd, initial, last, finite⟩
  phave eq : s = d
  · papply successor_unique[n, s, d]
    · pexact hs
    · pexact hd
  phave reverse : d = s
  · psymm
    pexact eq
  pcases successor_exists[d] with ⟨f, hf⟩
  phave extended : ∃ k, functionOn(k, f) ∧
        (∀ i a, i ∈ d → (valueAt(k, i, a) ↔ valueAt(h, i, a))) ∧ valueAt(k, d, v)
  · papply functionOn_append[h, d, f, v]
    · psubst reverse
      pexact hh
    · papply not_mem_self[d]
    · pexact hf
  pcases extended with ⟨k, hk, same, final⟩
  phave nd : n ∈ d
  · papply successor_mem_self[n, d]
    pexact hd
  phave df : d ∈ f
  · papply successor_mem_self[d, f]
    pexact hf
  phave od : ordinal(d)
  · papply ordinal_successor[n, d]
    · pexact ord
    · pexact hd
  pconstructor
  · papply finiteOrdinal_successor[n, d]
    · pexact hn
    · pexact hd
  pexists z
  pexists f
  pexists k
  pconstructor
  · pconstructor
    · pexact hz
    pconstructor
    · pexact hf
    pconstructor
    · pexact hk
    pconstructor
    · papply hf[z]
      pleft
      psubst reverse
      pexact zd
    pconstructor
    · phave agree : valueAt(k, z, b) ↔ valueAt(h, z, b)
      · papply same[z, b]
        psubst reverse
        pexact zd
      papply agree
      pexact initial
    pconstructor
    · pexact final
    pintro i a hi ha
    phave cases : i ∈ d ∨ i = d
    · papply hf[i]
      pexact hi
    pcases cases with old | new
    · phave closed : i ∈ d → valueAt(h, i, a) → finiteOrdinal(a)
      · psubst reverse
        pexact finite[i, a]
      papply closed
      · pexact old
      · phave agree : valueAt(k, i, a) ↔ valueAt(h, i, a)
        · papply same[i, a]
          pexact old
        papply agree
        pexact ha
    · phave eq : a = v
      · papply valueAt_unique[k, f, d, a, v]
        · pexact hk
        · pexact df
        · phave reverse : d = i
          · psymm
            pexact new
          · psubst reverse
            pexact ha
        · pexact final
      psubst eq
      pexact hv
  · pintro i j a b' hj hs ha hb'
    phave cases : j ∈ d ∨ j = d
    · papply hf[j]
      pexact hj
    pcases cases with old | new
    · phave hi : i ∈ d
      · papply mem_of_mem_of_ordinal[d, j, i]
        · pexact od
        · pexact old
        · papply successor_mem_self[i, j]
          pexact hs
      phave agi : valueAt(k, i, a) ↔ valueAt(h, i, a)
      · papply same[i, a]
        pexact hi
      phave agj : valueAt(k, j, b') ↔ valueAt(h, j, b')
      · papply same[j, b']
        pexact old
      phave stepOld : j ∈ d → successor(i, j) → valueAt(h, i, a) →
          valueAt(h, j, b') → step(i, a, b')
      · psubst reverse
        pexact steps[i, j, a, b']
      papply stepOld
      · pexact old
      · pexact hs
      · papply agi
        pexact ha
      · papply agj
        pexact hb'
    · phave revJ : d = j
      · psymm
        pexact new
      phave eq : i = n
      · papply successor_inj[i, n, d]
        · psubst revJ
          pexact hs
        · pexact hd
      psubst eq
      phave agree : valueAt(k, n, a) ↔ valueAt(h, n, a)
      · papply same[n, a]
        pexact nd
      phave useOld : a = u
      · papply valueAt_unique[h, d, n, a, u]
        · psubst reverse
          pexact hh
        · pexact nd
        · papply agree
          phave revI : n = i
          · psymm
            pexact eq
          · psubst revI
            pexact ha
        · pexact last
      phave useNew : b' = v
      · papply valueAt_unique[k, f, d, b', v]
        · pexact hk
        · pexact df
        · psubst revJ
          pexact hb'
        · pexact final
      psubst useOld
      psubst useNew
      pexact next

/-- Each finite index has a history when the starting value and every step are finite. -/
fol_theorem exists_finiteRecursion (step : formula of 3) : ZF ⊢
    ∀ b n, finiteOrdinal(b) → finiteOrdinal(n) →
      (∀ i u, finiteOrdinal(i) → finiteOrdinal(u) → ∃ v, finiteOrdinal(v) ∧ step(i, u, v)) →
      ∃ y, finiteOrdinal(y) ∧ (finiteRecursion (fun i u v => step(i, u, v)))(b, n, y) := by
  pintro b n hb hn total
  papply (finiteOrdinal_induction (fun i =>
    ∃ y, finiteOrdinal(y) ∧ (finiteRecursion (fun j u v => step(j, u, v)))(b, i, y)))[n]
  · pintro e empty
    pexists b
    pconstructor
    · pexact hb
    · papply (finiteRecursion_zero (fun i u v => step(i, u, v)))[e, b]
      · pexact empty
      · pexact hb
  · pintro i j hi hs before
    pcases before with ⟨u, hu, history⟩
    phave extension : ∃ v, finiteOrdinal(v) ∧ step(i, u, v)
    · papply total[i, u]
      · pexact hi
      · pexact hu
    pcases extension with ⟨v, hv, next⟩
    pexists v
    pconstructor
    · pexact hv
    · papply (finiteRecursion_successor (fun i u v => step(i, u, v)))[b, i, j, u, v]
      · pexact hi
      · pexact hs
      · pexact hv
      · pexact history
      · pexact next
  · pexact hn

end ZF

end FOL

namespace FOL

namespace ZF

open SetTheory

/-! ## Uniqueness for finite arithmetic -/

fol_theorem natAdd_unique : ZF ⊢ ∀ a b x y, natAdd(a, b, x) → natAdd(a, b, y) → x = y := by
  pintro a b x y hx hy
  papply (finiteRecursion_unique (fun i u v => successor(u, v)))[a, b, x, y]
  · pintro i u v w hv hw
    papply successor_unique[u, v, w]
    · pexact hv
    · pexact hw
  · pexact hx
  · pexact hy

fol_theorem natMul_unique : ZF ⊢ ∀ a b x y, natMul(a, b, x) → natMul(a, b, y) → x = y := by
  pintro a b x y hx hy
  pcases hx with ⟨_, e, he, leftHistory⟩
  pcases hy with ⟨_, f, hf, rightHistory⟩
  phave same : e = f
  · papply natZero_unique[e, f]
    · pexact he
    · pexact hf
  papply (finiteRecursion_unique_of_base_eq
    (fun i u v => natAdd(u, a, v)))[e, f, b, x, y]
  · pintro i u v w hv hw
    papply natAdd_unique[u, a, v, w]
    · pexact hv
    · pexact hw
  · pexact same
  · pexact leftHistory
  · pexact rightHistory

fol_theorem natTriangular_unique : ZF ⊢
    ∀ n x y, natTriangular(n, x) → natTriangular(n, y) → x = y := by
  pintro n x y hx hy
  pcases hx with ⟨e, he, leftHistory⟩
  pcases hy with ⟨f, hf, rightHistory⟩
  phave same : e = f
  · papply natZero_unique[e, f]
    · pexact he
    · pexact hf
  papply (finiteRecursion_unique_of_base_eq
    (fun i u v => ∃ k, successor(i, k) ∧ natAdd(u, k, v)))[e, f, n, x, y]
  · pintro i u v w hv hw
    pcases hv with ⟨j, hj, hv⟩
    pcases hw with ⟨k, hk, hw⟩
    phave sameIndex : j = k
    · papply successor_unique[i, j, k]
      · pexact hj
      · pexact hk
    papply natAdd_unique[u, j, v, w]
    · pexact hv
    · psubst sameIndex
      pexact hw
  · pexact same
  · pexact leftHistory
  · pexact rightHistory

fol_theorem natPair_unique : ZF ⊢
    ∀ i j x y, natPair(i, j, x) → natPair(i, j, y) → x = y := by
  pintro i j x y hx hy
  pcases hx with ⟨n, t, hn, ht, hx⟩
  pcases hy with ⟨m, u, hm, hu, hy⟩
  phave sum : n = m
  · papply natAdd_unique[i, j, n, m]
    · pexact hn
    · pexact hm
  phave triangle : t = u
  · papply natTriangular_unique[n, t, u]
    · pexact ht
    · psubst sum
      pexact hu
  papply natAdd_unique[t, i, x, y]
  · pexact hx
  · psubst triangle
    pexact hy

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

fol_theorem exists_finiteOrdinal_successor : ZF ⊢
    ∀ n, finiteOrdinal(n) → ∃ k, finiteOrdinal(k) ∧ successor(n, k) := by
  pintro n hn
  pcases successor_exists[n] with ⟨k, hk⟩
  pexists k
  pconstructor
  · papply finiteOrdinal_successor[n, k]
    · pexact hn
    · pexact hk
  · pexact hk

fol_theorem exists_natAdd : ZF ⊢ ∀ a b, finiteOrdinal(a) → finiteOrdinal(b) →
    ∃ c, finiteOrdinal(c) ∧ natAdd(a, b, c) := by
  pintro a b ha hb
  papply (exists_finiteRecursion (fun i u v => successor(u, v)))[a, b]
  · pexact ha
  · pexact hb
  · pintro i u hi hu
    papply exists_finiteOrdinal_successor[u]
    pexact hu

fol_theorem exists_natMul : ZF ⊢ ∀ a b, finiteOrdinal(a) → finiteOrdinal(b) →
    ∃ c, finiteOrdinal(c) ∧ natMul(a, b, c) := by
  pintro a b ha hb
  pcases ZF.emptySet with ⟨z, hz⟩
  phave history : ∃ c, finiteOrdinal(c) ∧
      (finiteRecursion (fun i u v => natAdd(u, a, v)))(z, b, c)
  · papply (exists_finiteRecursion (fun i u v => natAdd(u, a, v)))[z, b]
    · papply finiteOrdinal_empty[z]
      pexact hz
    · pexact hb
    · pintro i u hi hu
      papply exists_natAdd[u, a]
      · pexact hu
      · pexact ha
  pcases history with ⟨c, hc, code⟩
  pexists c
  pconstructor
  · pexact hc
  · pconstructor
    · pexact ha
    · pexists z
      pconstructor
      · pexact hz
      · pexact code

fol_theorem exists_natTriangular : ZF ⊢ ∀ n, finiteOrdinal(n) →
    ∃ t, finiteOrdinal(t) ∧ natTriangular(n, t) := by
  pintro n hn
  pcases ZF.emptySet with ⟨z, hz⟩
  phave history : ∃ t, finiteOrdinal(t) ∧
      (finiteRecursion (fun i u v => ∃ j, successor(i, j) ∧ natAdd(u, j, v)))(z, n, t)
  · papply (exists_finiteRecursion
        (fun i u v => ∃ j, successor(i, j) ∧ natAdd(u, j, v)))[z, n]
    · papply finiteOrdinal_empty[z]
      pexact hz
    · pexact hn
    · pintro i u hi hu
      phave next : ∃ j, finiteOrdinal(j) ∧ successor(i, j)
      · papply exists_finiteOrdinal_successor[i]
        pexact hi
      pcases next with ⟨j, hj, succ⟩
      phave sum : ∃ v, finiteOrdinal(v) ∧ natAdd(u, j, v)
      · papply exists_natAdd[u, j]
        · pexact hu
        · pexact hj
      pcases sum with ⟨v, hv, add⟩
      pexists v
      pconstructor
      · pexact hv
      · pexists j
        pconstructor
        · pexact succ
        · pexact add
  pcases history with ⟨t, ht, code⟩
  pexists t
  pconstructor
  · pexact ht
  · pexists z
    pconstructor
    · pexact hz
    · pexact code

fol_theorem exists_natPair : ZF ⊢ ∀ i j, finiteOrdinal(i) → finiteOrdinal(j) →
    ∃ p, finiteOrdinal(p) ∧ natPair(i, j, p) := by
  pintro i j hi hj
  phave sum : ∃ n, finiteOrdinal(n) ∧ natAdd(i, j, n)
  · papply exists_natAdd[i, j]
    · pexact hi
    · pexact hj
  pcases sum with ⟨n, hn, add⟩
  phave triangular : ∃ t, finiteOrdinal(t) ∧ natTriangular(n, t)
  · papply exists_natTriangular[n]
    pexact hn
  pcases triangular with ⟨t, ht, tri⟩
  phave total : ∃ p, finiteOrdinal(p) ∧ natAdd(t, i, p)
  · papply exists_natAdd[t, i]
    · pexact ht
    · pexact hi
  pcases total with ⟨p, hp, last⟩
  pexists p
  pconstructor
  · pexact hp
  · pexists n
    pexists t
    pconstructor
    · pexact add
    pconstructor
    · pexact tri
    · pexact last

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

fol_theorem finiteOrdinal_of_finiteHistory_result : ZF ⊢ ∀ z a n r d h,
    finiteHistory(z, a, n, r, d, h) → finiteOrdinal(r) := by
  pintro z a n r d h history
  pcases history with ⟨_, next, _, _, _, result, finite⟩
  papply finite[n, r]
  · papply successor_mem_self[n, d]
    pexact next
  · pexact result

fol_theorem finiteOrdinal_of_natAdd_result : ZF ⊢
    ∀ a b r, natAdd(a, b, r) → finiteOrdinal(r) := by
  pintro a b r add
  pcases add with ⟨_, z, d, h, trace, _⟩
  papply finiteOrdinal_of_finiteHistory_result[z, a, b, r, d, h]
  pexact trace

fol_theorem finiteOrdinal_of_natMul_result : ZF ⊢
    ∀ a b r, natMul(a, b, r) → finiteOrdinal(r) := by
  pintro a b r mul
  pcases mul with ⟨_, z, _, _, e, d, h, trace, _⟩
  papply finiteOrdinal_of_finiteHistory_result[e, z, b, r, d, h]
  pexact trace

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

fol_theorem finiteOrdinal_of_natAdd_left : ZF ⊢
    ∀ a b r, natAdd(a, b, r) → finiteOrdinal(a) := by
  pintro a b r add
  pcases add with ⟨_, z, d, h, trace, _⟩
  pcases trace with ⟨_, _, _, hz, value, _, finite⟩
  papply finite[z, a]
  · pexact hz
  · pexact value

/-- Adding a finite ordinal preserves or increases the starting value. If the number
of successor steps has a member, at least one step occurred. -/
fol_theorem natAdd_left_mem_or_eq : ZF ⊢ ∀ a b r, natAdd(a, b, r) →
    (a ∈ r ∨ a = r) ∧ (∀ k, k ∈ b → a ∈ r) := by
  pintro a b r add
  phave fa : finiteOrdinal(a)
  · papply finiteOrdinal_of_natAdd_left[a, b, r]
    pexact add
  phave fb : finiteOrdinal(b)
  · pcases add with ⟨fb, _⟩
    pexact fb
  phave monotone : ∀ j, finiteOrdinal(j) → ∃ u, finiteOrdinal(u) ∧ natAdd(a, j, u) ∧
      (a ∈ u ∨ a = u) ∧ (∀ k, k ∈ j → a ∈ u)
  · papply (finiteOrdinal_induction (fun j => ∃ u, finiteOrdinal(u) ∧ natAdd(a, j, u) ∧
      (a ∈ u ∨ a = u) ∧ (∀ k, k ∈ j → a ∈ u)))
    · pintro j empty
      pexists a
      pconstructor
      · pexact fa
      pconstructor
      · papply (finiteRecursion_zero (fun i u v => successor(u, v)))[j, a]
        · pexact empty
        · pexact fa
      pconstructor
      · pright
        prefl
      · pintro k hk
        pexfalso
        papply empty[k]
        pexact hk
    · pintro i j fi next previous
      pcases previous with ⟨u, fu, addU, before, _⟩
      phave existsV : ∃ v, finiteOrdinal(v) ∧ successor(u, v)
      · papply exists_finiteOrdinal_successor[u]
        pexact fu
      pcases existsV with ⟨v, fv, step⟩
      phave av : a ∈ v
      · papply step[a]
        pexact before
      pexists v
      pconstructor
      · pexact fv
      pconstructor
      · papply (finiteRecursion_successor (fun i u v => successor(u, v)))[a, i, j, u, v]
        · pexact fi
        · pexact next
        · pexact fv
        · pexact addU
        · pexact step
      pconstructor
      · pleft
        pexact av
      · pintro k hk
        pexact av
  phave existsU : ∃ u, finiteOrdinal(u) ∧ natAdd(a, b, u) ∧
      (a ∈ u ∨ a = u) ∧ (∀ k, k ∈ b → a ∈ u)
  · papply monotone[b]
    pexact fb
  pcases existsU with ⟨u, _, addU, before, strict⟩
  phave same : r = u
  · papply natAdd_unique[a, b, r, u]
    · pexact add
    · pexact addU
  psubst same
  pconstructor
  · pexact before
  · pexact strict

fol_theorem mem_or_eq_trans_of_ordinal : ZF ⊢ ∀ a b c, ordinal(c) →
    (a ∈ b ∨ a = b) → (b ∈ c ∨ b = c) → (a ∈ c ∨ a = c) := by
  pintro a b c ord ab bc
  pcases bc with bMem | eqBC
  · pleft
    pcases ab with aMem | eqAB
    · papply mem_of_mem_of_ordinal[c, b, a]
      · pexact ord
      · pexact bMem
      · pexact aMem
    · prw [eqAB]
      pexact bMem
  · prw [eqBC] at ab
    pexact ab

fol_theorem successor_mem_or_eq_of_mem : ZF ⊢ ∀ a b c, ordinal(b) →
    successor(a, c) → a ∈ b → (c ∈ b ∨ c = b) := by
  pintro a b c ob next member
  phave oc : ordinal(c)
  · papply ordinal_successor[a, c]
    · papply ordinal_of_mem[b, a]
      · pexact ob
      · pexact member
    · pexact next
  phave options : c = b ∨ c ∈ b
  · papply ordinal_eq_or_mem_of_subset[c, b]
    · pexact oc
    · pexact ob
    · pintro y hy
      phave cases : y ∈ a ∨ y = a
      · papply next[y]
        pexact hy
      pcases cases with old | same
      · papply mem_of_mem_of_ordinal[b, a, y]
        · pexact ob
        · pexact member
        · pexact old
      · psubst same
        pexact member
  pcases options with same | mem
  · pright
    pexact same
  · pleft
    pexact mem

fol_theorem successor_mem_or_eq_of_mem_or_eq : ZF ⊢ ∀ a b c d, ordinal(b) →
    successor(a, c) → successor(b, d) → (a ∈ b ∨ a = b) → (c ∈ d ∨ c = d) := by
  pintro a b c d ob nextC nextD before
  pcases before with member | same
  · phave earlier : c ∈ b ∨ c = b
    · papply successor_mem_or_eq_of_mem[a, b, c]
      · pexact ob
      · pexact nextC
      · pexact member
    pleft
    papply nextD[c]
    pexact earlier
  · pright
    papply successor_unique[b, c, d]
    · phave reverse : b = a
      · psymm
        pexact same
      psubst reverse
      pexact nextC
    · pexact nextD

fol_theorem natAdd_right_mem_or_eq : ZF ⊢ ∀ a b r, natAdd(a, b, r) →
    (b ∈ r ∨ b = r) := by
  pintro a b r add
  phave fa : finiteOrdinal(a)
  · papply finiteOrdinal_of_natAdd_left[a, b, r]
    pexact add
  phave oa : ordinal(a)
  · pcases fa with ⟨ord, _⟩
    pexact ord
  phave fb : finiteOrdinal(b)
  · pcases add with ⟨fb, _⟩
    pexact fb
  phave bounds : ∀ j, finiteOrdinal(j) → ∃ u, finiteOrdinal(u) ∧ natAdd(a, j, u) ∧
      (j ∈ u ∨ j = u)
  · papply (finiteOrdinal_induction (fun j => ∃ u, finiteOrdinal(u) ∧ natAdd(a, j, u) ∧
      (j ∈ u ∨ j = u)))
    · pintro j empty
      pexists a
      pconstructor
      · pexact fa
      pconstructor
      · papply (finiteRecursion_zero (fun i u v => successor(u, v)))[j, a]
        · pexact empty
        · pexact fa
      · phave options : j = a ∨ j ∈ a
        · papply ordinal_eq_or_mem_of_subset[j, a]
          · papply ordinal_empty[j]
            pexact empty
          · pexact oa
          · pintro y hy
            pexfalso
            papply empty[y]
            pexact hy
        pcases options with same | member
        · pright
          pexact same
        · pleft
          pexact member
    · pintro i j fi next previous
      pcases previous with ⟨u, fu, addU, before⟩
      phave existsV : ∃ v, finiteOrdinal(v) ∧ successor(u, v)
      · papply exists_finiteOrdinal_successor[u]
        pexact fu
      pcases existsV with ⟨v, fv, step⟩
      pexists v
      pconstructor
      · pexact fv
      pconstructor
      · papply (finiteRecursion_successor (fun i u v => successor(u, v)))[a, i, j, u, v]
        · pexact fi
        · pexact next
        · pexact fv
        · pexact addU
        · pexact step
      · papply successor_mem_or_eq_of_mem_or_eq[i, u, j, v]
        · pcases fu with ⟨ord, _⟩
          pexact ord
        · pexact next
        · pexact step
        · pexact before
  phave existsU : ∃ u, finiteOrdinal(u) ∧ natAdd(a, b, u) ∧ (b ∈ u ∨ b = u)
  · papply bounds[b]
    pexact fb
  pcases existsU with ⟨u, _, addU, before⟩
  phave same : r = u
  · papply natAdd_unique[a, b, r, u]
    · pexact add
    · pexact addU
  psubst same
  pexact before

/-- Multiplication by a nonzero finite ordinal is at least its right argument. -/
fol_theorem natMul_right_mem_or_eq : ZF ⊢ ∀ a b r l, natMul(a, b, r) → l ∈ a →
    (b ∈ r ∨ b = r) := by
  pintro a b r l mul positive
  pcases mul with ⟨fa, z, zero, fb, e, d, h, trace, rule⟩
  phave fz : finiteOrdinal(z)
  · papply finiteOrdinal_empty[z]
    pexact zero
  phave bounds : ∀ j, finiteOrdinal(j) → ∃ u, finiteOrdinal(u) ∧
      (finiteRecursion (fun i u v => natAdd(u, a, v)))(z, j, u) ∧ (j ∈ u ∨ j = u)
  · papply (finiteOrdinal_induction (fun j => ∃ u, finiteOrdinal(u) ∧
      (finiteRecursion (fun i u v => natAdd(u, a, v)))(z, j, u) ∧ (j ∈ u ∨ j = u)))
    · pintro j empty
      pexists z
      pconstructor
      · pexact fz
      pconstructor
      · papply (finiteRecursion_zero (fun i u v => natAdd(u, a, v)))[j, z]
        · pexact empty
        · pexact fz
      · pright
        papply natZero_unique[j, z]
        · pexact empty
        · pexact zero
    · pintro i j fi next previous
      pcases previous with ⟨u, fu, history, before⟩
      phave existsV : ∃ v, finiteOrdinal(v) ∧ natAdd(u, a, v)
      · papply exists_natAdd[u, a]
        · pexact fu
        · pexact fa
      pcases existsV with ⟨v, fv, add⟩
      phave uv : u ∈ v
      · phave step : (u ∈ v ∨ u = v) ∧ (∀ k, k ∈ a → u ∈ v)
        · papply natAdd_left_mem_or_eq[u, a, v]
          pexact add
        pcases step with ⟨_, strict⟩
        papply strict[l]
        pexact positive
      phave ov : ordinal(v)
      · pcases fv with ⟨ord, _⟩
        pexact ord
      phave iv : i ∈ v
      · pcases before with member | same
        · papply mem_of_mem_of_ordinal[v, u, i]
          · pexact ov
          · pexact uv
          · pexact member
        · psubst same
          pexact uv
      pexists v
      pconstructor
      · pexact fv
      pconstructor
      · papply (finiteRecursion_successor (fun i u v => natAdd(u, a, v)))[z, i, j, u, v]
        · pexact fi
        · pexact next
        · pexact fv
        · pexact history
        · pexact add
      · papply successor_mem_or_eq_of_mem[i, v, j]
        · pexact ov
        · pexact next
        · pexact iv
  phave existsU : ∃ u, finiteOrdinal(u) ∧
      (finiteRecursion (fun i u v => natAdd(u, a, v)))(z, b, u) ∧ (b ∈ u ∨ b = u)
  · papply bounds[b]
    pexact fb
  pcases existsU with ⟨u, _, history, before⟩
  phave mulU : natMul(a, b, u)
  · pconstructor
    · pexact fa
    · pexists z
      pconstructor
      · pexact zero
      · pexact history
  phave mulR : natMul(a, b, r)
  · pconstructor
    · pexact fa
    · pexists z
      pconstructor
      · pexact zero
      pconstructor
      · pexact fb
      pexists e
      pexists d
      pexists h
      pconstructor
      · pexact trace
      · pexact rule
  phave same : r = u
  · papply natMul_unique[a, b, r, u]
    · pexact mulR
    · pexact mulU
  psubst same
  pexact before

fol_theorem natTriangular_mem_or_eq : ZF ⊢
    ∀ n t, natTriangular(n, t) → (n ∈ t ∨ n = t) := by
  pintro n t triangular
  phave fn : finiteOrdinal(n)
  · pcases triangular with ⟨z, _, finite, _⟩
    pexact finite
  phave bounds : ∀ j, finiteOrdinal(j) → ∃ u, finiteOrdinal(u) ∧
      natTriangular(j, u) ∧ (j ∈ u ∨ j = u)
  · papply (finiteOrdinal_induction (fun j => ∃ u, finiteOrdinal(u) ∧
      natTriangular(j, u) ∧ (j ∈ u ∨ j = u)))
    · pintro j empty
      phave finite : finiteOrdinal(j)
      · papply finiteOrdinal_empty[j]
        pexact empty
      pexists j
      pconstructor
      · pexact finite
      pconstructor
      · pexists j
        pconstructor
        · pexact empty
        papply (finiteRecursion_zero
          (fun i u v => ∃ k, successor(i, k) ∧ natAdd(u, k, v)))[j, j]
        · pexact empty
        · pexact finite
      · pright
        prefl
    · pintro i j fi next previous
      pcases previous with ⟨u, fu, triangularU, _⟩
      phave fj : finiteOrdinal(j)
      · papply finiteOrdinal_successor[i, j]
        · pexact fi
        · pexact next
      phave existsV : ∃ v, finiteOrdinal(v) ∧ natAdd(u, j, v)
      · papply exists_natAdd[u, j]
        · pexact fu
        · pexact fj
      pcases existsV with ⟨v, fv, add⟩
      pexists v
      pconstructor
      · pexact fv
      pconstructor
      · pcases triangularU with ⟨z, empty, history⟩
        pexists z
        pconstructor
        · pexact empty
        papply (finiteRecursion_successor
          (fun i u v => ∃ k, successor(i, k) ∧ natAdd(u, k, v)))[z, i, j, u, v]
        · pexact fi
        · pexact next
        · pexact fv
        · pexact history
        · pexists j
          pconstructor
          · pexact next
          · pexact add
      · papply natAdd_right_mem_or_eq[u, j, v]
        pexact add
  phave existsU : ∃ u, finiteOrdinal(u) ∧ natTriangular(n, u) ∧ (n ∈ u ∨ n = u)
  · papply bounds[n]
    pexact fn
  pcases existsU with ⟨u, _, triangularU, before⟩
  phave same : t = u
  · papply natTriangular_unique[n, t, u]
    · pexact triangular
    · pexact triangularU
  psubst same
  pexact before

fol_theorem natPair_arguments_mem_or_eq : ZF ⊢ ∀ i j p, natPair(i, j, p) →
    (i ∈ p ∨ i = p) ∧ (j ∈ p ∨ j = p) := by
  pintro i j p pair
  pcases pair with ⟨n, t, addN, triangle, addP⟩
  phave first : i ∈ p ∨ i = p
  · papply natAdd_right_mem_or_eq[t, i, p]
    pexact addP
  phave jp : j ∈ p ∨ j = p
  · phave fp : finiteOrdinal(p)
    · papply finiteOrdinal_of_natAdd_result[t, i, p]
      pexact addP
    pcases fp with ⟨op, _⟩
    papply mem_or_eq_trans_of_ordinal[j, t, p]
    · pexact op
    · phave ft : finiteOrdinal(t)
      · papply finiteOrdinal_of_natAdd_left[t, i, p]
        pexact addP
      pcases ft with ⟨ot, _⟩
      papply mem_or_eq_trans_of_ordinal[j, n, t]
      · pexact ot
      · papply natAdd_right_mem_or_eq[i, j, n]
        pexact addN
      · papply natTriangular_mem_or_eq[n, t]
        pexact triangle
    · phave bounded : (t ∈ p ∨ t = p) ∧ (∀ k, k ∈ i → t ∈ p)
      · papply natAdd_left_mem_or_eq[t, i, p]
        pexact addP
      pcases bounded with ⟨tp, _⟩
      pexact tp
  pconstructor
  · pexact first
  · pexact jp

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
  phave advance : ∀ x, (x ∈ r ∨ x = r) → x ∈ e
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
  · phave bounded : (n ∈ e ∨ n = e) ∧ (∀ k, k ∈ three → n ∈ e)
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
