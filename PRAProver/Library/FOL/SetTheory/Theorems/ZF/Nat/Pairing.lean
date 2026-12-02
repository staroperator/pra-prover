module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Nat.Arithmetic

/-!
# Injectivity of Cantor pairing on finite ordinals

`ZF.natPair_injective` recovers both indices from their code by first recovering their sum.
-/

pra

namespace FOL

namespace ZF

open SetTheory

/-- Addition at a successor index ends with one successor step. -/
fol_theorem natAdd_at_successor : ZF ⊢ ∀ a i j v, successor(i, j) → natAdd(a, j, v) →
    ∃ u, natAdd(a, i, u) ∧ successor(u, v) := by
  pintro a i j v next add
  phave fa : finiteOrdinal(a)
  · papply finiteOrdinal_of_natAdd_left[a, j, v]
    pexact add
  phave fj : finiteOrdinal(j)
  · pcases add with ⟨finite, _⟩
    pexact finite
  phave fi : finiteOrdinal(i)
  · papply finiteOrdinal_of_mem[j, i]
    · pexact fj
    · papply successor_mem_self[i, j]
      pexact next
  phave predecessor : ∃ u, finiteOrdinal(u) ∧ natAdd(a, i, u)
  · papply exists_natAdd[a, i]
    · pexact fa
    · pexact fi
  pcases predecessor with ⟨u, fu, before⟩
  phave after : ∃ w, finiteOrdinal(w) ∧ successor(u, w)
  · papply exists_finiteOrdinal_successor[u]
    pexact fu
  pcases after with ⟨w, fw, step⟩
  phave addW : natAdd(a, j, w)
  · papply (finiteRecursion_successor (fun i u v => successor(u, v)))[a, i, j, u, w]
    · pexact fi
    · pexact next
    · pexact fw
    · pexact before
    · pexact step
  phave same : w = v
  · papply natAdd_unique[a, j, w, v]
    · pexact addW
    · pexact add
  prw [same] at step
  pexists u
  pconstructor
  · pexact before
  · pexact step

/-- Addition at index zero returns the starting value. -/
fol_theorem natAdd_at_zero : ZF ⊢ ∀ a z v, empty(z) → natAdd(a, z, v) → a = v := by
  pintro a z v empty add
  papply natAdd_unique[a, z, a, v]
  · papply (finiteRecursion_zero (fun i u v => successor(u, v)))[z, a]
    · pexact empty
    · papply finiteOrdinal_of_natAdd_left[a, z, v]
      pexact add
  · pexact add

/-- A relation that increases at each successor increases between any two finite ordinals. -/
fol_theorem finiteOrdinal_relation_strict (R : formula of 2) : ZF ⊢ ∀ j i u v,
    (∀ j, finiteOrdinal(j) → ∃ u, finiteOrdinal(u) ∧ R(j, u)) →
    (∀ i j u v, successor(i, j) → R(i, u) → R(j, v) → u ∈ v) →
    finiteOrdinal(j) → i ∈ j → ordinal(v) → R(i, u) → R(j, v) → u ∈ v := by
  pintro j i u v total increases fj member ov before after
  phave monotone : ∀ j, finiteOrdinal(j) →
      ∀ i u v, i ∈ j → ordinal(v) → R(i, u) → R(j, v) → u ∈ v
  · papply (finiteOrdinal_induction (fun j =>
      ∀ i u v, i ∈ j → ordinal(v) → R(i, u) → R(j, v) → u ∈ v))
    · pintro j empty i u v member ov before after
      pexfalso
      papply empty[i]
      pexact member
    · pintro k j fk next earlier i u v member ov before after
      phave cases : i ∈ k ∨ i = k
      · papply next[i]
        pexact member
      pcases cases with old | same
      · phave middle : ∃ w, finiteOrdinal(w) ∧ R(k, w)
        · papply total[k]
          pexact fk
        pcases middle with ⟨w, fw, hw⟩
        papply mem_of_mem_of_ordinal[v, w, u]
        · pexact ov
        · papply increases[k, j, w, v]
          · pexact next
          · pexact hw
          · pexact after
        · papply earlier[i, u, w]
          · pexact old
          · pcases fw with ⟨ow, _⟩
            pexact ow
          · pexact before
          · pexact hw
      · prw [same] at before
        papply increases[k, j, u, v]
        · pexact next
        · pexact before
        · pexact after
  phave atJ : ∀ i u v, i ∈ j → ordinal(v) → R(i, u) → R(j, v) → u ∈ v
  · papply monotone[j]
    pexact fj
  papply atJ[i, u, v]
  · pexact member
  · pexact ov
  · pexact before
  · pexact after

fol_theorem natAdd_mem_right : ZF ⊢ ∀ a i j u v, i ∈ j →
    natAdd(a, i, u) → natAdd(a, j, v) → u ∈ v := by
  pintro a i j u v member before after
  papply (finiteOrdinal_relation_strict (fun j u => natAdd(a, j, u)))[j, i, u, v]
  · pintro k fk
    papply exists_natAdd[a, k]
    · papply finiteOrdinal_of_natAdd_left[a, i, u]
      pexact before
    · pexact fk
  · pintro k l w x next addW addX
    phave backward : ∃ y, natAdd(a, k, y) ∧ successor(y, x)
    · papply natAdd_at_successor[a, k, l, x]
      · pexact next
      · pexact addX
    pcases backward with ⟨y, addY, step⟩
    phave same : y = w
    · papply natAdd_unique[a, k, y, w]
      · pexact addY
      · pexact addW
    prw [same] at step
    papply successor_mem_self[w, x]
    pexact step
  · pcases after with ⟨finite, _⟩
    pexact finite
  · pexact member
  · phave fv : finiteOrdinal(v)
    · papply finiteOrdinal_of_natAdd_result[a, j, v]
      pexact after
    pcases fv with ⟨ov, _⟩
    pexact ov
  · pexact before
  · pexact after

fol_theorem natAdd_left_cancel : ZF ⊢ ∀ a i j v,
    natAdd(a, i, v) → natAdd(a, j, v) → i = j := by
  pintro a i j v before after
  phave alternatives : i ∈ j ∨ i = j ∨ j ∈ i
  · papply ordinal_trichotomy[i, j]
    · pcases before with ⟨fi, _⟩
      pcases fi with ⟨oi, _⟩
      pexact oi
    · pcases after with ⟨fj, _⟩
      pcases fj with ⟨oj, _⟩
      pexact oj
  pcases alternatives with earlier | rest
  · pexfalso
    papply not_mem_self[v]
    papply natAdd_mem_right[a, i, j, v, v]
    · pexact earlier
    · pexact before
    · pexact after
  pcases rest with same | later
  · pexact same
  · pexfalso
    papply not_mem_self[v]
    papply natAdd_mem_right[a, j, i, v, v]
    · pexact later
    · pexact after
    · pexact before

fol_theorem natTriangular_successor : ZF ⊢ ∀ n m t s,
    successor(n, m) → natTriangular(n, t) → natAdd(t, m, s) → natTriangular(m, s) := by
  pintro n m t s next triangular add
  pcases triangular with ⟨z, empty, history⟩
  phave fn : finiteOrdinal(n)
  · pcases history with ⟨finite, _⟩
    pexact finite
  pexists z
  pconstructor
  · pexact empty
  · papply (finiteRecursion_successor
      (fun i u v => ∃ j, successor(i, j) ∧ natAdd(u, j, v)))[z, n, m, t, s]
    · pexact fn
    · pexact next
    · papply finiteOrdinal_of_natAdd_result[t, m, s]
      pexact add
    · pexact history
    · pexists m
      pconstructor
      · pexact next
      · pexact add

fol_theorem finiteOrdinal_of_natTriangular_result : ZF ⊢ ∀ n t,
    natTriangular(n, t) → finiteOrdinal(t) := by
  pintro n t code
  pcases code with ⟨z, _, _, e, d, h, trace, _⟩
  papply finiteOrdinal_of_finiteHistory_result[e, z, n, t, d, h]
  pexact trace

fol_theorem natTriangular_mem : ZF ⊢ ∀ n m t s, n ∈ m →
    natTriangular(n, t) → natTriangular(m, s) → t ∈ s := by
  pintro n m t s member first second
  papply (finiteOrdinal_relation_strict (fun n t => natTriangular(n, t)))[m, n, t, s]
  · pexact exists_natTriangular
  · pintro i j u v next triU triV
    phave sum : ∃ w, finiteOrdinal(w) ∧ natAdd(u, j, w)
    · papply exists_natAdd[u, j]
      · papply finiteOrdinal_of_natTriangular_result[i, u]
        pexact triU
      · pcases triV with ⟨_, _, finite, _⟩
        pexact finite
    pcases sum with ⟨w, fw, add⟩
    phave triW : natTriangular(j, w)
    · papply natTriangular_successor[i, j, u, w]
      · pexact next
      · pexact triU
      · pexact add
    phave same : w = v
    · papply natTriangular_unique[j, w, v]
      · pexact triW
      · pexact triV
    prw [same] at add
    phave increases : (u ∈ v ∨ u = v) ∧ (∀ k, k ∈ j → u ∈ v)
    · papply natAdd_left_mem_or_eq[u, j, v]
      pexact add
    pcases increases with ⟨_, strict⟩
    papply strict[i]
    papply successor_mem_self[i, j]
    pexact next
  · pcases second with ⟨_, _, finite, _⟩
    pexact finite
  · pexact member
  · phave fs : finiteOrdinal(s)
    · papply finiteOrdinal_of_natTriangular_result[m, s]
      pexact second
    pcases fs with ⟨os, _⟩
    pexact os
  · pexact first
  · pexact second

/-- A pair with sum n has code below the triangular number at every index above n. -/
fol_theorem natPair_mem_natTriangular_of_sum_mem : ZF ⊢ ∀ i j n t p m s,
    natAdd(i, j, n) → natTriangular(n, t) → natAdd(t, i, p) →
    n ∈ m → natTriangular(m, s) → p ∈ s := by
  pintro i j n t p m s sum triangular code nm triS
  phave fn : finiteOrdinal(n)
  · papply finiteOrdinal_of_natAdd_result[i, j, n]
    pexact sum
  phave nextIndex : ∃ q, finiteOrdinal(q) ∧ successor(n, q)
  · papply exists_finiteOrdinal_successor[n]
    pexact fn
  pcases nextIndex with ⟨q, fq, next⟩
  phave nextTriangle : ∃ r, finiteOrdinal(r) ∧ natAdd(t, q, r)
  · papply exists_natAdd[t, q]
    · papply finiteOrdinal_of_natTriangular_result[n, t]
      pexact triangular
    · pexact fq
  pcases nextTriangle with ⟨r, fr, add⟩
  phave pr : p ∈ r
  · papply natAdd_mem_right[t, i, q, p, r]
    · papply next[i]
      phave bounded : (i ∈ n ∨ i = n) ∧ (∀ k, k ∈ j → i ∈ n)
      · papply natAdd_left_mem_or_eq[i, j, n]
        pexact sum
      pcases bounded with ⟨before, _⟩
      pexact before
    · pexact code
    · pexact add
  phave fm : finiteOrdinal(m)
  · pcases triS with ⟨_, _, finite, _⟩
    pexact finite
  pcases fm with ⟨om, _⟩
  phave indices : q ∈ m ∨ q = m
  · papply successor_mem_or_eq_of_mem[n, m, q]
    · pexact om
    · pexact next
    · pexact nm
  phave triR : natTriangular(q, r)
  · papply natTriangular_successor[n, q, t, r]
    · pexact next
    · pexact triangular
    · pexact add
  pcases indices with qm | sameIndex
  · papply mem_of_mem_of_ordinal[s, r, p]
    · phave fs : finiteOrdinal(s)
      · papply finiteOrdinal_of_natTriangular_result[m, s]
        pexact triS
      pcases fs with ⟨os, _⟩
      pexact os
    · papply natTriangular_mem[q, m, r, s]
      · pexact qm
      · pexact triR
      · pexact triS
    · pexact pr
  · prw [sameIndex] at triR
    phave sameValue : r = s
    · papply natTriangular_unique[m, r, s]
      · pexact triR
      · pexact triS
    prw [sameValue] at pr
    pexact pr

fol_theorem natPair_sum_unique : ZF ⊢ ∀ i j k l n m t s p,
    natAdd(i, j, n) → natTriangular(n, t) → natAdd(t, i, p) →
    natAdd(k, l, m) → natTriangular(m, s) → natAdd(s, k, p) → n = m := by
  pintro i j k l n m t s p sumN triT codeT sumM triS codeS
  phave contradict : ∀ u v x y a b, u ∈ v → natAdd(x, y, u) → natTriangular(u, a) →
      natAdd(a, x, p) → natTriangular(v, b) → (b ∈ p ∨ b = p) → ⊥
  · pintro u v x y a b uv sum triA code triB bp
    phave pb : p ∈ b
    · papply natPair_mem_natTriangular_of_sum_mem[x, y, u, a, p, v, b]
      · pexact sum
      · pexact triA
      · pexact code
      · pexact uv
      · pexact triB
    pcases bp with member | same
    · papply mem_asymm[p, b]
      · pexact pb
      · pexact member
    · prw [same] at pb
      papply not_mem_self[p]
      pexact pb
  phave cases : n ∈ m ∨ n = m ∨ m ∈ n
  · papply ordinal_trichotomy[n, m]
    · phave finite : finiteOrdinal(n)
      · papply finiteOrdinal_of_natAdd_result[i, j, n]
        pexact sumN
      pcases finite with ⟨ord, _⟩
      pexact ord
    · phave finite : finiteOrdinal(m)
      · papply finiteOrdinal_of_natAdd_result[k, l, m]
        pexact sumM
      pcases finite with ⟨ord, _⟩
      pexact ord
  pcases cases with nm | rest
  · pexfalso
    papply contradict[n, m, i, j, t, s]
    · pexact nm
    · pexact sumN
    · pexact triT
    · pexact codeT
    · pexact triS
    · phave bound : (s ∈ p ∨ s = p) ∧ (∀ x, x ∈ k → s ∈ p)
      · papply natAdd_left_mem_or_eq[s, k, p]
        pexact codeS
      pcases bound with ⟨before, _⟩
      pexact before
  pcases rest with same | mn
  · pexact same
  · pexfalso
    papply contradict[m, n, k, l, s, t]
    · pexact mn
    · pexact sumM
    · pexact triS
    · pexact codeS
    · pexact triT
    · phave bound : (t ∈ p ∨ t = p) ∧ (∀ x, x ∈ i → t ∈ p)
      · papply natAdd_left_mem_or_eq[t, i, p]
        pexact codeT
      pcases bound with ⟨before, _⟩
      pexact before

/-- A numerical pair code determines both finite ordinal coordinates. -/
fol_theorem natPair_injective : ZF ⊢ ∀ i j k l p,
    natPair(i, j, p) → natPair(k, l, p) → i = k ∧ j = l := by
  pintro i j k l p first second
  pcases first with ⟨n, t, sumN, triT, codeT⟩
  pcases second with ⟨m, s, sumM, triS, codeS⟩
  phave nm : n = m
  · papply natPair_sum_unique[i, j, k, l, n, m, t, s, p]
    · pexact sumN
    · pexact triT
    · pexact codeT
    · pexact sumM
    · pexact triS
    · pexact codeS
  prw [nm] at triT
  prw [nm] at sumN
  phave ts : t = s
  · papply natTriangular_unique[m, t, s]
    · pexact triT
    · pexact triS
  prw [ts] at codeT
  phave ik : i = k
  · papply natAdd_left_cancel[s, i, k, p]
    · pexact codeT
    · pexact codeS
  pconstructor
  · pexact ik
  · prw [ik] at sumN
    papply natAdd_left_cancel[k, j, l, m]
    · pexact sumN
    · pexact sumM

end ZF

end FOL

end
