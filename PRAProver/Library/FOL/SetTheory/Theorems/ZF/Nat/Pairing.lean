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
fol_theorem natAdd_at_successor : ZF ⊢ ∀ a i j v, successor i j → natAdd a j v →
    ∃ u, natAdd a i u ∧ successor u v := by
  pintro a i j v next add
  phave fa := finiteOrdinal_of_natAdd_left(a, j, v)[add]
  phave fi := finiteOrdinal_of_mem(j, i)[and_left[add], successor_mem_self(i, j)[next]]
  pcases exists_natAdd(a, i)[fa, fi] with ⟨u, fu, before⟩
  pcases exists_finiteOrdinal_successor(u)[fu] with ⟨w, fw, step⟩
  phave addW : natAdd a j w :=
      (finiteRecursion_successor (fun i u v => (successor u v)))(a, i, j, u, w)[fi, next, fw,
        before, step]
  prw [natAdd_unique(a, j, w, v)[addW, add]] at step
  pexact ⟨u, before, step⟩

/-- Addition at index zero returns the starting value. -/
fol_theorem natAdd_at_zero : ZF ⊢ ∀ a z v, empty z → natAdd a z v → a = v := by
  pintro a z v empty add
  phave start : natAdd a z a := (finiteRecursion_zero (fun i u v => (successor u v)))(z, a)[empty,
      finiteOrdinal_of_natAdd_left(a, z, v)[add]]
  pexact natAdd_unique(a, z, a, v)[start, add]

/-- A relation that increases at each successor increases between any two finite ordinals. -/
fol_theorem finiteOrdinal_relation_strict (R : formula of 2) : ZF ⊢ ∀ j i u v,
    (∀ j, finiteOrdinal j → ∃ u, finiteOrdinal u ∧ R(j, u)) →
    (∀ i j u v, successor i j → R(i, u) → R(j, v) → u ∈ v) →
    finiteOrdinal j → i ∈ j → ordinal v → R(i, u) → R(j, v) → u ∈ v := by
  pintro j i u v total increases fj member ov before after
  phave monotone : ∀ j, finiteOrdinal j →
      ∀ i u v, i ∈ j → ordinal v → R(i, u) → R(j, v) → u ∈ v
  · pintro j fj
    pinduction j using finiteOrdinal_induction
    · pintro j empty i u v member ov before after
      pexact false_elim[empty(i)[member]]
    · pintro k j fk next earlier i u v member ov before after
      pcases and_left[next(i), member] with old | same
      · pcases total(k)[fk] with ⟨w, fw, hw⟩
        pexact mem_of_mem_of_ordinal(v, w, u)[ov, increases(k, j, w, v)[next, hw, after],
            earlier(i, u, w)[old, and_left[fw], before, hw]]
      · prw [same] at before
        pexact increases(k, j, u, v)[next, before, after]
    · pexact fj
  pexact monotone(j)[fj](i, u, v)[member, ov, before, after]

fol_theorem natAdd_mem_right : ZF ⊢ ∀ a i j u v, i ∈ j →
    natAdd a i u → natAdd a j v → u ∈ v := by
  pintro a i j u v member before after
  papply (finiteOrdinal_relation_strict (fun j u => (natAdd a j u)))(j, i, u, v)
  · pintro k fk
    pexact exists_natAdd(a, k)[finiteOrdinal_of_natAdd_left(a, i, u)[before], fk]
  · pintro k l w x next addW addX
    pcases natAdd_at_successor(a, k, l, x)[next, addX] with ⟨y, addY, step⟩
    prw [natAdd_unique(a, k, y, w)[addY, addW]] at step
    pexact successor_mem_self(w, x)[step]
  · pexact and_left[after]
  · pexact member
  · pexact and_left[finiteOrdinal_of_natAdd_result(a, j, v)[after]]
  · pexact before
  · pexact after

fol_theorem natAdd_left_cancel : ZF ⊢ ∀ a i j v,
    natAdd a i v → natAdd a j v → i = j := by
  pintro a i j v before after
  pcases ordinal_trichotomy(i, j)[and_left[and_left[before]],
      and_left[and_left[after]]] with earlier | same | later
  · pexact false_elim[not_mem_self(v)[natAdd_mem_right(a, i, j, v, v)[earlier, before, after]]]
  · pexact same
  · pexact false_elim[not_mem_self(v)[natAdd_mem_right(a, j, i, v, v)[later, after, before]]]

fol_theorem natTriangular_successor : ZF ⊢ ∀ n m t s,
    successor n m → natTriangular n t → natAdd t m s → natTriangular m s := by
  pintro n m t s next ⟨z, empty, history⟩ add
  pexact ⟨z, empty, (finiteRecursion_successor
      (fun i u v => ∃ j, (successor i j) ∧ (natAdd u j v)))(z, n, m, t, s)[and_left[history], next,
      finiteOrdinal_of_natAdd_result(t, m, s)[add], history, ⟨m, next, add⟩]⟩

fol_theorem finiteOrdinal_of_natTriangular_result : ZF ⊢ ∀ n t,
    natTriangular n t → finiteOrdinal t := by
  pintro n t ⟨z, _, _, e, d, h, trace, _⟩
  pexact finiteOrdinal_of_finiteHistory_result(e, z, n, t, d, h)[trace]

fol_theorem natTriangular_mem : ZF ⊢ ∀ n m t s, n ∈ m →
    natTriangular n t → natTriangular m s → t ∈ s := by
  pintro n m t s member first second
  papply (finiteOrdinal_relation_strict (fun n t => (natTriangular n t)))(m, n, t, s)
  · pexact exists_natTriangular
  · pintro i j u v next triU triV
    phave fj : finiteOrdinal j
    · pcases triV with ⟨_, _, finite, _⟩
      pexact finite
    phave fu := finiteOrdinal_of_natTriangular_result(i, u)[triU]
    pcases exists_natAdd(u, j)[fu, fj] with ⟨w, fw, add⟩
    phave triW := natTriangular_successor(i, j, u, w)[next, triU, add]
    prw [natTriangular_unique(j, w, v)[triW, triV]] at add
    pexact and_right[natAdd_left_mem_or_eq(u, j, v)[add]](i)[successor_mem_self(i, j)[next]]
  · pcases second with ⟨_, _, finite, _⟩
    pexact finite
  · pexact member
  · pexact and_left[finiteOrdinal_of_natTriangular_result(m, s)[second]]
  · pexact first
  · pexact second

/-- A pair with sum n has code below the triangular number at every index above n. -/
fol_theorem natPair_mem_natTriangular_of_sum_mem : ZF ⊢ ∀ i j n t p m s,
    natAdd i j n → natTriangular n t → natAdd t i p →
    n ∈ m → natTriangular m s → p ∈ s := by
  pintro i j n t p m s sum triangular code nm triS
  phave fn := finiteOrdinal_of_natAdd_result(i, j, n)[sum]
  pcases exists_finiteOrdinal_successor(n)[fn] with ⟨q, fq, next⟩
  phave ft := finiteOrdinal_of_natTriangular_result(n, t)[triangular]
  pcases exists_natAdd(t, q)[ft, fq] with ⟨r, fr, add⟩
  phave iq : i ∈ q := and_right[next(i), and_left[natAdd_left_mem_or_eq(i, j, n)[sum]]]
  phave pr : p ∈ r := natAdd_mem_right(t, i, q, p, r)[iq, code, add]
  phave fm : finiteOrdinal m
  · pcases triS with ⟨_, _, finite, _⟩
    pexact finite
  phave triR := natTriangular_successor(n, q, t, r)[next, triangular, add]
  pcases successor_mem_or_eq_of_mem(n, m, q)[and_left[fm], next, nm] with qm | sameIndex
  · phave fs := finiteOrdinal_of_natTriangular_result(m, s)[triS]
    pexact mem_of_mem_of_ordinal(s, r, p)[and_left[fs], natTriangular_mem(q, m, r, s)[qm, triR,
        triS],
        pr]
  · prw [sameIndex] at triR
    prw [natTriangular_unique(m, r, s)[triR, triS]] at pr
    pexact pr

fol_theorem natPair_sum_unique : ZF ⊢ ∀ i j k l n m t s p,
    natAdd i j n → natTriangular n t → natAdd t i p →
    natAdd k l m → natTriangular m s → natAdd s k p → n = m := by
  pintro i j k l n m t s p sumN triT codeT sumM triS codeS
  phave contradict : ∀ u v x y a b, u ∈ v → natAdd x y u → natTriangular u a →
      natAdd a x p → natTriangular v b → b ∈ p ∨ b = p → ⊥
  · pintro u v x y a b uv sum triA code triB bp
    phave pb := natPair_mem_natTriangular_of_sum_mem(x, y, u, a, p, v, b)[sum, triA, code, uv,
        triB]
    pcases bp with member | same
    · pexact mem_asymm(p, b)[pb, member]
    · prw [same] at pb
      pexact not_mem_self(p)[pb]
  phave fn := finiteOrdinal_of_natAdd_result(i, j, n)[sumN]
  phave fm := finiteOrdinal_of_natAdd_result(k, l, m)[sumM]
  pcases ordinal_trichotomy(n, m)[and_left[fn], and_left[fm]] with nm | same | mn
  · pexact false_elim[contradict(n, m, i, j, t, s)[nm, sumN, triT, codeT, triS,
        and_left[natAdd_left_mem_or_eq(s, k, p)[codeS]]]]
  · pexact same
  · pexact false_elim[contradict(m, n, k, l, s, t)[mn, sumM, triS, codeS, triT,
        and_left[natAdd_left_mem_or_eq(t, i, p)[codeT]]]]

/-- A numerical pair code determines both finite ordinal coordinates. -/
fol_theorem natPair_injective : ZF ⊢ ∀ i j k l p,
    natPair i j p → natPair k l p → i = k ∧ j = l := by
  pintro i j k l p ⟨n, t, sumN, triT, codeT⟩ ⟨m, s, sumM, triS, codeS⟩
  phave nm : n = m := natPair_sum_unique(..)[sumN, triT, codeT, sumM, triS, codeS]
  prw [nm] at triT
  prw [nm] at sumN
  prw [natTriangular_unique(m, t, s)[triT, triS]] at codeT
  phave ik := natAdd_left_cancel(s, i, k, p)[codeT, codeS]
  prw [ik] at sumN
  pexact ⟨ik, natAdd_left_cancel(k, j, l, m)[sumN, sumM]⟩

end ZF

end FOL

end
