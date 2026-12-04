module

public import PRAProver.Library.FOL.SetTheory.Defs.Ordinal
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Basic

/-!
# Ordinals, transfinite induction, and the first infinite ordinal

This module develops the theory of ordinals in ZF: successor operations, membership and
transfinite induction, trichotomy and least-element principles, and the construction of ω as
the least nonzero limit ordinal.

- `ZF.mem_induction_on`, `ZF.ordinal_induction`, `ZF.ordinal_induction_cases`, and
  `ZF.finiteOrdinal_induction` establish induction over set membership, ordinals,
  zero/successor/limit cases, and finite ordinals.
- `ZF.ordinal_trichotomy` and `ZF.exists_least_ordinal` prove linearity of the membership order
  on ordinals and existence of a least ordinal satisfying an inhabited property.
- `ZF.exists_limitOrdinal_cofinal` constructs a limit ordinal above any given ordinal.
- `ZF.exists_omega_limit` constructs ω as the nonzero limit ordinal whose members are the
  finite ordinals. `ZF.exists_omega`, `ZF.omega_unique`, and `ZF.ordinal_omega` give its
  existence, uniqueness, and ordinal property in terms of `omega(w)`.
-/

pra

namespace FOL

namespace ZF

open SetTheory

/-! ## The first finite ordinals -/

fol_theorem successor_mem_self : ZF ⊢ ∀ a b, (successor a b) → a ∈ b := by
  pintro a b hab
  papply hab[a]
  pright
  prefl

fol_theorem successor_exists : ZF ⊢ ∀ a, ∃ b, (successor a b) := by
  pintro a
  pcases ZF.pairing[a, a] with ⟨s, hs⟩
  pcases ZF.pairing[a, s] with ⟨p, hp⟩
  pcases ZF.unionSet[p] with ⟨b, hb⟩
  pexists b
  pintro x
  pconstructor
  · pintro hxb
    phave entry : ∃ q, q ∈ p ∧ x ∈ q
    · papply hb[x]
      pexact hxb
    · pcases entry with ⟨q, hqp, hxq⟩
      phave cases : q = a ∨ q = s
      · papply hp[q]
        pexact hqp
      · pcases cases with hqa | hqs
        · phave h : a = q
          · psymm
            pexact hqa
          · pleft
            psubst h
            pexact hxq
        · phave hxs : x ∈ s
          · phave h : s = q
            · psymm
              pexact hqs
            · psubst h
              pexact hxq
          · phave cases : x = a ∨ x = a
            · papply hs[x]
              pexact hxs
            · pright
              pcases cases with hxa | hxa
              · pexact hxa
              · pexact hxa
  · pintro hx
    papply hb[x]
    pcases hx with hxa | hxa
    · pexists a
      pconstructor
      · papply hp[a]
        pleft
        prefl
      · pexact hxa
    · pexists s
      pconstructor
      · papply hp[s]
        pright
        prefl
      · papply hs[x]
        pleft
        pexact hxa

fol_theorem empty_successor_mem : ZF ⊢
    ∀ e one x, (empty e) → (successor e one) → (x ∈ one ↔ x = e) := by
  pintro e one x he hone
  pconstructor
  · pintro hx
    phave cases : x ∈ e ∨ x = e
    · papply hone[x]
      pexact hx
    · pcases cases with hxe | hxe
      · pexfalso
        papply he[x]
        pexact hxe
      · pexact hxe
  · pintro hxe
    papply hone[x]
    pright
    pexact hxe

fol_theorem empty_ne_successor : ZF ⊢
    ∀ e one, (empty e) → (successor e one) → ¬ e = one := by
  pintro e one he hone heq
  papply he[one]
  psubst heq
  papply hone[one]
  pright
  psymm
  pexact heq

fol_theorem empty_successor_successor_mem : ZF ⊢
    ∀ e one two x, (empty e) → (successor e one) → (successor one two) →
    (x ∈ two ↔ x = e ∨ x = one) := by
  pintro e one two x he hone htwo
  pconstructor
  · pintro hx
    phave cases : x ∈ one ∨ x = one
    · papply htwo[x]
      pexact hx
    · pcases cases with hx | hx
      · pleft
        papply empty_successor_mem[e, one, x]
        · pexact he
        · pexact hone
        · pexact hx
      · pright
        pexact hx
  · pintro cases
    papply htwo[x]
    pcases cases with hx | hx
    · pleft
      papply empty_successor_mem[e, one, x]
      · pexact he
      · pexact hone
      · pexact hx
    · pright
      pexact hx

fol_theorem ordinal_empty : ZF ⊢ ∀ e, (empty e) → (ordinal e) := by
  pintro e he
  pconstructor
  · pintro x y hx hy
    pexfalso
    papply he[x]
    pexact hx
  · pintro x hx
    pexfalso
    papply he[x]
    pexact hx

fol_theorem ordinal_successor : ZF ⊢ ∀ a b, (ordinal a) → (successor a b) → (ordinal b) := by
  pintro a b ha hs
  pcases ha with ⟨htrans, helems⟩
  pconstructor
  · pintro x y hx hy
    papply hs[y]
    pleft
    phave cases : x ∈ a ∨ x = a
    · papply hs[x]
      pexact hx
    · pcases cases with hxa | hxa
      · papply htrans[x, y]
        · pexact hxa
        · pexact hy
      · phave eq : a = x
        · psymm
          pexact hxa
        · psubst eq
          pexact hy
  · pintro x hx
    phave cases : x ∈ a ∨ x = a
    · papply hs[x]
      pexact hx
    · pcases cases with hxa | hxa
      · papply helems[x]
        pexact hxa
      · psubst hxa
        pexact htrans

fol_theorem finiteOrdinal_empty : ZF ⊢ ∀ e, (empty e) → (finiteOrdinal e) := by
  pintro e he
  pconstructor
  · papply ordinal_empty[e]
    pexact he
  · pintro k hk
    pcases hk with hk | hk
    · pexfalso
      papply he[k]
      pexact hk
    · pleft
      psubst hk
      pexact he

fol_theorem finiteOrdinal_successor : ZF ⊢
    ∀ a b, (finiteOrdinal a) → (successor a b) → (finiteOrdinal b) := by
  pintro a b ha hs
  pcases ha with ⟨ha, hfinite⟩
  pconstructor
  · papply ordinal_successor[a, b]
    · pexact ha
    · pexact hs
  · pintro k hk
    pcases hk with hk | hk
    · papply hfinite[k]
      papply hs[k]
      pexact hk
    · psubst hk
      pright
      pexists a
      pexact hs

fol_theorem finiteOrdinal_empty_successor_exists : ZF ⊢
    ∀ e, (empty e) → ∃ one, (successor e one) ∧ e ∈ one ∧ (finiteOrdinal one) := by
  pintro e he
  pcases successor_exists[e] with ⟨one, hone⟩
  pexists one
  pconstructor
  · pexact hone
  · pconstructor
    · papply successor_mem_self[e, one]
      pexact hone
    · papply finiteOrdinal_successor[e, one]
      · papply finiteOrdinal_empty[e]
        pexact he
      · pexact hone

fol_theorem empty_not_limitOrdinal : ZF ⊢ ∀ e, (empty e) → ¬ (limitOrdinal e) := by
  pintro e he hl
  pcases hl with ⟨_, hnonempty, _⟩
  pcases hnonempty with ⟨x, hx⟩
  papply he[x]
  pexact hx

fol_theorem successor_not_limitOrdinal : ZF ⊢
    ∀ a b, (successor a b) → ¬ (limitOrdinal b) := by
  pintro a b hs hl
  pcases hl with ⟨_, _, hn⟩
  papply hn
  pexists a
  pexact hs

fol_theorem empty_not_successor : ZF ⊢ ∀ e a, (empty e) → ¬ (successor a e) := by
  pintro e a he hs
  papply he[a]
  papply successor_mem_self[a, e]
  pexact hs

/-! ## Uniqueness of successors and predecessors -/

fol_theorem mem_asymm : ZF ⊢ ∀ a b, a ∈ b → b ∉ a := by
  pintro a b hab hba
  pcases ZF.pairing[a, b] with ⟨p, pair⟩
  phave ha : a ∈ p
  · papply pair[a]
    pleft
    prefl
  phave hb : b ∈ p
  · papply pair[b]
    pright
    prefl
  phave minimal : ∃ x, x ∈ p ∧ ∀ y, y ∈ x → y ∉ p
  · papply ZF.foundation[p]
    pexists a
    pexact ha
  pcases minimal with ⟨x, hx, disjoint⟩
  phave cases : x = a ∨ x = b
  · papply pair[x]
    pexact hx
  pcases cases with eq | eq
  · papply disjoint[b]
    · psubst eq
      pexact hba
    · pexact hb
  · papply disjoint[a]
    · psubst eq
      pexact hab
    · pexact ha

fol_theorem not_mem_self : ZF ⊢ ∀ a, a ∉ a := by
  pintro a ha
  papply mem_asymm[a, a]
  · pexact ha
  · pexact ha

fol_theorem successor_unique : ZF ⊢ ∀ a b c, (successor a b) → (successor a c) → b = c := by
  pintro a b c hb hc
  papply ZF.extensionality[b, c]
  pintro x
  pconstructor
  · pintro hx
    papply hc[x]
    papply hb[x]
    pexact hx
  · pintro hx
    papply hb[x]
    papply hc[x]
    pexact hx

fol_theorem successor_inj : ZF ⊢ ∀ a b d, (successor a d) → (successor b d) → a = b := by
  pintro a b d ha hb
  phave leftCases : a ∈ b ∨ a = b
  · papply hb[a]
    papply successor_mem_self[a, d]
    pexact ha
  pcases leftCases with hab | eq
  · phave rightCases : b ∈ a ∨ b = a
    · papply ha[b]
      papply successor_mem_self[b, d]
      pexact hb
    pcases rightCases with hba | eq
    · pexfalso
      papply mem_asymm[a, b]
      · pexact hab
      · pexact hba
    · psymm
      pexact eq
  · pexact eq

/-! ## Ordinal bounds -/

fol_theorem ordinal_sUnion : ZF ⊢ ∀ s d, (∀ t, t ∈ s → (ordinal t)) →
    (sUnion s d) → (ordinal d) := by
  pintro s d ord union
  pconstructor
  · pintro x y hx hy
    phave whereX : ∃ t, t ∈ s ∧ x ∈ t
    · papply union[x]
      pexact hx
    pcases whereX with ⟨t, ht, hxt⟩
    papply union[y]
    pexists t
    pconstructor
    · pexact ht
    · phave ot : (ordinal t)
      · papply ord[t]
        pexact ht
      pcases ot with ⟨trans, _⟩
      papply trans[x, y]
      · pexact hxt
      · pexact hy
  · pintro x hx
    phave whereX : ∃ t, t ∈ s ∧ x ∈ t
    · papply union[x]
      pexact hx
    pcases whereX with ⟨t, ht, hxt⟩
    phave ot : (ordinal t)
    · papply ord[t]
      pexact ht
    pcases ot with ⟨_, members⟩
    papply members[x]
    pexact hxt

fol_theorem ordinals_common_bound : ZF ⊢ ∀ a b, (ordinal a) → (ordinal b) →
    ∃ d, (ordinal d) ∧ a ∈ d ∧ b ∈ d := by
  pintro a b oa ob
  pcases successor_exists[a] with ⟨f, sf⟩
  pcases successor_exists[b] with ⟨g, sg⟩
  pcases ZF.pairing[f, g] with ⟨s, pair⟩
  pcases ZF.unionSet[s] with ⟨d, union⟩
  pexists d
  pconstructor
  · papply ordinal_sUnion[s, d]
    · pintro t ht
      phave cases : t = f ∨ t = g
      · papply pair[t]
        pexact ht
      pcases cases with eq | eq
      · psubst eq
        papply ordinal_successor[a, f]
        · pexact oa
        · pexact sf
      · psubst eq
        papply ordinal_successor[b, g]
        · pexact ob
        · pexact sg
    · pexact union
  · pconstructor
    · papply union[a]
      pexists f
      pconstructor
      · papply pair[f]
        pleft
        prefl
      · papply successor_mem_self[a, f]
        pexact sf
    · papply union[b]
      pexists g
      pconstructor
      · papply pair[g]
        pright
        prefl
      · papply successor_mem_self[b, g]
        pexact sg

end ZF

end FOL

/-!
## Membership induction in ZF
`ZF.mem_induction_on` derives induction on the members of a set from separation and foundation.
An ordinal contains every predecessor of each of its members. Thus membership induction on
the ordinal gives `ZF.ordinal_induction`, with an induction hypothesis for every earlier index.
-/

namespace FOL

/-! ## Membership induction on a set -/

/-- To prove a property of every element of `d`, prove it for each element `x` assuming it
holds for every member of `x` that also belongs to `d`. -/
fol_theorem ZF.mem_induction_on (P : formula of 1) : ZF ⊢
    ∀ d, (∀ x, x ∈ d → (∀ y, y ∈ x → y ∈ d → P(y)) → P(x)) →
      ∀ x, x ∈ d → P(x) := by
  pintro d step x hxd
  pcontradiction
  pintro notPx
  phave separated : ∃ s, ∀ u, u ∈ s ↔ u ∈ d ∧ ¬ P(u)
  · papply (ZF.separate (fun a u => ¬ P(u)))[d]
  · pcases separated with ⟨s, hs⟩
    phave inhabited : ∃ u, u ∈ s
    · pexists x
      papply hs[x]
      pconstructor
      · pexact hxd
      · pexact notPx
    · phave minimal : ∃ u, u ∈ s ∧ ∀ y, y ∈ u → y ∉ s
      · papply ZF.foundation[s]
        pexact inhabited
      · pcases minimal with ⟨u, hus, hu⟩
        phave counterexample : u ∈ d ∧ ¬ P(u)
        · papply hs[u]
          pexact hus
        · pcases counterexample with ⟨hud, notPu⟩
          papply notPu
          papply step[u]
          · pexact hud
          · pintro y hyu hyd
            pcontradiction
            pintro notPy
            papply hu[y]
            · pexact hyu
            · papply hs[y]
              pconstructor
              · pexact hyd
              · pexact notPy

/-! ## Induction below an ordinal -/

namespace ZF

open SetTheory

fol_theorem mem_of_mem_of_ordinal : ZF ⊢ ∀ d i j, (ordinal d) → i ∈ d → j ∈ i → j ∈ d := by
  pintro d i j hd hi hj
  pcases hd with ⟨trans, _⟩
  papply trans[i, j]
  · pexact hi
  · pexact hj

fol_theorem ordinal_of_mem : ZF ⊢ ∀ d i, (ordinal d) → i ∈ d → (ordinal i) := by
  pintro d i hd hi
  pcases hd with ⟨trans, members⟩
  pconstructor
  · papply members[i]
    pexact hi
  · pintro j hj
    papply members[j]
    papply trans[i, j]
    · pexact hi
    · pexact hj

/-- A property follows throughout d if it follows at each member of d from all earlier cases. -/
fol_theorem ordinal_induction (P : formula of 1) : ZF ⊢ ∀ d, (ordinal d) →
    (∀ i, i ∈ d → (∀ j, j ∈ i → P(j)) → P(i)) → ∀ i, i ∈ d → P(i) := by
  pintro d hd step
  papply (mem_induction_on (fun i => P(i)))[d]
  pintro i hi previous
  papply step[i]
  · pexact hi
  · pintro j hj
    papply previous[j]
    · pexact hj
    · papply mem_of_mem_of_ordinal[d, i, j]
      · pexact hd
      · pexact hi
      · pexact hj

end ZF

end FOL

/-!
## Induction over ordinals and finite ordinals
- `ZF.ordinal_induction_cases` gives transfinite induction with separate hypotheses for
  zero, successors, and nonzero limits.
- `ZF.finiteOrdinal_induction` gives natural number induction for a formula of set theory.
- `ZF.zero_mem_finite_successor` and `ZF.successor_mem_finite_successor` give indices
  in the successor of a finite ordinal.
-/

namespace FOL

namespace ZF

open SetTheory

/-! ## Transfinite induction by cases -/

fol_theorem ordinal_induction_cases (P : formula of 1) : ZF ⊢
    (∀ e, (empty e) → P(e)) →
    (∀ j i, (ordinal j) → (successor j i) → P(j) → P(i)) →
    (∀ i, (limitOrdinal i) → (∀ j, j ∈ i → P(j)) → P(i)) → ∀ i, (ordinal i) → P(i) := by
  pintro zero next limit alpha oa
  pcases successor_exists[alpha] with ⟨d, succ⟩
  phave od : (ordinal d)
  · papply ordinal_successor[alpha, d]
    · pexact oa
    · pexact succ
  phave through : ∀ i, i ∈ d → P(i)
  · papply (ordinal_induction (fun i => P(i)))[d]
    · pexact od
    · pintro i hi before
      phave oi : (ordinal i)
      · papply ordinal_of_mem[d, i]
        · pexact od
        · pexact hi
      pcontradiction
      pintro denied
      phave inhabited : ∃ j, j ∈ i
      · pcontradiction
        pintro none
        papply denied
        papply zero[i]
        pintro j hj
        papply none
        pexists j
        pexact hj
      phave noPred : ¬ ∃ j, (successor j i)
      · pintro pred
        pcases pred with ⟨j, step⟩
        phave hj : j ∈ i
        · papply successor_mem_self[j, i]
          pexact step
        papply denied
        papply next[j, i]
        · papply ordinal_of_mem[i, j]
          · pexact oi
          · pexact hj
        · pexact step
        · papply before[j]
          pexact hj
      papply denied
      papply limit[i]
      · pconstructor
        · pexact oi
        · pconstructor
          · pexact inhabited
          · pexact noPred
      · pexact before
  papply through[alpha]
  papply successor_mem_self[alpha, d]
  pexact succ

/-! ## Induction on finite ordinals -/

fol_theorem finiteOrdinal_of_mem : ZF ⊢
    ∀ n i, (finiteOrdinal n) → i ∈ n → (finiteOrdinal i) := by
  pintro n i hn hi
  pcases hn with ⟨ord, finite⟩
  pconstructor
  · papply ordinal_of_mem[n, i]
    · pexact ord
    · pexact hi
  · pintro k hk
    papply finite[k]
    pleft
    pcases hk with old | eq
    · papply mem_of_mem_of_ordinal[n, i, k]
      · pexact ord
      · pexact hi
      · pexact old
    · psubst eq
      pexact hi

fol_theorem finiteOrdinal_induction (P : formula of 1) : ZF ⊢
    (∀ z, (empty z) → P(z)) →
    (∀ j k, (finiteOrdinal j) → (successor j k) → P(j) → P(k)) →
    ∀ n, (finiteOrdinal n) → P(n) := by
  pintro base step n hn
  phave along : ∀ k, (ordinal k) → (finiteOrdinal k) → P(k)
  · papply (ordinal_induction_cases (fun k => (finiteOrdinal k) → P(k)))
    · pintro z hz unused
      papply base[z]
      pexact hz
    · pintro j k oj succ previous finite
      phave fj : (finiteOrdinal j)
      · papply finiteOrdinal_of_mem[k, j]
        · pexact finite
        · papply successor_mem_self[j, k]
          pexact succ
      papply step[j, k]
      · pexact fj
      · pexact succ
      · papply previous
        pexact fj
    · pintro k limit previous finite
      pcases limit with ⟨_, inhabited, noPred⟩
      pcases finite with ⟨_, cases⟩
      phave alternatives : (empty k) ∨ ∃ j, (successor j k)
      · papply cases[k]
        pright
        prefl
      pexfalso
      pcases alternatives with empty | pred
      · pcases inhabited with ⟨t, ht⟩
        papply empty[t]
        pexact ht
      · papply noPred
        pexact pred
  papply along[n]
  · pcases hn with ⟨ord, _⟩
    pexact ord
  · pexact hn

/-! ## Members of a finite successor -/

fol_theorem zero_mem_finite_successor : ZF ⊢ ∀ m n z, (finiteOrdinal m) →
    (successor m n) → (empty z) → z ∈ n := by
  pintro m n z finite succ empty
  phave below : ∀ k, (finiteOrdinal k) → z ∈ k ∨ z = k
  · papply (finiteOrdinal_induction (fun k => z ∈ k ∨ z = k))
    · pintro k hk
      pright
      papply ZF.extensionality[z, k]
      pintro v
      pconstructor
      · pintro hv
        pexfalso
        papply empty[v]
        pexact hv
      · pintro hv
        pexfalso
        papply hk[v]
        pexact hv
    · pintro j k finiteJ next old
      pleft
      papply next[z]
      pexact old
  papply succ[z]
  papply below[m]
  pexact finite

fol_theorem successor_mem_finite_successor : ZF ⊢ ∀ m n j k, (finiteOrdinal m) →
    (successor m n) → j ∈ m → (successor j k) → k ∈ n := by
  pintro m n j k finite succ hj next
  phave below : ∀ d, (finiteOrdinal d) → j ∈ d → k ∈ d ∨ k = d
  · papply (finiteOrdinal_induction (fun d => j ∈ d → k ∈ d ∨ k = d))
    · pintro z empty h
      pexfalso
      papply empty[j]
      pexact h
    · pintro i d finiteI step ih h
      phave cases : j ∈ i ∨ j = i
      · papply step[j]
        pexact h
      pcases cases with old | eq
      · pleft
        papply step[k]
        papply ih
        pexact old
      · pright
        papply successor_unique[j, k, d]
        · pexact next
        · psubst eq
          pexact step
  papply succ[k]
  papply below[m]
  · pexact finite
  · pexact hj

end ZF

end FOL

/-! ## Ordinal comparison and least ordinals -/

namespace FOL

namespace ZF

open SetTheory

/-- Two ordinals are equal or one is a member of the other. -/
fol_theorem ordinal_trichotomy : ZF ⊢ ∀ a b, (ordinal a) → (ordinal b) →
    a ∈ b ∨ a = b ∨ b ∈ a := by
  pintro a b oa ob
  phave bound : ∃ d, (ordinal d) ∧ a ∈ d ∧ b ∈ d
  · papply ordinals_common_bound[a, b]
    · pexact oa
    · pexact ob
  pcases bound with ⟨d, od, ha, hb⟩
  phave compare : ∀ i, i ∈ d → ∀ j, j ∈ d → i ∈ j ∨ i = j ∨ j ∈ i
  · papply (ordinal_induction
      (fun i => ∀ j, j ∈ d → i ∈ j ∨ i = j ∨ j ∈ i))[d]
    · pexact od
    · pintro i hi beforeI
      papply (ordinal_induction (fun j => i ∈ j ∨ i = j ∨ j ∈ i))[d]
      · pexact od
      · pintro j hj beforeJ
        phave oi : (ordinal i)
        · papply ordinal_of_mem[d, i]
          · pexact od
          · pexact hi
        phave oj : (ordinal j)
        · papply ordinal_of_mem[d, j]
          · pexact od
          · pexact hj
        pcontradiction
        pintro denied
        papply denied
        pright
        pleft
        papply ZF.extensionality[i, j]
        pintro x
        pconstructor
        · pintro hx
          phave compareX : ∀ k, k ∈ d → x ∈ k ∨ x = k ∨ k ∈ x
          · papply beforeI[x]
            pexact hx
          phave cases : x ∈ j ∨ x = j ∨ j ∈ x
          · papply compareX[j]
            pexact hj
          pcases cases with hxj | rest
          · pexact hxj
          · pexfalso
            papply denied
            pright
            pright
            pcases rest with eq | hjx
            · phave eq' : j = x
              · psymm
                pexact eq
              psubst eq'
              pexact hx
            · papply mem_of_mem_of_ordinal[i, x, j]
              · pexact oi
              · pexact hx
              · pexact hjx
        · pintro hx
          phave cases : i ∈ x ∨ i = x ∨ x ∈ i
          · papply beforeJ[x]
            pexact hx
          pcases cases with hix | rest
          · pexfalso
            papply denied
            pleft
            papply mem_of_mem_of_ordinal[j, x, i]
            · pexact oj
            · pexact hx
            · pexact hix
          · pcases rest with eq | hxi
            · pexfalso
              papply denied
              pleft
              psubst eq
              pexact hx
            · pexact hxi
  phave compareA : ∀ j, j ∈ d → a ∈ j ∨ a = j ∨ j ∈ a
  · papply compare[a]
    pexact ha
  papply compareA[b]
  pexact hb

fol_theorem ordinal_eq_or_mem_of_subset : ZF ⊢ ∀ w d, (ordinal w) → (ordinal d) →
    (subset w d) → w = d ∨ w ∈ d := by
  pintro w d ow od sub
  phave cases : w ∈ d ∨ w = d ∨ d ∈ w
  · papply ordinal_trichotomy[w, d]
    · pexact ow
    · pexact od
  pcases cases with mem | rest
  · pright
    pexact mem
  · pcases rest with eq | mem
    · pleft
      pexact eq
    · pexfalso
      papply not_mem_self[d]
      papply sub[d]
      pexact mem

fol_theorem leastOrdinal_unique (P : formula of 1) : ZF ⊢ ∀ i j,
    (leastOrdinal P)(i) → (leastOrdinal P)(j) → i = j := by
  pintro i j leftMin rightMin
  pcases leftMin with ⟨oi, pi, beforeI⟩
  pcases rightMin with ⟨oj, pj, beforeJ⟩
  phave compare : i ∈ j ∨ i = j ∨ j ∈ i
  · papply ordinal_trichotomy[i, j]
    · pexact oi
    · pexact oj
  pcases compare with lt | eq | gt
  · pexfalso
    papply beforeJ[i]
    · pexact lt
    · pexact pi
  · pexact eq
  · pexfalso
    papply beforeI[j]
    · pexact gt
    · pexact pj

/-- An inhabited class of ordinals defined by Q has a least member. Separation below the
successor of one witness gives a set to which Foundation applies. -/
fol_theorem exists_least_ordinal (Q : formula of 1) : ZF ⊢
    (∃ k, (ordinal k) ∧ Q(k)) →
    ∃ i, (ordinal i) ∧ Q(i) ∧ ∀ j, j ∈ i → ¬ Q(j) := by
  pintro existsK
  pcases existsK with ⟨k, ok, hk⟩
  pcases successor_exists[k] with ⟨d, hd⟩
  phave od : (ordinal d)
  · papply ordinal_successor[k, d]
    · pexact ok
    · pexact hd
  phave domain : ∃ s, ∀ i, i ∈ s ↔ i ∈ d ∧ Q(i)
  · papply (separate (fun domain i => Q(i)))[d]
  pcases domain with ⟨s, hs⟩
  phave inhabited : ∃ i, i ∈ s
  · pexists k
    papply hs[k]
    pconstructor
    · papply successor_mem_self[k, d]
      pexact hd
    · pexact hk
  phave minimal : ∃ i, i ∈ s ∧ ∀ j, j ∈ i → j ∉ s
  · papply ZF.foundation[s]
    pexact inhabited
  pcases minimal with ⟨i, hi, earlier⟩
  phave inDomain : i ∈ d ∧ Q(i)
  · papply hs[i]
    pexact hi
  pcases inDomain with ⟨hid, qi⟩
  pexists i
  pconstructor
  · papply ordinal_of_mem[d, i]
    · pexact od
    · pexact hid
  pconstructor
  · pexact qi
  · pintro j hji qj
    papply earlier[j]
    · pexact hji
    · papply hs[j]
      pconstructor
      · papply mem_of_mem_of_ordinal[d, i, j]
        · pexact od
        · pexact hid
        · pexact hji
      · pexact qj

/-- For each parameter admitting an ordinal witness, some witness lies below one common bound. -/
fol_theorem exists_ordinal_bounding_witnesses (P : formula of 2) : ZF ⊢ ∀ a,
    ∃ d, (ordinal d) ∧ ∀ x, x ∈ a → (∃ i, (ordinal i) ∧ P(x, i)) →
      ∃ i, i ∈ d ∧ P(x, i) := by
  pintro a
  pcases (separate (fun s x => ∃ i, (ordinal i) ∧ P(x, i)))[a] with ⟨s, domain⟩
  phave image : ∃ r, ∀ i, i ∈ r ↔ ∃ x, x ∈ s ∧ (leastOrdinal (fun j => P(x, j)))(i)
  · papply (ZF.replacement (fun t x i => (leastOrdinal (fun j => P(x, j)))(i)))[s]
    pintro x hx
    phave occurs : x ∈ a ∧ ∃ i, (ordinal i) ∧ P(x, i)
    · papply domain[x]
      pexact hx
    pcases occurs with ⟨_, witness⟩
    phave first : ∃ i, (leastOrdinal (fun j => P(x, j)))(i)
    · papply (exists_least_ordinal (fun j => P(x, j)))
      pexact witness
    pcases first with ⟨i, hi⟩
    pexists i
    pconstructor
    · pexact hi
    · pintro j hj
      papply (leastOrdinal_unique (fun k => P(x, k)))[j, i]
      · pexact hj
      · pexact hi
  pcases image with ⟨r, hr⟩
  pcases ZF.unionSet[r] with ⟨u, union⟩
  phave ou : (ordinal u)
  · papply ordinal_sUnion[r, u]
    · pintro i hi
      phave preimage : ∃ x, x ∈ s ∧ (leastOrdinal (fun j => P(x, j)))(i)
      · papply hr[i]
        pexact hi
      pcases preimage with ⟨x, _, oi, _⟩
      pexact oi
    · pexact union
  pcases successor_exists[u] with ⟨d, next⟩
  pexists d
  pconstructor
  · papply ordinal_successor[u, d]
    · pexact ou
    · pexact next
  · pintro x hx witness
    phave first : ∃ i, (leastOrdinal (fun j => P(x, j)))(i)
    · papply (exists_least_ordinal (fun j => P(x, j)))
      pexact witness
    pcases first with ⟨i, least⟩
    phave hi : i ∈ r
    · papply hr[i]
      pexists x
      pconstructor
      · papply domain[x]
        pconstructor
        · pexact hx
        · pexact witness
      · pexact least
    pcases least with ⟨oi, found, _⟩
    phave bound : i = u ∨ i ∈ u
    · papply ordinal_eq_or_mem_of_subset[i, u]
      · pexact oi
      · pexact ou
      · pintro j hj
        papply union[j]
        pexists i
        pconstructor
        · pexact hi
        · pexact hj
    pexists i
    pconstructor
    · papply next[i]
      pcases bound with eq | mem
      · pright
        pexact eq
      · pleft
        pexact mem
    · pexact found

/-- A nonempty set of ordinals with no largest member is cofinal in its union. -/
fol_theorem exists_limitOrdinal_cofinal : ZF ⊢ ∀ r, (∃ i, i ∈ r) →
    (∀ i, i ∈ r → (ordinal i)) → (∀ i, i ∈ r → ∃ j, j ∈ r ∧ i ∈ j) →
    ∃ d, (limitOrdinal d) ∧ (∀ i, i ∈ r → i ∈ d) ∧
      ∀ k, k ∈ d → ∃ i, i ∈ r ∧ k ∈ i := by
  pintro r inhabited ordinals larger
  pcases ZF.unionSet[r] with ⟨d, union⟩
  phave below : ∀ i, i ∈ r → i ∈ d
  · pintro i hi
    papply union[i]
    papply larger[i]
    pexact hi
  pexists d
  pconstructor
  · pconstructor
    · papply ordinal_sUnion[r, d]
      · pexact ordinals
      · pexact union
    · pconstructor
      · pcases inhabited with ⟨i, hi⟩
        pexists i
        papply below[i]
        pexact hi
      · pintro last
        pcases last with ⟨k, succ⟩
        phave hk : k ∈ d
        · papply successor_mem_self[k, d]
          pexact succ
        phave witness : ∃ i, i ∈ r ∧ k ∈ i
        · papply union[k]
          pexact hk
        pcases witness with ⟨i, hi, hki⟩
        phave cases : i ∈ k ∨ i = k
        · papply succ[i]
          papply below[i]
          pexact hi
        pcases cases with hik | eq
        · papply not_mem_self[i]
          papply mem_of_mem_of_ordinal[i, k, i]
          · papply ordinals[i]
            pexact hi
          · pexact hki
          · pexact hik
        · phave different : k ∉ i
          · psubst eq
            pexact not_mem_self[k]
          papply different
          pexact hki
  pconstructor
  · pexact below
  · pintro k hk
    papply union[k]
    pexact hk

fol_theorem successor_mem_of_mem_limitOrdinal : ZF ⊢ ∀ d i j, (limitOrdinal d) →
    i ∈ d → (successor i j) → j ∈ d := by
  pintro d i j limit hi succ
  pcases limit with ⟨od, _, noPredecessor⟩
  phave oj : (ordinal j)
  · papply ordinal_successor[i, j]
    · papply ordinal_of_mem[d, i]
      · pexact od
      · pexact hi
    · pexact succ
  phave compare : j ∈ d ∨ j = d ∨ d ∈ j
  · papply ordinal_trichotomy[j, d]
    · pexact oj
    · pexact od
  pcases compare with hj | eq | hdj
  · pexact hj
  · pexfalso
    papply noPredecessor
    pexists i
    phave reverse : d = j
    · psymm
      pexact eq
    psubst reverse
    pexact succ
  · phave cases : d ∈ i ∨ d = i
    · papply succ[d]
      pexact hdj
    pcases cases with hdi | eq
    · pexfalso
      papply mem_asymm[i, d]
      · pexact hi
      · pexact hdi
    · pexfalso
      phave absent : i ∉ d
      · psubst eq
        papply not_mem_self[i]
      papply absent
      pexact hi

end ZF

end FOL

/-! ## The first infinite ordinal -/

namespace FOL

namespace ZF

open SetTheory

fol_theorem mem_of_finiteOrdinal_of_inductiveSet : ZF ⊢ ∀ a, (inductiveSet a) →
    ∀ n, (finiteOrdinal n) → n ∈ a := by
  pintro a ha
  pcases ha with ⟨zero, next⟩
  pcases zero with ⟨e, he, empty⟩
  papply (finiteOrdinal_induction (fun n => n ∈ a))
  · pintro z hz
    phave eq : z = e
    · papply ZF.extensionality[z, e]
      pintro x
      pconstructor
      · pintro hx
        pexfalso
        papply hz[x]
        pexact hx
      · pintro hx
        pexfalso
        papply empty[x]
        pexact hx
    psubst eq
    pexact he
  · pintro j k finiteJ step hj
    phave nextExists : ∃ s, s ∈ a ∧ (successor j s)
    · papply next[j]
      pexact hj
    pcases nextExists with ⟨s, hs, stepS⟩
    phave eq : k = s
    · papply successor_unique[j, k, s]
      · pexact step
      · pexact stepS
    psubst eq
    pexact hs

fol_theorem inductiveSet_of_mem_iff_finiteOrdinal : ZF ⊢ ∀ w,
    (∀ n, n ∈ w ↔ (finiteOrdinal n)) → (inductiveSet w) := by
  pintro w finite
  pconstructor
  · pcases ZF.emptySet with ⟨e, empty⟩
    pexists e
    pconstructor
    · papply finite[e]
      papply finiteOrdinal_empty[e]
      pexact empty
    · pexact empty
  · pintro n hn
    pcases successor_exists[n] with ⟨m, succ⟩
    pexists m
    pconstructor
    · papply finite[m]
      papply finiteOrdinal_successor[n, m]
      · papply finite[n]
        pexact hn
      · pexact succ
    · pexact succ

/-- The finite ordinals form a nonzero limit ordinal. -/
fol_theorem exists_omega_limit : ZF ⊢
    ∃ w, (limitOrdinal w) ∧ ∀ n, n ∈ w ↔ (finiteOrdinal n) := by
  pcases ZF.infinity with ⟨a, ha⟩
  phave finiteInA : ∀ n, (finiteOrdinal n) → n ∈ a
  · papply mem_of_finiteOrdinal_of_inductiveSet[a]
    pexact ha
  pcases ha with ⟨zero, _⟩
  pcases zero with ⟨e, _, empty⟩
  pcases (ZF.separate (fun a n => (finiteOrdinal n)))[a] with ⟨w, hw⟩
  phave mem_iff : ∀ n, n ∈ w ↔ (finiteOrdinal n)
  · pintro n
    pconstructor
    · pintro hn
      phave both : n ∈ a ∧ (finiteOrdinal n)
      · papply hw[n]
        pexact hn
      pcases both with ⟨_, finite⟩
      pexact finite
    · pintro finite
      papply hw[n]
      pconstructor
      · papply finiteInA[n]
        pexact finite
      · pexact finite
  pexists w
  pconstructor
  · pconstructor
    · pconstructor
      · pintro n m hn hm
        papply mem_iff[m]
        papply finiteOrdinal_of_mem[n, m]
        · papply mem_iff[n]
          pexact hn
        · pexact hm
      · pintro n hn
        phave finite : (finiteOrdinal n)
        · papply mem_iff[n]
          pexact hn
        pcases finite with ⟨ord, _⟩
        pcases ord with ⟨trans, _⟩
        pexact trans
    · pconstructor
      · pexists e
        papply mem_iff[e]
        papply finiteOrdinal_empty[e]
        pexact empty
      · pintro pred
        pcases pred with ⟨j, step⟩
        papply not_mem_self[w]
        papply mem_iff[w]
        papply finiteOrdinal_successor[j, w]
        · papply mem_iff[j]
          papply successor_mem_self[j, w]
          pexact step
        · pexact step
  · pexact mem_iff

fol_theorem exists_omega : ZF ⊢ ∃ w, omega(w) := by
  pcases exists_omega_limit with ⟨w, _, hw⟩
  pexists w
  pexact hw

fol_theorem omega_unique : ZF ⊢ ∀ w v, omega(w) → omega(v) → w = v := by
  pintro w v hw hv
  papply ZF.extensionality[w, v]
  pintro n
  pconstructor
  · pintro hn
    papply hv[n]
    papply hw[n]
    pexact hn
  · pintro hn
    papply hw[n]
    papply hv[n]
    pexact hn

fol_theorem limitOrdinal_omega : ZF ⊢ ∀ w, omega(w) → (limitOrdinal w) := by
  pintro w hw
  pcases exists_omega_limit with ⟨v, limit, hv⟩
  phave eq : w = v
  · papply omega_unique[w, v]
    · pexact hw
    · pexact hv
  psubst eq
  pexact limit

fol_theorem ordinal_omega : ZF ⊢ ∀ w, omega(w) → (ordinal w) := by
  pintro w hw
  phave limit : (limitOrdinal w)
  · papply limitOrdinal_omega[w]
    pexact hw
  pcases limit with ⟨ord, _⟩
  pexact ord

end ZF

end FOL

end
