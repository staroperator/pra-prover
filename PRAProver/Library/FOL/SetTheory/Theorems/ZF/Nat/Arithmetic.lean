module

public import PRAProver.Library.FOL.SetTheory.Defs.Nat.Arithmetic
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Function

/-!
# Arithmetic of finite ordinals

- `ZF.exists_finiteRecursion` constructs the graph of a finite recursion.
- `ZF.exists_natPair` and `ZF.natPair_unique` give each pair of indices a unique code.
- `ZF.natPair_arguments_mem_or_eq` bounds the two indices by their code.
-/

pra

namespace FOL

namespace ZF

open SetTheory

fol_theorem natZero_unique : ZF ⊢ ∀ z w, natZero z → natZero w → z = w := by
  pintro z w hz hw
  papply ZF.extensionality(z, w)
  pintro x
  pconstructor
  · pintro h
    pexact false_elim[hz(x)[h]]
  · pintro h
    pexact false_elim[hw(x)[h]]

/-- Histories that start at the same value and follow a deterministic step agree at the end. -/
fol_theorem finiteRecursion_unique_of_base_eq (step : formula of 3) : ZF ⊢
    ∀ b a n y z, (∀ i u v w, step(i, u, v) → step(i, u, w) → v = w) → b = a →
    finiteRecursion (fun i u v => step(i, u, v)) b n y →
    finiteRecursion (fun i u v => step(i, u, v)) a n z → y = z := by
  pintro b a n y z deterministic baseEq leftHistory rightHistory
  pcases leftHistory with ⟨finite, e, d, h, leftTrace, leftStep⟩
  pcases rightHistory with ⟨_, f, c, g, rightTrace, rightStep⟩
  pcases leftTrace with ⟨zeroE, nextD, leftGraph, _, leftBase, leftLast, _⟩
  pcases rightTrace with ⟨zeroF, nextC, rightGraph, fMem, rightBase, rightLast, _⟩
  phave domains : c = d := successor_unique(n, c, d)[nextC, nextD]
  pcases ordinal_successor(n, d)[and_left[finite], nextD] with ⟨trans, _⟩
  phave agreement : ∀ j, finiteOrdinal j →
      ∀ u v, j ∈ d → valueAt h j u → valueAt g j v → u = v
  · pintro j fj
    pinduction j using finiteOrdinal_induction
    · pintro j empty u v hj leftVal rightVal
      phave je : j = e := natZero_unique(j, e)[empty, zeroE]
      phave jf : j = f := natZero_unique(j, f)[empty, zeroF]
      prw [← je] at leftBase
      prw [← jf] at fMem
      prw [← jf] at rightBase
      phave ub : u = b := valueAt_unique(h, d, j, u, b)[leftGraph, hj, leftVal, leftBase]
      phave vb : v = a := valueAt_unique(g, c, j, v, a)[rightGraph, fMem, rightVal, rightBase]
      prw [ub, vb, baseEq]
    · pintro i j finiteI next agree u v hj leftVal rightVal
      phave hi : i ∈ d := trans(j, i)[hj, successor_mem_self(i, j)[next]]
      phave jc : j ∈ c
      · psubst domains
        pexact hj
      phave ic : i ∈ c
      · psubst domains
        pexact hi
      pcases and_right[leftGraph](i)[hi] with ⟨x, hx, _⟩
      pcases and_right[rightGraph](i)[ic] with ⟨w, hw, _⟩
      phave same : x = w := agree(x, w)[hi, hx, hw]
      prw [← same] at hw
      pexact deterministic(i, x, u, v)[leftStep(i, j, x, u)[hj, next, hx, leftVal],
          rightStep(i, j, x, v)[jc, next, hw, rightVal]]
    · pexact fj
  pexact agreement(n)[finite](y, z)[successor_mem_self(n, d)[nextD], leftLast, rightLast]

fol_theorem finiteRecursion_unique (step : formula of 3) : ZF ⊢
    ∀ b n y z, (∀ i u v w, step(i, u, v) → step(i, u, w) → v = w) →
    finiteRecursion (fun i u v => step(i, u, v)) b n y →
    finiteRecursion (fun i u v => step(i, u, v)) b n z → y = z := by
  pintro b n y z deterministic leftHistory rightHistory
  pexact (finiteRecursion_unique_of_base_eq
      (fun i u v => step(i, u, v)))(b, b, n, y, z)[deterministic, rfl, leftHistory, rightHistory]

fol_theorem finiteRecursion_zero (step : formula of 3) : ZF ⊢
    ∀ z b, empty z → finiteOrdinal b →
      finiteRecursion (fun i u v => step(i, u, v)) b z b := by
  pintro z b hz hb
  pcases successor_exists(z) with ⟨d, hd⟩
  pcases functionOn_successor_empty(z, d, b)[hz, hd] with ⟨h, hh, initial⟩
  phave zd : z ∈ d := successor_mem_self(z, d)[hd]
  phave finite : ∀ i u, i ∈ d → valueAt h i u → finiteOrdinal u
  · pintro i u hi hu
    phave eq : i = z := and_left[empty_successor_mem(z, d, i)[hz, hd], hi]
    prw [eq] at hu
    prw [valueAt_unique(h, d, z, u, b)[hh, zd, hu, initial]]
    pexact hb
  phave steps : ∀ i j u v, j ∈ d → successor i j → valueAt h i u → valueAt h j v →
      step(i, u, v)
  · pintro i j u v hj succ hu hv
    phave eq : j = z := and_left[empty_successor_mem(z, d, j)[hz, hd], hj]
    prw [eq] at succ
    pexact false_elim[empty_not_successor(z, i)[hz, succ]]
  pexact ⟨finiteOrdinal_empty(z)[hz], z, d, h, ⟨hz, hd, hh, zd, initial, initial, finite⟩,
      steps⟩

fol_theorem finiteRecursion_successor (step : formula of 3) : ZF ⊢
    ∀ b n d u v, finiteOrdinal n → successor n d → finiteOrdinal v →
      finiteRecursion (fun i u v => step(i, u, v)) b n u → step(n, u, v) →
      finiteRecursion (fun i u v => step(i, u, v)) b d v := by
  pintro b n d u v hn hd hv history next
  pcases history with ⟨_, z, s, h, ⟨hz, hs, hh, zd, initial, last, finite⟩, steps⟩
  phave eq : s = d := successor_unique(n, s, d)[hs, hd]
  prw [eq] at hh
  prw [eq] at zd
  prw [eq] at finite
  prw [eq] at steps
  pcases successor_exists(d) with ⟨f, hf⟩
  pcases functionOn_append(h, d, f, v)[hh, not_mem_self(d), hf] with ⟨k, hk, same, final⟩
  phave nd : n ∈ d := successor_mem_self(n, d)[hd]
  phave df : d ∈ f := successor_mem_self(d, f)[hf]
  phave od : ordinal d := ordinal_successor(n, d)[and_left[hn], hd]
  phave zf : z ∈ f := and_right[hf(z), or_left[zd]]
  phave extendedFinite : ∀ i a, i ∈ f → valueAt k i a → finiteOrdinal a
  · pintro i a hi ha
    pcases and_left[hf(i), hi] with old | new
    · pexact finite(i, a)[old, and_left[same(i, a)[old], ha]]
    · prw [new] at ha
      prw [valueAt_unique(k, f, d, a, v)[hk, df, ha, final]]
      pexact hv
  phave extendedSteps : ∀ i j a b', j ∈ f → successor i j → valueAt k i a →
      valueAt k j b' → step(i, a, b')
  · pintro i j a b' hj hs ha hb'
    pcases and_left[hf(j), hj] with old | new
    · phave hi : i ∈ d := mem_of_mem_of_ordinal(d, j, i)[od, old, successor_mem_self(i, j)[hs]]
      pexact steps(i, j, a, b')[old, hs, and_left[same(i, a)[hi], ha], and_left[same(j, b')[old],
          hb']]
    · prw [new] at hs
      prw [new] at hb'
      phave eq : i = n := successor_inj(i, n, d)[hs, hd]
      prw [eq] at ha
      phave useOld : a = u := valueAt_unique(h, d, n, a, u)[hh, nd, and_left[same(n, a)[nd], ha],
          last]
      phave useNew : b' = v := valueAt_unique(k, f, d, b', v)[hk, df, hb', final]
      prw [eq, useOld, useNew]
      pexact next
  pexact ⟨finiteOrdinal_successor(n, d)[hn, hd], z, f, k,
      ⟨hz, hf, hk, zf, and_right[same(z, b)[zd], initial], final, extendedFinite⟩, extendedSteps⟩

/-- Each finite index has a history when the starting value and every step are finite. -/
fol_theorem exists_finiteRecursion (step : formula of 3) : ZF ⊢
    ∀ b n, finiteOrdinal b → finiteOrdinal n →
      (∀ i u, finiteOrdinal i → finiteOrdinal u → ∃ v, finiteOrdinal v ∧ step(i, u, v)) →
      ∃ y, finiteOrdinal y ∧ finiteRecursion (fun i u v => step(i, u, v)) b n y := by
  pintro b n hb hn total
  pinduction n using finiteOrdinal_induction
  · pintro e empty
    pexact ⟨b, hb, (finiteRecursion_zero (fun i u v => step(i, u, v)))(e, b)[empty, hb]⟩
  · pintro i j hi hs ⟨u, hu, history⟩
    pcases total(i, u)[hi, hu] with ⟨v, hv, next⟩
    pexact ⟨v, hv, (finiteRecursion_successor (fun i u v => step(i, u, v)))(..)[hi, hs, hv,
        history, next]⟩
  · pexact hn

fol_theorem natAdd_unique : ZF ⊢ ∀ a b x y, natAdd a b x → natAdd a b y → x = y := by
  pintro a b x y hx hy
  phave deterministic : ∀ i u v w, successor u v → successor u w → v = w
  · pintro i u v w hv hw
    pexact successor_unique(u, v, w)[hv, hw]
  pexact (finiteRecursion_unique (fun i u v => (successor u v)))(a, b, x, y)[deterministic,
      hx, hy]

fol_theorem natMul_unique : ZF ⊢ ∀ a b x y, natMul a b x → natMul a b y → x = y := by
  pintro a b x y ⟨_, e, he, leftHistory⟩ ⟨_, f, hf, rightHistory⟩
  phave deterministic : ∀ i u v w, natAdd u a v → natAdd u a w → v = w
  · pintro i u v w hv hw
    pexact natAdd_unique(u, a, v, w)[hv, hw]
  pexact (finiteRecursion_unique_of_base_eq (fun i u v => (natAdd u a v)))(..)[deterministic,
      natZero_unique(e, f)[he, hf], leftHistory, rightHistory]

fol_theorem natTriangular_unique : ZF ⊢
    ∀ n x y, natTriangular n x → natTriangular n y → x = y := by
  pintro n x y ⟨e, he, leftHistory⟩ ⟨f, hf, rightHistory⟩
  papply (finiteRecursion_unique_of_base_eq
    (fun i u v => ∃ k, (successor i k) ∧ (natAdd u k v)))(e, f, n, x, y)
  · pintro i u v w ⟨j, hj, hv⟩ ⟨k, hk, hw⟩
    prw [← successor_unique(i, j, k)[hj, hk]] at hw
    pexact natAdd_unique(u, j, v, w)[hv, hw]
  · pexact natZero_unique(e, f)[he, hf]
  · pexact leftHistory
  · pexact rightHistory

fol_theorem natPair_unique : ZF ⊢
    ∀ i j x y, natPair i j x → natPair i j y → x = y := by
  pintro i j x y ⟨n, t, hn, ht, hx⟩ ⟨m, u, hm, hu, hy⟩
  phave sum : n = m := natAdd_unique(i, j, n, m)[hn, hm]
  prw [← sum] at hu
  phave triangle : t = u := natTriangular_unique(n, t, u)[ht, hu]
  prw [← triangle] at hy
  pexact natAdd_unique(t, i, x, y)[hx, hy]

fol_theorem exists_finiteOrdinal_successor : ZF ⊢
    ∀ n, finiteOrdinal n → ∃ k, finiteOrdinal k ∧ successor n k := by
  pintro n hn
  pcases successor_exists(n) with ⟨k, hk⟩
  pexact ⟨k, finiteOrdinal_successor(n, k)[hn, hk], hk⟩

fol_theorem exists_natAdd : ZF ⊢ ∀ a b, finiteOrdinal a → finiteOrdinal b →
    ∃ c, finiteOrdinal c ∧ natAdd a b c := by
  pintro a b ha hb
  papply (exists_finiteRecursion (fun i u v => (successor u v)))(a, b)[ha, hb]
  pintro i u hi hu
  pexact exists_finiteOrdinal_successor(u)[hu]

fol_theorem exists_natMul : ZF ⊢ ∀ a b, finiteOrdinal a → finiteOrdinal b →
    ∃ c, finiteOrdinal c ∧ natMul a b c := by
  pintro a b ha hb
  pcases ZF.emptySet with ⟨z, hz⟩
  phave history : ∃ c, finiteOrdinal c ∧
      finiteRecursion (fun i u v => (natAdd u a v)) z b c
  · papply (exists_finiteRecursion (fun i u v => (natAdd u a v)))(z, b)[
        finiteOrdinal_empty(z)[hz], hb]
    pintro i u hi hu
    pexact exists_natAdd(u, a)[hu, ha]
  pcases history with ⟨c, hc, code⟩
  pexact ⟨c, hc, ha, z, hz, code⟩

fol_theorem exists_natTriangular : ZF ⊢ ∀ n, finiteOrdinal n →
    ∃ t, finiteOrdinal t ∧ natTriangular n t := by
  pintro n hn
  pcases ZF.emptySet with ⟨z, hz⟩
  phave history : ∃ t, finiteOrdinal t ∧
      finiteRecursion (fun i u v => ∃ j, (successor i j) ∧ (natAdd u j v)) z n t
  · papply (exists_finiteRecursion
        (fun i u v => ∃ j, (successor i j) ∧ (natAdd u j v)))(z, n)[
        finiteOrdinal_empty(z)[hz], hn]
    pintro i u hi hu
    pcases exists_finiteOrdinal_successor(i)[hi] with ⟨j, hj, succ⟩
    pcases exists_natAdd(u, j)[hu, hj] with ⟨v, hv, add⟩
    pexact ⟨v, hv, j, succ, add⟩
  pcases history with ⟨t, ht, code⟩
  pexact ⟨t, ht, z, hz, code⟩

fol_theorem exists_natPair : ZF ⊢ ∀ i j, finiteOrdinal i → finiteOrdinal j →
    ∃ p, finiteOrdinal p ∧ natPair i j p := by
  pintro i j hi hj
  pcases exists_natAdd(i, j)[hi, hj] with ⟨n, hn, add⟩
  pcases exists_natTriangular(n)[hn] with ⟨t, ht, tri⟩
  pcases exists_natAdd(t, i)[ht, hi] with ⟨p, hp, last⟩
  pexact ⟨p, hp, n, t, add, tri, last⟩

fol_theorem finiteOrdinal_of_finiteHistory_result : ZF ⊢ ∀ z a n r d h,
    finiteHistory z a n r d h → finiteOrdinal r := by
  pintro z a n r d h ⟨_, next, _, _, _, result, finite⟩
  pexact finite(n, r)[successor_mem_self(n, d)[next], result]

fol_theorem finiteOrdinal_of_natAdd_result : ZF ⊢
    ∀ a b r, natAdd a b r → finiteOrdinal r := by
  pintro a b r ⟨_, z, d, h, trace, _⟩
  pexact finiteOrdinal_of_finiteHistory_result(z, a, b, r, d, h)[trace]

fol_theorem finiteOrdinal_of_natMul_result : ZF ⊢
    ∀ a b r, natMul a b r → finiteOrdinal r := by
  pintro a b r ⟨_, z, _, _, e, d, h, trace, _⟩
  pexact finiteOrdinal_of_finiteHistory_result(e, z, b, r, d, h)[trace]

fol_theorem finiteOrdinal_of_natAdd_left : ZF ⊢
    ∀ a b r, natAdd a b r → finiteOrdinal a := by
  pintro a b r ⟨_, z, d, h, ⟨_, _, _, hz, value, _, finite⟩, _⟩
  pexact finite(z, a)[hz, value]

/-- Adding a finite ordinal preserves or increases the starting value. If the number
of successor steps has a member, at least one step occurred. -/
fol_theorem natAdd_left_mem_or_eq : ZF ⊢ ∀ a b r, natAdd a b r →
    (a ∈ r ∨ a = r) ∧ ∀ k, k ∈ b → a ∈ r := by
  pintro a b r add
  phave fa : finiteOrdinal a := finiteOrdinal_of_natAdd_left(a, b, r)[add]
  phave monotone : ∀ j, finiteOrdinal j → ∃ u, finiteOrdinal u ∧ natAdd a j u ∧
      (a ∈ u ∨ a = u) ∧ ∀ k, k ∈ j → a ∈ u
  · pintro j fj
    pinduction j using finiteOrdinal_induction
    · pintro j empty
      phave vacuous : ∀ k, k ∈ j → a ∈ a
      · pintro k hk
        pexact false_elim[empty(k)[hk]]
      pexact ⟨a, fa, (finiteRecursion_zero (fun i u v => (successor u v)))(j, a)[empty, fa],
          or_right[rfl], vacuous⟩
    · pintro i j fi next ⟨u, fu, addU, before, _⟩
      pcases exists_finiteOrdinal_successor(u)[fu] with ⟨v, fv, step⟩
      phave av : a ∈ v := and_right[step(a), before]
      phave below : ∀ k, k ∈ j → a ∈ v
      · pintro k hk
        pexact av
      pexact ⟨v, fv, (finiteRecursion_successor (fun i u v => (successor u v)))(..)[fi, next,
          fv, addU, step], or_left[av], below⟩
    · pexact fj
  pcases monotone(b)[and_left[add]] with ⟨u, _, addU, before, strict⟩
  psubst natAdd_unique(a, b, r, u)[add, addU]
  pexact ⟨before, strict⟩

fol_theorem mem_or_eq_trans_of_ordinal : ZF ⊢ ∀ a b c, ordinal c →
    a ∈ b ∨ a = b → b ∈ c ∨ b = c → a ∈ c ∨ a = c := by
  pintro a b c ord ab bc
  pcases bc with bMem | eqBC
  · pcases ab with aMem | eqAB
    · pexact or_left[mem_of_mem_of_ordinal(c, b, a)[ord, bMem, aMem]]
    · prw [eqAB]
      pexact or_left[bMem]
  · prw [eqBC] at ab
    pexact ab

fol_theorem successor_mem_or_eq_of_mem : ZF ⊢ ∀ a b c, ordinal b →
    successor a c → a ∈ b → c ∈ b ∨ c = b := by
  pintro a b c ob next member
  phave oc : ordinal c := ordinal_successor(a, c)[ordinal_of_mem(b, a)[ob, member], next]
  phave sub : subset c b
  · pintro y hy
    pcases and_left[next(y), hy] with old | same
    · pexact mem_of_mem_of_ordinal(b, a, y)[ob, member, old]
    · psubst same
      pexact member
  pcases ordinal_eq_or_mem_of_subset(c, b)[oc, ob, sub] with same | mem
  · pexact or_right[same]
  · pexact or_left[mem]

fol_theorem successor_mem_or_eq_of_mem_or_eq : ZF ⊢ ∀ a b c d, ordinal b →
    successor a c → successor b d → a ∈ b ∨ a = b → c ∈ d ∨ c = d := by
  pintro a b c d ob nextC nextD (member | same)
  · phave earlier : c ∈ b ∨ c = b := successor_mem_or_eq_of_mem(a, b, c)[ob, nextC, member]
    pexact or_left[and_right[nextD(c), earlier]]
  · prw [same] at nextC
    pexact or_right[successor_unique(b, c, d)[nextC, nextD]]

fol_theorem natAdd_right_mem_or_eq : ZF ⊢ ∀ a b r, natAdd a b r →
    b ∈ r ∨ b = r := by
  pintro a b r add
  phave fa : finiteOrdinal a := finiteOrdinal_of_natAdd_left(a, b, r)[add]
  phave bounds : ∀ j, finiteOrdinal j → ∃ u, finiteOrdinal u ∧ natAdd a j u ∧
      (j ∈ u ∨ j = u)
  · pintro j fj
    pinduction j using finiteOrdinal_induction
    · pintro j empty
      phave sub : subset j a
      · pintro y hy
        pexact false_elim[empty(y)[hy]]
      phave zeroAdd := (finiteRecursion_zero (fun i u v => (successor u v)))(j, a)[empty, fa]
      pcases ordinal_eq_or_mem_of_subset(j, a)[ordinal_empty(j)[empty], and_left[fa], sub] with
          same | member
      · pexact ⟨a, fa, zeroAdd, or_right[same]⟩
      · pexact ⟨a, fa, zeroAdd, or_left[member]⟩
    · pintro i j fi next ⟨u, fu, addU, before⟩
      pcases exists_finiteOrdinal_successor(u)[fu] with ⟨v, fv, step⟩
      pexact ⟨v, fv,
          (finiteRecursion_successor (fun i u v => (successor u v)))(..)[fi, next, fv, addU, step],
          successor_mem_or_eq_of_mem_or_eq(i, u, j, v)[and_left[fu], next, step, before]⟩
    · pexact fj
  pcases bounds(b)[and_left[add]] with ⟨u, _, addU, before⟩
  psubst natAdd_unique(a, b, r, u)[add, addU]
  pexact before

/-- Multiplication by a nonzero finite ordinal is at least its right argument. -/
fol_theorem natMul_right_mem_or_eq : ZF ⊢ ∀ a b r l, natMul a b r → l ∈ a →
    b ∈ r ∨ b = r := by
  pintro a b r l mul positive
  pcases and_right[mul] with ⟨z, zero, recursion⟩
  phave fz : finiteOrdinal z := finiteOrdinal_empty(z)[zero]
  phave bounds : ∀ j, finiteOrdinal j → ∃ u, finiteOrdinal u ∧
      finiteRecursion (fun i u v => (natAdd u a v)) z j u ∧ (j ∈ u ∨ j = u)
  · pintro j fj
    pinduction j using finiteOrdinal_induction
    · pintro j empty
      pexact ⟨z, fz, (finiteRecursion_zero (fun i u v => (natAdd u a v)))(j, z)[empty, fz],
          or_right[natZero_unique(j, z)[empty, zero]]⟩
    · pintro i j fi next ⟨u, fu, history, before⟩
      pcases exists_natAdd(u, a)[fu, and_left[mul]] with ⟨v, fv, add⟩
      phave uv : u ∈ v := and_right[natAdd_left_mem_or_eq(u, a, v)[add]](l)[positive]
      phave iv : i ∈ v
      · pcases before with member | same
        · pexact mem_of_mem_of_ordinal(v, u, i)[and_left[fv], uv, member]
        · psubst same
          pexact uv
      pexact ⟨v, fv, (finiteRecursion_successor (fun i u v => (natAdd u a v)))(..)[fi, next, fv,
          history, add], successor_mem_or_eq_of_mem(i, v, j)[and_left[fv], next, iv]⟩
    · pexact fj
  pcases bounds(b)[and_left[recursion]] with ⟨u, _, history, before⟩
  psubst natMul_unique(a, b, r, u)[mul, ⟨and_left[mul], z, zero, history⟩]
  pexact before

fol_theorem natTriangular_mem_or_eq : ZF ⊢
    ∀ n t, natTriangular n t → n ∈ t ∨ n = t := by
  pintro n t triangular
  phave fn : finiteOrdinal n
  · pcases triangular with ⟨z, _, finite, _⟩
    pexact finite
  phave bounds : ∀ j, finiteOrdinal j → ∃ u, finiteOrdinal u ∧
      natTriangular j u ∧ (j ∈ u ∨ j = u)
  · pintro j fj
    pinduction j using finiteOrdinal_induction
    · pintro j empty
      phave finite : finiteOrdinal j := finiteOrdinal_empty(j)[empty]
      phave zeroHistory := (finiteRecursion_zero
          (fun i u v => ∃ k, (successor i k) ∧ (natAdd u k v)))(j, j)[empty, finite]
      pexact ⟨j, finite, ⟨j, empty, zeroHistory⟩, or_right[rfl]⟩
    · pintro i j fi next ⟨u, fu, ⟨z, empty, history⟩, _⟩
      phave fj : finiteOrdinal j := finiteOrdinal_successor(i, j)[fi, next]
      pcases exists_natAdd(u, j)[fu, fj] with ⟨v, fv, add⟩
      phave historyV := (finiteRecursion_successor
          (fun i u v => ∃ k, (successor i k) ∧ (natAdd u k v)))(z, i, j, u, v)[fi, next, fv,
          history, ⟨j, next, add⟩]
      pexact ⟨v, fv, ⟨z, empty, historyV⟩, natAdd_right_mem_or_eq(u, j, v)[add]⟩
    · pexact fj
  pcases bounds(n)[fn] with ⟨u, _, triangularU, before⟩
  psubst natTriangular_unique(n, t, u)[triangular, triangularU]
  pexact before

fol_theorem natPair_arguments_mem_or_eq : ZF ⊢ ∀ i j p, natPair i j p →
    (i ∈ p ∨ i = p) ∧ (j ∈ p ∨ j = p) := by
  pintro i j p ⟨n, t, addN, triangle, addP⟩
  phave first : i ∈ p ∨ i = p := natAdd_right_mem_or_eq(t, i, p)[addP]
  phave ft : finiteOrdinal t := finiteOrdinal_of_natAdd_left(t, i, p)[addP]
  phave fp : finiteOrdinal p := finiteOrdinal_of_natAdd_result(t, i, p)[addP]
  phave jt : j ∈ t ∨ j = t := mem_or_eq_trans_of_ordinal(j, n, t)[and_left[ft],
      natAdd_right_mem_or_eq(i, j, n)[addN], natTriangular_mem_or_eq(n, t)[triangle]]
  phave tp : t ∈ p ∨ t = p := and_left[natAdd_left_mem_or_eq(t, i, p)[addP]]
  pexact ⟨first, mem_or_eq_trans_of_ordinal(j, t, p)[and_left[fp], jt, tp]⟩

end ZF

end FOL

end
