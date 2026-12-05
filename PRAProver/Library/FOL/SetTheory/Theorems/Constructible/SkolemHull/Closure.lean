module

public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.SkolemHull.Elementarity
public import PRAProver.Library.FOL.SetTheory.Theorems.ZFC.Cardinal

/-!
# Countable Skolem iteration and cardinal bounds for hulls

This module constructs sets closed under witness queries on finite parameter tuples by iterating
one-step witness adjoinment along `ω`, specializes the closure to coded first-order
counterexamples, and proves in ZFC that closing a seed of size at most `k` under a single-valued
query relation preserves the infinite cardinal bound `k`.
-/

pra

namespace FOL

/-!
## Countable iteration of tuple witness steps
- `ZF.assignment_captured_by_stage` places any finite assignment from an increasing `ω`-union
  inside a single finite stage.
- `ZF.exists_skolem_history` and `ZF.exists_skolem_closed` iterate one-step witness adjoinment
  along `ω` and take the union of the stages to obtain a witness-closed subset.
- `ZF.counterexampleClosedSubset_of_skolem` derives Tarski–Vaught counterexample closure when a
  subset selector chooses counterexamples in an ambient domain.
- `ZFC.exists_small_skolem_closed_of_stage_bound` bounds the `ω`-union by `k` from a stage bound.
-/

namespace ZF

open SetTheory

/-- A finite family of upward-closed conditions, each attained below an inhabited ordinal,
is attained at a common index below that ordinal. -/
fol_theorem exists_finite_upper_bound (P : formula of 2) : ZF ⊢ ∀ w,
    ordinal w → (∃ j, j ∈ w) →
    (∀ i j k, j ∈ w → k ∈ w → j ∈ k → P(i, j) → P(i, k)) →
    ∀ n, finiteOrdinal n →
      (∀ i, i ∈ n → ∃ j, j ∈ w ∧ P(i, j)) →
      ∃ j, j ∈ w ∧ ∀ i, i ∈ n → P(i, j) := by
  pintro w ow inhabited monotone n fn
  pinduction n using finiteOrdinal_induction
  · pintro e empty bounds
    pcases inhabited with ⟨j, hj⟩
    pexists j
    pconstructor
    · pexact hj
    · pintro i hi
      pexact false_elim[empty(i)[hi]]
  · pintro n m finite succ before bounds
    phave old : ∃ j, j ∈ w ∧ ∀ i, i ∈ n → P(i, j)
    · papply before
      pintro i hi
      pexact bounds(i)[and_right[succ(i), or_left[hi]]]
    pcases old with ⟨j, hj, earlier⟩
    pcases bounds(n)[successor_mem_self(n, m)[succ]] with ⟨k, hk, last⟩
    pcases exists_mem_subset_subset(w, j, k)[ow, hj, hk] with ⟨l, hl, jl, kl⟩
    phave ol := ordinal_of_mem(w, l)[ow, hl]
    phave comparison : ∀ u i, u ∈ w → subset u l → P(i, u) → P(i, l)
    · pintro u i hu incl start
      phave ou := ordinal_of_mem(w, u)[ow, hu]
      pcases ordinal_eq_or_mem_of_subset(u, l)[ou, ol, incl] with eq | lt
      · prw [← eq]
        pexact start
      · pexact monotone(i, u, l)[hu, hl, lt, start]
    pexists l
    pconstructor
    · pexact hl
    · pintro i hi
      pcases and_left[succ(i), hi] with previous | lastIndex
      · pexact comparison(j, i)[hj, jl, earlier(i)[previous]]
      · psubst lastIndex
        pexact comparison(k, n)[hk, kl, last]
  · pexact fn

/-- A finite assignment whose values lie in an increasing union already has all its values
in one stage. -/
fol_theorem assignment_captured_by_stage : ZF ⊢ ∀ w h a n s,
    ordinal w → (∃ i, i ∈ w) → functionOn h w →
    (∀ i j u v, i ∈ w → j ∈ w → i ∈ j → valueAt h i u → valueAt h j v → subset u v) →
    (∀ x, x ∈ a → ∃ i u, i ∈ w ∧ valueAt h i u ∧ x ∈ u) →
    finiteOrdinal n → assignment a n s →
    ∃ i u, i ∈ w ∧ valueAt h i u ∧ assignment u n s := by
  pintro w h a n s ow inhabited history monotone union finite ⟨graph, into⟩
  phave boundIndices : ∀ m, finiteOrdinal m →
      (∀ i, i ∈ m → ∃ j, j ∈ w ∧ ∀ x u, valueAt s i x → valueAt h j u → x ∈ u) →
      ∃ j, j ∈ w ∧ ∀ i, i ∈ m → ∀ x u, valueAt s i x → valueAt h j u → x ∈ u
  · papply (exists_finite_upper_bound
      (fun i j => ∀ x u, valueAt s i x → valueAt h j u → x ∈ u))(w)[ow, inhabited]
    pintro i j k hj hk jk earlier x u six hku
    pcases and_right[history](j)[hj] with ⟨v, hjv, _⟩
    pexact monotone(j, k, v, u)[hj, hk, jk, hjv, hku](x)[earlier(x, v)[six, hjv]]
  phave bound : ∃ i, i ∈ w ∧ ∀ j, j ∈ n →
      ∀ x u, valueAt s j x → valueAt h i u → x ∈ u
  · papply boundIndices(n)[finite]
    pintro j hj
    pcases and_right[graph](j)[hj] with ⟨x, sx, unique⟩
    pcases union(x)[into(j, x)[sx]] with ⟨i, u, hi, hiu, hxu⟩
    pexists i
    pconstructor
    · pexact hi
    · pintro y v sy hiv
      psubst unique(y)[sy]
      psubst valueAt_unique(h, w, i, v, u)[history, hi, hiv, hiu]
      pexact hxu
  pcases bound with ⟨i, hi, covers⟩
  pcases and_right[history](i)[hi] with ⟨u, hiu, _⟩
  phave inStage : ∀ j x, valueAt s j x → x ∈ u
  · pintro j x sjx
    pexact covers(j)[mem_of_valueAt(s, n, j, x)[graph, sjx]](x, u)[sjx, hiu]
  pexact ⟨i, u, hi, hiu, graph, inStage⟩

/-- If each consecutive pair of values in a sequence on ω is increasing by inclusion,
then every earlier value is included in every later one. -/
fol_theorem omega_iteration_monotone : ZF ⊢ ∀ w h, omega(w) → functionOn h w →
    (∀ i j u v, i ∈ w → successor i j → valueAt h i u → valueAt h j v → subset u v) →
    ∀ j, j ∈ w → ∀ i u v, i ∈ j → valueAt h i u → valueAt h j v → subset u v := by
  pintro w h members graph next j hj
  phave induction : ∀ k, finiteOrdinal k →
      ∀ i u v, i ∈ k → valueAt h i u → valueAt h k v → subset u v
  · pintro k fk
    pinduction k using finiteOrdinal_induction
    · pintro e empty i u v hi hiu hev x hx
      pexact false_elim[empty(i)[hi]]
    · pintro n k fn succ prior i u v hi hiu hkv
      phave hn := and_right[members(n), fn]
      pcases and_left[succ(i), hi] with earlier | last
      · pcases and_right[graph](n)[hn] with ⟨z, hnz, _⟩
        phave nz := prior(i, u, z)[earlier, hiu, hnz]
        phave zv := next(n, k, z, v)[hn, succ, hnz, hkv]
        pintro x hx
        pexact zv(x)[nz(x)[hx]]
      · prw [last] at hiu
        pexact next(n, k, u, v)[hn, succ, hiu, hkv]
    · pexact fk
  pexact induction(j)[and_left[members(j), hj]]

end ZF

namespace SetTheory

/-- A hull step adds the chosen witnesses for each coded query with a finite row in u. -/
fol_def skolemStep over SetTheory (W : formula of 2) : formula of 3 := fun a u v =>
  ∀ x, x ∈ v ↔ x ∈ u ∨ x ∈ a ∧ ∃ n e p q,
    finiteOrdinal n ∧ finiteOrdinal e ∧ assignment u n p ∧ orderedPair e p q ∧ W(q, x)

end SetTheory

namespace ZF

open SetTheory

/-- Pairing, union, and Separation form the next hull stage as a unique set. -/
fol_theorem exists_skolemStep (W : formula of 2) : ZF ⊢ ∀ a u,
    ∃ v, (skolemStep W)(a, u, v) ∧ ∀ z, (skolemStep W)(a, u, z) → z = v := by
  pintro a u
  pcases unorderedPair_exists(u, a) with ⟨p, pair⟩
  pcases ZF.unionSet(p) with ⟨d, union⟩
  phave stage : ∃ v, ∀ x, x ∈ v ↔ x ∈ u ∨ x ∈ a ∧ ∃ n e r q,
      finiteOrdinal n ∧ finiteOrdinal e ∧ assignment u n r ∧ orderedPair e r q ∧
        W(q, x)
  · papply (separate_bounded_predicate (fun x => x ∈ u ∨ x ∈ a ∧ ∃ n e r q,
        finiteOrdinal n ∧ finiteOrdinal e ∧ assignment u n r ∧ orderedPair e r q ∧
          W(q, x)))(d)
    pintro x hx
    papply union(x)
    pcases hx with old | ⟨ha, _⟩
    · pexact ⟨u, unorderedPair_mem_left(u, a, p)[pair], old⟩
    · pexact ⟨a, unorderedPair_mem_right(u, a, p)[pair], ha⟩
  pcases stage with ⟨v, hv⟩
  pexists v
  pconstructor
  · pexact hv
  · pintro z hz
    papply ZF.extensionality(z, v)
    pintro x
    pconstructor
    · pintro hx
      pexact and_right[hv(x), and_left[hz(x), hx]]
    · pintro hx
      pexact and_right[hz(x), and_left[hv(x), hx]]

/-- Iterate the hull step over ω and take the union of the resulting stages. -/
fol_theorem exists_skolem_history (W : formula of 2) : ZF ⊢ ∀ w a seed, omega(w) →
    ∃ h b, functionOn h w ∧ (∀ e, empty e → valueAt h e seed) ∧
      (∀ i j u v, i ∈ w → successor i j → valueAt h i u → valueAt h j v →
        (skolemStep W)(a, u, v)) ∧
      ∀ x, x ∈ b ↔ ∃ i u, i ∈ w ∧ valueAt h i u ∧ x ∈ u := by
  pintro w a seed hw
  pcases (exists_omega_iteration (fun u v => (skolemStep W)(a, u, v)))[
      (exists_skolemStep W)(a)](seed, w)[hw] with ⟨h, graph, start, next⟩
  phave range : ∃ d, ∀ u, u ∈ d ↔ ∃ i, i ∈ w ∧ valueAt h i u :=
    (ZF.replacement (fun s i u => (valueAt h i u)))(w)[and_right[graph]]
  pcases range with ⟨d, hd⟩
  pcases ZF.unionSet(d) with ⟨b, hb⟩
  phave members : ∀ x, x ∈ b ↔ ∃ i u, i ∈ w ∧ valueAt h i u ∧ x ∈ u
  · pintro x
    pconstructor
    · pintro hx
      pcases and_left[hb(x), hx] with ⟨u, hu, hxu⟩
      pcases and_left[hd(u), hu] with ⟨i, hi, hiu⟩
      pexact ⟨i, u, hi, hiu, hxu⟩
    · pintro ⟨i, u, hi, hiu, hxu⟩
      pexact and_right[hb(x), ⟨u, and_right[hd(u), ⟨i, hi, hiu⟩], hxu⟩]
  pexact ⟨h, b, graph, start, next, members⟩

/-- The union of a hull history contains the seed, stays within a, and contains each chosen
witness for a finite row in the union. -/
fol_theorem skolem_history_closed (W : formula of 2) : ZF ⊢ ∀ w a seed h b, omega(w) →
    subset seed a → functionOn h w → (∀ e, empty e → valueAt h e seed) →
    (∀ i j u v, i ∈ w → successor i j → valueAt h i u → valueAt h j v →
      (skolemStep W)(a, u, v)) →
    (∀ x, x ∈ b ↔ ∃ i u, i ∈ w ∧ valueAt h i u ∧ x ∈ u) →
    subset seed b ∧ subset b a ∧
      ∀ n e p q x, finiteOrdinal n → finiteOrdinal e → assignment b n p →
        orderedPair e p q → W(q, x) → x ∈ a → x ∈ b := by
  pintro w a seed h b hw seedSub graph start next union
  phave included : ∀ i, finiteOrdinal i → ∀ u, valueAt h i u → subset u a
  · pintro i fi
    pinduction i using finiteOrdinal_induction
    · pintro e empty u value
      phave he := and_right[hw(e), finiteOrdinal_empty(e)[empty]]
      psubst valueAt_unique(h, w, e, u, seed)[graph, he, value, start(e)[empty]]
      pexact seedSub
    · pintro i j fi succ prior v hjv x hx
      phave hi := and_right[hw(i), fi]
      pcases and_right[graph](i)[hi] with ⟨u, hiu, _⟩
      phave step := next(i, j, u, v)[hi, succ, hiu, hjv]
      pcases and_left[step(x), hx] with old | ⟨ha, _⟩
      · pexact prior(u)[hiu](x)[old]
      · pexact ha
    · pexact fi
  pconstructor
  · pintro x hx
    pcases ZF.emptySet with ⟨e, empty⟩
    papply union(x)
    pexact ⟨e, seed, and_right[hw(e), finiteOrdinal_empty(e)[empty]], start(e)[empty], hx⟩
  · pconstructor
    · pintro x hx
      pcases and_left[union(x), hx] with ⟨i, u, hi, hiu, hxu⟩
      pexact included(i)[and_left[hw(i), hi]](u)[hiu](x)[hxu]
    · pintro n e p q x fn fe row pair witness ha
      pcases limitOrdinal_omega(w)[hw] with ⟨ow, inhabited, _⟩
      phave grows : ∀ k l y z, k ∈ w → successor k l → valueAt h k y → valueAt h l z →
          subset y z
      · pintro k l y z hk kl hky hlz r hr
        pexact and_right[next(k, l, y, z)[hk, kl, hky, hlz](r), or_left[hr]]
      phave singleStage : ∃ i u, i ∈ w ∧ valueAt h i u ∧ assignment u n p
      · papply assignment_captured_by_stage(w, h, b, n, p)[ow, inhabited, graph]
        · pintro i j u v hi hj ij hiu hjv
          pexact omega_iteration_monotone(w, h)[hw, graph, grows](j)[hj](i, u, v)[ij, hiu, hjv]
        · pintro y hy
          pexact and_left[union(y), hy]
        · pexact fn
        · pexact row
      pcases singleStage with ⟨i, u, hi, hiu, inU⟩
      pcases successor_exists(i) with ⟨j, ij⟩
      phave hj := and_right[hw(j), finiteOrdinal_successor(i, j)[and_left[hw(i), hi], ij]]
      pcases and_right[graph](j)[hj] with ⟨v, hjv, _⟩
      phave step := next(i, j, u, v)[hi, ij, hiu, hjv]
      phave added : x ∈ v := and_right[step(x), or_right[⟨ha, n, e, p, q, fn, fe, inU, pair,
          witness⟩]]
      pexact and_right[union(x), ⟨j, v, hj, hjv, added⟩]

/-- Every subset of a sits inside a subset of a closed under the designated finite-row
witnesses from a. -/
fol_theorem exists_skolem_closed (W : formula of 2) : ZF ⊢ ∀ w a seed,
    omega(w) → subset seed a →
    ∃ b, subset seed b ∧ subset b a ∧
      ∀ n e p q x, finiteOrdinal n → finiteOrdinal e → assignment b n p →
        orderedPair e p q → W(q, x) → x ∈ a → x ∈ b := by
  pintro w a seed hw seedSub
  pcases (exists_skolem_history W)(w, a, seed)[hw] with ⟨h, b, graph, start, next, union⟩
  pexists b
  pexact (skolem_history_closed W)(w, a, seed, h, b)[hw, seedSub, graph, start, next, union]

end ZF

namespace SetTheory

/-- For the formula code e and row p, x supplies a counterexample in the ambient domain a. -/
fol_def skolemCounterexample over SetTheory : formula of 4 := fun a e p x =>
  x ∈ a ∧ ∃ n m r t, assignment a n p ∧ successor n m ∧ formulaExtension a m e r ∧
    prependAssignment p x t ∧ assignment a m t ∧ t ∉ r

/-- The query q specifies a formula code and a row. The selector f picks x among their
counterexamples in a. -/
fol_def skolemChoice over SetTheory : formula of 4 := fun a f q x =>
  ∃ e p d, orderedPair e p q ∧
    (∀ y, y ∈ d ↔ skolemCounterexample(a, e, p, y)) ∧ valueAt f d x ∧ x ∈ d

end SetTheory

namespace ZF

open SetTheory

/-- A selector chooses at most one counterexample for a given formula and row. -/
fol_theorem skolemChoice_unique : ZF ⊢ ∀ a f q x y, subsetChoiceFunction(a, f) →
    skolemChoice(a, f, q, x) → skolemChoice(a, f, q, y) → x = y := by
  pintro a f q x y select ⟨e, p, d, ep, entries, dx, inD⟩
  pintro ⟨k, s, b, ks, otherEntries, pickedY, inB⟩
  pcases orderedPair_inj(k, s, e, p, q)[ks, ep] with ⟨ke, sp⟩
  prw [ke, sp] at otherEntries
  phave eq : b = d
  · papply ZF.extensionality(b, d)
    pintro z
    pconstructor
    · pintro hz
      pexact and_right[entries(z), and_left[otherEntries(z), hz]]
    · pintro hz
      pexact and_right[otherEntries(z), and_left[entries(z), hz]]
  phave inA : ∀ z, z ∈ d → z ∈ a
  · pintro z hz
    pexact and_left[and_left[entries(z), hz]]
  pcases select(d)[⟨⟨x, inD⟩, inA⟩] with ⟨z, _, _, unique⟩
  prw [eq] at pickedY
  prw [unique(x)[dx], unique(y)[pickedY]]

/-- Closure under the chosen witnesses gives the counterexample form of the witness criterion. -/
fol_theorem counterexampleClosedSubset_of_skolem : ZF ⊢ ∀ a b f, subset b a →
    subsetChoiceFunction(a, f) →
    (∀ n e p q x, finiteOrdinal n → finiteOrdinal e → assignment b n p →
      orderedPair e p q → skolemChoice(a, f, q, x) → x ∈ a → x ∈ b) →
    counterexampleClosedSubset(b, a) := by
  pintro a b f included select closed n m p e r row succ truth counter
  phave ambientRow := assignment_of_subset(b, a, n, p)[included, row]
  phave candidates : ∃ d, ∀ x, x ∈ d ↔ skolemCounterexample(a, e, p, x)
  · papply (separate_bounded_predicate (fun x => skolemCounterexample(a, e, p, x)))(a)
    pintro x ⟨ha, _⟩
    pexact ha
  pcases candidates with ⟨d, entries⟩
  phave chosen : ∃ x, valueAt f d x ∧ x ∈ d ∧ ∀ y, valueAt f d y → y = x
  · papply select(d)
    pconstructor
    · pcases counter with ⟨x, t, hx, prepend, ht, outside⟩
      pexists x
      pexact and_right[entries(x), ⟨hx, n, m, r, t, ambientRow, succ, truth, prepend, ht, outside⟩]
    · pintro x hx
      pexact and_left[and_left[entries(x), hx]]
  pcases chosen with ⟨x, picked, inD, _⟩
  pcases and_left[entries(x), inD]
      with ⟨hx, i, j, u, t, aRow, iSucc, iTruth, prepend, extRow, missing⟩
  phave sameN := assignment_length_unique(a, p, i, n)[aRow, ambientRow]
  prw [sameN] at iSucc
  phave sameM := successor_unique(n, j, m)[iSucc, succ]
  prw [sameM] at iTruth
  prw [sameM] at extRow
  phave sameR := formulaExtension_unique(a, m, e, u, r)[iTruth, truth]
  prw [sameR] at missing
  phave finiteM := and_left[formulaExtension_cases(a, m, e, r)[truth]]
  phave finiteN := finiteOrdinal_of_mem(m, n)[finiteM, successor_mem_self(n, m)[succ]]
  phave finiteE := finiteOrdinal_of_formulaExtension_code(a, m, e, r)[truth]
  pcases orderedPair_exists(e, p) with ⟨q, pair⟩
  phave choice : skolemChoice(a, f, q, x) := ⟨e, p, d, pair, entries, picked, inD⟩
  phave xb := closed(n, e, p, q, x)[finiteN, finiteE, row, pair, choice, hx]
  pexact ⟨x, t, xb, prepend, extRow, missing⟩

end ZF

namespace ZFC

open SetTheory

/-- If one Skolem step preserves the cardinal bound k, the union of the ω stages does too,
provided ω × k has size at most k. -/
fol_theorem exists_small_skolem_closed_of_stage_bound (W : formula of 2) : ZFC ⊢ ∀ w a seed k c,
    omega(w) → subset seed a → injectsInto(seed, k) →
    cartesianProduct(w, k, c) → injectsInto(c, k) →
    (∀ u v, injectsInto(u, k) → (skolemStep W)(a, u, v) → injectsInto(v, k)) →
    ∃ b, subset seed b ∧ subset b a ∧ injectsInto(b, k) ∧
      ∀ n e p q x, finiteOrdinal n → finiteOrdinal e → assignment b n p →
        orderedPair e p q → W(q, x) → x ∈ a → x ∈ b := by
  pintro w a seed k c hw seedSub seedBound product productBound stageBound
  pcases (ZF.exists_skolem_history W)(w, a, seed)[hw] with ⟨h, b, graph, start, next, union⟩
  pcases (ZF.skolem_history_closed W)(w, a, seed, h, b)[hw, seedSub, graph, start, next, union]
      with ⟨seedIn, sub, closed⟩
  phave bounds : ∀ i, finiteOrdinal i → ∀ u, valueAt h i u → injectsInto(u, k)
  · pintro i fi
    pinduction i using ZF.finiteOrdinal_induction
    · pintro e empty u value
      phave he := and_right[hw(e), ZF.finiteOrdinal_empty(e)[empty]]
      psubst ZF.valueAt_unique(h, w, e, u, seed)[graph, he, value, start(e)[empty]]
      pexact seedBound
    · pintro i j fi succ prior v hjv
      phave hi := and_right[hw(i), fi]
      pcases and_right[graph](i)[hi] with ⟨u, hiu, _⟩
      pexact stageBound(u, v)[prior(u)[hiu], next(i, j, u, v)[hi, succ, hiu, hjv]]
    · pexact fi
  phave bInto : injectsInto(b, k)
  · papply ZF.injectsInto_trans(b, c, k)
    · papply (indexed_union_injectsInto_product (fun i u => (valueAt h i u)))(w, b, k, c)[
          and_right[graph], union, product]
      pintro i u hi value
      pexact bounds(i)[and_left[hw(i), hi]](u)[value]
    · pexact productBound
  pexact ⟨b, seedIn, sub, bInto, closed⟩

/-!
## Infinite cardinal bounds for Skolem closure and hull seeds
- `ZFC.skolemStep_injectsInto_of_square` and `ZFC.exists_small_skolem_closed` prove that closing
  a seed of size at most `k` under any single-valued query relation produces a closed set of
  size at most `k`.
- `ZFC.exists_small_counterexampleClosed` constructs a counterexample-closed subset of size at
  most `k` inside any ambient set.
- `ZFC.exists_small_hull_seed` builds the initial seed `k ∪ {k, x}` of size at most `k` inside a
  transitive ambient set containing `k` and `x`.
-/

/-- A hull step for a partial function preserves the bound by an infinite square. -/
fol_theorem skolemStep_injectsInto_of_square (W : formula of 2) : ZFC ⊢ ∀ a u v w k q,
    (∀ c x y, W(c, x) → W(c, y) → x = y) →
    (skolemStep W)(a, u, v) → omega(w) → injectsInto(w, k) → injectsInto(u, k) →
    cartesianProduct(k, k, q) → injectsInto(q, k) → injectsInto(v, k) := by
  pintro a u v w k q unique step numbers wInto uInto square qInto
  pcases ZF.exists_finiteAssignmentSet(u) with ⟨t, assignments⟩
  pcases ZF.exists_cartesianProduct(w, t) with ⟨p, product⟩
  phave image : ∃ d, ∀ x, x ∈ d ↔ x ∈ v ∧ x ∈ a ∧ ∃ n e s c,
      finiteOrdinal n ∧ finiteOrdinal e ∧ assignment u n s ∧
      orderedPair e s c ∧ W(c, x)
  · papply (ZF.separate (fun v x => x ∈ a ∧ ∃ n e s c,
      finiteOrdinal n ∧ finiteOrdinal e ∧ assignment u n s ∧
      orderedPair e s c ∧ W(c, x)))(v)
  pcases image with ⟨d, hd⟩
  phave dInto : injectsInto(d, k)
  · papply ZF.injectsInto_trans(d, p, k)
    · phave graph : ∃ f, functionOn f d ∧
          ∀ x c, x ∈ d → valueAt f x c → c ∈ p ∧ W(c, x)
      · papply (ZFC.exists_choice_graph (fun x c => W(c, x)))(d, p)
        pintro x hx
        pcases and_left[hd(x), hx] with ⟨_, _, n, e, s, c, hn, he, hs, pair, chosen⟩
        phave sRow := and_right[assignments(s), ⟨n, hn, hs⟩]
        pexact ⟨c, and_right[product(c), ⟨e, s, and_right[numbers(e), he], sRow, pair⟩], chosen⟩
      pcases graph with ⟨f, hf, values⟩
      pexists f
      pconstructor
      · pexact hf
      · pconstructor
        · pintro x c hx hxc
          pexact and_left[values(x, c)[hx, hxc]]
        · pintro x y c hx hy hxc hyc
          pexact unique(c, x, y)[and_right[values(x, c)[hx, hxc]], and_right[values(y, c)[hy, hyc]]]
    · phave tInto := finiteAssignmentSet_injectsInto_of_square(u, t, w, k, q)[assignments,
          numbers, wInto, uInto, square, qInto]
      pexact ZF.injectsInto_trans(p, q, k)[
          ZF.cartesianProduct_injectsInto(w, t, k, k, p, q)[product, square, wInto, tInto], qInto]
  phave split : ∀ x, x ∈ v ↔ x ∈ u ∨ x ∈ d
  · pintro x
    pconstructor
    · pintro hx
      pcases and_left[step(x), hx] with old | added
      · pexact or_left[old]
      · pexact or_right[and_right[hd(x), ⟨hx, added⟩]]
    · pintro (old | added)
      · pexact and_right[step(x), or_left[old]]
      · pexact and_left[and_left[hd(x), added]]
  pexact union_injectsInto_of_square(u, d, v, w, k, q)[split, numbers, wInto, uInto, dInto,
      square, qInto]

/-- An infinite cardinal bounds a hull grown by a partial function on coded queries. -/
fol_theorem exists_small_skolem_closed (W : formula of 2) : ZFC ⊢ ∀ a seed k,
    cardinal(k) → infinite(k) → subset seed a → injectsInto(seed, k) →
    (∀ c x y, W(c, x) → W(c, y) → x = y) →
    ∃ b, subset seed b ∧ subset b a ∧ injectsInto(b, k) ∧
      ∀ n e p q x, finiteOrdinal n → finiteOrdinal e → assignment b n p →
        orderedPair e p q → W(q, x) → x ∈ a → x ∈ b := by
  pintro a seed k ck inf seedSub seedBound unique
  pcases ZF.exists_omega with ⟨w, numbers⟩
  pcases ZF.exists_cartesianProduct(k, k) with ⟨q, square⟩
  pcases ZF.exists_cartesianProduct(w, k) with ⟨p, product⟩
  phave wInto := ZF.injectsInto_of_subset(w, k)[
      ZF.omega_subset_of_infinite_ordinal(w, k)[numbers, and_left[ck], inf]]
  phave qInto := ZF.infinite_cardinal_square_injectsInto(k, q)[ck, inf, square]
  papply (exists_small_skolem_closed_of_stage_bound W)(w, a, seed, k, p)[numbers, seedSub,
      seedBound, product]
  · papply ZF.injectsInto_trans(p, q, k)
    · papply ZF.cartesianProduct_injectsInto(w, k, k, k, p, q)[product, square, wInto]
      papply ZF.injectsInto_of_subset(k, k)
      pintro x hx
      pexact hx
    · pexact qInto
  · pintro u v uInto step
    pexact (skolemStep_injectsInto_of_square W)(a, u, v, w, k, q)[unique, step, numbers,
        wInto, uInto, square, qInto]

/-- An infinite cardinal bounds a hull grown by selecting counterexamples from its ambient set. -/
fol_theorem exists_small_counterexampleClosed : ZFC ⊢ ∀ a seed k,
    cardinal(k) → infinite(k) → subset seed a → injectsInto(seed, k) →
    ∃ b, subset seed b ∧ subset b a ∧ counterexampleClosedSubset(b, a) ∧ injectsInto(b, k) := by
  pintro a seed k ck inf seedSub seedBound
  pcases ZFC.exists_subsetChoiceFunction(a) with ⟨f, select⟩
  phave hull : ∃ b, subset seed b ∧ subset b a ∧ injectsInto(b, k) ∧
      ∀ n e p q x, finiteOrdinal n → finiteOrdinal e → assignment b n p →
        orderedPair e p q → skolemChoice(a, f, q, x) → x ∈ a → x ∈ b
  · papply (exists_small_skolem_closed (fun c x => skolemChoice(a, f, c, x)))(a, seed, k)[ck,
        inf, seedSub, seedBound]
    pintro c x y first second
    pexact ZF.skolemChoice_unique(a, f, c, x, y)[select, first, second]
  pcases hull with ⟨b, seedIn, sub, size, closed⟩
  phave counterexamples := ZF.counterexampleClosedSubset_of_skolem(a, b, f)[sub, select, closed]
  pexact ⟨b, seedIn, sub, counterexamples, size⟩

/-- The set κ ∪ {κ, x} has size at most κ and lies in the transitive ambient domain. -/
fol_theorem exists_small_hull_seed : ZFC ⊢ ∀ a k x,
    transitive a → k ∈ a → x ∈ a → cardinal(k) → infinite(k) →
    ∃ seed, subset k seed ∧ k ∈ seed ∧ x ∈ seed ∧
      subset seed a ∧ injectsInto(seed, k) := by
  pintro a k x trans ka xa ck inf
  pcases ZF.unorderedPair_exists(k, x) with ⟨p, hp⟩
  pcases ZF.unorderedPair_exists(k, p) with ⟨r, hr⟩
  pcases ZF.unionSet(r) with ⟨seed, hs⟩
  phave membership : ∀ y, y ∈ seed ↔ y ∈ k ∨ y ∈ p
  · pintro y
    pconstructor
    · pintro hy
      pcases and_left[hs(y), hy] with ⟨z, hz, hyz⟩
      pcases ZF.unorderedPair_mem_cases(k, p, r, z)[hr, hz] with eq | eq
      · prw [eq] at hyz
        pexact or_left[hyz]
      · prw [eq] at hyz
        pexact or_right[hyz]
    · pintro (hk | hp')
      · pexact and_right[hs(y), ⟨k, ZF.unorderedPair_mem_left(k, p, r)[hr], hk⟩]
      · pexact and_right[hs(y), ⟨p, ZF.unorderedPair_mem_right(k, p, r)[hr], hp'⟩]
  pexists seed
  pconstructor
  · pintro y hy
    pexact and_right[membership(y), or_left[hy]]
  pconstructor
  · pexact and_right[membership(k), or_right[ZF.unorderedPair_mem_left(k, x, p)[hp]]]
  pconstructor
  · pexact and_right[membership(x), or_right[ZF.unorderedPair_mem_right(k, x, p)[hp]]]
  pconstructor
  · pintro y hy
    pcases and_left[membership(y), hy] with hky | hpy
    · pexact trans(k, y)[ka, hky]
    · pcases ZF.unorderedPair_mem_cases(k, x, p, y)[hp, hpy] with eq | eq
      · psubst eq
        pexact ka
      · psubst eq
        pexact xa
  pcases ZF.exists_omega with ⟨w, numbers⟩
  pcases ZF.exists_cartesianProduct(k, k) with ⟨q, square⟩
  phave wink := ZF.injectsInto_of_subset(w, k)[
      ZF.omega_subset_of_infinite_ordinal(w, k)[numbers, and_left[ck], inf]]
  phave pInto := ZF.injectsInto_trans(p, w, k)[
      ZF.unorderedPair_injectsInto_omega(k, x, p, w)[hp, numbers], wink]
  phave kInto : injectsInto(k, k)
  · papply ZF.injectsInto_of_subset(k, k)
    pintro y hy
    pexact hy
  phave qInto := ZF.infinite_cardinal_square_injectsInto(k, q)[ck, inf, square]
  pexact union_injectsInto_of_square(k, p, seed, w, k, q)[membership, numbers, wink, kInto,
      pInto, square, qInto]

end ZFC

end FOL

end
