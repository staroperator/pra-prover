module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Choice
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Relation

/-!
# Well-founded relations, well-orders, and dependent choice

A relation `r` is well-founded on `a` when every nonempty subset of `a` has a minimal member:
one with no other member of the subset below it. The first section shows that the well-orders
are the well-founded total orders. The second section compares well-founded relations with
infinite descending sequences. A well-founded relation has no infinite descending sequence, and
`ZF` proves this without choice. The converse is the principle of dependent choice in another
form: `ZF` proves that `DC` holds exactly when every relation without an infinite descending
sequence is well-founded.
-/

pra

namespace FOL

namespace ZF

open SetTheory

/-!
## Well-orders
- `wellOrder_iff_totalOrder_and_wellFounded`: a relation is a well-order exactly when it is a
  well-founded total order.
-/

/-- A relation `r` is a well-order on `a` exactly when it is a total order on `a` and
well-founded on `a`. In a well-order the least member of a pair shows that its two members are
comparable, and a least member is minimal by antisymmetry. In a total order a minimal member
of a subset is below every other member of it. -/
fol_theorem wellOrder_iff_totalOrder_and_wellFounded : ZF ⊢ ∀ r a,
    wellOrder(r, a) ↔ totalOrder(r, a) ∧ wellFounded(r, a) := by
  pintro r a
  pconstructor
  · pintro ⟨order, least⟩
    pconstructor
    · pconstructor
      · pexact order
      · pintro x y xa ya
        pcases unorderedPair_exists(x, y) with ⟨b, hb⟩
        phave xb : x ∈ b := unorderedPair_mem_left(x, y, b)[hb]
        phave yb : y ∈ b := unorderedPair_mem_right(x, y, b)[hb]
        phave sub : subset b a
        · pintro z zb
          pcases unorderedPair_mem_cases(x, y, b, z)[hb, zb] with zx | zy
          · prw [zx]
            pexact xa
          · prw [zy]
            pexact ya
        pcases least(b)[sub, ⟨x, xb⟩] with ⟨m, mb, lower⟩
        pcases unorderedPair_mem_cases(x, y, b, m)[hb, mb] with mx | my
        · phave below := lower(y)[yb]
          prw [mx] at below
          pexact or_left[below]
        · phave below := lower(x)[xb]
          prw [my] at below
          pexact or_right[below]
    · pintro b ba inhabited
      pcases least(b)[ba, inhabited] with ⟨m, mb, lower⟩
      pexists m
      pconstructor
      · pexact mb
      · pintro x xb xm
        pexact and_left[and_right[order]](x, m)[ba(x)[xb], ba(m)[mb], xm, lower(x)[xb]]
  · pintro ⟨⟨order, total⟩, founded⟩
    pconstructor
    · pexact order
    · pintro b ba inhabited
      pcases founded(b)[ba, inhabited] with ⟨m, mb, minimal⟩
      pexists m
      pconstructor
      · pexact mb
      · pintro x xb
        pcases total(m, x)[ba(m)[mb], ba(x)[xb]] with mx | xm
        · pexact mx
        · prw [minimal(x)[xb, xm]]
          pexact and_left[order](m)[ba(m)[mb]]

/-!
## Descending sequences and dependent choice
- `not_exists_descendingSequence_of_wellFounded`: a well-founded relation has no infinite
  descending sequence.
- `wellFounded_of_not_exists_descendingSequence`: under `DC`, a relation without an infinite
  descending sequence is well-founded.
- `wellFounded_iff_not_exists_descendingSequence`: under `DC`, the two conditions agree.
- `DC_iff_wellFounded_of_not_exists_descendingSequence`: `DC` is equivalent to the second
  statement for all relations.
-/

/-- A well-founded relation has no infinite descending sequence. The values of such a sequence
`f` would form a nonempty subset, and below each value `f(n)` lies the different value
`f(n + 1)`. -/
fol_theorem not_exists_descendingSequence_of_wellFounded : ZF ⊢ ∀ r a w, omega(w) →
    wellFounded(r, a) → ¬ ∃ f, descendingSequence(r, a, w, f) := by
  pintro r a w hw founded ⟨f, fGraph, inA, steps⟩
  pcases (ZF.separate (fun d x => ∃ n, valueAt f n x))(a) with ⟨b, hb⟩
  pcases ZF.emptySet with ⟨z, hz⟩
  phave zw : z ∈ w := and_right[hw(z), finiteOrdinal_empty(z)[hz]]
  pcases and_right[fGraph](z)[zw] with ⟨start, fz, _⟩
  phave sub : subset b a
  · pintro x xb
    pexact and_left[and_left[hb(x), xb]]
  phave inhabited : nonempty(b) := ⟨start, and_right[hb(start), ⟨inA(z, start)[fz], z, fz⟩]⟩
  pcases founded(b)[sub, inhabited] with ⟨m, mb, minimal⟩
  pcases and_right[and_left[hb(m), mb]] with ⟨n, fn⟩
  phave nw : n ∈ w := mem_of_valueAt(f, w, n, m)[fGraph, fn]
  pcases successor_exists(n) with ⟨k, succ⟩
  phave kw : k ∈ w :=
    and_right[hw(k), finiteOrdinal_successor(n, k)[and_left[hw(n), nw], succ]]
  pcases and_right[fGraph](k)[kw] with ⟨y, fk, _⟩
  phave yb : y ∈ b := and_right[hb(y), ⟨inA(k, y)[fk], k, fk⟩]
  pcases steps(n, k, m, y)[succ, fn, fk] with ⟨below, distinct⟩
  pexact distinct[minimal(y)[yb, below]]

/-- Under dependent choice, a relation `r` without an infinite descending sequence is
well-founded. If a nonempty subset `b` had no minimal member, every member of `b` would have
another member of `b` below it, and dependent choice applied to this reversed relation on `b`
would give a descending sequence. -/
fol_theorem wellFounded_of_not_exists_descendingSequence : ZF ⊢ ∀ r a w, DC → omega(w) →
    (¬ ∃ f, descendingSequence(r, a, w, f)) → wellFounded(r, a) := by
  pintro r a w choice hw noSequence b ba inhabited
  pcontradiction
  pintro noMinimal
  pcases exists_cartesianProduct(b, b) with ⟨c, product⟩
  pcases (exists_subrelation (fun x y => valueAt r y x ∧ ¬ y = x))(b, b, c)[product]
    with ⟨rc, _, hrc⟩
  phave entire : ∀ x, x ∈ b → ∃ y, y ∈ b ∧ valueAt rc x y
  · pintro x xb
    pcontradiction
    pintro noLower
    papply noMinimal
    pexists x
    pconstructor
    · pexact xb
    · pintro y yb yx
      pcontradiction
      pintro distinct
      pexact noLower[⟨y, yb, and_right[hrc(x, y), ⟨xb, yb, yx, distinct⟩]⟩]
  pcases choice(b, rc, w)[hw, inhabited, entire] with ⟨f, fGraph, inB, steps⟩
  papply noSequence
  pexists f
  pconstructor
  · pexact fGraph
  pconstructor
  · pintro n x fx
    pexact ba(x)[inB(n, x)[fx]]
  · pintro n m x y succ fx fy
    pexact and_right[and_right[and_left[hrc(x, y), steps(n, m, x, y)[succ, fx, fy]]]]

/-- Under dependent choice, a relation is well-founded exactly when it has no infinite
descending sequence. The direction from well-foundedness does not use choice. -/
fol_theorem wellFounded_iff_not_exists_descendingSequence : ZF ⊢ ∀ r a w, DC → omega(w) →
    (wellFounded(r, a) ↔ ¬ ∃ f, descendingSequence(r, a, w, f)) := by
  pintro r a w choice hw
  pconstructor
  · pexact not_exists_descendingSequence_of_wellFounded(r, a, w)[hw]
  · pexact wellFounded_of_not_exists_descendingSequence(r, a, w)[choice, hw]

/-- Dependent choice holds exactly when every relation without an infinite descending sequence
is well-founded. For the direction to `DC`, let every member of the nonempty set `a` be related
by `r` to a member of `a`. If no sequence as in `DC` existed, the reversed relation would have
no descending sequence and so be well-founded. A minimal member `m` of `a` for the reversed
relation is related by `r` only to itself, and the constant sequence with value `m` is a
sequence as in `DC`. -/
fol_theorem DC_iff_wellFounded_of_not_exists_descendingSequence : ZF ⊢ DC ↔ ∀ r a w,
    omega(w) → (¬ ∃ f, descendingSequence(r, a, w, f)) → wellFounded(r, a) := by
  pconstructor
  · pintro choice r a w hw
    pexact wellFounded_of_not_exists_descendingSequence(r, a, w)[choice, hw]
  · pintro principle a r w hw inhabited entire
    pcontradiction
    pintro noSequence
    pcases exists_cartesianProduct(a, a) with ⟨c, product⟩
    pcases (exists_subrelation (fun x y => valueAt r y x))(a, a, c)[product] with ⟨rc, _, hrc⟩
    phave founded : wellFounded(rc, a)
    · papply principle(rc, a, w)[hw]
      pintro ⟨f, fGraph, inA, steps⟩
      papply noSequence
      pexists f
      pconstructor
      · pexact fGraph
      pconstructor
      · pexact inA
      · pintro n m x y succ fx fy
        pexact and_right[and_right[and_left[hrc(y, x),
            and_left[steps(n, m, x, y)[succ, fx, fy]]]]]
    phave sub : subset a a
    · pintro x xa
      pexact xa
    pcases founded(a)[sub, inhabited] with ⟨m, ma, minimal⟩
    pcases entire(m)[ma] with ⟨y, ya, my⟩
    phave ym : y = m := minimal(y)[ya, and_right[hrc(y, m), ⟨ya, ma, my⟩]]
    prw [ym] at my
    phave sequence : ∃ f, functionOn f w ∧ ∀ n x, valueAt f n x ↔ x = m ∧ n ∈ w
    · papply (functionGraph_exists (fun n x => x = m))(w)
      pintro n nw
      pexists m
      pconstructor
      · prefl
      · pintro t tm
        pexact tm
    pcases sequence with ⟨f, fGraph, fValues⟩
    papply noSequence
    pexists f
    pconstructor
    · pexact fGraph
    pconstructor
    · pintro n x fx
      prw [and_left[and_left[fValues(n, x), fx]]]
      pexact ma
    · pintro n k x y succ fx fy
      prw [and_left[and_left[fValues(n, x), fx]], and_left[and_left[fValues(k, y), fy]]]
      pexact my

end ZF

end FOL

end
