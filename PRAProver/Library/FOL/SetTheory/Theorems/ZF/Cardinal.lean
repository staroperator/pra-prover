module

public import PRAProver.Library.FOL.SetTheory.Defs.Cardinal
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Function.Inverse

/-!
# Cardinal comparison and successor cardinals in ZF

This module develops cardinal comparisons by injections and bijections in ZF without the Axiom
of Choice, proves Cantor's theorem and the Cantor–Bernstein theorem, and constructs successor
cardinals for sets that admit initial-ordinal representatives.
-/

pra

namespace FOL

/-!
## Injections, bijections, and initial-ordinal representatives
- `ZF.injectsInto_trans` and `ZF.equinumerous_trans` compose injections and bijections, and
  `ZF.equinumerous_symm` inverts a bijection.
- `ZF.equinumerous_powerset` transports bijections to power sets.
- `ZF.exists_cardinal_equinumerous_of_ordinal` selects the least ordinal in bijection with any
  well-orderable set.
- `ZF.injectsInto_of_relation` collects a functional injective relation into an injection.
-/

namespace ZF

open SetTheory

/-- A bijection from a to b supplies an injection from a to b. -/
fol_theorem injectsInto_of_equinumerous : ZF ⊢ ∀ a b, equinumerous(a, b) → injectsInto(a, b) := by
  pintro a b ⟨f, graph, into, onto⟩
  pexists f
  pconstructor
  · pexact graph
  · pconstructor
    · pexact into
    · pintro x z y hx hz hxy hzy
      pcases onto(y)[into(x, y)[hx, hxy]] with ⟨w, _, _, unique⟩
      prw [unique(x)[hx, hxy], unique(z)[hz, hzy]]

/-- Every bijection has an inverse bijection. -/
fol_theorem equinumerous_symm : ZF ⊢ ∀ a b, equinumerous(a, b) → equinumerous(b, a) := by
  pintro a b ⟨f, bijection⟩
  pcases exists_inverse_of_bijectiveGraph(f, a, b)[bijection] with ⟨g, inverseBijection, _⟩
  pexact ⟨g, inverseBijection⟩

/-- The composition of two graphs has the usual values through the intermediate set. -/
fol_theorem functionGraph_comp : ZF ⊢ ∀ a b f g,
    functionOn f a → functionOn g b →
    (∀ x y, x ∈ a → valueAt f x y → y ∈ b) →
    ∃ h, functionOn h a ∧ ∀ x z,
      valueAt h x z ↔ (∃ y, y ∈ b ∧ valueAt f x y ∧ valueAt g y z) ∧ x ∈ a := by
  pintro a b f g hf hg into
  papply (functionGraph_exists (fun x z =>
    ∃ y, y ∈ b ∧ valueAt f x y ∧ valueAt g y z))(a)
  pintro x hx
  pcases and_right[hf](x)[hx] with ⟨y, hxy, fUnique⟩
  phave hy := into(x, y)[hx, hxy]
  pcases and_right[hg](y)[hy] with ⟨z, hyz, gUnique⟩
  pexists z
  pconstructor
  · pexact ⟨y, hy, hxy, hyz⟩
  · pintro w ⟨v, hv, hxv, hvw⟩
    papply gUnique(w)
    prw [← fUnique(v)[hxv]]
    pexact hvw

/-- Injections compose. -/
fol_theorem injectsInto_trans : ZF ⊢ ∀ a b c, injectsInto(a, b) → injectsInto(b, c) →
    injectsInto(a, c) := by
  pintro a b c ⟨f, hf, fInto, fInj⟩ ⟨g, hg, gInto, gInj⟩
  pcases functionGraph_comp(a, b, f, g)[hf, hg, fInto] with ⟨h, hh, values⟩
  pexists h
  pconstructor
  · pexact hh
  · pconstructor
    · pintro x z hx hxz
      pcases and_left[values(x, z), hxz] with ⟨⟨y, hy, _, hyz⟩, _⟩
      pexact gInto(y, z)[hy, hyz]
    · pintro x w z hx hw hxz hwz
      pcases and_left[values(x, z), hxz] with ⟨⟨y, hy, hxy, hyz⟩, _⟩
      pcases and_left[values(w, z), hwz] with ⟨⟨v, hv, hwv, hvz⟩, _⟩
      prw [gInj(v, y, z)[hv, hy, hvz, hyz]] at hwv
      pexact fInj(x, w, y)[hx, hw, hxy, hwv]

/-- Bijections compose. -/
fol_theorem equinumerous_trans : ZF ⊢ ∀ a b c, equinumerous(a, b) → equinumerous(b, c) →
    equinumerous(a, c) := by
  pintro a b c ⟨f, hf, fInto, fOnto⟩ ⟨g, hg, gInto, gOnto⟩
  pcases functionGraph_comp(a, b, f, g)[hf, hg, fInto] with ⟨h, hh, values⟩
  pexists h
  pconstructor
  · pexact hh
  · pconstructor
    · pintro x z hx hxz
      pcases and_left[values(x, z), hxz] with ⟨⟨y, hy, _, hyz⟩, _⟩
      pexact gInto(y, z)[hy, hyz]
    · pintro z hz
      pcases gOnto(z)[hz] with ⟨y, hy, hyz, gUnique⟩
      pcases fOnto(y)[hy] with ⟨x, hx, hxy, fUnique⟩
      pexists x
      pconstructor
      · pexact hx
      · pconstructor
        · pexact and_right[values(x, z), ⟨⟨y, hy, hxy, hyz⟩, hx⟩]
        · pintro w hw hwz
          pcases and_left[values(w, z), hwz] with ⟨⟨v, hv, hwv, hvz⟩, _⟩
          prw [gUnique(v)[hv, hvz]] at hwv
          pexact fUnique(w)[hw, hwv]

/-- A set in bijection with an infinite set is infinite. -/
fol_theorem infinite_of_equinumerous : ZF ⊢ ∀ a b, infinite(a) → equinumerous(a, b) →
    infinite(b) := by
  pintro a b infinite bij ⟨n, hn, nb⟩
  pexact infinite[⟨n, hn, equinumerous_trans(n, b, a)[nb, equinumerous_symm(a, b)[bij]]⟩]

/-- A relation with one preimage in a for each member of b sends each subset of a to a unique
subset of b by membership in those preimages. -/
fol_theorem powerset_match_exists (P : formula of 2) : ZF ⊢ ∀ a b q s, powerset b q →
    (∀ y, y ∈ b → ∃ x, x ∈ a ∧ P(x, y) ∧ ∀ z, z ∈ a → P(z, y) → z = x) →
    ∃ t, (t ∈ q ∧ ∀ x y, x ∈ a → y ∈ b → P(x, y) → (x ∈ s ↔ y ∈ t)) ∧
      ∀ u, u ∈ q ∧ (∀ x y, x ∈ a → y ∈ b → P(x, y) → (x ∈ s ↔ y ∈ u)) → u = t := by
  pintro a b q s hq preimage
  pcases (separate (fun d y => ∃ x, x ∈ a ∧ P(x, y) ∧ x ∈ s))(b) with ⟨t, ht⟩
  phave sub : subset t b
  · pintro y hy
    pexact and_left[and_left[ht(y), hy]]
  phave membership : ∀ x y, x ∈ a → y ∈ b → P(x, y) → (x ∈ s ↔ y ∈ t)
  · pintro x y hx hy hxy
    pconstructor
    · pintro hxs
      pexact and_right[ht(y), ⟨hy, x, hx, hxy, hxs⟩]
    · pintro hyt
      pcases and_left[ht(y), hyt] with ⟨_, w, hw, hwy, hws⟩
      pcases preimage(y)[hy] with ⟨z, _, _, unique⟩
      prw [unique(x)[hx, hxy], ← unique(w)[hw, hwy]]
      pexact hws
  pexists t
  pconstructor
  · pexact ⟨and_right[hq(t), sub], membership⟩
  · pintro u ⟨hu, same⟩
    papply ZF.extensionality(u, t)
    pintro y
    pconstructor
    · pintro hy
      phave hyb := and_left[hq(u), hu](y)[hy]
      pcases preimage(y)[hyb] with ⟨x, hx, hxy, _⟩
      pexact and_left[membership(x, y)[hx, hyb, hxy], and_right[same(x, y)[hx, hyb, hxy], hy]]
    · pintro hy
      phave hyb := sub(y)[hy]
      pcases preimage(y)[hyb] with ⟨x, hx, hxy, _⟩
      pexact and_left[same(x, y)[hx, hyb, hxy], and_right[membership(x, y)[hx, hyb, hxy], hy]]

/-- The direct images of subsets under a bijection give a bijection of the power sets. -/
fol_theorem equinumerous_powerset : ZF ⊢ ∀ a b p q, equinumerous(a, b) →
    powerset a p → powerset b q → equinumerous(p, q) := by
  pintro a b p q ⟨f, hf, into, onto⟩ hp hq
  phave image : ∀ s, ∃ t,
      (t ∈ q ∧ ∀ x y, x ∈ a → y ∈ b → valueAt f x y → (x ∈ s ↔ y ∈ t)) ∧
      ∀ u, u ∈ q ∧ (∀ x y, x ∈ a → y ∈ b → valueAt f x y → (x ∈ s ↔ y ∈ u)) →
        u = t
  · pintro s
    pexact (powerset_match_exists (fun x y => (valueAt f x y)))(a, b, q, s)[hq, onto]
  phave preimage : ∀ t, ∃ s,
      (s ∈ p ∧ ∀ y x, y ∈ b → x ∈ a → valueAt f x y → (y ∈ t ↔ x ∈ s)) ∧
      ∀ u, u ∈ p ∧ (∀ y x, y ∈ b → x ∈ a → valueAt f x y → (y ∈ t ↔ x ∈ u)) →
        u = s
  · pintro t
    papply (powerset_match_exists (fun y x => (valueAt f x y)))(b, a, p, t)[hp]
    pintro x hx
    pcases and_right[hf](x)[hx] with ⟨y, hxy, funUnique⟩
    pexists y
    pconstructor
    · pexact into(x, y)[hx, hxy]
    · pconstructor
      · pexact hxy
      · pintro z _ hxz
        pexact funUnique(z)[hxz]
  phave direct : ∃ g, functionOn g p ∧ ∀ s t,
      valueAt g s t ↔
        (t ∈ q ∧ ∀ x y, x ∈ a → y ∈ b → valueAt f x y → (x ∈ s ↔ y ∈ t)) ∧ s ∈ p
  · papply (functionGraph_exists (fun s t =>
      t ∈ q ∧ ∀ x y, x ∈ a → y ∈ b → valueAt f x y → (x ∈ s ↔ y ∈ t)))(p)
    pintro s hs
    pexact image(s)
  pcases direct with ⟨g, hg, values⟩
  pexists g
  pconstructor
  · pexact hg
  · pconstructor
    · pintro s t hs hst
      pexact and_left[and_left[and_left[values(s, t), hst]]]
    · pintro t ht
      pcases preimage(t) with ⟨s, ⟨hs, correspond⟩, unique⟩
      pexists s
      pconstructor
      · pexact hs
      · pconstructor
        · papply values(s, t)
          pconstructor
          · pconstructor
            · pexact ht
            · pintro x y hx hy hxy
              phave swapped := correspond(y, x)[hy, hx, hxy]
              pexact ⟨and_right[swapped], and_left[swapped]⟩
          · pexact hs
        · pintro u hu hut
          pcases and_left[values(u, t), hut] with ⟨⟨_, forw⟩, _⟩
          papply unique(u)
          pconstructor
          · pexact hu
          · pintro y x hy hx hxy
            phave swapped := forw(x, y)[hx, hy, hxy]
            pexact ⟨and_right[swapped], and_left[swapped]⟩

/-- The identity on a subset gives an injection into its ambient set. -/
fol_theorem injectsInto_of_subset : ZF ⊢ ∀ a b, subset a b → injectsInto(a, b) := by
  pintro a b sub
  phave idGraph : ∃ f, functionOn f a ∧ ∀ x y,
      valueAt f x y ↔ y = x ∧ x ∈ a
  · papply (functionGraph_exists (fun x y => y = x))(a)
    pintro x hx
    pexists x
    pconstructor
    · prefl
    · pintro y eq
      pexact eq
  pcases idGraph with ⟨f, graph, values⟩
  pexists f
  pconstructor
  · pexact graph
  · pconstructor
    · pintro x y hx hxy
      psubst and_left[and_left[values(x, y), hxy]]
      pexact sub(x)[hx]
    · pintro x z y hx hz hxy hzy
      prw [← and_left[and_left[values(x, y), hxy]], ← and_left[and_left[values(z, y), hzy]]]

/-- A well-orderable set is equinumerous with a cardinal, found by choosing the least
equivalent ordinal. -/
fol_theorem exists_cardinal_equinumerous_of_ordinal : ZF ⊢ ∀ a,
    (∃ i, ordinal i ∧ equinumerous(i, a)) →
    ∃ k, cardinal(k) ∧ equinumerous(k, a) := by
  pintro a existsOrdinal
  pcases (exists_least_ordinal (fun k => equinumerous(k, a)))[existsOrdinal]
    with ⟨k, ok, ka, minimal⟩
  pexists k
  pconstructor
  · pconstructor
    · pexact ok
    · pintro j hjk jk
      pexact minimal(j)[hjk, equinumerous_trans(j, k, a)[jk, ka]]
  · pexact ka

/-- Replacement turns a single-valued injective relation on a into an injection to b. -/
fol_theorem injectsInto_of_relation (R : formula of 2) : ZF ⊢ ∀ a b,
    (∀ x, x ∈ a → ∃ y, y ∈ b ∧ R(x, y) ∧ ∀ t, R(x, t) → t = y) →
    (∀ x z y, x ∈ a → z ∈ a → R(x, y) → R(z, y) → x = z) → injectsInto(a, b) := by
  pintro a b total inj
  phave graph : ∃ f, functionOn f a ∧ ∀ x y, valueAt f x y ↔ R(x, y) ∧ x ∈ a
  · papply (functionGraph_exists R)(a)
    pintro x hx
    pcases total(x)[hx] with ⟨y, _, hy, unique⟩
    pexact ⟨y, hy, unique⟩
  pcases graph with ⟨f, domain, values⟩
  pexists f
  pconstructor
  · pexact domain
  · pconstructor
    · pintro x y hx hv
      pcases total(x)[hx] with ⟨t, ht, _, unique⟩
      psubst unique(y)[and_left[and_left[values(x, y), hv]]]
      pexact ht
    · pintro x z y hx hz hxy hzy
      pexact inj(x, z, y)[hx, hz, and_left[and_left[values(x, y), hxy]],
          and_left[and_left[values(z, y), hzy]]]

/-- A smaller codomain gives the same injection when it contains every value. -/
fol_theorem injectiveGraph_of_values_mem : ZF ⊢ ∀ f a b d, injectiveGraph(f, a, b) →
    (∀ x y, x ∈ a → valueAt f x y → y ∈ d) → injectiveGraph(f, a, d) := by
  pintro f a b d ⟨graph, _, inj⟩ values
  pexact ⟨graph, values, inj⟩

/-- The union of the images of two injections is a common codomain covered by their values. -/
fol_theorem exists_union_of_images : ZF ⊢ ∀ a h p f g, injectiveGraph(f, a, p) →
    injectiveGraph(g, h, p) → ∃ d, subset d p ∧ injectiveGraph(f, a, d) ∧
    injectiveGraph(g, h, d) ∧ ∀ y, y ∈ d →
      (∃ x, x ∈ a ∧ valueAt f x y) ∨ (∃ v, v ∈ h ∧ valueAt g v y) := by
  pintro a h p f g first second
  pcases (separate (fun s y => (∃ x, x ∈ a ∧ valueAt f x y) ∨
    (∃ v, v ∈ h ∧ valueAt g v y)))(p) with ⟨d, members⟩
  phave sub : subset d p
  · pintro y hy
    pexact and_left[and_left[members(y), hy]]
  pexists d
  pconstructor
  · pexact sub
  · pconstructor
    · papply injectiveGraph_of_values_mem(f, a, p, d)[first]
      pintro x y hx xy
      pexact and_right[members(y), ⟨and_left[and_right[first]](x, y)[hx, xy], or_left[⟨x, hx, xy⟩]⟩]
    · pconstructor
      · papply injectiveGraph_of_values_mem(g, h, p, d)[second]
        pintro v y hv vy
        pexact and_right[members(y), ⟨and_left[and_right[second]](v, y)[hv, vy], or_right[⟨v, hv,
            vy⟩]⟩]
      · pintro y hy
        pexact and_right[and_left[members(y), hy]]

/-!
## Cantor's theorem and the Cantor–Bernstein theorem
- `ZF.not_equinumerous_powerset` proves by diagonalization that no set is equinumerous with its
  power set.
- `ZF.equinumerous_of_injectsInto` proves the Cantor–Bernstein theorem from mutual injections by
  taking the relational closure of elements lacking preimages under the reverse map.
- `ZF.mem_or_eq_of_cardinal_injectsInto` compares initial ordinals by injection.
-/

/-- A partial single-valued relation on a set omits at least one of its subsets. -/
fol_theorem exists_subset_omitted (R : formula of 2) : ZF ⊢ ∀ a,
    (∀ x u v, x ∈ a → R(x, u) → R(x, v) → u = v) →
    ∃ d, subset d a ∧ ∀ x, x ∈ a → ¬ R(x, d) := by
  pintro a unique
  pcases (separate (fun s x => ∃ y, R(x, y) ∧ x ∉ y))(a) with ⟨d, diagonal⟩
  pexists d
  pconstructor
  · pintro x hx
    pexact and_left[and_left[diagonal(x), hx]]
  · pintro x hx found
    phave outside : x ∉ d
    · pintro inside
      pcases and_left[diagonal(x), inside] with ⟨_, y, hit, missing⟩
      prw [unique(x, y, d)[hx, hit, found]] at missing
      pexact missing[inside]
    pexact outside[and_right[diagonal(x), ⟨hx, d, found, outside⟩]]

/-- The elements outside their own function values form a subset outside the range of f. -/
fol_theorem exists_subset_not_valueAt : ZF ⊢ ∀ a f, functionOn f a →
    ∃ d, subset d a ∧ ∀ x, x ∈ a → ¬ valueAt f x d := by
  pintro a f graph
  papply (exists_subset_omitted (fun x y => (valueAt f x y)))(a)
  pintro x u v hx hu hv
  pexact valueAt_unique(f, a, x, u, v)[graph, hx, hu, hv]

fol_theorem not_equinumerous_powerset : ZF ⊢ ∀ a p,
    powerset a p → ¬ equinumerous(a, p) := by
  pintro a p power ⟨f, graph, _, onto⟩
  pcases exists_subset_not_valueAt(a, f)[graph] with ⟨d, sub, omitted⟩
  pcases onto(d)[and_right[power(d), sub]] with ⟨x, hx, value, _⟩
  pexact omitted(x)[hx, value]

/-- Close the members of a that satisfy S under R within a. Every member of the resulting set
is a seed or follows by one application of R to another member of the set. -/
fol_theorem exists_relation_closure (S : formula of 1) (R : formula of 2) : ZF ⊢ ∀ a,
    ∃ c, subset c a ∧ ∀ x, x ∈ a → (x ∈ c ↔ S(x) ∨ ∃ z, z ∈ c ∧ R(z, x)) := by
  pintro a
  pcases (separate (fun d x => ∀ s, subset s a →
    (∀ y, y ∈ a → S(y) → y ∈ s) →
    (∀ y z, y ∈ s → z ∈ a → R(y, z) → z ∈ s) → x ∈ s))(a) with ⟨c, hc⟩
  phave subC : subset c a
  · pintro x hx
    pexact and_left[and_left[hc(x), hx]]
  phave seedC : ∀ x, x ∈ a → S(x) → x ∈ c
  · pintro x ha seed
    papply hc(x)
    pconstructor
    · pexact ha
    · pintro s subS seedS stepS
      pexact seedS(x)[ha, seed]
  phave stepC : ∀ x y, x ∈ c → y ∈ a → R(x, y) → y ∈ c
  · pintro x y hx hy hxy
    pcases and_left[hc(x), hx] with ⟨_, all⟩
    papply hc(y)
    pconstructor
    · pexact hy
    · pintro s subS seedS stepS
      pexact stepS(x, y)[all(s)[subS, seedS, stepS], hy, hxy]
  pcases (separate (fun d x => S(x) ∨ ∃ z, z ∈ c ∧ R(z, x)))(a) with ⟨e, he⟩
  phave subE : subset e a
  · pintro x hx
    pexact and_left[and_left[he(x), hx]]
  phave seedE : ∀ x, x ∈ a → S(x) → x ∈ e
  · pintro x ha root
    pexact and_right[he(x), ⟨ha, or_left[root]⟩]
  phave intoC : ∀ x, x ∈ a → (S(x) ∨ ∃ z, z ∈ c ∧ R(z, x)) → x ∈ c
  · pintro x ha (seed | ⟨z, hz, hzx⟩)
    · pexact seedC(x)[ha, seed]
    · pexact stepC(z, x)[hz, ha, hzx]
  phave stepE : ∀ x y, x ∈ e → y ∈ a → R(x, y) → y ∈ e
  · pintro x y hx hy hxy
    pcases and_left[he(x), hx] with ⟨ha, split⟩
    pexact and_right[he(y), ⟨hy, or_right[⟨x, intoC(x)[ha, split], hxy⟩]⟩]
  pexists c
  pconstructor
  · pexact subC
  · pintro x ha
    pconstructor
    · pintro hx
      pcases and_left[hc(x), hx] with ⟨_, all⟩
      pexact and_right[and_left[he(x), all(e)[subE, seedE, stepE]]]
    · pexact intoC(x)[ha]

/-- Injections in both directions yield a bijection. On the closure of the points outside the
range of g under g ∘ f, use f. On the rest of a, use the inverse of g. -/
fol_theorem equinumerous_of_injectsInto : ZF ⊢ ∀ a b,
    injectsInto(a, b) → injectsInto(b, a) → equinumerous(a, b) := by
  pintro a b ⟨f, hf, fInto, fInj⟩ ⟨g, hg, gInto, gInj⟩
  phave closure : ∃ c, subset c a ∧ ∀ x, x ∈ a →
      (x ∈ c ↔ (¬ ∃ y, y ∈ b ∧ valueAt g y x) ∨
        ∃ z, z ∈ c ∧ ∃ y, y ∈ b ∧ valueAt f z y ∧ valueAt g y x)
  · pexact (exists_relation_closure
      (fun x => ¬ ∃ y, y ∈ b ∧ valueAt g y x)
      (fun z x => ∃ y, y ∈ b ∧ valueAt f z y ∧ valueAt g y x))(a)
  pcases closure with ⟨c, sub, closed⟩
  phave step : ∀ x y z, x ∈ c → y ∈ b → valueAt f x y → valueAt g y z → z ∈ c
  · pintro x y z hx hy hxy hyz
    pexact and_right[closed(z)[gInto(y, z)[hy, hyz]], or_right[⟨x, hx, y, hy, hxy, hyz⟩]]
  phave graph : ∃ h, functionOn h a ∧ ∀ x y,
      valueAt h x y ↔
        (y ∈ b ∧ (x ∈ c ∧ valueAt f x y ∨ x ∉ c ∧ valueAt g y x)) ∧ x ∈ a
  · papply (functionGraph_exists (fun x y =>
      y ∈ b ∧ (x ∈ c ∧ valueAt f x y ∨ x ∉ c ∧ valueAt g y x)))(a)
    pintro x hx
    phave cases : x ∈ c ∨ x ∉ c
    · pcontradiction
      pintro neither
      pexact and_left[neither, and_right[neither]]
    pcases cases with inside | outside
    · pcases and_right[hf](x)[hx] with ⟨y, hxy, unique⟩
      pexists y
      pconstructor
      · pexact ⟨fInto(x, y)[hx, hxy], or_left[⟨inside, hxy⟩]⟩
      · pintro z ⟨_, branch⟩
        pcases branch with ⟨_, hxz⟩ | ⟨notIn, _⟩
        · pexact unique(z)[hxz]
        · pexact false_elim[notIn[inside]]
    · phave previous : ∃ y, y ∈ b ∧ valueAt g y x
      · pcontradiction
        pintro root
        pexact outside[and_right[closed(x)[hx], or_left[root]]]
      pcases previous with ⟨y, hy, hyx⟩
      pexists y
      pconstructor
      · pexact ⟨hy, or_right[⟨outside, hyx⟩]⟩
      · pintro z ⟨hzb, branch⟩
        pcases branch with ⟨inC, _⟩ | ⟨_, hzx⟩
        · pexact false_elim[outside[inC]]
        · pexact gInj(z, y, x)[hzb, hy, hzx, hyx]
  pcases graph with ⟨h, hh, values⟩
  pexists h
  pconstructor
  · pexact hh
  · pconstructor
    · pintro x y hx hxy
      pexact and_left[and_left[and_left[values(x, y), hxy]]]
    · pintro y hy
      phave cases : (∃ x, x ∈ c ∧ valueAt f x y) ∨ ¬ ∃ x, x ∈ c ∧ valueAt f x y
      · pcontradiction
        pintro neither
        pexact and_left[neither, and_right[neither]]
      pcases cases with ⟨x, hx, hxy⟩ | omitted
      · phave ha := sub(x)[hx]
        pexists x
        pconstructor
        · pexact ha
        · pconstructor
          · pexact and_right[values(x, y), ⟨⟨hy, or_left[⟨hx, hxy⟩]⟩, ha⟩]
          · pintro z hz hzy
            pcases and_left[values(z, y), hzy] with ⟨⟨_, branch⟩, _⟩
            pcases branch with ⟨_, hfzy⟩ | ⟨outside, hgyz⟩
            · pexact fInj(z, x, y)[hz, ha, hfzy, hxy]
            · pexact false_elim[outside[step(x, y, z)[hx, hy, hxy, hgyz]]]
      · pcases and_right[hg](y)[hy] with ⟨x, hyx, unique⟩
        phave ha := gInto(y, x)[hy, hyx]
        phave outside : x ∉ c
        · pintro hc
          pcases and_left[closed(x)[ha], hc] with root | ⟨z, hz, v, hv, hzv, hvx⟩
          · pexact root[⟨y, hy, hyx⟩]
          · prw [← gInj(y, v, x)[hy, hv, hyx, hvx]] at hzv
            pexact omitted[⟨z, hz, hzv⟩]
        pexists x
        pconstructor
        · pexact ha
        · pconstructor
          · pexact and_right[values(x, y), ⟨⟨hy, or_right[⟨outside, hyx⟩]⟩, ha⟩]
          · pintro z hz hzy
            pcases and_left[values(z, y), hzy] with ⟨⟨_, branch⟩, _⟩
            pcases branch with ⟨hzc, hfzy⟩ | ⟨_, hgyz⟩
            · pexact false_elim[omitted[⟨z, hzc, hfzy⟩]]
            · pexact unique(z)[hgyz]

/-- An injection between two initial ordinals puts the source at or below the target. -/
fol_theorem mem_or_eq_of_cardinal_injectsInto : ZF ⊢ ∀ a b,
    cardinal(a) → cardinal(b) → injectsInto(a, b) → a ∈ b ∨ a = b := by
  pintro a b ⟨oa, minA⟩ ⟨ob, _⟩ ab
  pcases ordinal_trichotomy(a, b)[oa, ob] with lt | eq | gt
  · pexact or_left[lt]
  · pexact or_right[eq]
  · phave ba : injectsInto(b, a)
    · papply injectsInto_of_subset(b, a)
      pintro x hx
      pexact mem_of_mem_of_ordinal(a, b, x)[oa, gt, hx]
    pexact false_elim[minA(b)[gt, equinumerous_of_injectsInto(b, a)[ba, ab]]]

fol_theorem equinumerous_refl : ZF ⊢ ∀ a, equinumerous(a, a) := by
  pintro a
  phave self : injectsInto(a, a)
  · papply injectsInto_of_subset(a, a)
    pintro x hx
    pexact hx
  pexact equinumerous_of_injectsInto(a, a)[self, self]

fol_theorem not_finiteOrdinal_of_infinite : ZF ⊢ ∀ a, infinite(a) → ¬ finiteOrdinal a := by
  pintro a inf finite
  pexact inf[⟨a, finite, equinumerous_refl(a)⟩]

/-- An ordinal strictly below an initial ordinal cannot contain an injection of it. -/
fol_theorem not_injectsInto_of_mem_cardinal : ZF ⊢ ∀ j k,
    cardinal(k) → j ∈ k → ¬ injectsInto(k, j) := by
  pintro j k ⟨ok, initial⟩ below contrary
  phave jk : injectsInto(j, k)
  · papply injectsInto_of_subset(j, k)
    pintro x hx
    pexact mem_of_mem_of_ordinal(k, j, x)[ok, below, hx]
  pexact initial(j)[below, equinumerous_of_injectsInto(j, k)[jk, contrary]]

/-!
## Successor cardinals
- `ZF.injectsInto_powerset` embeds every set into its power set via singletons.
- `ZF.exists_successorCardinal` constructs the successor cardinal `k⁺` from initial-ordinal
  representatives of the power set.
- `ZF.equinumerous_powerset_of_successorCardinal` equates a power set bounded by `k⁺` with `k⁺`.
- `ZF.ordinal_mem_of_injectsInto_cardinal` places an ordinal strictly below `k⁺` whenever it
  injects into `k`.
- `ZF.injectsInto_of_mem_successorCardinal` injects every member of `k⁺` into `k`.
-/

/-- Sending each element to its singleton gives an injection into the power set. -/
fol_theorem injectsInto_powerset : ZF ⊢ ∀ a p, powerset a p → injectsInto(a, p) := by
  pintro a p hp
  phave singletons : ∃ f, functionOn f a ∧ ∀ x s,
      valueAt f x s ↔ unorderedPair x x s ∧ x ∈ a
  · papply (functionGraph_exists (fun x s => (unorderedPair x x s)))(a)
    pintro x hx
    pcases unorderedPair_exists(x, x) with ⟨s, hs⟩
    pexists s
    pconstructor
    · pexact hs
    · pintro t ht
      pexact unorderedPair_unique(x, x, t, s)[ht, hs]
  pcases singletons with ⟨f, hf, values⟩
  pexists f
  pconstructor
  · pexact hf
  · pconstructor
    · pintro x s hx hxs
      pcases and_left[values(x, s), hxs] with ⟨singleton, _⟩
      papply hp(s)
      pintro z hz
      psubst unorderedPair_self_mem(x, s, z)[singleton, hz]
      pexact hx
    · pintro x y s hx hy hxs hys
      phave xs : x ∈ s := unorderedPair_mem_left(x, x, s)[and_left[and_left[values(x, s), hxs]]]
      pexact unorderedPair_self_mem(y, s, x)[and_left[and_left[values(y, s), hys]], xs]

/-- If all sets have cardinal representatives, every cardinal has a successor cardinal.
Cantor's theorem supplies a larger cardinal by taking the representative of the power set. -/
fol_theorem exists_successorCardinal : ZF ⊢
    ∀ k, (∀ a, ∃ j, cardinal(j) ∧ equinumerous(j, a)) →
      cardinal(k) → ∃ s, successorCardinal(k, s) := by
  pintro k representatives card
  pcases ZF.powerSet(k) with ⟨p, power⟩
  pcases representatives(p) with ⟨t, ct, tp⟩
  phave pt := equinumerous_symm(t, p)[tp]
  phave kt : injectsInto(k, t) := injectsInto_trans(k, p, t)[injectsInto_powerset(k, p)[power],
      injectsInto_of_equinumerous(p, t)[pt]]
  phave larger : ∃ s, ordinal s ∧ cardinal(s) ∧ k ∈ s
  · pcases mem_or_eq_of_cardinal_injectsInto(k, t)[card, ct, kt] with lt | eq
    · pexact ⟨t, and_left[ct], ct, lt⟩
    · prw [← eq] at tp
      pexact false_elim[not_equinumerous_powerset(k, p)[power, tp]]
  pcases (exists_least_ordinal (fun s => cardinal(s) ∧ k ∈ s))[larger]
    with ⟨s, _, ⟨cs, ks⟩, noMiddle⟩
  pexists s
  pconstructor
  · pexact card
  · pconstructor
    · pexact cs
    · pconstructor
      · pexact ks
      · pintro j js kj cj
        pexact noMiddle(j)[js, ⟨cj, kj⟩]

/-- Between a cardinal and its successor, every cardinal equals an endpoint. -/
fol_theorem eq_or_eq_of_successorCardinal : ZF ⊢ ∀ k j s, successorCardinal(k, s) →
    cardinal(j) → injectsInto(k, j) → injectsInto(j, s) → k = j ∨ j = s := by
  pintro k j s ⟨ck, cs, _, noMiddle⟩ cj kj js
  pcases mem_or_eq_of_cardinal_injectsInto(k, j)[ck, cj, kj] with lt | eq
  · pcases mem_or_eq_of_cardinal_injectsInto(j, s)[cj, cs, js] with mid | eq
    · pexact false_elim[noMiddle(j)[mid, lt, cj]]
    · pexact or_right[eq]
  · pexact or_left[eq]

/-- If the power set of k embeds into the successor of k, it has exactly that size. -/
fol_theorem equinumerous_powerset_of_successorCardinal : ZF ⊢
    ∀ k s p, (∀ a, ∃ j, cardinal(j) ∧ equinumerous(j, a)) →
      successorCardinal(k, s) → powerset k p → injectsInto(p, s) → equinumerous(s, p) := by
  pintro k s p representatives next power ps
  pcases representatives(p) with ⟨j, card, jp⟩
  phave kj : injectsInto(k, j) := injectsInto_trans(k, p, j)[injectsInto_powerset(k, p)[power],
      injectsInto_of_equinumerous(p, j)[equinumerous_symm(j, p)[jp]]]
  phave js : injectsInto(j, s) :=
      injectsInto_trans(j, p, s)[injectsInto_of_equinumerous(j, p)[jp], ps]
  pcases eq_or_eq_of_successorCardinal(k, j, s)[next, card, kj, js] with small | large
  · prw [← small] at jp
    pexact false_elim[not_equinumerous_powerset(k, p)[power, jp]]
  · prw [← large]
    pexact jp

/-- An ordinal which injects into a smaller cardinal lies below the larger cardinal. -/
fol_theorem ordinal_mem_of_injectsInto_cardinal : ZF ⊢ ∀ i k s,
    ordinal i → cardinal(k) → cardinal(s) → k ∈ s → injectsInto(i, k) → i ∈ s := by
  pintro i k s oi ck cs ks ik
  phave os : ordinal s := and_left[cs]
  pcases ordinal_trichotomy(i, s)[oi, os] with lt | eqOrGt
  · pexact lt
  · phave sk : injectsInto(s, k)
    · pcases eqOrGt with eq | gt
      · prw [← eq]
        pexact ik
      · papply injectsInto_trans(s, i, k)
        · papply injectsInto_of_subset(s, i)
          pintro x hx
          pexact mem_of_mem_of_ordinal(i, s, x)[oi, gt, hx]
        · pexact ik
    pcases mem_or_eq_of_cardinal_injectsInto(s, k)[cs, ck, sk] with cycle | same
    · pexact false_elim[not_mem_self(s)[mem_of_mem_of_ordinal(s, k, s)[os, ks, cycle]]]
    · prw [← same] at ks
      pexact false_elim[not_mem_self(s)[ks]]

/-- Every member of the successor cardinal of k injects into k. -/
fol_theorem injectsInto_of_mem_successorCardinal : ZF ⊢ ∀ k s i, successorCardinal(k, s) →
    i ∈ s → injectsInto(i, k) := by
  pintro k s i ⟨ck, cs, ks, between⟩ hi
  phave os : ordinal s := and_left[cs]
  phave oi : ordinal i := ordinal_of_mem(s, i)[os, hi]
  pcases exists_cardinal_equinumerous_of_ordinal(i)[⟨i, oi, equinumerous_refl(i)⟩]
      with ⟨j, cj, ji⟩
  phave ij : injectsInto(i, j) := injectsInto_of_equinumerous(i, j)[equinumerous_symm(j, i)[ji]]
  phave js : j ∈ s
  · pcases ordinal_trichotomy(j, s)[and_left[cj], os] with lt | eq | gt
    · pexact lt
    · prw [eq] at ji
      pexact false_elim[not_injectsInto_of_mem_cardinal(i, s)[cs, hi,
          injectsInto_of_equinumerous(s, i)[ji]]]
    · phave sj : injectsInto(s, j)
      · papply injectsInto_of_subset(s, j)
        pintro x hx
        pexact mem_of_mem_of_ordinal(j, s, x)[and_left[cj], gt, hx]
      pexact false_elim[not_injectsInto_of_mem_cardinal(i, s)[cs, hi,
          injectsInto_trans(s, j, i)[sj, injectsInto_of_equinumerous(j, i)[ji]]]]
  pcases ordinal_trichotomy(j, k)[and_left[cj], and_left[ck]] with lt | eq | gt
  · papply injectsInto_trans(i, j, k)[ij]
    papply injectsInto_of_subset(j, k)
    pintro x hx
    pexact mem_of_mem_of_ordinal(k, j, x)[and_left[ck], lt, hx]
  · prw [← eq]
    pexact ij
  · pexact false_elim[between(j)[js, gt, cj]]

end ZF

end FOL

end
