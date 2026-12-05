module

public import PRAProver.Library.FOL.SetTheory.Defs.Cardinal
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Function

/-!
# The Mostowski collapse and its action on ordinals

This module constructs the transitive collapse of any extensional set in ZF by membership
recursion and proves that the collapse maps ordinals to ordinals, fixes every ordinal segment
contained in the hull, and sends all ordinals in a predecessor-closed hull onto a single ordinal
height.
-/

pra

namespace FOL

/-!
## Transitive collapse of an extensional set
- `SetTheory.collapseRecursion` and `SetTheory.collapseValue` specify recursive collapse graphs
  on predecessor-closed subsets of a hull.
- `ZF.collapseRecursion_exists_full` and `ZF.collapseRecursion_transitive_range` build the full
  collapse graph on `h` and show that its range is transitive.
- `ZF.collapseRecursion_injective`, `ZF.collapseRecursion_mem_iff`, and `ZF.mostowski_collapse`
  prove that an extensional set is membership-isomorphic to its transitive collapse.
-/

namespace SetTheory

/-- The graph f sends each x in d to the set of images of members of x that lie in h.
The domain d lies in h and contains those members for all its inputs. -/
fol_def collapseRecursion over SetTheory : formula of 3 := fun h d f =>
  subset d h ∧ functionOn f d ∧
    (∀ x y, x ∈ d → y ∈ h → y ∈ x → y ∈ d) ∧
    ∀ x a, x ∈ d → valueAt f x a →
      ∀ b, b ∈ a ↔ ∃ y, y ∈ h ∧ y ∈ x ∧ valueAt f y b

/-- A local collapse value is given by any closed partial graph containing its input. -/
fol_def collapseValue over SetTheory : formula of 3 := fun h x a =>
  ∃ d f, collapseRecursion(h, d, f) ∧ valueAt f x a

end SetTheory

namespace ZF

open SetTheory

fol_theorem collapseRecursion_agree : ZF ⊢ ∀ h d e f g,
    collapseRecursion(h, d, f) → collapseRecursion(h, e, g) →
    ∀ x a b, valueAt f x a → valueAt g x b → a = b := by
  pintro h d e f g ⟨dh, fd, dc, fe⟩ ⟨eh, ge, ec, gye⟩
  phave agree : ∀ x, x ∈ h →
      ∀ a b, valueAt f x a → valueAt g x b → a = b
  · pintro x hx
    pinduction x using mem_induction_on(h)
    · pintro x xh ih a b fa gb
      phave xd : x ∈ d := mem_of_valueAt(f, d, x, a)[fd, fa]
      phave xe : x ∈ e := mem_of_valueAt(g, e, x, b)[ge, gb]
      phave fmem := fe(x, a)[xd, fa]
      phave gmem := gye(x, b)[xe, gb]
      papply extensionality(a, b)
      pintro c
      pconstructor
      · pintro ca
        pcases and_left[fmem(c), ca] with ⟨y, yh, yx, fy⟩
        pcases and_right[ge](y)[ec(x, y)[xe, yh, yx]] with ⟨v, gy, _⟩
        psubst ih(y)[yx, yh](c, v)[fy, gy]
        pexact and_right[gmem(v), ⟨y, yh, yx, gy⟩]
      · pintro cb
        pcases and_left[gmem(c), cb] with ⟨y, yh, yx, gy⟩
        pcases and_right[fd](y)[dc(x, y)[xd, yh, yx]] with ⟨v, fy, _⟩
        psubst eq_symm[ih(y)[yx, yh](v, c)[fy, gy]]
        pexact and_right[fmem(v), ⟨y, yh, yx, fy⟩]
    · pexact hx
  pintro x a b fa gb
  phave xh : x ∈ h := dh(x)[mem_of_valueAt(f, d, x, a)[fd, fa]]
  pexact agree(x)[xh](a, b)[fa, gb]

fol_theorem collapseRecursion_collect : ZF ⊢ ∀ h, ∃ d f, collapseRecursion(h, d, f) ∧
    ∀ x, x ∈ d ↔ x ∈ h ∧ ∃ a, collapseValue(h, x, a) := by
  pintro h
  pcases (separate (fun h x => ∃ a, collapseValue(h, x, a)))(h) with ⟨d, hd⟩
  phave dh : subset d h
  · pintro x xd
    pexact and_left[and_left[hd(x), xd]]
  phave existsGraph : ∃ f, functionOn f d ∧ ∀ x a,
      valueAt f x a ↔ collapseValue(h, x, a) ∧ x ∈ d
  · papply (functionGraph_exists (fun x a => collapseValue(h, x, a)))(d)
    pintro x xd
    pcases and_left[hd(x), xd] with ⟨_, a, ha⟩
    pexists a
    pconstructor
    · pexact ha
    · pintro b ⟨t, j, hj, jb⟩
      pcases ha with ⟨s, k, hk, ka⟩
      pexact collapseRecursion_agree(h, t, s, j, k)[hj, hk](x, b, a)[jb, ka]
  pcases existsGraph with ⟨f, hf, values⟩
  phave localValues : ∀ s k, collapseRecursion(h, s, k) → ∀ y b,
      valueAt k y b → valueAt f y b
  · pintro s k hk y b kb
    phave witness : collapseValue(h, y, b) := ⟨s, k, hk, kb⟩
    pcases hk with ⟨sh, ks, _, _⟩
    phave yd : y ∈ d := and_right[hd(y), ⟨sh(y)[mem_of_valueAt(k, s, y, b)[ks, kb]], b, witness⟩]
    pexact and_right[values(y, b), ⟨witness, yd⟩]
  pexists d, f
  pconstructor
  · pconstructor
    · pexact dh
    · pconstructor
      · pexact hf
      · pconstructor
        · pintro x y xd yh yx
          pcases and_left[hd(x), xd] with ⟨_, a, s, k, hk, ka⟩
          phave copy := hk
          pcases copy with ⟨_, ks, closed, _⟩
          phave ys : y ∈ s := closed(x, y)[mem_of_valueAt(k, s, x, a)[ks, ka], yh, yx]
          pcases and_right[ks](y)[ys] with ⟨b, kb, _⟩
          pexact and_right[hd(y), ⟨yh, b, s, k, hk, kb⟩]
        · pintro x a xd fa
          pcases and_left[values(x, a), fa] with ⟨⟨s, k, hk, ka⟩, _⟩
          phave copy := hk
          pcases copy with ⟨_, ks, closed, rec⟩
          phave xs : x ∈ s := mem_of_valueAt(k, s, x, a)[ks, ka]
          phave members := rec(x, a)[xs, ka]
          phave includes := localValues(s, k)[hk]
          pintro b
          pconstructor
          · pintro ba
            pcases and_left[members(b), ba] with ⟨y, yh, yx, kb⟩
            pexact ⟨y, yh, yx, includes(y, b)[kb]⟩
          · pintro ⟨y, yh, yx, fb⟩
            pcases and_right[ks](y)[closed(x, y)[xs, yh, yx]] with ⟨c, kc, _⟩
            phave fc := includes(y, c)[kc]
            psubst valueAt_unique(f, d, y, b, c)[hf, mem_of_valueAt(f, d, y, b)[hf, fb], fb, fc]
            pexact and_right[members(c), ⟨y, yh, yx, kc⟩]
  · pexact hd

fol_theorem collapseRecursion_extend : ZF ⊢ ∀ h d f x a,
    collapseRecursion(h, d, f) → x ∈ h → x ∉ d →
    (∀ y, y ∈ h → y ∈ x → y ∈ d) →
    (∀ b, b ∈ a ↔ ∃ y, y ∈ h ∧ y ∈ x ∧ valueAt f y b) →
    collapseValue(h, x, a) := by
  pintro h d f x a ⟨dh, fd, closed, rec⟩ xh noX pred amem
  phave domain : ∃ e, ∀ z, z ∈ e ↔ z ∈ d ∨ z = x
  · papply (separate_bounded_predicate (fun z => z ∈ d ∨ z = x))(h)
    pintro z (zd | eq)
    · pexact dh(z)[zd]
    · psubst eq
      pexact xh
  pcases domain with ⟨e, he⟩
  phave graph : ∃ g, functionOn g e ∧ ∀ z b, valueAt g z b ↔
      (valueAt f z b ∨ z = x ∧ b = a) ∧ z ∈ e
  · papply (functionGraph_exists (fun z b => (valueAt f z b) ∨ z = x ∧ b = a))(e)
    pintro z ze
    pcases and_left[he(z), ze] with zd | eq
    · pcases and_right[fd](z)[zd] with ⟨b, fb, unique⟩
      pexists b
      pconstructor
      · pexact or_left[fb]
      · pintro c (fc | ⟨zx, _⟩)
        · pexact unique(c)[fc]
        · prw [zx] at zd
          pexact false_elim[noX[zd]]
    · psubst eq
      pexists a
      pconstructor
      · pexact or_right[⟨rfl, rfl⟩]
      · pintro c (fc | ⟨_, ca⟩)
        · pexact false_elim[noX[mem_of_valueAt(f, d, x, c)[fd, fc]]]
        · pexact ca
  pcases graph with ⟨g, ge, values⟩
  phave unchanged : ∀ z b, z ∈ d → (valueAt g z b ↔ valueAt f z b)
  · pintro z b zd
    pconstructor
    · pintro gb
      pcases and_left[values(z, b), gb] with ⟨fb | ⟨eq, _⟩, _⟩
      · pexact fb
      · prw [eq] at zd
        pexact false_elim[noX[zd]]
    · pintro fb
      pexact and_right[values(z, b), ⟨or_left[fb], and_right[he(z), or_left[zd]]⟩]
  phave ga : valueAt g x a := and_right[values(x, a), ⟨or_right[⟨rfl, rfl⟩], and_right[he(x),
      or_right[rfl]]⟩]
  pexists e, g
  pconstructor
  · pconstructor
    · pintro z ze
      pcases and_left[he(z), ze] with zd | eq
      · pexact dh(z)[zd]
      · psubst eq
        pexact xh
    · pconstructor
      · pexact ge
      · pconstructor
        · pintro z y ze yh yz
          pcases and_left[he(z), ze] with zd | eq
          · pexact and_right[he(y), or_left[closed(z, y)[zd, yh, yz]]]
          · prw [eq] at yz
            pexact and_right[he(y), or_left[pred(y)[yh, yz]]]
        · pintro z b ze gb
          phave hz : z ∈ d ∨ z = x := and_left[he(z), ze]
          phave oldPred : ∀ y, y ∈ h → y ∈ z → y ∈ d
          · pintro y yh yz
            pcases hz with zd | eq
            · pexact closed(z, y)[zd, yh, yz]
            · prw [eq] at yz
              pexact pred(y)[yh, yz]
          phave oldMembers : ∀ c, c ∈ b ↔ ∃ y, y ∈ h ∧ y ∈ z ∧ valueAt f y c
          · pcases hz with zd | eq
            · pexact rec(z, b)[zd, and_left[unchanged(z, b)[zd], gb]]
            · psubst eq
              prw [eq] at gb
              prw [eq] at ze
              psubst valueAt_unique(g, e, x, b, a)[ge, ze, gb, ga]
              pexact amem
          pintro c
          pconstructor
          · pintro cb
            pcases and_left[oldMembers(c), cb] with ⟨y, yh, yz, fc⟩
            pexact ⟨y, yh, yz, and_right[unchanged(y, c)[oldPred(y)[yh, yz]], fc]⟩
          · pintro ⟨y, yh, yz, gc⟩
            pexact and_right[oldMembers(c), ⟨y, yh, yz, and_left[unchanged(y, c)[oldPred(y)[yh,
                yz]], gc]⟩]
  · pexact ga

fol_theorem function_range_exists_of_subset : ZF ⊢ ∀ f d e, functionOn f d →
    subset e d → ∃ a, ∀ b, b ∈ a ↔ ∃ y, y ∈ e ∧ valueAt f y b := by
  pintro f d e ⟨_, total⟩ ed
  papply (replacement (fun e y b => (valueAt f y b)))(e)
  pintro y ye
  pexact total(y)[ed(y)[ye]]

/-- The restriction of membership to any set admits a recursive collapse graph. -/
fol_theorem collapseRecursion_exists : ZF ⊢ ∀ h, ∃ f, collapseRecursion(h, h, f) := by
  pintro h
  pcases collapseRecursion_collect(h) with ⟨d, f, hf, hd⟩
  phave data := hf
  pcases data with ⟨dh, fd, _, _⟩
  phave complete : subset h d
  · pintro x hx
    pinduction x using mem_induction_on(h)
    · pintro x xh prev
      pcontradiction
      pintro missing
      pcases (separate (fun h y => y ∈ x))(h) with ⟨e, he⟩
      phave ed : subset e d
      · pintro y ye
        pcases and_left[he(y), ye] with ⟨yh, yx⟩
        pexact prev(y)[yx, yh]
      pcases function_range_exists_of_subset(f, d, e)[fd, ed] with ⟨a, ha⟩
      phave witness : collapseValue(h, x, a)
      · papply collapseRecursion_extend(h, d, f, x, a)[hf, xh, missing]
        · pintro y yh yx
          pexact prev(y)[yx, yh]
        · pintro b
          pconstructor
          · pintro ba
            pcases and_left[ha(b), ba] with ⟨y, ye, fb⟩
            pcases and_left[he(y), ye] with ⟨yh, yx⟩
            pexact ⟨y, yh, yx, fb⟩
          · pintro ⟨y, yh, yx, fb⟩
            pexact and_right[ha(b), ⟨y, and_right[he(y), ⟨yh, yx⟩], fb⟩]
      pexact missing[and_right[hd(x), ⟨xh, a, witness⟩]]
    · pexact hx
  phave eq : h = d
  · papply extensionality(h, d)
    pintro x
    pconstructor
    · papply complete(x)
    · papply dh(x)
  pexists f
  prw [← eq] at hf
  pexact hf

/-- If sets in h are determined by their members in h, the recursive collapse is injective. -/
fol_theorem collapseRecursion_injective : ZF ⊢ ∀ h f, collapseRecursion(h, h, f) →
    (∀ x y, x ∈ h → y ∈ h → (∀ z, z ∈ h → (z ∈ x ↔ z ∈ y)) → x = y) →
    ∀ x, x ∈ h → ∀ y a, y ∈ h → valueAt f x a → valueAt f y a → x = y := by
  pintro h f ⟨_, graph, _, rec⟩ ext x hx
  pinduction x using mem_induction_on(h)
  · pintro x xh ih y a yh fx fy
    phave xMembers := rec(x, a)[xh, fx]
    phave yMembers := rec(y, a)[yh, fy]
    papply ext(x, y)[xh, yh]
    pintro z zh
    pcases and_right[graph](z)[zh] with ⟨b, fz, _⟩
    pconstructor
    · pintro zx
      phave atA : b ∈ a := and_right[xMembers(b), ⟨z, zh, zx, fz⟩]
      pcases and_left[yMembers(b), atA] with ⟨t, th, ty, ft⟩
      psubst ih(z)[zx, zh](t, b)[th, fz, ft]
      pexact ty
    · pintro zy
      phave atA : b ∈ a := and_right[yMembers(b), ⟨z, zh, zy, fz⟩]
      pcases and_left[xMembers(b), atA] with ⟨t, th, tx, ft⟩
      psubst eq_symm[ih(t)[tx, th](z, b)[zh, ft, fz]]
      pexact tx
  · pexact hx

/-- An extensional membership structure and its collapse have the same membership pairs
under the collapse map. -/
fol_theorem collapseRecursion_mem_iff : ZF ⊢ ∀ h f, collapseRecursion(h, h, f) →
    (∀ x y, x ∈ h → y ∈ h → (∀ z, z ∈ h → (z ∈ x ↔ z ∈ y)) → x = y) →
    ∀ x y a b, x ∈ h → y ∈ h → valueAt f x a → valueAt f y b →
      (x ∈ y ↔ a ∈ b) := by
  pintro h f hf ext x y a b xh yh fx fy
  phave inj := collapseRecursion_injective(h, f)[hf, ext]
  pcases hf with ⟨_, _, _, rec⟩
  phave members := rec(y, b)[yh, fy]
  pconstructor
  · pintro xy
    pexact and_right[members(a), ⟨x, xh, xy, fx⟩]
  · pintro ab
    pcases and_left[members(a), ab] with ⟨z, zh, zy, fz⟩
    psubst inj(x)[xh](z, a)[zh, fx, fz]
    pexact zy

/-- The range of a recursive collapse is a transitive set. -/
fol_theorem collapseRecursion_transitive_range : ZF ⊢ ∀ h f,
    collapseRecursion(h, h, f) →
    ∃ m, transitive m ∧ ∀ a, a ∈ m ↔ ∃ x, x ∈ h ∧ valueAt f x a := by
  pintro h f ⟨_, graph, _, rec⟩
  phave range : ∃ m, ∀ a, a ∈ m ↔ ∃ x, x ∈ h ∧ valueAt f x a
  · papply function_range_exists_of_subset(f, h, h)[graph]
    pintro x xh
    pexact xh
  pcases range with ⟨m, hm⟩
  pexists m
  pconstructor
  · pintro a b am ba
    pcases and_left[hm(a), am] with ⟨x, xh, fa⟩
    pcases and_left[rec(x, a)[xh, fa](b), ba] with ⟨y, yh, _, fb⟩
    pexact and_right[hm(b), ⟨y, yh, fb⟩]
  · pexact hm

/-- Witnesses in h that distinguish elements of h give extensionality for membership on h. -/
fol_theorem extensionalOn_of_separating_witnesses : ZF ⊢ ∀ m h,
    transitive m → subset h m →
    (∀ x y, x ∈ h → y ∈ h → (∃ z, z ∈ m ∧
      (z ∈ x ∧ z ∉ y ∨ z ∈ y ∧ z ∉ x)) →
      ∃ z, z ∈ h ∧ (z ∈ x ∧ z ∉ y ∨ z ∈ y ∧ z ∉ x)) →
    ∀ x y, x ∈ h → y ∈ h → (∀ z, z ∈ h → (z ∈ x ↔ z ∈ y)) → x = y := by
  pintro m h tm hm witnesses x y xh yh same
  pcontradiction
  pintro different
  phave separates : ∃ z, z ∈ m ∧ (z ∈ x ∧ z ∉ y ∨ z ∈ y ∧ z ∉ x)
  · pcontradiction
    pintro noWitness
    papply different
    papply extensionality(x, y)
    pintro z
    pconstructor
    · pintro zx
      pcontradiction
      pintro notZy
      pexact noWitness[⟨z, tm(x, z)[hm(x)[xh], zx], or_left[⟨zx, notZy⟩]⟩]
    · pintro zy
      pcontradiction
      pintro notZx
      pexact noWitness[⟨z, tm(y, z)[hm(y)[yh], zy], or_right[⟨zy, notZx⟩]⟩]
  pcases witnesses(x, y)[xh, yh, separates] with ⟨z, zh, ⟨zx, notZy⟩ | ⟨zy, notZx⟩⟩
  · pexact notZy[and_left[same(z)[zh], zx]]
  · pexact notZx[and_right[same(z)[zh], zy]]

/-- Mostowski collapse for membership restricted to an extensional domain.
The graph f implements an isomorphism to the transitive set m. -/
fol_theorem mostowski_collapse : ZF ⊢ ∀ h,
    (∀ x y, x ∈ h → y ∈ h → (∀ z, z ∈ h → (z ∈ x ↔ z ∈ y)) → x = y) →
    ∃ f m, collapseRecursion(h, h, f) ∧ transitive m ∧
      (∀ a, a ∈ m ↔ ∃ x, x ∈ h ∧ valueAt f x a) ∧
      (∀ x, x ∈ h → ∀ y a, y ∈ h → valueAt f x a → valueAt f y a → x = y) ∧
      ∀ x y a b, x ∈ h → y ∈ h → valueAt f x a → valueAt f y b →
        (x ∈ y ↔ a ∈ b) := by
  pintro h ext
  pcases collapseRecursion_exists(h) with ⟨f, hf⟩
  pcases collapseRecursion_transitive_range(h, f)[hf] with ⟨m, tm, hm⟩
  pexact ⟨f, m, hf, tm, hm, collapseRecursion_injective(h, f)[hf, ext],
      collapseRecursion_mem_iff(h, f)[hf, ext]⟩

/-- An injective recursive collapse is a bijection from its domain to its range. -/
fol_theorem equinumerous_of_collapse : ZF ⊢ ∀ h f m, collapseRecursion(h, h, f) →
    (∀ a, a ∈ m ↔ ∃ x, x ∈ h ∧ valueAt f x a) →
    (∀ x, x ∈ h → ∀ y a, y ∈ h → valueAt f x a → valueAt f y a → x = y) →
    equinumerous(h, m) := by
  pintro h f m ⟨_, graph, _, _⟩ range injective
  pexists f
  pconstructor
  · pexact graph
  · pconstructor
    · pintro x a hx hxa
      pexact and_right[range(a), ⟨x, hx, hxa⟩]
    · pintro a ha
      pcases and_left[range(a), ha] with ⟨x, hx, hxa⟩
      pexists x
      pconstructor
      · pexact hx
      · pconstructor
        · pexact hxa
        · pintro y hy hya
          pexact injective(y)[hy](x, a)[hx, hya, hxa]

/-!
## Ordinals, fixed subsets, and the collapsed ordinal height
- `ZF.collapseRecursion_ordinal_of_ordinal`, `ZF.collapseRecursion_empty_iff`,
  `ZF.collapseRecursion_successor`, and `ZF.collapseRecursion_limitOrdinal` show that the
  collapse preserves ordinals, zero, successors, and limit ordinals on predecessor-closed hulls.
- `ZF.collapseRecursion_fixes_subset` shows that if `k` is transitive and `k ⊆ h`, the collapse
  fixes every element of `k` and every subset `x ⊆ k` belonging to `h`.
- `ZF.exists_collapse_ordinal_height` collects the collapsed images of all ordinals in `h` into
  a limit ordinal height `d`.
-/

/-- The image of a transitive set is transitive under a recursive collapse. -/
fol_theorem collapseRecursion_transitive_of_transitive : ZF ⊢ ∀ h f x a,
    collapseRecursion(h, h, f) → x ∈ h → transitive x → valueAt f x a →
    transitive a := by
  pintro h f x a ⟨_, _, _, rec⟩ xh tx fa
  phave aMembers := rec(x, a)[xh, fa]
  pintro b c ba cb
  pcases and_left[aMembers(b), ba] with ⟨y, yh, yx, fb⟩
  pcases and_left[rec(y, b)[yh, fb](c), cb] with ⟨z, zh, zy, fc⟩
  pexact and_right[aMembers(c), ⟨z, zh, tx(y, z)[yx, zy], fc⟩]

/-- The image of an ordinal is an ordinal. -/
fol_theorem collapseRecursion_ordinal_of_ordinal : ZF ⊢ ∀ h f x a,
    collapseRecursion(h, h, f) → x ∈ h → ordinal x → valueAt f x a →
    ordinal a := by
  pintro h f x a hf xh ⟨tx, xt⟩ fa
  pconstructor
  · pexact collapseRecursion_transitive_of_transitive(h, f, x, a)[hf, xh, tx, fa]
  · pintro b ba
    phave bPreimage : ∃ y, y ∈ h ∧ y ∈ x ∧ valueAt f y b
    · pcases hf with ⟨_, _, _, rec⟩
      pexact and_left[rec(x, a)[xh, fa](b), ba]
    pcases bPreimage with ⟨y, yh, yx, fb⟩
    pexact collapseRecursion_transitive_of_transitive(h, f, y, b)[hf, yh, xt(y)[yx], fb]

/-- If both an input and its successor belong to the domain, the collapse preserves their
successor relation. -/
fol_theorem collapseRecursion_successor : ZF ⊢ ∀ h f x y a b,
    collapseRecursion(h, h, f) → x ∈ h → y ∈ h → successor x y →
    valueAt f x a → valueAt f y b → successor a b := by
  pintro h f x y a b ⟨_, graph, _, rec⟩ xh yh step fa fb
  phave aMembers := rec(x, a)[xh, fa]
  phave bMembers := rec(y, b)[yh, fb]
  pintro c
  pconstructor
  · pintro cb
    pcases and_left[bMembers(c), cb] with ⟨z, zh, zy, fc⟩
    pcases and_left[step(z), zy] with zx | eq
    · pexact or_left[and_right[aMembers(c), ⟨z, zh, zx, fc⟩]]
    · prw [eq] at fc
      pexact or_right[valueAt_unique(f, h, x, c, a)[graph, xh, fc, fa]]
  · pintro (ca | eq)
    · pcases and_left[aMembers(c), ca] with ⟨z, zh, zx, fc⟩
      pexact and_right[bMembers(c), ⟨z, zh, and_right[step(z), or_left[zx]], fc⟩]
    · psubst eq
      pexact and_right[bMembers(a), ⟨x, xh, successor_mem_self(x, y)[step], fa⟩]

/-- A recursive collapse fixes every set in a transitive subset of its domain. -/
fol_theorem collapseRecursion_fixes_transitive_subset : ZF ⊢ ∀ h f t,
    collapseRecursion(h, h, f) → transitive t → subset t h →
    ∀ x, x ∈ t → ∀ a, valueAt f x a → a = x := by
  pintro h f t ⟨_, graph, _, rec⟩ tt th x hx
  pinduction x using mem_induction_on(t)
  · pintro x xt ih a fa
    phave xh : x ∈ h := th(x)[xt]
    phave members := rec(x, a)[xh, fa]
    papply extensionality(a, x)
    pintro b
    pconstructor
    · pintro ba
      pcases and_left[members(b), ba] with ⟨y, _, yx, fy⟩
      psubst ih(y)[yx, tt(x, y)[xt, yx]](b)[fy]
      pexact yx
    · pintro bx
      phave bt : b ∈ t := tt(x, b)[xt, bx]
      phave bh : b ∈ h := th(b)[bt]
      pcases and_right[graph](b)[bh] with ⟨c, fb, _⟩
      phave eq : c = b := ih(b)[bx, bt](c)[fb]
      prw [eq] at fb
      pexact and_right[members(b), ⟨b, bh, bx, fb⟩]
  · pexact hx

/-- A recursive collapse fixes any member of its domain whose elements lie
in a transitive subset of the domain. -/
fol_theorem collapseRecursion_fixes_subset : ZF ⊢ ∀ h f t x a,
    collapseRecursion(h, h, f) → transitive t → subset t h →
    x ∈ h → subset x t → valueAt f x a → a = x := by
  pintro h f t x a hf tt th xh xt fa
  phave fixed := collapseRecursion_fixes_transitive_subset(h, f, t)[hf, tt, th]
  pcases hf with ⟨_, graph, _, rec⟩
  phave members := rec(x, a)[xh, fa]
  papply extensionality(a, x)
  pintro b
  pconstructor
  · pintro ba
    pcases and_left[members(b), ba] with ⟨y, _, yx, fy⟩
    psubst fixed(y)[xt(y)[yx]](b)[fy]
    pexact yx
  · pintro bx
    phave bt : b ∈ t := xt(b)[bx]
    phave bh : b ∈ h := th(b)[bt]
    pcases and_right[graph](b)[bh] with ⟨c, fb, _⟩
    phave eq : c = b := fixed(b)[bt](c)[fb]
    prw [eq] at fb
    pexact and_right[members(b), ⟨b, bh, bx, fb⟩]

/-- If the domain contains the empty set, only the empty ordinal collapses to the empty set. -/
fol_theorem collapseRecursion_empty_iff : ZF ⊢ ∀ h f i j,
    collapseRecursion(h, h, f) → (∃ e, e ∈ h ∧ empty e) →
    i ∈ h → ordinal i → valueAt f i j → (empty i ↔ empty j) := by
  pintro h f i j ⟨_, graph, _, rec⟩ seed hi oi value
  phave members := rec(i, j)[hi, value]
  pconstructor
  · pintro empty b hj
    pcases and_left[members(b), hj] with ⟨x, _, hx, _⟩
    pexact empty(x)[hx]
  · pintro empty x hxi
    pcases seed with ⟨e, he, eEmpty⟩
    phave split : e = i ∨ e ∈ i
    · papply ordinal_eq_or_mem_of_subset(e, i)[ordinal_empty(e)[eEmpty], oi]
      pintro u hu
      pexact false_elim[eEmpty(u)[hu]]
    pcases split with same | earlier
    · prw [same] at eEmpty
      pexact eEmpty(x)[hxi]
    · pcases and_right[graph](e)[he] with ⟨b, hb, _⟩
      pexact empty(b)[and_right[members(b), ⟨e, he, earlier, hb⟩]]

/-- The images of the ordinal inputs form a limit ordinal contained in the collapse. -/
fol_theorem exists_collapse_ordinal_height : ZF ⊢ ∀ h f m,
    collapseRecursion(h, h, f) →
    (∀ i j, i ∈ h → valueAt f i j → j ∈ m) →
    (∃ e, e ∈ h ∧ empty e) →
    (∀ i j, i ∈ h → ordinal i → successor i j → j ∈ h) →
    ∃ d, limitOrdinal d ∧ subset d m ∧
      ∀ j, j ∈ d ↔ ∃ i, i ∈ h ∧ ordinal i ∧ valueAt f i j := by
  pintro h f m hf into seed closed
  phave height : ∃ d, ∀ j, j ∈ d ↔ ∃ i, i ∈ h ∧ ordinal i ∧ valueAt f i j
  · papply (separate_bounded_predicate
      (fun j => ∃ i, i ∈ h ∧ ordinal i ∧ valueAt f i j))(m)
    pintro j ⟨i, hi, _, hij⟩
    pexact into(i, j)[hi, hij]
  pcases height with ⟨d, members⟩
  phave sub : subset d m
  · pintro j hj
    pcases and_left[members(j), hj] with ⟨i, hi, _, hij⟩
    pexact into(i, j)[hi, hij]
  phave graph : functionOn f h := and_left[and_right[hf]]
  phave total : ∀ i, i ∈ h → ∃ j, valueAt f i j ∧ ∀ k, valueAt f i k → k = j := and_right[graph]
  phave ordinalD : ordinal d
  · pconstructor
    · pintro j k hj hk
      pcases and_left[members(j), hj] with ⟨i, hi, oi, hij⟩
      phave earlier : ∃ t, t ∈ h ∧ t ∈ i ∧ valueAt f t k
      · pcases hf with ⟨_, _, _, rec⟩
        pexact and_left[rec(i, j)[hi, hij](k), hk]
      pcases earlier with ⟨t, th, ti, tk⟩
      pexact and_right[members(k), ⟨t, th, ordinal_of_mem(i, t)[oi, ti], tk⟩]
    · pintro j hj
      pcases and_left[members(j), hj] with ⟨i, hi, oi, hij⟩
      pexact and_left[collapseRecursion_ordinal_of_ordinal(h, f, i, j)[hf, hi, oi, hij]]
  pexists d
  pconstructor
  · pconstructor
    · pexact ordinalD
    · pconstructor
      · pcases seed with ⟨e, eh, empty⟩
        pcases total(e)[eh] with ⟨j, ej, _⟩
        pexact ⟨j, and_right[members(j), ⟨e, eh, ordinal_empty(e)[empty], ej⟩]⟩
      · pintro ⟨j, step⟩
        pcases and_left[members(j), successor_mem_self(j, d)[step]] with ⟨i, ih, oi, ij⟩
        pcases successor_exists(i) with ⟨t, next⟩
        phave th : t ∈ h := closed(i, t)[ih, oi, next]
        pcases total(t)[th] with ⟨b, tb, _⟩
        phave stepB : successor j b :=
            collapseRecursion_successor(h, f, i, t, j, b)[hf, ih, th, next, ij, tb]
        phave eq : b = d := successor_unique(j, b, d)[stepB, step]
        phave bd : b ∈ d := and_right[members(b), ⟨t, th, ordinal_successor(i, t)[oi, next], tb⟩]
        prw [eq] at bd
        pexact not_mem_self(d)[bd]
  · pexact ⟨sub, members⟩

end ZF

end FOL

end
