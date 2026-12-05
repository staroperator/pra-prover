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
  pintro h d e f g hf hg
  pcases hf with ⟨dh, fd, dc, fe⟩
  pcases hg with ⟨eh, ge, ec, gye⟩
  phave agree : ∀ x, x ∈ h →
      ∀ a b, valueAt f x a → valueAt g x b → a = b
  · pintro x hx
    pinduction x using mem_induction_on[h]
    · pintro x xh ih a b fa gb
      phave xd : x ∈ d
      · papply mem_of_valueAt[f, d, x, a]
        · pexact fd
        · pexact fa
      phave xe : x ∈ e
      · papply mem_of_valueAt[g, e, x, b]
        · pexact ge
        · pexact gb
      phave fmem : ∀ c, c ∈ a ↔ ∃ y, y ∈ h ∧ y ∈ x ∧ valueAt f y c
      · papply fe[x, a]
        · pexact xd
        · pexact fa
      phave gmem : ∀ c, c ∈ b ↔ ∃ y, y ∈ h ∧ y ∈ x ∧ valueAt g y c
      · papply gye[x, b]
        · pexact xe
        · pexact gb
      papply extensionality[a, b]
      pintro c
      pconstructor
      · pintro ca
        phave ex : ∃ y, y ∈ h ∧ y ∈ x ∧ valueAt f y c
        · papply fmem[c]
          pexact ca
        pcases ex with ⟨y, yh, yx, fy⟩
        phave ye : y ∈ e
        · papply ec[x, y]
          · pexact xe
          · pexact yh
          · pexact yx
        phave entry : ∃ v, valueAt g y v ∧ ∀ w, valueAt g y w → w = v
        · pcases ge with ⟨_, total⟩
          papply total[y]
          pexact ye
        pcases entry with ⟨v, gy, _⟩
        phave prev : ∀ u w, valueAt f y u → valueAt g y w → u = w
        · papply ih[y]
          · pexact yx
          · pexact yh
        phave eq : c = v
        · papply prev[c, v]
          · pexact fy
          · pexact gy
        psubst eq
        papply gmem[v]
        pexists y
        pconstructor
        · pexact yh
        · pconstructor
          · pexact yx
          · pexact gy
      · pintro cb
        phave ex : ∃ y, y ∈ h ∧ y ∈ x ∧ valueAt g y c
        · papply gmem[c]
          pexact cb
        pcases ex with ⟨y, yh, yx, gy⟩
        phave yd : y ∈ d
        · papply dc[x, y]
          · pexact xd
          · pexact yh
          · pexact yx
        phave entry : ∃ v, valueAt f y v ∧ ∀ w, valueAt f y w → w = v
        · pcases fd with ⟨_, total⟩
          papply total[y]
          pexact yd
        pcases entry with ⟨v, fy, _⟩
        phave prev : ∀ u w, valueAt f y u → valueAt g y w → u = w
        · papply ih[y]
          · pexact yx
          · pexact yh
        phave eq : c = v
        · psymm
          papply prev[v, c]
          · pexact fy
          · pexact gy
        psubst eq
        papply fmem[v]
        pexists y
        pconstructor
        · pexact yh
        · pconstructor
          · pexact yx
          · pexact fy
    · pexact hx
  pintro x a b fa gb
  phave xh : x ∈ h
  · papply dh[x]
    papply mem_of_valueAt[f, d, x, a]
    · pexact fd
    · pexact fa
  phave atX : ∀ u v, valueAt f x u → valueAt g x v → u = v
  · papply agree[x]
    pexact xh
  papply atX[a, b]
  · pexact fa
  · pexact gb

fol_theorem collapseRecursion_collect : ZF ⊢ ∀ h, ∃ d f, collapseRecursion(h, d, f) ∧
    ∀ x, x ∈ d ↔ x ∈ h ∧ ∃ a, collapseValue(h, x, a) := by
  pintro h
  pcases (separate (fun h x => ∃ a, collapseValue(h, x, a)))[h] with ⟨d, hd⟩
  phave dh : subset d h
  · pintro x xd
    phave hx : x ∈ h ∧ ∃ a, collapseValue(h, x, a)
    · papply hd[x]
      pexact xd
    pcases hx with ⟨xh, _⟩
    pexact xh
  phave existsGraph : ∃ f, functionOn f d ∧ ∀ x a,
      valueAt f x a ↔ collapseValue(h, x, a) ∧ x ∈ d
  · papply (functionGraph_exists (fun x a => collapseValue(h, x, a)))[d]
    pintro x xd
    phave hx : x ∈ h ∧ ∃ a, collapseValue(h, x, a)
    · papply hd[x]
      pexact xd
    pcases hx with ⟨_, a, ha⟩
    pexists a
    pconstructor
    · pexact ha
    · pintro b hb
      pcases ha with ⟨s, k, hk, ka⟩
      pcases hb with ⟨t, j, hj, jb⟩
      papply collapseRecursion_agree[h, t, s, j, k, x, b, a]
      · pexact hj
      · pexact hk
      · pexact jb
      · pexact ka
  pcases existsGraph with ⟨f, hf, values⟩
  phave localValues : ∀ s k, collapseRecursion(h, s, k) → ∀ y b,
      valueAt k y b → valueAt f y b
  · pintro s k hk y b kb
    phave witness : collapseValue(h, y, b)
    · pexists s
      pexists k
      pconstructor
      · pexact hk
      · pexact kb
    papply values[y, b]
    pconstructor
    · pexact witness
    · papply hd[y]
      pconstructor
      · pcases hk with ⟨sh, ks, _, _⟩
        papply sh[y]
        papply mem_of_valueAt[k, s, y, b]
        · pexact ks
        · pexact kb
      · pexists b
        pexact witness
  pexists d
  pexists f
  pconstructor
  · pconstructor
    · pexact dh
    · pconstructor
      · pexact hf
      · pconstructor
        · pintro x y xd yh yx
          phave hx : x ∈ h ∧ ∃ a, collapseValue(h, x, a)
          · papply hd[x]
            pexact xd
          pcases hx with ⟨_, a, s, k, hk, ka⟩
          phave copy : collapseRecursion(h, s, k)
          · pexact hk
          pcases copy with ⟨_, ks, closed, _⟩
          phave ys : y ∈ s
          · papply closed[x, y]
            · papply mem_of_valueAt[k, s, x, a]
              · pexact ks
              · pexact ka
            · pexact yh
            · pexact yx
          phave entry : ∃ b, valueAt k y b ∧ ∀ c, valueAt k y c → c = b
          · pcases ks with ⟨_, total⟩
            papply total[y]
            pexact ys
          pcases entry with ⟨b, kb, _⟩
          papply hd[y]
          pconstructor
          · pexact yh
          · pexists b
            pexists s
            pexists k
            pconstructor
            · pexact hk
            · pexact kb
        · pintro x a xd fa
          phave hx : collapseValue(h, x, a) ∧ x ∈ d
          · papply values[x, a]
            pexact fa
          pcases hx with ⟨witness, _⟩
          pcases witness with ⟨s, k, hk, ka⟩
          phave copy : collapseRecursion(h, s, k)
          · pexact hk
          pcases copy with ⟨_, ks, closed, rec⟩
          phave xs : x ∈ s
          · papply mem_of_valueAt[k, s, x, a]
            · pexact ks
            · pexact ka
          phave members : ∀ b, b ∈ a ↔ ∃ y, y ∈ h ∧ y ∈ x ∧ valueAt k y b
          · papply rec[x, a]
            · pexact xs
            · pexact ka
          phave includes : ∀ y b, valueAt k y b → valueAt f y b
          · papply localValues[s, k]
            pexact hk
          pintro b
          pconstructor
          · pintro ba
            phave preds : ∃ y, y ∈ h ∧ y ∈ x ∧ valueAt k y b
            · papply members[b]
              pexact ba
            pcases preds with ⟨y, yh, yx, kb⟩
            pexists y
            pconstructor
            · pexact yh
            · pconstructor
              · pexact yx
              · papply includes[y, b]
                pexact kb
          · pintro preds
            pcases preds with ⟨y, yh, yx, fb⟩
            phave ys : y ∈ s
            · papply closed[x, y]
              · pexact xs
              · pexact yh
              · pexact yx
            phave entry : ∃ c, valueAt k y c ∧ ∀ v, valueAt k y v → v = c
            · pcases ks with ⟨_, total⟩
              papply total[y]
              pexact ys
            pcases entry with ⟨c, kc, _⟩
            phave fc : valueAt f y c
            · papply includes[y, c]
              pexact kc
            phave eq : b = c
            · papply valueAt_unique[f, d, y, b, c]
              · pexact hf
              · papply mem_of_valueAt[f, d, y, b]
                · pexact hf
                · pexact fb
              · pexact fb
              · pexact fc
            psubst eq
            papply members[c]
            pexists y
            pconstructor
            · pexact yh
            · pconstructor
              · pexact yx
              · pexact kc
  · pexact hd

fol_theorem collapseRecursion_extend : ZF ⊢ ∀ h d f x a,
    collapseRecursion(h, d, f) → x ∈ h → x ∉ d →
    (∀ y, y ∈ h → y ∈ x → y ∈ d) →
    (∀ b, b ∈ a ↔ ∃ y, y ∈ h ∧ y ∈ x ∧ valueAt f y b) →
    collapseValue(h, x, a) := by
  pintro h d f x a hf xh noX pred amem
  pcases hf with ⟨dh, fd, closed, rec⟩
  phave domain : ∃ e, ∀ z, z ∈ e ↔ z ∈ d ∨ z = x
  · papply (separate_bounded_predicate (fun z => z ∈ d ∨ z = x))[h]
    pintro z hz
    pcases hz with zd | eq
    · papply dh[z]
      pexact zd
    · psubst eq
      pexact xh
  pcases domain with ⟨e, he⟩
  phave graph : ∃ g, functionOn g e ∧ ∀ z b, valueAt g z b ↔
      (valueAt f z b ∨ z = x ∧ b = a) ∧ z ∈ e
  · papply (functionGraph_exists (fun z b => (valueAt f z b) ∨ z = x ∧ b = a))[e]
    pintro z ze
    phave hz : z ∈ d ∨ z = x
    · papply he[z]
      pexact ze
    pcases hz with zd | eq
    · phave entry : ∃ b, valueAt f z b ∧ ∀ c, valueAt f z c → c = b
      · pcases fd with ⟨_, total⟩
        papply total[z]
        pexact zd
      pcases entry with ⟨b, fb, unique⟩
      pexists b
      pconstructor
      · pleft
        pexact fb
      · pintro c hc
        pcases hc with fc | new
        · papply unique[c]
          pexact fc
        · pcases new with ⟨zx, _⟩
          prw [zx] at zd
          pexfalso
          papply noX
          pexact zd
    · psubst eq
      pexists a
      pconstructor
      · pright
        pconstructor
        · prefl
        · prefl
      · pintro c hc
        pcases hc with fc | new
        · pexfalso
          papply noX
          papply mem_of_valueAt[f, d, x, c]
          · pexact fd
          · pexact fc
        · pcases new with ⟨_, ca⟩
          pexact ca
  pcases graph with ⟨g, ge, values⟩
  phave unchanged : ∀ z b, z ∈ d → (valueAt g z b ↔ valueAt f z b)
  · pintro z b zd
    pconstructor
    · pintro gb
      phave gb' : (valueAt f z b ∨ z = x ∧ b = a) ∧ z ∈ e
      · papply values[z, b]
        pexact gb
      pcases gb' with ⟨cases, _⟩
      pcases cases with fb | new
      · pexact fb
      · pcases new with ⟨eq, _⟩
        prw [eq] at zd
        pexfalso
        papply noX
        pexact zd
    · pintro fb
      papply values[z, b]
      pconstructor
      · pleft
        pexact fb
      · papply he[z]
        pleft
        pexact zd
  phave ga : valueAt g x a
  · papply values[x, a]
    pconstructor
    · pright
      pconstructor
      · prefl
      · prefl
    · papply he[x]
      pright
      prefl
  pexists e
  pexists g
  pconstructor
  · pconstructor
    · pintro z ze
      phave hz : z ∈ d ∨ z = x
      · papply he[z]
        pexact ze
      pcases hz with zd | eq
      · papply dh[z]
        pexact zd
      · psubst eq
        pexact xh
    · pconstructor
      · pexact ge
      · pconstructor
        · pintro z y ze yh yz
          phave hz : z ∈ d ∨ z = x
          · papply he[z]
            pexact ze
          papply he[y]
          pleft
          pcases hz with zd | eq
          · papply closed[z, y]
            · pexact zd
            · pexact yh
            · pexact yz
          · prw [eq] at yz
            papply pred[y]
            · pexact yh
            · pexact yz
        · pintro z b ze gb
          phave hz : z ∈ d ∨ z = x
          · papply he[z]
            pexact ze
          phave oldPred : ∀ y, y ∈ h → y ∈ z → y ∈ d
          · pintro y yh yz
            pcases hz with zd | eq
            · papply closed[z, y]
              · pexact zd
              · pexact yh
              · pexact yz
            · prw [eq] at yz
              papply pred[y]
              · pexact yh
              · pexact yz
          phave oldMembers : ∀ c, c ∈ b ↔ ∃ y, y ∈ h ∧ y ∈ z ∧ valueAt f y c
          · pcases hz with zd | eq
            · phave same : valueAt g z b ↔ valueAt f z b
              · papply unchanged[z, b]
                pexact zd
              papply rec[z, b]
              · pexact zd
              · papply same
                pexact gb
            · psubst eq
              prw [eq] at gb
              prw [eq] at ze
              phave ba : b = a
              · papply valueAt_unique[g, e, x, b, a]
                · pexact ge
                · pexact ze
                · pexact gb
                · pexact ga
              psubst ba
              pexact amem
          pintro c
          pconstructor
          · pintro cb
            phave old : ∃ y, y ∈ h ∧ y ∈ z ∧ valueAt f y c
            · papply oldMembers[c]
              pexact cb
            pcases old with ⟨y, yh, yz, fc⟩
            phave same : valueAt g y c ↔ valueAt f y c
            · papply unchanged[y, c]
              papply oldPred[y]
              · pexact yh
              · pexact yz
            pexists y
            pconstructor
            · pexact yh
            · pconstructor
              · pexact yz
              · papply same
                pexact fc
          · pintro new
            pcases new with ⟨y, yh, yz, gc⟩
            phave same : valueAt g y c ↔ valueAt f y c
            · papply unchanged[y, c]
              papply oldPred[y]
              · pexact yh
              · pexact yz
            papply oldMembers[c]
            pexists y
            pconstructor
            · pexact yh
            · pconstructor
              · pexact yz
              · papply same
                pexact gc
  · pexact ga

fol_theorem function_range_exists_of_subset : ZF ⊢ ∀ f d e, functionOn f d →
    subset e d → ∃ a, ∀ b, b ∈ a ↔ ∃ y, y ∈ e ∧ valueAt f y b := by
  pintro f d e fd ed
  papply (replacement (fun e y b => (valueAt f y b)))[e]
  pintro y ye
  pcases fd with ⟨_, total⟩
  papply total[y]
  papply ed[y]
  pexact ye

/-- The restriction of membership to any set admits a recursive collapse graph. -/
fol_theorem collapseRecursion_exists : ZF ⊢ ∀ h, ∃ f, collapseRecursion(h, h, f) := by
  pintro h
  pcases collapseRecursion_collect[h] with ⟨d, f, hf, hd⟩
  phave data : collapseRecursion(h, d, f)
  · pexact hf
  pcases data with ⟨dh, fd, _, _⟩
  phave complete : subset h d
  · pintro x hx
    pinduction x using mem_induction_on[h]
    · pintro x xh prev
      pcontradiction
      pintro missing
      phave domain : ∃ e, ∀ y, y ∈ e ↔ y ∈ h ∧ y ∈ x
      · papply (separate (fun h y => y ∈ x))[h]
      pcases domain with ⟨e, he⟩
      phave ed : subset e d
      · pintro y ye
        phave hy : y ∈ h ∧ y ∈ x
        · papply he[y]
          pexact ye
        pcases hy with ⟨yh, yx⟩
        papply prev[y]
        · pexact yx
        · pexact yh
      phave range : ∃ a, ∀ b, b ∈ a ↔ ∃ y, y ∈ e ∧ valueAt f y b
      · papply function_range_exists_of_subset[f, d, e]
        · pexact fd
        · pexact ed
      pcases range with ⟨a, ha⟩
      phave witness : collapseValue(h, x, a)
      · papply collapseRecursion_extend[h, d, f, x, a]
        · pexact hf
        · pexact xh
        · pexact missing
        · pintro y yh yx
          papply prev[y]
          · pexact yx
          · pexact yh
        · pintro b
          pconstructor
          · pintro ba
            phave ex : ∃ y, y ∈ e ∧ valueAt f y b
            · papply ha[b]
              pexact ba
            pcases ex with ⟨y, ye, fb⟩
            phave hy : y ∈ h ∧ y ∈ x
            · papply he[y]
              pexact ye
            pcases hy with ⟨yh, yx⟩
            pexists y
            pconstructor
            · pexact yh
            · pconstructor
              · pexact yx
              · pexact fb
          · pintro ex
            pcases ex with ⟨y, yh, yx, fb⟩
            papply ha[b]
            pexists y
            pconstructor
            · papply he[y]
              pconstructor
              · pexact yh
              · pexact yx
            · pexact fb
      papply missing
      papply hd[x]
      pconstructor
      · pexact xh
      · pexists a
        pexact witness
    · pexact hx
  phave eq : h = d
  · papply extensionality[h, d]
    pintro x
    pconstructor
    · papply complete[x]
    · papply dh[x]
  pexists f
  prw [← eq] at hf
  pexact hf

/-- If sets in h are determined by their members in h, the recursive collapse is injective. -/
fol_theorem collapseRecursion_injective : ZF ⊢ ∀ h f, collapseRecursion(h, h, f) →
    (∀ x y, x ∈ h → y ∈ h → (∀ z, z ∈ h → (z ∈ x ↔ z ∈ y)) → x = y) →
    ∀ x, x ∈ h → ∀ y a, y ∈ h → valueAt f x a → valueAt f y a → x = y := by
  pintro h f hf ext
  pcases hf with ⟨_, graph, _, rec⟩
  pintro x hx
  pinduction x using mem_induction_on[h]
  · pintro x xh ih y a yh fx fy
    phave xMembers : ∀ b, b ∈ a ↔ ∃ z, z ∈ h ∧ z ∈ x ∧ valueAt f z b
    · papply rec[x, a]
      · pexact xh
      · pexact fx
    phave yMembers : ∀ b, b ∈ a ↔ ∃ z, z ∈ h ∧ z ∈ y ∧ valueAt f z b
    · papply rec[y, a]
      · pexact yh
      · pexact fy
    papply ext[x, y]
    · pexact xh
    · pexact yh
    · pintro z zh
      phave entry : ∃ b, valueAt f z b ∧ ∀ c, valueAt f z c → c = b
      · pcases graph with ⟨_, total⟩
        papply total[z]
        pexact zh
      pcases entry with ⟨b, fz, _⟩
      pconstructor
      · pintro zx
        phave atA : b ∈ a
        · papply xMembers[b]
          pexists z
          pconstructor
          · pexact zh
          · pconstructor
            · pexact zx
            · pexact fz
        phave preds : ∃ t, t ∈ h ∧ t ∈ y ∧ valueAt f t b
        · papply yMembers[b]
          pexact atA
        pcases preds with ⟨t, th, ty, ft⟩
        phave prev : ∀ u c, u ∈ h → valueAt f z c → valueAt f u c → z = u
        · papply ih[z]
          · pexact zx
          · pexact zh
        phave eq : z = t
        · papply prev[t, b]
          · pexact th
          · pexact fz
          · pexact ft
        psubst eq
        pexact ty
      · pintro zy
        phave atA : b ∈ a
        · papply yMembers[b]
          pexists z
          pconstructor
          · pexact zh
          · pconstructor
            · pexact zy
            · pexact fz
        phave preds : ∃ t, t ∈ h ∧ t ∈ x ∧ valueAt f t b
        · papply xMembers[b]
          pexact atA
        pcases preds with ⟨t, th, tx, ft⟩
        phave prev : ∀ u c, u ∈ h → valueAt f t c → valueAt f u c → t = u
        · papply ih[t]
          · pexact tx
          · pexact th
        phave eq : z = t
        · psymm
          papply prev[z, b]
          · pexact zh
          · pexact ft
          · pexact fz
        psubst eq
        pexact tx
  · pexact hx

/-- An extensional membership structure and its collapse have the same membership pairs
under the collapse map. -/
fol_theorem collapseRecursion_mem_iff : ZF ⊢ ∀ h f, collapseRecursion(h, h, f) →
    (∀ x y, x ∈ h → y ∈ h → (∀ z, z ∈ h → (z ∈ x ↔ z ∈ y)) → x = y) →
    ∀ x y a b, x ∈ h → y ∈ h → valueAt f x a → valueAt f y b →
      (x ∈ y ↔ a ∈ b) := by
  pintro h f hf ext x y a b xh yh fx fy
  phave inj : ∀ x, x ∈ h → ∀ y a, y ∈ h → valueAt f x a → valueAt f y a → x = y
  · papply collapseRecursion_injective[h, f]
    · pexact hf
    · pexact ext
  pcases hf with ⟨_, _, _, rec⟩
  phave members : ∀ c, c ∈ b ↔ ∃ z, z ∈ h ∧ z ∈ y ∧ valueAt f z c
  · papply rec[y, b]
    · pexact yh
    · pexact fy
  pconstructor
  · pintro xy
    papply members[a]
    pexists x
    pconstructor
    · pexact xh
    · pconstructor
      · pexact xy
      · pexact fx
  · pintro ab
    phave preds : ∃ z, z ∈ h ∧ z ∈ y ∧ valueAt f z a
    · papply members[a]
      pexact ab
    pcases preds with ⟨z, zh, zy, fz⟩
    phave atX : ∀ u c, u ∈ h → valueAt f x c → valueAt f u c → x = u
    · papply inj[x]
      pexact xh
    phave eq : x = z
    · papply atX[z, a]
      · pexact zh
      · pexact fx
      · pexact fz
    psubst eq
    pexact zy

/-- The range of a recursive collapse is a transitive set. -/
fol_theorem collapseRecursion_transitive_range : ZF ⊢ ∀ h f,
    collapseRecursion(h, h, f) →
    ∃ m, transitive m ∧ ∀ a, a ∈ m ↔ ∃ x, x ∈ h ∧ valueAt f x a := by
  pintro h f hf
  pcases hf with ⟨_, graph, _, rec⟩
  phave range : ∃ m, ∀ a, a ∈ m ↔ ∃ x, x ∈ h ∧ valueAt f x a
  · papply function_range_exists_of_subset[f, h, h]
    · pexact graph
    · pintro x xh
      pexact xh
  pcases range with ⟨m, hm⟩
  pexists m
  pconstructor
  · pintro a b am ba
    phave preimage : ∃ x, x ∈ h ∧ valueAt f x a
    · papply hm[a]
      pexact am
    pcases preimage with ⟨x, xh, fa⟩
    phave members : ∀ c, c ∈ a ↔ ∃ y, y ∈ h ∧ y ∈ x ∧ valueAt f y c
    · papply rec[x, a]
      · pexact xh
      · pexact fa
    phave preds : ∃ y, y ∈ h ∧ y ∈ x ∧ valueAt f y b
    · papply members[b]
      pexact ba
    pcases preds with ⟨y, yh, _, fb⟩
    papply hm[b]
    pexists y
    pconstructor
    · pexact yh
    · pexact fb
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
    papply extensionality[x, y]
    pintro z
    pconstructor
    · pintro zx
      pcontradiction
      pintro notZy
      papply noWitness
      pexists z
      pconstructor
      · papply tm[x, z]
        · papply hm[x]
          pexact xh
        · pexact zx
      · pleft
        pconstructor
        · pexact zx
        · pexact notZy
    · pintro zy
      pcontradiction
      pintro notZx
      papply noWitness
      pexists z
      pconstructor
      · papply tm[y, z]
        · papply hm[y]
          pexact yh
        · pexact zy
      · pright
        pconstructor
        · pexact zy
        · pexact notZx
  phave reflected : ∃ z, z ∈ h ∧ (z ∈ x ∧ z ∉ y ∨ z ∈ y ∧ z ∉ x)
  · papply witnesses[x, y]
    · pexact xh
    · pexact yh
    · pexact separates
  pcases reflected with ⟨z, zh, branches⟩
  phave equiv : z ∈ x ↔ z ∈ y
  · papply same[z]
    pexact zh
  pcases branches with left | right
  · pcases left with ⟨zx, notZy⟩
    papply notZy
    papply equiv
    pexact zx
  · pcases right with ⟨zy, notZx⟩
    papply notZx
    papply equiv
    pexact zy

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
  pcases collapseRecursion_exists[h] with ⟨f, hf⟩
  phave range : ∃ m, transitive m ∧ ∀ a, a ∈ m ↔ ∃ x, x ∈ h ∧ valueAt f x a
  · papply collapseRecursion_transitive_range[h, f]
    pexact hf
  pcases range with ⟨m, tm, hm⟩
  pexists f
  pexists m
  pconstructor
  · pexact hf
  · pconstructor
    · pexact tm
    · pconstructor
      · pexact hm
      · pconstructor
        · papply collapseRecursion_injective[h, f]
          · pexact hf
          · pexact ext
        · papply collapseRecursion_mem_iff[h, f]
          · pexact hf
          · pexact ext

/-- An injective recursive collapse is a bijection from its domain to its range. -/
fol_theorem equinumerous_of_collapse : ZF ⊢ ∀ h f m, collapseRecursion(h, h, f) →
    (∀ a, a ∈ m ↔ ∃ x, x ∈ h ∧ valueAt f x a) →
    (∀ x, x ∈ h → ∀ y a, y ∈ h → valueAt f x a → valueAt f y a → x = y) →
    equinumerous(h, m) := by
  pintro h f m collapse range injective
  pcases collapse with ⟨_, graph, _, _⟩
  pexists f
  pconstructor
  · pexact graph
  · pconstructor
    · pintro x a hx hxa
      papply range[a]
      pexists x
      pconstructor
      · pexact hx
      · pexact hxa
    · pintro a ha
      phave preimage : ∃ x, x ∈ h ∧ valueAt f x a
      · papply range[a]
        pexact ha
      pcases preimage with ⟨x, hx, hxa⟩
      pexists x
      pconstructor
      · pexact hx
      · pconstructor
        · pexact hxa
        · pintro y hy hya
          phave first : ∀ z b, z ∈ h → valueAt f y b → valueAt f z b → y = z
          · papply injective[y]
            pexact hy
          papply first[x, a]
          · pexact hx
          · pexact hya
          · pexact hxa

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
  pintro h f x a hf xh tx fa
  pcases hf with ⟨_, _, _, rec⟩
  phave aMembers : ∀ b, b ∈ a ↔ ∃ y, y ∈ h ∧ y ∈ x ∧ valueAt f y b
  · papply rec[x, a]
    · pexact xh
    · pexact fa
  pintro b c ba cb
  phave bPreimage : ∃ y, y ∈ h ∧ y ∈ x ∧ valueAt f y b
  · papply aMembers[b]
    pexact ba
  pcases bPreimage with ⟨y, yh, yx, fb⟩
  phave bMembers : ∀ v, v ∈ b ↔ ∃ z, z ∈ h ∧ z ∈ y ∧ valueAt f z v
  · papply rec[y, b]
    · pexact yh
    · pexact fb
  phave cPreimage : ∃ z, z ∈ h ∧ z ∈ y ∧ valueAt f z c
  · papply bMembers[c]
    pexact cb
  pcases cPreimage with ⟨z, zh, zy, fc⟩
  papply aMembers[c]
  pexists z
  pconstructor
  · pexact zh
  · pconstructor
    · papply tx[y, z]
      · pexact yx
      · pexact zy
    · pexact fc

/-- The image of an ordinal is an ordinal. -/
fol_theorem collapseRecursion_ordinal_of_ordinal : ZF ⊢ ∀ h f x a,
    collapseRecursion(h, h, f) → x ∈ h → ordinal x → valueAt f x a →
    ordinal a := by
  pintro h f x a hf xh ox fa
  pcases ox with ⟨tx, xt⟩
  pconstructor
  · papply collapseRecursion_transitive_of_transitive[h, f, x, a]
    · pexact hf
    · pexact xh
    · pexact tx
    · pexact fa
  · pintro b ba
    phave bPreimage : ∃ y, y ∈ h ∧ y ∈ x ∧ valueAt f y b
    · pcases hf with ⟨_, _, _, rec⟩
      phave members : ∀ v, v ∈ a ↔ ∃ z, z ∈ h ∧ z ∈ x ∧ valueAt f z v
      · papply rec[x, a]
        · pexact xh
        · pexact fa
      papply members[b]
      pexact ba
    pcases bPreimage with ⟨y, yh, yx, fb⟩
    papply collapseRecursion_transitive_of_transitive[h, f, y, b]
    · pexact hf
    · pexact yh
    · papply xt[y]
      pexact yx
    · pexact fb

/-- If both an input and its successor belong to the domain, the collapse preserves their
successor relation. -/
fol_theorem collapseRecursion_successor : ZF ⊢ ∀ h f x y a b,
    collapseRecursion(h, h, f) → x ∈ h → y ∈ h → successor x y →
    valueAt f x a → valueAt f y b → successor a b := by
  pintro h f x y a b hf xh yh step fa fb
  pcases hf with ⟨_, graph, _, rec⟩
  phave aMembers : ∀ c, c ∈ a ↔ ∃ z, z ∈ h ∧ z ∈ x ∧ valueAt f z c
  · papply rec[x, a]
    · pexact xh
    · pexact fa
  phave bMembers : ∀ c, c ∈ b ↔ ∃ z, z ∈ h ∧ z ∈ y ∧ valueAt f z c
  · papply rec[y, b]
    · pexact yh
    · pexact fb
  pintro c
  pconstructor
  · pintro cb
    phave earlier : ∃ z, z ∈ h ∧ z ∈ y ∧ valueAt f z c
    · papply bMembers[c]
      pexact cb
    pcases earlier with ⟨z, zh, zy, fc⟩
    phave cases : z ∈ x ∨ z = x
    · papply step[z]
      pexact zy
    pcases cases with zx | eq
    · pleft
      papply aMembers[c]
      pexists z
      pconstructor
      · pexact zh
      · pconstructor
        · pexact zx
        · pexact fc
    · pright
      prw [eq] at fc
      papply valueAt_unique[f, h, x, c, a]
      · pexact graph
      · pexact xh
      · pexact fc
      · pexact fa
  · pintro cases
    pcases cases with ca | eq
    · phave earlier : ∃ z, z ∈ h ∧ z ∈ x ∧ valueAt f z c
      · papply aMembers[c]
        pexact ca
      pcases earlier with ⟨z, zh, zx, fc⟩
      papply bMembers[c]
      pexists z
      pconstructor
      · pexact zh
      · pconstructor
        · papply step[z]
          pleft
          pexact zx
        · pexact fc
    · psubst eq
      papply bMembers[a]
      pexists x
      pconstructor
      · pexact xh
      · pconstructor
        · papply successor_mem_self[x, y]
          pexact step
        · pexact fa

/-- A recursive collapse fixes every set in a transitive subset of its domain. -/
fol_theorem collapseRecursion_fixes_transitive_subset : ZF ⊢ ∀ h f t,
    collapseRecursion(h, h, f) → transitive t → subset t h →
    ∀ x, x ∈ t → ∀ a, valueAt f x a → a = x := by
  pintro h f t hf tt th
  pcases hf with ⟨_, graph, _, rec⟩
  pintro x hx
  pinduction x using mem_induction_on[t]
  · pintro x xt ih a fa
    phave xh : x ∈ h
    · papply th[x]
      pexact xt
    phave members : ∀ b, b ∈ a ↔ ∃ y, y ∈ h ∧ y ∈ x ∧ valueAt f y b
    · papply rec[x, a]
      · pexact xh
      · pexact fa
    papply extensionality[a, x]
    pintro b
    pconstructor
    · pintro ba
      phave ex : ∃ y, y ∈ h ∧ y ∈ x ∧ valueAt f y b
      · papply members[b]
        pexact ba
      pcases ex with ⟨y, _, yx, fy⟩
      phave yt : y ∈ t
      · papply tt[x, y]
        · pexact xt
        · pexact yx
      phave prev : ∀ c, valueAt f y c → c = y
      · papply ih[y]
        · pexact yx
        · pexact yt
      phave eq : b = y
      · papply prev[b]
        pexact fy
      psubst eq
      pexact yx
    · pintro bx
      phave bt : b ∈ t
      · papply tt[x, b]
        · pexact xt
        · pexact bx
      phave bh : b ∈ h
      · papply th[b]
        pexact bt
      phave entry : ∃ c, valueAt f b c ∧ ∀ v, valueAt f b v → v = c
      · pcases graph with ⟨_, total⟩
        papply total[b]
        pexact bh
      pcases entry with ⟨c, fb, _⟩
      phave prev : ∀ v, valueAt f b v → v = b
      · papply ih[b]
        · pexact bx
        · pexact bt
      phave eq : c = b
      · papply prev[c]
        pexact fb
      papply members[b]
      pexists b
      pconstructor
      · pexact bh
      · pconstructor
        · pexact bx
        · prw [eq] at fb
          pexact fb
  · pexact hx

/-- A recursive collapse fixes any member of its domain whose elements lie
in a transitive subset of the domain. -/
fol_theorem collapseRecursion_fixes_subset : ZF ⊢ ∀ h f t x a,
    collapseRecursion(h, h, f) → transitive t → subset t h →
    x ∈ h → subset x t → valueAt f x a → a = x := by
  pintro h f t x a hf tt th xh xt fa
  phave fixed : ∀ y, y ∈ t → ∀ b, valueAt f y b → b = y
  · papply collapseRecursion_fixes_transitive_subset[h, f, t]
    · pexact hf
    · pexact tt
    · pexact th
  pcases hf with ⟨_, graph, _, rec⟩
  phave members : ∀ b, b ∈ a ↔ ∃ y, y ∈ h ∧ y ∈ x ∧ valueAt f y b
  · papply rec[x, a]
    · pexact xh
    · pexact fa
  papply extensionality[a, x]
  pintro b
  pconstructor
  · pintro ba
    phave ex : ∃ y, y ∈ h ∧ y ∈ x ∧ valueAt f y b
    · papply members[b]
      pexact ba
    pcases ex with ⟨y, _, yx, fy⟩
    phave eq : b = y
    · phave atY : ∀ c, valueAt f y c → c = y
      · papply fixed[y]
        papply xt[y]
        pexact yx
      papply atY[b]
      pexact fy
    psubst eq
    pexact yx
  · pintro bx
    phave bt : b ∈ t
    · papply xt[b]
      pexact bx
    phave bh : b ∈ h
    · papply th[b]
      pexact bt
    phave entry : ∃ c, valueAt f b c ∧ ∀ v, valueAt f b v → v = c
    · pcases graph with ⟨_, total⟩
      papply total[b]
      pexact bh
    pcases entry with ⟨c, fb, _⟩
    phave eq : c = b
    · phave atB : ∀ v, valueAt f b v → v = b
      · papply fixed[b]
        pexact bt
      papply atB[c]
      pexact fb
    papply members[b]
    pexists b
    pconstructor
    · pexact bh
    · pconstructor
      · pexact bx
      · prw [eq] at fb
        pexact fb

/-- If the domain contains the empty set, only the empty ordinal collapses to the empty set. -/
fol_theorem collapseRecursion_empty_iff : ZF ⊢ ∀ h f i j,
    collapseRecursion(h, h, f) → (∃ e, e ∈ h ∧ empty e) →
    i ∈ h → ordinal i → valueAt f i j → (empty i ↔ empty j) := by
  pintro h f i j hf seed hi oi value
  pcases hf with ⟨_, graph, _, rec⟩
  phave members : ∀ b, b ∈ j ↔ ∃ x, x ∈ h ∧ x ∈ i ∧ valueAt f x b
  · papply rec[i, j]
    · pexact hi
    · pexact value
  pconstructor
  · pintro empty b hj
    phave preimage : ∃ x, x ∈ h ∧ x ∈ i ∧ valueAt f x b
    · papply members[b]
      pexact hj
    pcases preimage with ⟨x, _, hx, _⟩
    papply empty[x]
    pexact hx
  · pintro empty x hxi
    pcases seed with ⟨e, he, eEmpty⟩
    phave split : e = i ∨ e ∈ i
    · papply ordinal_eq_or_mem_of_subset[e, i]
      · papply ordinal_empty[e]
        pexact eEmpty
      · pexact oi
      · pintro u hu
        pexfalso
        papply eEmpty[u]
        pexact hu
    pcases split with same | earlier
    · papply eEmpty[x]
      prw [same]
      pexact hxi
    · phave atE : ∃ b, valueAt f e b ∧ ∀ c, valueAt f e c → c = b
      · pcases graph with ⟨_, total⟩
        papply total[e]
        pexact he
      pcases atE with ⟨b, hb, _⟩
      papply empty[b]
      papply members[b]
      pexists e
      pconstructor
      · pexact he
      · pconstructor
        · pexact earlier
        · pexact hb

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
      (fun j => ∃ i, i ∈ h ∧ ordinal i ∧ valueAt f i j))[m]
    pintro j hj
    pcases hj with ⟨i, hi, _, hij⟩
    papply into[i, j]
    · pexact hi
    · pexact hij
  pcases height with ⟨d, members⟩
  phave sub : subset d m
  · pintro j hj
    phave preimage : ∃ i, i ∈ h ∧ ordinal i ∧ valueAt f i j
    · papply members[j]
      pexact hj
    pcases preimage with ⟨i, hi, _, hij⟩
    papply into[i, j]
    · pexact hi
    · pexact hij
  phave graph : functionOn f h
  · pcases hf with ⟨_, graph, _, _⟩
    pexact graph
  phave total : ∀ i, i ∈ h → ∃ j, valueAt f i j ∧ ∀ k, valueAt f i k → k = j
  · pcases graph with ⟨_, total⟩
    pexact total
  phave ordinalD : ordinal d
  · pconstructor
    · pintro j k hj hk
      phave preimage : ∃ i, i ∈ h ∧ ordinal i ∧ valueAt f i j
      · papply members[j]
        pexact hj
      pcases preimage with ⟨i, hi, oi, hij⟩
      phave earlier : ∃ t, t ∈ h ∧ t ∈ i ∧ valueAt f t k
      · phave inImage : k ∈ j ↔ ∃ t, t ∈ h ∧ t ∈ i ∧ valueAt f t k
        · pcases hf with ⟨_, _, _, rec⟩
          phave atI : ∀ b, b ∈ j ↔ ∃ t, t ∈ h ∧ t ∈ i ∧ valueAt f t b
          · papply rec[i, j]
            · pexact hi
            · pexact hij
          · pexact atI[k]
        · papply inImage
          pexact hk
      pcases earlier with ⟨t, th, ti, tk⟩
      papply members[k]
      pexists t
      pconstructor
      · pexact th
      · pconstructor
        · papply ordinal_of_mem[i, t]
          · pexact oi
          · pexact ti
        · pexact tk
    · pintro j hj
      phave preimage : ∃ i, i ∈ h ∧ ordinal i ∧ valueAt f i j
      · papply members[j]
        pexact hj
      pcases preimage with ⟨i, hi, oi, hij⟩
      phave oj : ordinal j
      · papply collapseRecursion_ordinal_of_ordinal[h, f, i, j]
        · pexact hf
        · pexact hi
        · pexact oi
        · pexact hij
      pcases oj with ⟨tj, _⟩
      pexact tj
  pexists d
  pconstructor
  · pconstructor
    · pexact ordinalD
    · pconstructor
      · pcases seed with ⟨e, eh, empty⟩
        phave first : ∃ j, valueAt f e j ∧ ∀ k, valueAt f e k → k = j
        · papply total[e]
          pexact eh
        pcases first with ⟨j, ej, _⟩
        pexists j
        papply members[j]
        pexists e
        pconstructor
        · pexact eh
        · pconstructor
          · papply ordinal_empty[e]
            pexact empty
          · pexact ej
      · pintro pred
        pcases pred with ⟨j, step⟩
        phave preimage : ∃ i, i ∈ h ∧ ordinal i ∧ valueAt f i j
        · papply members[j]
          papply successor_mem_self[j, d]
          pexact step
        pcases preimage with ⟨i, ih, oi, ij⟩
        pcases successor_exists[i] with ⟨t, next⟩
        phave th : t ∈ h
        · papply closed[i, t]
          · pexact ih
          · pexact oi
          · pexact next
        phave atT : ∃ b, valueAt f t b ∧ ∀ k, valueAt f t k → k = b
        · papply total[t]
          pexact th
        pcases atT with ⟨b, tb, _⟩
        phave eq : b = d
        · papply successor_unique[j, b, d]
          · papply collapseRecursion_successor[h, f, i, t, j, b]
            · pexact hf
            · pexact ih
            · pexact th
            · pexact next
            · pexact ij
            · pexact tb
          · pexact step
        phave bd : b ∈ d
        · papply members[b]
          pexists t
          pconstructor
          · pexact th
          · pconstructor
            · papply ordinal_successor[i, t]
              · pexact oi
              · pexact next
            · pexact tb
        papply not_mem_self[d]
        prw [eq] at bd
        pexact bd
  · pconstructor
    · pexact sub
    · pexact members

end ZF

end FOL

end
