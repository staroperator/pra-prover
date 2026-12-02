module

public import PRAProver.Library.FOL.SetTheory.Defs.FOL.Assignment
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Function

/-!
# Sets of finite assignments

- `SetTheory.assignmentSet(a, n, rows)` collects the assignments of length `n` in `a`.
- `ZF.assignmentSet_exists` constructs `assignmentSet` for any domain and length.
-/

pra

namespace FOL

namespace SetTheory

/-- `assignmentSet(a, n, rows)` collects the assignments from `n` into `a`. -/
fol_def assignmentSet over SetTheory : formula of 3 := fun a n rows =>
  ∀ s, s ∈ rows ↔ assignment(a, n, s)

end SetTheory

namespace ZF

open SetTheory

/-- All the graphs from `n` to `a` form a set. -/
fol_theorem assignmentSet_exists : ZF ⊢ ∀ a n, ∃ rows, assignmentSet(a, n, rows) := by
  pintro a n
  phave unorderedPair_subset : ∀ d x y p,
    x ∈ d → y ∈ d → unorderedPair(x, y, p) → ∀ u, u ∈ p → u ∈ d
  · pintro d x y p hx hy hp u hu
    phave cases : u = x ∨ u = y
    · papply unorderedPair_mem_cases[x, y, p, u]
      · pexact hp
      · pexact hu
    pcases cases with eq | eq
    · psubst eq
      pexact hx
    · psubst eq
      pexact hy
  pcases unorderedPair_exists[a, n] with ⟨u, hu⟩
  pcases ZF.unionSet[u] with ⟨d, hd⟩
  phave ha : ∀ x, x ∈ a → x ∈ d
  · pintro x hx
    papply hd[x]
    pexists a
    pconstructor
    · papply unorderedPair_mem_left[a, n, u]
      pexact hu
    · pexact hx
  phave hn : ∀ i, i ∈ n → i ∈ d
  · pintro i hi
    papply hd[i]
    pexists n
    pconstructor
    · papply unorderedPair_mem_right[a, n, u]
      pexact hu
    · pexact hi
  pcases ZF.powerSet[d] with ⟨p, hp⟩
  pcases ZF.powerSet[p] with ⟨q, hq⟩
  pcases ZF.powerSet[q] with ⟨r, hr⟩
  papply (separate_bounded_predicate
    (fun s => functionOn(s, n) ∧ ∀ i x, valueAt(s, i, x) → x ∈ a))[r]
  pintro s row
  pcases row with ⟨⟨entries, _⟩, range⟩
  papply hr[s]
  pintro k hk
  phave coords : ∃ i x, i ∈ n ∧ orderedPair(i, x, k)
  · papply entries[k]
    pexact hk
  pcases coords with ⟨i, x, hi, pair⟩
  phave hid : i ∈ d
  · papply hn[i]
    pexact hi
  phave hxd : x ∈ d
  · papply ha[x]
    papply range[i, x]
    papply valueAt_of_orderedPair[s, i, x, k]
    · pexact hk
    · pexact pair
  pcases pair with ⟨l, m, hl, hm, hpair⟩
  papply hq[k]
  papply unorderedPair_subset[p, l, m, k]
  · papply hp[l]
    papply unorderedPair_subset[d, i, i, l]
    · pexact hid
    · pexact hid
    · pexact hl
  · papply hp[m]
    papply unorderedPair_subset[d, i, x, m]
    · pexact hid
    · pexact hxd
    · pexact hm
  · pexact hpair

end ZF

end FOL

end
