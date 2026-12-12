module

public import PRAProver.Library.FOL.Arithmetic.Representation.Beta

/-!
# Representing primitive recursion

In the base formula the free variables, starting at position zero, are the output and the
parameter. In the step formula they are the output, the step index, the previous value, and the
parameter. Both formulas may have further free variables.

`betaRecGraph p q y n x` says that a beta code stores a sequence starting with a value of `p`
at `x`, following the steps of `q`, and ending with `y` at index `n`. Keeping `x` and `n`
separate lets the successor rule append one value while keeping `x` fixed. The programs
represented by `Arithmetic.rep` take one input. Their recursion formula `recGraph p q y z`
therefore takes `z = pair x n` and supplies `pair x (pair i u)` to the step program at index
`i` with previous value `u`.

`recGraph` requires that the code give at most one value at each index through `n`. For a
numeral step count, Q can then identify the output of each step with the value read by the
next. Several codes may describe the same computation. The argument works for each of them,
so the formula simply asks for a code with this property. The uniqueness check uses only
bounded quantifiers, so the graph is Σ₁ when the base and step graphs are Σ₁.

- `Q.betaSequence_of_isProofOf` builds a proof that a given code satisfies the base and step
  formulas from proofs of their numeral instances. `Q.recGraph_num_iff_of_isProofOf` identifies
  the output at a numeral input.
- `ISigma₁.betaRecGraph_total` proves totality when the base and step formulas are total and Σ₁.
  `PA.betaRecGraph_total` gives the same conclusion for arbitrary total base and step formulas.
- In IΣ₁, uniqueness of remainders gives the decoding condition for every code.
  `ISigma₁.recGraph_iff_betaRecGraph` therefore lets the proofs of `ISigma₁.recGraph_total` and
  `ISigma₁.recGraph_unique` use the corresponding results for `betaRecGraph`.
-/

set_option pra.maxDepth 8192

namespace FOL

pra

namespace Arithmetic

/-- `(betaSequence p q b c n x)` states that the beta code `(b, c)` starts with a
base value for `p` on `x` and satisfies the step graph `q` below `n`. -/
fol_def betaSequence over Arithmetic (p : formula of 2) (q : formula of 4) :
    term → term → term → term → formula :=
  fun b c n x =>
  (∃ u, p(x, u) ∧ betaBounded u b c 0) ∧
    ∀ i, i < n → ∃ u v,
      betaBounded u b c i ∧ q(x, u, i, v) ∧ betaBounded v b c succ(i)

/-- `betaRecGraph p q y n x` says that some beta sequence for base `p` and step `q` with
parameter `x` has value `y` at index `n`. -/
fol_def betaRecGraph over Arithmetic (p : formula of 2) (q : formula of 4) :
    term → term → term → formula :=
  fun y n x =>
  ∃ b c, betaSequence p q b c n x ∧ betaBounded y b c n

/-- `recStepGraph q v i u x` applies the unary step graph `q` to the encoded triple
`pair x (pair i u)` with output `v`. -/
fol_def recStepGraph over Arithmetic (q : formula of 2) : term → term → term → term → formula :=
  fun v i u x =>
  ∃ a b, pair a i u ∧ pair b x a ∧ q(b, v)

/-- `recStepFormula q` is the step formula for `q` with positions `(output, index, accumulator,
parameter)`. -/
fol_def recStepFormula over Arithmetic (q : formula of 2) : formula of 4 := fun x u i v =>
  recStepGraph ${q} v i u x

theorem recStepFormula_eq (q : Nat) :
    recStepFormula q = recStepGraph
      (FOL.Formula.subst
        (FOL.liftSubst (FOL.shiftSubst language 4) language 2)
        language q)
      (Term.var language 0) (Term.var language 1)
      (Term.var language 2) (Term.var language 3) := rfl

/-- `betaFunctional b c n` states that at each index `i < succ(n)`, `betaBounded` holds for at most
one value `r < betaModulus c i`. -/
fol_def betaFunctional over Arithmetic : term → term → term → formula := fun b c n =>
  ∀ i, i < succ(n) → ∀ r, r < betaModulus c i → ∀ s, s < betaModulus c i →
    betaBounded r b c i → betaBounded s b c i → r = s

/-- `recGraph p q y z` states that for the input `z = pair x n`, some beta sequence on `x`
follows base `p` and step `q`, has at most one value at each index through `n`, and gives `y`
at index `n`. -/
fol_def recGraph over Arithmetic (p q : formula of 2) : term → term → formula := fun y z =>
  ∃ x n b c, pair z x n ∧ betaFunctional b c n ∧
    betaSequence p (fun a u i v => recStepGraph q v i u a) b c n x ∧ betaBounded y b c n

/-- For a beta sequence on `num x` that follows `p` and `q` and is functional through `num n`,
every value at index `num k` equals `num r`. -/
fol_def certifiedEntryEq over Arithmetic (p : formula of 2) (q : formula of 4)
    (n x k r : Nat) : formula :=
  ∀ b c, betaFunctional b c ${num n} → betaSequence p q b c ${num n} ${num x} →
    ∀ y, betaBounded y b c ${num k} → y = ${num r}

end Arithmetic

end

open PRAProver.Library.FOL.DSL in
run_cmd do
  registerCalculation `FOL.Arithmetic.recStepFormula_eq

pra

namespace ISigma₁

open Arithmetic

fol_theorem betaSequence_of_succ (p q : Nat) : ISigma₁ ⊢
    ∀ b c n x, betaSequence ${p} ${q} b c succ(n) x → betaSequence ${p} ${q} b c n x := by
  pintro b c n x ⟨base, steps⟩
  pconstructor
  · pexact base
  · pintro i hi
    pexact steps(i)[lt_succ_of_lt(i, n)[hi]]

fol_theorem betaSequence_mono (p : formula of 2) (q : formula of 4) : ISigma₁ ⊢
    ∀ b c n x d e,
    (∀ i r, i < succ(n) → betaBounded r b c i → betaBounded r d e i) →
    betaSequence p q b c n x → betaSequence p q d e n x := by
  pintro b c n x d e preserve ⟨⟨r, hpr, hbr⟩, steps⟩
  pconstructor
  · pexact ⟨r, hpr, preserve(0, r)[Q.zero_lt_succ(n), hbr]⟩
  · pintro i hi
    pcases steps(i)[hi] with ⟨u, v, hu, step, hv⟩
    pexact ⟨u, v, preserve(i, u)[lt_succ_of_lt(i, n)[hi], hu], step,
      preserve(succ(i), v)[and_right[Q.succ_lt_succ_iff(i, n), hi], hv]⟩

fol_theorem betaSequence_succ (p : formula of 2) (q : formula of 4) : ISigma₁ ⊢
    ∀ b c n x u v, betaSequence p q b c n x →
    betaBounded u b c n → q(x, u, n, v) → betaBounded v b c succ(n) →
    betaSequence p q b c succ(n) x := by
  pintro b c n x u v ⟨base, steps⟩ hu step hv
  pconstructor
  · pexact base
  · pintro i hi
    pcases and_left[lt_succ_iff_lt_or_eq(i, n), hi] with hin | he
    · pexact steps(i)[hin]
    · psubst he
      pexact ⟨u, v, hu, step, hv⟩

/-- If the sequence has value `u` at `n` and the step formula takes `u` to `v`, there is a
code for the sequence extended by `v`. -/
fol_theorem exists_betaSequence_succ (p : formula of 2) (q : formula of 4) : ISigma₁ ⊢
    ∀ b c n v x u, betaSequence p q b c n x →
    betaBounded u b c n → q(x, u, n, v) → ∃ d e, betaSequence p q d e succ(n) x ∧
    betaBounded v d e succ(n) := by
  pintro b c n v x u sequence hu step
  pcases betaBounded_extend(b, c, succ(n), v) with ⟨d, e, preserve, last⟩
  phave moved := (betaSequence_mono ${p} ${q})(b, c, n, x, d, e)[preserve, sequence]
  pexact ⟨d, e, (betaSequence_succ ${p} ${q})(d, e, n, x, u, v)[moved,
    preserve(n, u)[lt_succ_self(n), hu], step, last], last⟩

fol_theorem betaRecGraph_zero_elim (p : formula of 2) (q : formula of 4) : ISigma₁ ⊢
    ∀ y x, betaRecGraph p q y 0 x → p(x, y) := by
  pintro y x ⟨b, c, ⟨⟨u, hpu, hu⟩, _⟩, hy⟩
  psubst betaBounded_unique(y, u, b, c, 0)[hy, hu]
  pexact hpu

fol_theorem betaRecGraph_zero_intro (p : formula of 2) (q : formula of 4) : ISigma₁ ⊢
    ∀ y x, p(x, y) → betaRecGraph p q y 0 x := by
  pintro y x h
  pcases betaBounded_extend(0, 0, 0, y) with ⟨b, c, _, hy⟩
  pexists b, c
  pconstructor
  · pconstructor
    · pexact ⟨y, h, hy⟩
    · pintro i hi
      pexact false_elim[Q.not_lt_zero(i)[hi]]
  · pexact hy

fol_theorem betaRecGraph_succ_elim (p : formula of 2) (q : formula of 4) : ISigma₁ ⊢
    ∀ y n x, betaRecGraph p q y succ(n) x →
    ∃ u, betaRecGraph p q u n x ∧ q(x, u, n, y) := by
  phave restrict := betaSequence_of_succ p q
  pintro y n x ⟨b, c, sequence, hy⟩
  phave previous := restrict(b, c, n, x)[sequence]
  pcases and_right[sequence](n)[lt_succ_self(n)] with ⟨u, v, hu, step, hv⟩
  psubst betaBounded_unique(y, v, b, c, succ(n))[hy, hv]
  pexact ⟨u, ⟨b, c, previous, hu⟩, step⟩

fol_theorem betaRecGraph_succ_intro (p : formula of 2) (q : formula of 4) : ISigma₁ ⊢
    ∀ y n x, (∃ u, betaRecGraph p q u n x ∧ q(x, u, n, y)) →
    betaRecGraph p q y succ(n) x := by
  pintro y n x ⟨u, ⟨b, c, sequence, hu⟩, step⟩
  pexact (exists_betaSequence_succ ${p} ${q})(b, c, n, y, x, u)[sequence, hu, step]

/-- `ISigma₁` proves that primitive recursion is total when the Σ₁ base and step graphs are
total. -/
theorem betaRecGraph_total (p q : Nat) : isSigma₁ p = 1 → isSigma₁ q = 1 →
    (ISigma₁ ⊢ (∀ x, ∃ y, ${p}(x, y)) → (∀ i u x, ∃ v, ${q}(x, u, i, v)) →
      ∀ x n, ∃ y, betaRecGraph ${p} ${q} y n x) := by
  intro cp cq
  have base := betaRecGraph_zero_intro p q
  have step := betaRecGraph_succ_intro p q
  phave start := base
  phave extend := step
  pintro hp hq x n
  pinduction n
  · pcases hp(x) with ⟨y, hy⟩
    pexact ⟨y, start(y, x)[hy]⟩
  · pintro k ⟨u, hu⟩
    pcases hq(k, u, x) with ⟨v, hv⟩
    pexact ⟨v, extend(v, k, x)[⟨u, hu, hv⟩]⟩

/-- If the base and step graphs have unique outputs, the recursion graph does too. -/
fol_theorem betaRecGraph_unique (p : formula of 2) (q : formula of 4) : ISigma₁ ⊢
    (∀ x y z, p(x, y) → p(x, z) → y = z) →
    (∀ i u x y z, q(x, u, i, y) → q(x, u, i, z) → y = z) → ∀ x n y z,
    betaRecGraph p q y n x →
    betaRecGraph p q z n x → y = z := by
  pintro hp hq x n y z ⟨b, c, ⟨⟨u, hu, hbu⟩, hs⟩, hy⟩ ⟨d, e, ⟨⟨v, hv, hdv⟩, ht⟩, hz⟩
  phave agree : ∀ i, i ≤ n → ∃ r, betaBounded r b c i ∧ betaBounded r d e i
  · pintro i
    pinduction i
    · pintro _
      prw [← hp(x, u, v)[hu, hv]] at hdv
      pexact ⟨u, hbu, hdv⟩
    · pintro k ih hk
      phave hlt := and_left[Q.succ_le_iff_lt(k, n), hk]
      pcases ih[le_of_lt(k, n)[hlt]] with ⟨r, hrb, hrd⟩
      pcases hs(k)[hlt] with ⟨u, s, hub, hqs, hsb⟩
      pcases ht(k)[hlt] with ⟨v, t, hvd, hqt, htd⟩
      prw [betaBounded_unique(u, r, b, c, k)[hub, hrb]] at hqs
      prw [betaBounded_unique(v, r, d, e, k)[hvd, hrd]] at hqt
      prw [← hq(k, r, x, s, t)[hqs, hqt]] at htd
      pexact ⟨s, hsb, htd⟩
  pcases agree(n)[le_refl(n)] with ⟨r, hrb, hrd⟩
  ptrans r
  · pexact betaBounded_unique(y, r, b, c, n)[hy, hrb]
  · pexact betaBounded_unique(r, z, d, e, n)[hrd, hz]

fol_theorem recStepGraph_total (q : formula of 2) : ISigma₁ ⊢
    (∀ x, ∃ y, q(x, y)) → ∀ i u x, ∃ v, recStepGraph q v i u x := by
  pintro hq i u x
  pcases pair_total(i, u) with ⟨a, ha⟩
  pcases pair_total(x, a) with ⟨b, hb⟩
  pcases hq(b) with ⟨v, hv⟩
  pexact ⟨v, a, b, ha, hb, hv⟩

fol_theorem recStepGraph_unique (q : formula of 2) : ISigma₁ ⊢
    (∀ x y z, q(x, y) → q(x, z) → y = z) → ∀ i u x v w, recStepGraph q v i u x →
    recStepGraph q w i u x → v = w := by
  pintro hq i u x v w ⟨a, b, ha, hb, hqb⟩ ⟨c, d, hc, hd, hqd⟩
  prw [pair_unique(i, u, a, c)[ha, hc]] at hb
  prw [pair_unique(x, c, b, d)[hb, hd]] at hqb
  pexact hq(d, v, w)[hqb, hqd]

fol_theorem pair_exists_unique (p : formula of 3) : ISigma₁ ⊢
    (∀ x n y v, p(x, n, y) → p(x, n, v) → y = v) → ∀ z y v,
    (∃ x n, Arithmetic.pair z x n ∧ p(x, n, y)) → (∃ x n, Arithmetic.pair z x n ∧ p(x, n, v)) → y =
    v := by
  pintro unique z y v ⟨x, n, hxn, hpy⟩ ⟨a, m, ham, hpv⟩
  pcases pair_injective(z, x, n, a, m)[hxn, ham] with ⟨hx, hn⟩
  prw [hx, hn] at hpy
  pexact unique(a, m, y, v)[hpy, hpv]

end ISigma₁

namespace PA

open Arithmetic

/-- PA proves that primitive recursion is total when the base and step graphs are total. -/
fol_theorem betaRecGraph_total (p : formula of 2) (q : formula of 4) : PA ⊢
    (∀ x, ∃ y, p(x, y)) → (∀ i u x, ∃ v, q(x, u, i, v)) →
    ∀ x n, ∃ y, betaRecGraph p q y n x := by
  pintro hp hq x n
  pinduction n
  · pcases hp(x) with ⟨y, hy⟩
    pexact ⟨y, (ISigma₁.betaRecGraph_zero_intro ${p} ${q})(y, x)[hy]⟩
  · pintro k ⟨u, hu⟩
    pcases hq(k, u, x) with ⟨v, hv⟩
    pexact ⟨v, (ISigma₁.betaRecGraph_succ_intro ${p} ${q})(v, k, x)[⟨u, hu, hv⟩]⟩

end PA

namespace Q

open Arithmetic

fol_theorem exists_exists_eq_elim (p : formula of 1) (q : formula of 2) (r : formula of 1) : Q ⊢
    ∀ a b, (∀ x, p(x) → x = a) → (∀ y, q(a, y) → y = b) →
    (∃ x y, p(x) ∧ q(x, y) ∧ r(y)) → r(b) := by
  pintro a b firstUnique secondUnique ⟨x, y, hx, hy, hr⟩
  prw [firstUnique(x)[hx]] at hy
  prw [secondUnique(y)[hy]] at hr
  pexact hr

fol_theorem exists_exists_conj_intro (p : formula of 1) (q : formula of 2)
    (r : formula of 1) : Q ⊢
    ∀ a b, p(a) → q(a, b) → r(b) → ∃ x y, p(x) ∧ q(x, y) ∧ r(y) := by
  pintro a b ha hb hr
  pexact ⟨a, b, ha, hb, hr⟩

end Q

namespace Arithmetic

/-- `(representsAt p a b)` states that the graph `p` has output `num b` on
numeral input `num a`. -/
fol_def representsAt over Arithmetic (p : formula of 2) (a : Nat) (b : Nat) : formula :=
  ∀ y, p(${num a}, y) ↔ y = ${num b}

/-- `(stepRepresentsAt q x i u v)` states that the step graph `q`
at numeral parameter `x`, index `i`, and accumulator `u` has output `num v`. -/
fol_def stepRepresentsAt over Arithmetic (q : formula of 4) (x : Nat) (i : Nat) (u : Nat)
    (v : Nat) : formula :=
  ∀ y, q(${num x}, ${num u}, ${num i}, y) ↔ y = ${num v}

end Arithmetic

namespace Q

open Arithmetic

fol_theorem betaBounded_num_unique (b c i : Nat) : Q ⊢
    ∀ y z, betaBounded y ${num b} ${num c} ${num i} →
    betaBounded z ${num b} ${num c} ${num i} → y = z := by
  have represented := betaBounded_num_iff b c i
  pintro y z hy hz
  prw [and_left[represented(y), hy], and_left[represented(z), hz]]

theorem exists_betaBounded_of_isProofOf (q b c x i u v proof : Nat) :
    _root_.beta b c i = u → _root_.beta b c (S i) = v → IsProofOf language isAxiomOf
    (stepRepresentsAt q x i u v) proof →
    (Q ⊢ ${Formula.instantiate language (fol_formula[Arithmetic |
      ∃ u v, betaBounded u ${num b} ${num c} ${Term.var language 0} ∧
        ${Formula.subst (liftSubst (shiftSubst language 1) language 4) language q}(
          ${num x}, u, ${Term.var language 0}, v) ∧
        betaBounded v ${num b} ${num c} succ(${Term.var language 0})]) (num i)}) := by
  intro hu hv hp
  have current := betaBounded_num b c i
  have next := betaBounded_num b c (S i)
  rw [hu] at current
  rw [hv, num_succ] at next
  have step : Q ⊢ stepRepresentsAt ${q} x i u v := ⟨proof, hp⟩
  pexact (exists_exists_conj_intro (fun a => betaBounded a ${num b} ${num c} ${num i})
      (fun a v => ${q}(${num x}, a, ${num i}, v))
      (fun v => betaBounded v ${num b} ${num c} succ(${num i})))(${num u}, ${num v})[current,
      and_right[step(${num v}), rfl], next]

extract_witness exists_betaBounded_of_isProofOf

/-- Construct a Q proof of the sequence from checked base and step instances and a beta code. -/
theorem betaSequence_of_isProofOf (values proofs : Nat → Nat) (p q b c n x base : Nat) :
    IsProofOf language isAxiomOf (representsAt p x (values 0)) base → (∀ i, i < n → IsProofOf
    language isAxiomOf (stepRepresentsAt q x i (values i) (values (S i))) (proofs i)) →
    (∀ i, i ≤ n → _root_.beta b c i = values i) →
    (Q ⊢ betaSequence ${p} ${q} ${num b} ${num c} ${num n} ${num x}) := by
  intro hb hs encoded
  have steps := boundedAll_of_isProofOf (fol_formula[Arithmetic |
      ∃ u v, betaBounded u ${num b} ${num c} ${Term.var language 0} ∧
        ${Formula.subst (liftSubst (shiftSubst language 1) language 4) language q}(
          ${num x}, u, ${Term.var language 0}, v) ∧
        betaBounded v ${num b} ${num c} succ(${Term.var language 0})]) n
    (fun i => exists_betaBounded_of_isProofOf.witness
      q b c x i (values i) (values (S i)) (proofs i))
    (fun i hi => exists_betaBounded_of_isProofOf.witness_correct q b c x i (values i) (values (S i))
      (proofs i)
      (encoded i (le_of_lt i n hi)) (encoded (S i) hi) (hs i hi))
  rw [boundedAll] at steps
  have initial : Q ⊢ representsAt ${p} x (values 0) := ⟨base, hb⟩
  have value := betaBounded_num b c 0
  rw [encoded 0 (_root_.zero_le n)] at value
  pexact ⟨⟨${num (values 0)}, and_right[initial(${num (values 0)}), rfl], value⟩, steps⟩

fol_theorem eq_num_of_recStepGraph (q : formula of 2) (x i u v : Nat) : Q ⊢
    (∀ y, q(${num (_root_.pair x (_root_.pair i u))}, y) ↔ y = ${num v}) →
    ∀ y, recStepGraph q y ${num i} ${num u} ${num x} → y = ${num v} := by
  have firstPair := pair_num_iff i u
  have secondPair := pair_num_iff x (_root_.pair i u)
  pintro hq y witness
  papply hq(y)
  papply (exists_exists_eq_elim (fun a => Arithmetic.pair a ${num i} ${num u})
      (fun a b => Arithmetic.pair b ${num x} a)
      (fun b => q(b, y)))(${num (_root_.pair i u)}, ${num (_root_.pair x (_root_.pair i u))})
  · pintro a ha
    pexact and_left[firstPair(a), ha]
  · pintro b hb
    pexact and_left[secondPair(b), hb]
  · pexact witness

fol_theorem recStepGraph_of_eq_num (q : formula of 2) (x i u v : Nat) : Q ⊢
    (∀ y, q(${num (_root_.pair x (_root_.pair i u))}, y) ↔ y = ${num v}) → ∀ y, y = ${num v} →
    recStepGraph q y ${num i} ${num u} ${num x} := by
  have firstPair := pair_num i u
  have secondPair := pair_num x (_root_.pair i u)
  pintro hq y hy
  pexact (exists_exists_conj_intro (fun a => Arithmetic.pair a ${num i} ${num u})
      (fun a b => Arithmetic.pair b ${num x} a)
      (fun b => q(b, y)))(${num (_root_.pair i u)}, ${num (_root_.pair x (_root_.pair i u))})[
      firstPair, secondPair, and_right[hq(y), hy]]

fol_theorem recStepGraph_num_iff (q : formula of 2) (x i u v : Nat) : Q ⊢
    (∀ y, q(${num (_root_.pair x (_root_.pair i u))}, y) ↔ y = ${num v}) →
    ∀ y, recStepGraph q y ${num i} ${num u} ${num x} ↔ y = ${num v} := by
  have forward := eq_num_of_recStepGraph q x i u v
  have backward := recStepGraph_of_eq_num q x i u v
  pintro hq
  phave hf := forward[hq]
  phave hb := backward[hq]
  pintro y
  pexact ⟨hf(y), hb(y)⟩

end Q

extract_witness FOL.ISigma₁.pair_exists_unique FOL.PA.betaRecGraph_total
  FOL.ISigma₁.betaRecGraph_unique FOL.ISigma₁.recStepGraph_total FOL.ISigma₁.recStepGraph_unique
  FOL.Q.recStepGraph_num_iff FOL.Q.recStepGraph_of_eq_num FOL.Q.eq_num_of_recStepGraph

namespace Q

open Arithmetic

fol_theorem betaFunctional_unique : Q ⊢ ∀ b c n i r s,
    betaFunctional b c n → i < succ(n) → betaBounded r b c i → betaBounded s b c i → r = s := by
  pintro b c n i r s hf hi hr hs
  pexact hf(i)[hi](r)[and_left[hr]](s)[and_left[hs], hr, hs]

theorem certifiedEntryEq_zero (p q n x r proof : Nat) :
    IsProofOf language isAxiomOf (representsAt p x r) proof
      → (Q ⊢ certifiedEntryEq ${p} ${q} n x 0 r) := by
  intro checked
  have base : Q ⊢ representsAt ${p} x r := ⟨proof, checked⟩
  have bound := lt_num 0 (S n) (and_right (_root_.succ_le_succ 0 n) (_root_.zero_le n))
  rw [num_zero, num_succ] at bound
  phave hb : ∀ u, ${p}(${num x}, u) ↔ u = ${num r} := base
  pintro b c hf seq y hy
  pcases and_left[seq] with ⟨u, hu, hbu⟩
  phave eq := and_left[hb(u), hu]
  ptrans u
  · pexact betaFunctional_unique(b, c, ${num n}, 0, y, u)[hf, bound, hy, hbu]
  · pexact eq

theorem certifiedEntryEq_succ (p q n x k r s prev proof : Nat) : k < n →
    IsProofOf language isAxiomOf (certifiedEntryEq p q n x k r) prev →
    IsProofOf language isAxiomOf (stepRepresentsAt q x k r s) proof →
    (Q ⊢ certifiedEntryEq ${p} ${q} n x (S k) s) := by
  intro hk hprev hs
  have previous : Q ⊢ certifiedEntryEq ${p} ${q} n x k r := ⟨prev, hprev⟩
  have step : Q ⊢ stepRepresentsAt ${q} x k r s := ⟨proof, hs⟩
  have bound := lt_num (S k) (S n) (and_right (_root_.succ_le_succ (S k) n) hk)
  rw [num_succ k, num_succ n] at bound
  rw [certifiedEntryEq, num_succ]
  phave earlier := previous
  phave result := step
  pintro b c hf seq y hy
  pcases and_right[seq](${num k})[(lt_num k n hk)] with ⟨u, v, hu, hq, hv⟩
  prw [earlier(b, c)[hf, seq](u)[hu]] at hq
  ptrans v
  · pexact betaFunctional_unique(b, c, ${num n}, succ(${num k}), y, v)[hf, bound, hy, hv]
  · pexact and_left[result(v), hq]

extract_witness certifiedEntryEq_zero certifiedEntryEq_succ

def certifiedEntryProof (values proofs : Nat → Nat) (p q n x base : Nat) : Nat → Nat :=
  primrec (certifiedEntryEq_zero.witness p q n x (values 0) base)
    (fun k prev => certifiedEntryEq_succ.witness p q n x k (values k) (values (S k))
      prev (proofs k))

theorem certifiedEntryEq_of_isProofOf (values proofs : Nat → Nat) (p q n x base k : Nat) :
    IsProofOf language isAxiomOf (representsAt p x (values 0)) base →
    (∀ i, i < n → IsProofOf language isAxiomOf
      (stepRepresentsAt q x i (values i) (values (S i))) (proofs i)) →
    k ≤ n → (Q ⊢ certifiedEntryEq ${p} ${q} n x k (values k)) := by
  intro hb hs
  let proof := certifiedEntryProof values proofs p q n x base
  have checked : ∀ j, j ≤ n → IsProofOf language isAxiomOf (certifiedEntryEq p q n x j (values j))
      (proof j) := by
    intro j
    induction j with j ih
    · intro hj
      exact certifiedEntryEq_zero.witness_correct p q n x (values 0) base hb
    · intro hj
      exact certifiedEntryEq_succ.witness_correct p q n x j (values j) (values (S j)) (proof j)
        (proofs j) hj (ih (le_trans j (S j) n (le_succ_self j) hj)) (hs j hj)
  exact fun hk => ⟨proof k, checked k hk⟩

theorem betaFunctional_at_num (b c i : Nat) :
    (Q ⊢ ${Formula.instantiate language (fol_formula[Arithmetic |
      ∀ r, r < betaModulus ${num c} #0 → ∀ s, s < betaModulus ${num c} #0 →
        betaBounded r ${num b} ${num c} #0 → betaBounded s ${num b} ${num c} #0 → r = s])
      (num i)}) := by
  have unique := betaBounded_num_unique b c i
  pintro r hr s hs hbr hbs
  pexact unique(r, s)[hbr, hbs]

extract_witness betaFunctional_at_num

theorem betaFunctional_num (b c n : Nat) :
    (Q ⊢ betaFunctional ${num b} ${num c} ${num n}) := by
  have all := boundedAll_of_isProofOf (fol_formula[Arithmetic |
      ∀ r, r < betaModulus ${num c} #0 → ∀ s, s < betaModulus ${num c} #0 →
        betaBounded r ${num b} ${num c} #0 → betaBounded s ${num b} ${num c} #0 → r = s])
    (S n) (fun i => betaFunctional_at_num.witness b c i)
    (fun i _ => betaFunctional_at_num.witness_correct b c i)
  rw [boundedAll, num_succ] at all
  pexact all

theorem recGraph_num_iff_of_isProofOf (values proofs : Nat → Nat) (p q x n base : Nat) :
    IsProofOf language isAxiomOf (representsAt p x (values 0)) base →
    (∀ i, i < n → IsProofOf language isAxiomOf
      (stepRepresentsAt (recStepFormula q) x i (values i) (values (S i))) (proofs i)) →
    (Q ⊢ ∀ y, recGraph ${p} ${q} y ${num (_root_.pair x n)} ↔ y = ${num (values n)}) := by
  intro hb hs
  have entry := certifiedEntryEq_of_isProofOf values proofs p (recStepFormula q) n x base n
    hb hs (le_refl n)
  have input := pair_components_num (_root_.pair x n)
  rw [unpairLeft_pair, unpairRight_pair] at input
  rcases beta_exists values (S n) with ⟨b, c, hcode⟩
  have encoded : ∀ i, i ≤ n → _root_.beta b c i = values i :=
    fun i hi => hcode i (and_right (lt_succ i n) hi)
  have seq := betaSequence_of_isProofOf values proofs p (recStepFormula q) b c n x base
      hb hs encoded
  have last := betaBounded_num b c n
  rw [encoded n (le_refl n)] at last
  phave determined := entry
  phave sequence := seq
  pintro y
  pconstructor
  · pintro ⟨a, k, d, e, hp, hf, hseq, hlast⟩
    pcases input(a, k)[hp] with ⟨ha, hk⟩
    prw [ha, hk] at hseq
    prw [hk] at hf
    prw [hk] at hlast
    pexact determined(d, e)[hf, hseq](y)[hlast]
  · pintro he
    psubst he
    pexact ⟨${num x}, ${num n}, ${num b}, ${num c}, (pair_num x n),
      (betaFunctional_num b c n), sequence, last⟩

end Q

namespace ISigma₁

open Arithmetic

fol_theorem betaFunctional_all : ISigma₁ ⊢ ∀ b c n, betaFunctional b c n := by
  pintro b c n i hi r hr s hs hbr hbs
  pexact betaBounded_unique(r, s, b, c, i)[hbr, hbs]

fol_theorem recGraph_iff_betaRecGraph (p q : Nat) : ISigma₁ ⊢ ∀ z y,
    recGraph ${p} ${q} y z ↔ ∃ x n, Arithmetic.pair z x n ∧
      betaRecGraph ${p} ${recStepFormula q} y n x := by
  pintro z y
  pconstructor
  · pintro ⟨x, n, b, c, hp, hf, seq, last⟩
    pexact ⟨x, n, hp, b, c, seq, last⟩
  · pintro ⟨x, n, hp, b, c, seq, last⟩
    pexact ⟨x, n, b, c, hp, betaFunctional_all(b, c, n), seq, last⟩

/-- `ISigma₁` proves that `recGraph` has unique outputs when `p` and `q` have unique outputs. -/
fol_theorem recGraph_unique (p q : formula of 2) : ISigma₁ ⊢
    (∀ x y z, p(x, y) → p(x, z) → y = z) → (∀ x y z, q(x, y) → q(x, z) → y = z) →
    ∀ x y z, recGraph p q y x → recGraph p q z x → y = z := by
  have iff := recGraph_iff_betaRecGraph p q
  phave equiv := iff
  pintro hp hq
  phave steps := (recStepGraph_unique (fun x y => q(x, y)))[hq]
  phave unique := (betaRecGraph_unique (fun x y => p(x, y))
    (fun x u i v => ${recStepFormula q}(x, u, i, v)))[hp, steps]
  phave paired := (pair_exists_unique (fun x n y =>
    betaRecGraph ${p} ${recStepFormula q} y n x))[unique]
  pintro x y z hy hz
  pexact paired(x, y, z)[and_left[equiv(x, y), hy], and_left[equiv(x, z), hz]]

/-- `ISigma₁` proves that `recGraph` is total when `p` and `q` are total Σ₁ graphs. -/
theorem recGraph_total (p q : Nat) : isSigma₁ p = 1 → isSigma₁ q = 1 →
    (ISigma₁ ⊢ (∀ x, ∃ y, ${p}(x, y)) → (∀ x, ∃ y, ${q}(x, y)) →
      ∀ z, ∃ y, recGraph ${p} ${q} y z) := by
  intro cp cq
  have stepClass : isSigma₁ (recStepFormula q) = 1 := by classify_sigma₁
  have total := betaRecGraph_total p (recStepFormula q) cp stepClass
  have eqv := recGraph_iff_betaRecGraph p q
  phave iff := eqv
  phave recur := total
  pintro hp hq
  phave steps := (recStepGraph_total (fun x y => ${q}(x, y)))[hq]
  phave outputs := recur[hp, steps]
  pintro z
  pcases pair_surjective(z) with ⟨x, n, hpair⟩
  pcases outputs(x, n) with ⟨y, hy⟩
  pexact ⟨y, and_right[iff(z, y), ⟨x, n, hpair, hy⟩]⟩

end ISigma₁

extract_witness ISigma₁.recGraph_unique Q.recGraph_num_iff_of_isProofOf

end

end FOL
