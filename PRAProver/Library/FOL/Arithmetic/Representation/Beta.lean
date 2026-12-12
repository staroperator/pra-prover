module

public import PRAProver.Library.FOL.Arithmetic.Representation.ChineseRemainder
public import PRAProver.Library.FOL.Arithmetic.Representation.Basic
public import PRAProver.Library.Nat.Beta

/-!
# Coding finite sequences with the beta function

- `Arithmetic.beta r b c i` says that the value at index `i` of code `(b, c)` is `r`, the
  remainder of `b` modulo `1 + (i + 1) * c`. `ISigma₁.beta_total` and `ISigma₁.beta_unique`
  prove that this value exists and is unique.
- `ISigma₁.bezout_betaModulus_of_lt` gives a Bézout identity for the moduli at `i < j` when
  `c` is positive and divisible by every positive number up to `j`.
- `ISigma₁.beta_extend` uses `ISigma₁.chinese_remainder` to append a value to a coded sequence
  while preserving its earlier values.
- `ISigma₁.beta_comprehension` gives a single code for a sequence of witnesses when a Σ₁ formula
  has a witness at every index below a bound. `PA.beta_comprehension` allows any formula.
- `Arithmetic.betaBounded` also bounds the quotient in the remainder equation.
  `Q.betaBounded_num_iff` identifies its value when the code and index are numerals.
  IΣ₁ proves that `betaBounded` agrees with `beta`.
-/

namespace FOL

set_option pra.maxDepth 4096

pra

namespace Arithmetic

/-- `beta r b c i` states that `r` is the value of the beta code `(b, c)` at index `i`. -/
fol_def beta over Arithmetic : term → term → term → term → formula := fun r b c i =>
  remainder r b (Arithmetic.betaModulus c i)

end Arithmetic

namespace ISigma₁

open Arithmetic

/-- If `a * x = b * y` and `x = y + b²`, then `x` is a Bézout coefficient for
`succ(a)` modulo `succ(b)`. The other coefficient is the predecessor of `y + b`. -/
fol_theorem bezout_succ_of_square_difference : ISigma₁ ⊢
    ∀ a b x y, 0 < b → a * x = b * y → x = y + b * b → bezout succ(a) succ(b) := by
  pintro a b x y hb hmul hdiff
  phave hpos : 0 < y + b := lt_of_lt_of_le(..)[hb, le_add_left(b, y)]
  pcases positive_predecessor(y + b)[hpos] with ⟨z, hz⟩
  pexists x, z
  papply add_right_cancel(succ(a) * x, 1 + succ(b) * z, succ(b))
  ptrans b * y + (y + b * b) + succ(b)
  · prw [succ_mul, hmul, hdiff]
  · ptrans 1 + succ(b) * (y + b)
    · pring
    · prw [hz, ArithmeticBase.mul_succ, add_assoc]

fol_theorem bezout_succ_mul_of_mul_eq_add : ISigma₁ ⊢
    ∀ u v c t, 0 < v * c → v * t = u * t + c → bezout succ(u * c) succ(v * c) := by
  pintro u v c t hpos hstep
  papply bezout_succ_of_square_difference(u * c, v * c,
    v * v * c * (v * t), v * v * c * (u * t))[hpos]
  · pring
  · ptrans v * v * c * (u * t + c)
    · prw [hstep]
    · pring

/-- The beta moduli at distinct increasing indices admit an oriented Bézout identity. -/
fol_theorem bezout_betaModulus_of_lt : ISigma₁ ⊢
    ∀ i j c, 0 < c → i < j → (∀ g, 0 < g → g ≤ j → divides g c) →
    bezout (Arithmetic.betaModulus c i) (Arithmetic.betaModulus c j) := by
  pintro i j c hc hij hdiv
  pcases ArithmeticBase.exists_add_of_lt(..)[hij] with ⟨k, hk⟩
  phave hj : j = i + succ(k)
  · ptrans k + succ(i)
    · pexact eq_symm[hk]
    · pring
  pcases hdiv(succ(k))[Q.zero_lt_succ(k), Q.le_of_add_eq(..)[eq_symm[hj]]] with ⟨t, ht⟩
  papply bezout_succ_mul_of_mul_eq_add(succ(i), succ(j), c, t)
  · pexact and_right[mul_pos_iff(succ(j), c), ⟨Q.zero_lt_succ(j), hc⟩]
  · ptrans succ(i + succ(k)) * t
    · prw [hj]
    · ptrans succ(i) * t + succ(k) * t
      · pring
      · prw [ht]

/-- Every beta code has a value at every index. -/
fol_theorem beta_total : ISigma₁ ⊢ ∀ b c i, ∃ r, Arithmetic.beta r b c i := by
  pintro b c i
  pexact remainder_total(Arithmetic.betaModulus c i, b)[Q.zero_lt_succ(succ(i) * c)]

/-- A beta code has at most one value at each index. -/
fol_theorem beta_unique : ISigma₁ ⊢
    ∀ r s b c i, Arithmetic.beta r b c i → Arithmetic.beta s b c i → r = s := by
  pintro r s b c i hr hs
  pexact remainder_unique(r, s, b, Arithmetic.betaModulus c i)[hr, hs]

fol_theorem lt_betaModulus_mul_succ_of_le : ISigma₁ ⊢
    ∀ a b i r, 0 < a → r ≤ b → r < Arithmetic.betaModulus (a * succ(b)) i := by
  pintro a b i r ha hr
  papply Q.lt_succ_iff_le(r, succ(i) * (a * succ(b)))
  papply le_trans(..)[hr]
  papply le_trans(..)[le_succ_self(b)]
  pexact le_trans(..)[le_mul_left(succ(b), a)[ha],
      le_mul_left(a * succ(b), succ(i))[Q.zero_lt_succ(i)]]

fol_theorem bezout_betaModulus_mul_succ_of_lt : ISigma₁ ⊢
    ∀ a b l, 0 < a → (∀ g, 0 < g → g ≤ l → divides g a) → ∀ i j, i < j → j < l →
    bezout (Arithmetic.betaModulus (a * succ(b)) i) (Arithmetic.betaModulus (a * succ(b)) j) := by
  pintro a b l ha hdiv i j hij hjl
  phave hpos : 0 < a * succ(b) := and_right[mul_pos_iff(a, succ(b)), ⟨ha, Q.zero_lt_succ(b)⟩]
  papply bezout_betaModulus_of_lt(i, j, a * succ(b))[hpos, hij]
  pintro g hg hgj
  phave hgl : g ≤ l := le_trans(..)[hgj, le_of_lt(j, l)[hjl]]
  pexact divides_mul_right(g, a, succ(b))[hdiv(g)[hg, hgl]]

end ISigma₁

namespace Arithmetic

/-- `betaBounded r b c i` is the beta relation with its quotient bounded by `b`. -/
fol_def betaBounded over Arithmetic : term → term → term → term → formula := fun r b c i =>
  r < Arithmetic.betaModulus c i ∧ ∃ q, q ≤ b ∧ b = Arithmetic.betaModulus c i * q + r

/-- The residue at `i` when appending `z` to the first `n` values of the code `(b, c)`. -/
fol_def betaAppendResidue over Arithmetic (b c n z : term) : formula of 2 := fun i r =>
  (i < n ∧ Arithmetic.beta r b c i) ∨ (i = n ∧ r = z)

end Arithmetic

namespace ISigma₁

open Arithmetic

fol_theorem exists_betaAppendResidue : ISigma₁ ⊢ ∀ a b c n z, 0 < a →
    ∀ i, i < succ(n) → ∃ r, (betaAppendResidue b c n z)(i, r) ∧
      r < betaModulus (a * succ(b + z)) i := by
  pintro a b c n z ha i hi
  pcases and_left[lt_succ_iff_lt_or_eq(i, n), hi] with hin | he
  · pcases beta_total(b, c, i) with ⟨r, hr⟩
    pcases hr with ⟨hlt, q, hq⟩
    phave hrb : r ≤ b
    · prw [hq]
      pexact le_add_left(r, betaModulus c i * q)
    pexact ⟨r, or_left[⟨hin, hlt, q, hq⟩],
      lt_betaModulus_mul_succ_of_le(a, b + z, i, r)[ha, le_add_of_le_right(r, b, z)[hrb]]⟩
  · pexact ⟨z, or_right[⟨he, rfl⟩],
      lt_betaModulus_mul_succ_of_le(a, b + z, i, z)[ha, le_add_left(z, b)]⟩

fol_theorem beta_extend_of_betaAppendResidue : ISigma₁ ⊢ ∀ b c n z d e,
    (∀ i, i < succ(n) → ∃ r, (betaAppendResidue b c n z)(i, r) ∧ Arithmetic.beta r d e i) →
    (∀ i r, i < n → Arithmetic.beta r b c i → Arithmetic.beta r d e i) ∧
      Arithmetic.beta z d e n := by
  pintro b c n z d e hall
  pconstructor
  · pintro i r hin hr
    pcases hall(i)[lt_succ_of_lt(i, n)[hin]] with ⟨s, ⟨hi, hs⟩ | ⟨hi, hs⟩, value⟩
    · psubst beta_unique(r, s, b, c, i)[hr, hs]
      pexact value
    · prw [hi] at hin
      pexact false_elim[not_lt_of_ge(n, n)[le_refl(n), hin]]
  · pcases hall(n)[lt_succ_self(n)] with ⟨r, ⟨hi, hr⟩ | ⟨hi, hr⟩, value⟩
    · pexact false_elim[not_lt_of_ge(n, n)[le_refl(n), hi]]
    · prw [hr] at value
      pexact value

/-- A finite beta sequence can be extended by one value, preserving all earlier entries. -/
fol_theorem beta_extend : ISigma₁ ⊢
    ∀ b c n z, ∃ d e, (∀ i r, i < n → Arithmetic.beta r b c i → Arithmetic.beta r d e i) ∧
    Arithmetic.beta z d e n := by
  pintro b c n z
  pcases finite_common_multiple(succ(n)) with ⟨a, ha, hdiv⟩
  phave pairs := bezout_betaModulus_mul_succ_of_lt(a, b + z, succ(n))[ha, hdiv]
  have admissible : isSigma₁ (betaAppendResidue b c n z) = 1 := by classify_sigma₁
  have crt := chinese_remainder (betaAppendResidue b c n z) admissible
  pcases crt(a * succ(b + z), succ(n))[exists_betaAppendResidue(a, b, c, n, z)[ha], pairs] with
    ⟨d, hall⟩
  pexact ⟨d, a * succ(b + z),
    beta_extend_of_betaAppendResidue(b, c, n, z, d, a * succ(b + z))[hall]⟩

/-- If a Σ₁ formula has a witness at every index below `l`, one beta code stores a witness for
each index. -/
theorem beta_comprehension (p : Nat) : isSigma₁ p = 1 →
    (ISigma₁ ⊢ ∀ l, (∀ i, i < l → ∃ r, ${p}(i, r)) →
      ∃ b c, ∀ i, i < l → ∃ r, ${p}(i, r) ∧ Arithmetic.beta r b c i) := by
  intro hp
  pintro l witnesses
  phave prefixes : ∀ k, k ≤ l → ∃ b c, ∀ i, i < k → ∃ r, ${p}(i, r) ∧ Arithmetic.beta r b c i
  · pintro k
    pinduction k
    · pintro _
      pexists 0, 0
      pintro i hi
      pexact false_elim[Q.not_lt_zero(i)[hi]]
    · pintro k ih hk
      phave hkl := and_left[Q.succ_le_iff_lt(k, l), hk]
      pcases ih[le_of_lt(k, l)[hkl]] with ⟨b, c, coded⟩
      pcases witnesses(k)[hkl] with ⟨z, hz⟩
      pcases beta_extend(b, c, k, z) with ⟨d, e, earlier, last⟩
      pexists d, e
      pintro i hi
      pcases and_left[lt_succ_iff_lt_or_eq(i, k), hi] with hik | he
      · pcases coded(i)[hik] with ⟨r, hr, value⟩
        pexact ⟨r, hr, earlier(i, r)[hik, value]⟩
      · psubst he
        pexact ⟨z, hz, last⟩
  pexact prefixes(l)[le_refl(l)]

fol_theorem betaBounded_iff : ISigma₁ ⊢
    ∀ r b c i, betaBounded r b c i ↔ Arithmetic.beta r b c i := by
  pintro r b c i
  pconstructor
  · pintro ⟨hr, q, hqb, he⟩
    pexact ⟨hr, q, he⟩
  · pintro ⟨hr, q, he⟩
    phave hq : q ≤ Arithmetic.betaModulus c i * q + r := le_trans(..)[
        le_mul_left(q, Arithmetic.betaModulus c i)[Q.zero_lt_succ(succ(i) * c)],
        le_add_right(Arithmetic.betaModulus c i * q, r)]
    pexact ⟨hr, q, le_of_eq_right(..)[hq, eq_symm[he]], he⟩

fol_theorem betaBounded_total : ISigma₁ ⊢ ∀ b c i, ∃ r, betaBounded r b c i := by
  pintro b c i
  pcases beta_total(b, c, i) with ⟨r, hr⟩
  pexact ⟨r, and_right[betaBounded_iff(r, b, c, i), hr]⟩

fol_theorem betaBounded_unique : ISigma₁ ⊢
    ∀ r s b c i, betaBounded r b c i → betaBounded s b c i → r = s :=
    by
  pintro r s b c i hr hs
  pexact beta_unique(r, s, b, c, i)[and_left[betaBounded_iff(r, b, c, i), hr],
      and_left[betaBounded_iff(s, b, c, i), hs]]

fol_theorem betaBounded_extend : ISigma₁ ⊢
    ∀ b c n z, ∃ d e,
    (∀ i r, i < n → betaBounded r b c i → betaBounded r d e i) ∧
    betaBounded z d e n := by
  pintro b c n z
  pcases beta_extend(b, c, n, z) with ⟨d, e, earlier, last⟩
  pexists d, e
  pconstructor
  · pintro i r hi hr
    papply betaBounded_iff(r, d, e, i)
    pexact earlier(i, r)[hi, and_left[betaBounded_iff(r, b, c, i), hr]]
  · pexact and_right[betaBounded_iff(z, d, e, n), last]

end ISigma₁

namespace PA

open Arithmetic

/-- If a formula has a witness at every index below `l`, PA proves that one beta code stores
a witness for each index. -/
fol_theorem beta_comprehension (p : formula of 2) : PA ⊢
    ∀ l, (∀ i, i < l → ∃ r, p(i, r)) → ∃ b c, ∀ i, i < l → ∃ r, p(i, r) ∧
    Arithmetic.beta r b c i := by
  pintro l h
  pcases (finite_witness_bound (fun i r => p(i, r)))(l)[h] with ⟨bound, hwitnesses⟩
  pcases ISigma₁.finite_common_multiple(l) with ⟨a, hapos, hdiv⟩
  phave hcode : ∃ b, remainderPrefix p (a * succ(bound)) l b
  · papply (chinese_remainder (fun i r => p(i, r)))(a * succ(bound), l)
    · pintro i hi
      pcases hwitnesses(i)[hi] with ⟨r, hpr, hrbound⟩
      pexact ⟨r, hpr, ISigma₁.lt_betaModulus_mul_succ_of_le(a, bound, i, r)[hapos, hrbound]⟩
    · pexact ISigma₁.bezout_betaModulus_mul_succ_of_lt(a, bound, l)[hapos, hdiv]
  pcases hcode with ⟨b, hb⟩
  pexact ⟨b, a * succ(bound), hb⟩

end PA

namespace Q

open Arithmetic

fol_theorem betaModulus_num (c i : Nat) : Q ⊢
    Arithmetic.betaModulus ${num c} ${num i} = ${num (S (S i * c))} := by
  have h := mul_num (S i) c
  rw [num_succ] at h
  rw [num_succ]
  prw [h]

fol_theorem betaBounded_num (b c i : Nat) : Q ⊢
    betaBounded ${num (_root_.beta b c i)} ${num b} ${num c} ${num i} := by
  have hr := lt_num (_root_.beta b c i) (S (S i * c)) (_root_.beta_lt b c i)
  have hq := le_num (b / S (S i * c)) b (div_le_self b (S (S i * c)))
  have hm := betaModulus_num c i
  have hp := mul_num (S (S i * c)) (b / S (S i * c))
  have hs := add_num (S (S i * c) * (b / S (S i * c))) (_root_.beta b c i)
  have he : S (S i * c) * (b / S (S i * c)) + _root_.beta b c i = b :=
    div_mod b (S (S i * c))
  rw [he] at hs
  pconstructor
  · prw [hm]
    pexact hr
  · pexists ${num (b / S (S i * c))}
    pconstructor
    · pexact hq
    · prw [hm, hp, hs]

theorem num_ne_betaModulus_mul_add (b c i r q : Nat) :
    r < S (S i * c) → ¬ r = _root_.beta b c i → (Q ⊢ ${Formula.instantiate language
    (fol_formula[Arithmetic |
      ${num b} ≠ Arithmetic.betaModulus ${num c} ${num i} *
        ${Term.var language 0} + ${num r}]) (num q)}) := by
  intro hr hne
  have hn : ¬ b = S (S i * c) * q + r := by
    intro he
    have value := and_right (div_mod_unique b (S (S i * c)) q r
      (_root_.succ_ne_zero (S i * c)) (eq_symm he) hr)
    exact hne (eq_symm value)
  have unequal := num_ne b (S (S i * c) * q + r) hn
  have hm := betaModulus_num c i
  have hp := mul_num (S (S i * c)) q
  have hs := add_num (S (S i * c) * q) r
  pintro he
  papply unequal
  prw [he, hm, hp, hs]

extract_witness num_ne_betaModulus_mul_add

theorem not_betaBounded_num (b c i r : Nat) :
    r < S (S i * c) → ¬ r = _root_.beta b c i →
    (Q ⊢ ¬ betaBounded ${num r} ${num b} ${num c} ${num i}) := by
  intro hr hne
  have all := boundedAll_of_isProofOf
    (fol_formula[Arithmetic |
      ${num b} ≠ Arithmetic.betaModulus ${num c} ${num i} *
        ${Term.var language 0} + ${num r}]) (S b)
    (fun q => num_ne_betaModulus_mul_add.witness b c i r q)
    (fun q hq => num_ne_betaModulus_mul_add.witness_correct b c i r q hr hne)
  rw [boundedAll, num_succ b] at all
  pintro ⟨hlt, q, hqb, he⟩
  pexact all(q)[hqb, he]

theorem betaBounded_num_iff_of_eq (b c i r : Nat) :
    r = _root_.beta b c i →
    (Q ⊢ ${Formula.instantiate language (fol_formula[Arithmetic |
      betaBounded ${Term.var language 0} ${num b} ${num c} ${num i} ↔
        ${Term.var language 0} = ${num (_root_.beta b c i)}]) (num r)}) := by
  intro h
  rw [h]
  pconstructor
  · pintro hr
    prefl
  · pintro hr
    pexact betaBounded_num b c i

theorem betaBounded_num_iff_of_ne (b c i r : Nat) :
    r < S (S i * c) → ¬ r = _root_.beta b c i →
    (Q ⊢ ${Formula.instantiate language (fol_formula[Arithmetic |
      betaBounded ${Term.var language 0} ${num b} ${num c} ${num i} ↔
        ${Term.var language 0} = ${num (_root_.beta b c i)}]) (num r)}) := by
  intro hr hne
  have hn := not_betaBounded_num b c i r hr hne
  have neq := num_ne r (_root_.beta b c i) hne
  pconstructor
  · pintro h
    pexact false_elim[hn[h]]
  · pintro h
    pexact false_elim[neq[h]]

extract_witness betaBounded_num_iff_of_eq betaBounded_num_iff_of_ne

/-- `betaBoundedNumIffProof b c i r` builds the Q proof of the beta equivalence for a numeral
remainder `r` below the modulus. -/
def betaBoundedNumIffProof (b c i r : Nat) : Nat := ite (eqb r (_root_.beta b c i))
  (betaBounded_num_iff_of_eq.witness b c i r) (betaBounded_num_iff_of_ne.witness b c i r)

theorem betaBoundedNumIffProof_isProofOf (b c i r : Nat) :
    r < S (S i * c) → IsProofOf language isAxiomOf
    (Formula.instantiate language (fol_formula[Arithmetic |
      betaBounded ${Term.var language 0} ${num b} ${num c} ${num i} ↔
        ${Term.var language 0} = ${num (_root_.beta b c i)}]) (num r))
    (betaBoundedNumIffProof b c i r) := by
  intro hr
  by_cases h : r = _root_.beta b c i
  · rw [betaBoundedNumIffProof, and_right (eqb_eq_one r (_root_.beta b c i)) h]
    exact betaBounded_num_iff_of_eq.witness_correct b c i r h
  · rw [betaBoundedNumIffProof, and_right (eqb_eq_zero r (_root_.beta b c i)) h]
    exact betaBounded_num_iff_of_ne.witness_correct b c i r hr h

fol_theorem betaBounded_iff_of_lt (b c i : Nat) : Q ⊢
    ∀ r, r < ${num (S (S i * c))} →
    (betaBounded r ${num b} ${num c} ${num i} ↔ r = ${num (_root_.beta b c i)}) := by
  have all := boundedAll_of_isProofOf (fol_formula[Arithmetic |
      betaBounded ${Term.var language 0} ${num b} ${num c} ${num i} ↔
        ${Term.var language 0} = ${num (_root_.beta b c i)}])
    (S (S i * c)) (fun r => betaBoundedNumIffProof b c i r)
    (fun r hr => betaBoundedNumIffProof_isProofOf b c i r hr)
  pexact all

fol_theorem betaBounded_num_iff (b c i : Nat) : Q ⊢
    ∀ r, betaBounded r ${num b} ${num c} ${num i} ↔ r = ${num (_root_.beta b c i)} :=
    by
  have bounded := betaBounded_iff_of_lt b c i
  have hm := betaModulus_num c i
  pintro r
  pconstructor
  · pintro h
    phave bound : r < ${num (S (S i * c))}
    · pcases h with ⟨hlt, _⟩
      prw [hm] at hlt
      pexact hlt
    pexact and_left[bounded(r)[bound], h]
  · pintro h
    psubst h
    pexact betaBounded_num b c i

end Q

extract_witness FOL.ISigma₁.betaBounded_extend FOL.ISigma₁.betaBounded_iff
  FOL.ISigma₁.betaBounded_unique
  FOL.ISigma₁.beta_extend FOL.Q.betaBounded_iff_of_lt FOL.Q.betaBounded_num_iff

extract_witness FOL.PA.beta_comprehension FOL.ISigma₁.bezout_betaModulus_of_lt
  FOL.ISigma₁.bezout_betaModulus_mul_succ_of_lt FOL.ISigma₁.lt_betaModulus_mul_succ_of_le
  FOL.ISigma₁.beta_total
  FOL.ISigma₁.beta_unique FOL.ISigma₁.bezout_succ_mul_of_mul_eq_add

end

end FOL
