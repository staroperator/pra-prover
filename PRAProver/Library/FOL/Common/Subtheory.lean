module

public import PRAProver.Library.FOL.Common.Theory

/-!
# Subtheories from proofs of axioms

If every axiom of a theory `T` has a proof in a theory `U`, then every theorem of `T` is a theorem
of `U`. Given a numerical function `proof` such that `proof A w` is a `U`-proof of `A` whenever
`T A w = 1`, `Proof.replace proof` translates any `T`-proof tree into a `U`-proof tree of the same
conclusion by substituting `proof A w` for each hypothesis leaf `Proof.hypothesis A w`.

- `isProof_cases` decomposes a proof tree with `isProof L T p = 1` into one of the four proof
  constructors.
- `Proof.replace proof p` substitutes `proof A w` for every leaf `Proof.hypothesis A w` in `p`.
- `isProofOf_replace` proves that `Proof.replace proof p` is a `U`-proof of `Proof.conclusion p`.
- `subtheory_of_isProofOf` derives `Subtheory L T U` from `U`-proofs of the axioms of `T`.
- `subtheory_withAxiom_of_isProofOf` derives `Subtheory L (withAxiom T A) U` from `U`-proofs of the
  axioms of `T` and a `U`-proof of `A`.
-/

@[expose] public section

pra

namespace FOL

/-- An accepted proof tree is a logical axiom, a theory axiom, an application of modus ponens to
two accepted trees, or a generalization of an accepted tree. -/
theorem isProof_cases (L : Nat) (T : Nat → Nat → Nat) : ∀ p, isProof L T p = 1 →
    (∃ A w, p = Proof.axiom A w ∧ isLogicalAxiomOf L A w = 1) ∨
    (∃ A w, p = Proof.hypothesis A w ∧ T A w = 1) ∨
    (∃ A q r, p = Proof.mp A q r ∧ isProof L T q = 1 ∧ isProof L T r = 1 ∧
      Proof.conclusion q = Formula.imp (Proof.conclusion r) A) ∨
    (∃ q, p = Proof.gen (Proof.conclusion q) q ∧ isProof L T q = 1) := by
  intro p hp
  have hz : ¬ p = 0 := by
    intro h0
    rw [h0, isProof_zero L T] at hp
    exact zero_ne_succ 0 hp
  have reconstruct :
      S (pair (Proof.rule p) (pair (Proof.conclusion p) (Proof.premises p))) = p := by
    rw [Proof.rule, Proof.conclusion, Proof.premises, pair_unpair, pair_unpair]
    exact succ_pred p hz
  have node := isProof_node_eq L T (Proof.rule p) (Proof.conclusion p) (Proof.premises p)
  rw [reconstruct] at node
  rw [node] at hp
  by_cases h0 : Proof.rule p = 0
  · rw [h0, eqb_self 0, ite_succ] at hp
    left
    exists Proof.conclusion p, Proof.premises p
    have form : S (pair (Proof.rule p) (pair (Proof.conclusion p) (Proof.premises p))) =
        Proof.axiom (Proof.conclusion p) (Proof.premises p) := by
      rw [h0]
      rfl
    exact ⟨eq_trans (eq_symm reconstruct) form, and_left (eqb_eq_one _ _) hp⟩
  rw [and_right (eqb_eq_zero (Proof.rule p) 0) h0] at hp
  by_cases h1 : Proof.rule p = 1
  · rw [h1] at hp
    right
    left
    exists Proof.conclusion p, Proof.premises p
    have form : S (pair (Proof.rule p) (pair (Proof.conclusion p) (Proof.premises p))) =
        Proof.hypothesis (Proof.conclusion p) (Proof.premises p) := by
      rw [h1]
      rfl
    exact ⟨eq_trans (eq_symm reconstruct) form, and_left (eqb_eq_one _ _) hp⟩
  rw [and_right (eqb_eq_zero (Proof.rule p) 1) h1] at hp
  by_cases h2 : Proof.rule p = 2
  · rw [h2, ite_zero, ite_zero, eqb_self 2, ite_succ] at hp
    let q := unpairLeft (Proof.premises p)
    let r := unpairRight (Proof.premises p)
    have parts := and_left (band_eq_one _ _) hp
    have both := and_left (band_eq_one _ _)
      (and_right (bool_eq_one _ (band_bool _ _)) (and_left parts))
    right
    right
    left
    exists Proof.conclusion p, q, r
    have form : S (pair (Proof.rule p) (pair (Proof.conclusion p) (Proof.premises p))) =
        Proof.mp (Proof.conclusion p) q r := by
      rw [h2, Proof.mp, pair_unpair]
    exact ⟨eq_trans (eq_symm reconstruct) form,
      and_right (bool_eq_one _ (isProof_bool L T q)) (and_left both),
      and_right (bool_eq_one _ (isProof_bool L T r)) (and_right both),
      and_left (decidedBy_eqb _ _) (and_right parts)⟩
  rw [and_right (eqb_eq_zero (Proof.rule p) 2) h2] at hp
  by_cases h3 : Proof.rule p = 3
  · rw [h3] at hp
    let q := Proof.premises p
    have hp : band (isProof L T q)
        (eqb (Proof.conclusion p) (Formula.all (Proof.conclusion q))) = 1 := hp
    have parts := and_left (band_eq_one _ _) hp
    have he := and_left (decidedBy_eqb _ _) (and_right parts)
    right
    right
    right
    exists q
    have form : S (pair (Proof.rule p) (pair (Proof.conclusion p) (Proof.premises p))) =
        Proof.gen (Proof.conclusion q) q := by
      rw [h3, he]
      rfl
    exact ⟨eq_trans (eq_symm reconstruct) form,
      and_right (bool_eq_one _ (isProof_bool L T q)) (and_left parts)⟩
  rw [and_right (eqb_eq_zero (Proof.rule p) 3) h3] at hp
  exact false_elim (zero_ne_succ 0 hp)

namespace Proof

/-- `Proof.replace proof p` substitutes the tree `proof A w` for every hypothesis leaf
`Proof.hypothesis A w` in `p`, while rebuilding logical axiom leaves, modus ponens nodes, and
generalization nodes with their original conclusions. -/
def replace (proof : Nat → Nat → Nat) : Nat → Nat :=
  rec «axiom» proof (fun A p q x y => mp A x y) (fun A p x => gen (conclusion p) x)

theorem replace_axiom (proof : Nat → Nat → Nat) : ∀ A w, replace proof («axiom» A w) = «axiom» A
    w :=
  rec_axiom «axiom» proof (fun A p q x y => mp A x y) (fun A p x => gen (conclusion p) x)

theorem replace_hypothesis (proof : Nat → Nat → Nat) : ∀ A w, replace proof (hypothesis A w) = proof
    A w :=
  rec_hypothesis «axiom» proof (fun A p q x y => mp A x y) (fun A p x => gen (conclusion p) x)

theorem replace_mp (proof : Nat → Nat → Nat) : ∀ A p q,
    replace proof (mp A p q) = mp A (replace proof p) (replace proof q) :=
  rec_mp «axiom» proof (fun A p q x y => mp A x y) (fun A p x => gen (conclusion p) x)

theorem replace_gen (proof : Nat → Nat → Nat) : ∀ A p,
    replace proof (gen A p) = gen (conclusion p) (replace proof p) :=
  rec_gen «axiom» proof (fun A p q x y => mp A x y) (fun A p x => gen (conclusion p) x)

end Proof

/-- If `proof A w` is a `U`-proof of `A` whenever `T A w = 1`, then for every valid `T`-proof tree
`p`, `Proof.replace proof p` is a `U`-proof of `Proof.conclusion p`. -/
theorem isProofOf_replace (L : Nat) (T U proof : Nat → Nat → Nat) :
    (∀ A w, T A w = 1 → IsProofOf L U A (proof A w)) →
    ∀ p, isProof L T p = 1 → IsProofOf L U (Proof.conclusion p) (Proof.replace proof p) := by
  intro supplied
  have invariant : ∀ p,
      ite (isProof L T p)
        (pair (isProof L U (Proof.replace proof p)) (Proof.conclusion (Proof.replace proof p)))
        (pair 1 (Proof.conclusion p)) = pair 1 (Proof.conclusion p) := by
    apply strong_induction_eq
      (fun p => ite (isProof L T p)
        (pair (isProof L U (Proof.replace proof p)) (Proof.conclusion (Proof.replace proof p)))
        (pair 1 (Proof.conclusion p)))
      (fun p => pair 1 (Proof.conclusion p))
    intro p ih
    have earlier : ∀ q, q < p → isProof L T q = 1 →
        IsProofOf L U (Proof.conclusion q) (Proof.replace proof q) := by
      intro q hq valid
      have h : ite (isProof L T q)
          (pair (isProof L U (Proof.replace proof q)) (Proof.conclusion (Proof.replace proof q)))
          (pair 1 (Proof.conclusion q)) = pair 1 (Proof.conclusion q) := ih q hq
      rw [valid] at h
      exact pair_injective _ _ _ _ h
    change ite (isProof L T p)
        (pair (isProof L U (Proof.replace proof p)) (Proof.conclusion (Proof.replace proof p)))
        (pair 1 (Proof.conclusion p)) = pair 1 (Proof.conclusion p)
    by_cases hv : isProof L T p = 0
    · rw [hv]
      rfl
    have valid := and_right (bool_eq_one _ (isProof_bool L T p)) hv
    have result : IsProofOf L U (Proof.conclusion p) (Proof.replace proof p) := by
      rcases isProof_cases L T p valid with
        ⟨A, w, hpe, hax⟩ | ⟨A, w, hpe, ht⟩ | ⟨A, q, r, hpe, hq, hr, hc⟩ | ⟨q, hpe, hq⟩
      · rw [hpe, Proof.replace_axiom proof A w, Proof.conclusion_axiom A w]
        exact ⟨isProof_axiom L U A w hax, Proof.conclusion_axiom A w⟩
      · rw [hpe, Proof.replace_hypothesis proof A w, Proof.conclusion_hypothesis A w]
        exact supplied A w ht
      · have hql : q < p := by
          rw [hpe]
          exact Proof.left_lt_mp A q r
        have hrl : r < p := by
          rw [hpe]
          exact Proof.right_lt_mp A q r
        have pq := earlier q hql hq
        have pr := earlier r hrl hr
        rw [hc] at pq
        rw [hpe, Proof.replace_mp proof A q r, Proof.conclusion_mp A q r]
        exact IsProofOf.mp L U (Proof.conclusion r) A (Proof.replace proof q)
          (Proof.replace proof r) pq pr
      · have hql : q < p := by
          rw [hpe]
          exact Proof.premise_lt_gen (Proof.conclusion q) q
        rw [hpe, Proof.replace_gen proof (Proof.conclusion q) q,
          Proof.conclusion_gen (Proof.conclusion q) q]
        exact IsProofOf.gen L U (Proof.conclusion q) (Proof.replace proof q) (earlier q hql hq)
    rw [ite_of_ne_zero _ _ _ hv, and_left result, and_right result]
  intro p valid
  have h := invariant p
  rw [valid] at h
  exact pair_injective _ _ _ _ h

/-- A theory whose axioms all have explicit proofs in `U` is a subtheory of `U`. -/
theorem subtheory_of_isProofOf (L : Nat) (T U proof : Nat → Nat → Nat) :
    (∀ A w, T A w = 1 → IsProofOf L U A (proof A w)) → Subtheory L T U := by
  rintro supplied A ⟨p, valid, conclusion⟩
  have h := isProofOf_replace L T U proof supplied p valid
  rw [conclusion] at h
  exact ⟨Proof.replace proof p, h⟩

/-- Every theory `T` is a subtheory of the extended theory `withAxiom T A`, with each hypothesis
witness `w` shifted to `S w`. -/
theorem subtheory_withAxiom (L : Nat) (T : Nat → Nat → Nat) :
    ∀ A, Subtheory L T (withAxiom T A) := by
  intro A
  apply subtheory_of_isProofOf L T (withAxiom T A) (fun B w => Proof.hypothesis B (S w))
  intro B w h
  refine ⟨isProof_hypothesis L (withAxiom T A) B (S w) ?_, Proof.conclusion_hypothesis B (S w)⟩
  rw [withAxiom, ite_succ, pred_succ]
  exact h

/-- Proofs of the axioms of T and a proof of A carry derivations from T + A into U. -/
theorem subtheory_withAxiom_of_isProofOf (L : Nat) (T U proof : Nat → Nat → Nat) :
    ∀ A, (∀ B w, T B w = 1 → IsProofOf L U B (proof B w)) → Provable L U A →
      Subtheory L (withAxiom T A) U := by
  rintro A axioms ⟨p, hp⟩
  apply subtheory_of_isProofOf L (withAxiom T A) U (fun B w => ite w (proof B (pred w)) p)
  intro B w h
  by_cases hz : w = 0
  · rw [hz, withAxiom, ite_zero, eqb_eq_one] at h
    rw [hz, ite_zero, h]
    exact hp
  · rw [withAxiom, ite_of_ne_zero _ _ _ hz] at h
    rw [ite_of_ne_zero _ _ _ hz]
    exact axioms B (pred w) h

end FOL

end
