/- Reading edition
Combines effective compactness, polynomial normal forms, uniform witness bounds and model
transfer to obtain computable bounds for witnesses to definable predicates.
-/

import P.AdditionalResults.F.FieldFormulaBoundPrinciples

set_option autoImplicit false
noncomputable section
namespace Complexes.EffectiveFieldBounds
open MvPolynomial
def shiftOdd (φ : CodedFieldFormula) : CodedFieldFormula := .reindex2 id (fun _ i => 2 * i + 1) .id (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) .snd)).to₂ φ
theorem satisfies_odd_reindex_interleave (K : Type) [Field K] (φ : CodedFieldFormula) (n : ℕ) (e e' : ℕ → K) : (shiftOdd φ).holdsOnAssignment K n (interleave2 e e') ↔ φ.holdsOnAssignment K n e' := by
  show φ.holdsOnAssignment K n (fun i => interleave2 e e' (2 * i + 1)) ↔ _
  rw [show (fun i => interleave2 e e' (2 * i + 1)) = e' from _root_.funext fun i => by rw [interleave2, if_neg (by omega), show (2 * i + 1) / 2 = i by omega]]
def existsForallDual (φ : CodedFieldFormula) : CodedFieldFormula := .not (.ex (shiftOdd (.all (.not φ))))
theorem satisfies_uniform_bound_iff (K : Type) [Field K] (φ : CodedFieldFormula) (k W : ℕ) (e : ℕ → K) : (existsForallDual φ).holdsOnAssignment K (Nat.pair k W) e ↔ ∀ e', ∃ w < W, φ.holdsOnAssignment K (Nat.pair k w) e' := by
  show (¬ ∃ e', (shiftOdd (.all (.not φ))).holdsOnAssignment K _ (interleave2 e e')) ↔ _
  simp only [satisfies_odd_reindex_interleave]
  simp [CodedFieldFormula.holdsOnAssignment]
theorem satisfies_zero_iff_complex (hFormulaNormalForm : PolynomialNormalForm) (φ : CodedFieldFormula) (n : ℕ) (K : Type) [Field K] [IsAlgClosed K] [CharZero K] : φ.holdsOnAssignment K n 0 ↔ φ.holdsOnAssignment ℂ n 0 := by
  obtain ⟨T, h⟩ := hFormulaNormalForm φ n
  simp only [h K, h ℂ, aeval_zero, eq_intCast, ne_eq, Int.cast_eq_zero]
theorem numeral_standard (j : ℕ) : numeral (EffectiveCompactness.standardInterpretation sortCarrier) j = j := (Nat.succ_iterate 0 j).trans (zero_add j)

theorem computable_witness_bound_of_principles : WitnessBoundFromCompactness := by
  rintro hComputableBound hFormulaNormalForm hUniformWitnessBound rep hKerFixedField abs P ⟨φ, hφ⟩ tot
  have : ∀ s, Nonempty (sortCarrier s) := fun s => by cases s <;> infer_instance
  let noEarlierHalt : ℕ → ℕ → Prop := fun k B => ∀ W < B, ¬ (existsForallDual φ).holdsOnAssignment ℂ (Nat.pair k W) 0
  have hdBinary := EffectiveCompactness.IsSortedTerm.hd (sortCarrier := sortCarrier) [.n, .n] .n
  have hdUnaryLimit := (EffectiveCompactness.IsSortedTerm.hd (sortCarrier := sortCarrier) [.n] .n).weakenContext .n
  have hdNullaryLimit := ((EffectiveCompactness.IsSortedTerm.hd (sortCarrier := sortCarrier) [] .n).weakenContext .n).weakenContext .n
  have F := ((EffectiveCompactness.IsFormula.binaryRelationSymbol noEarlierHalt hdNullaryLimit hdUnaryLimit).and ((EffectiveCompactness.IsFormula.binaryRelationSymbol (· < ·) hdBinary hdUnaryLimit).and (EffectiveCompactness.IsFormula.binaryRelationSymbol ((existsForallDual φ).holdsOnAssignment ℂ) (EffectiveCompactness.IsSortedTerm.ap (c := .n) Nat.pair hdNullaryLimit hdBinary) (EffectiveCompactness.IsSortedTerm.constantSymbol _ .e 0)))).not.all.all.all
  have E : EffectiveCompactness.HasStandardWitnessFormula fun M : UniformBoundCertificate => ∀ x B W, ¬ (M.binaryRelationSymbol (a := .n) (b := .n) noEarlierHalt x B ∧ M.binaryRelationSymbol (a := .n) (b := .n) (· < ·) W B ∧
      M.binaryRelationSymbol (a := .n) (b := .e) ((existsForallDual φ).holdsOnAssignment ℂ) (M.ap (a := .n) (b := .n) (c := .n) Nat.pair x W) (M.constantSymbol (a := .e) 0)) := ⟨_, F, fun x B W h => h.1 W h.2.1 h.2.2, fun _ h => h⟩
  obtain ⟨G, g, hG⟩ := hComputableBound FieldModelSort sortCarrier .n (0 : ℕ) (fun a _ : ℕ => a + 1) (· < ·) noEarlierHalt (((E.conj2 (rep.1 _ Primrec₂.natPair)).conj2 (hKerFixedField.conj2 (abs (existsForallDual φ)))).mono (by
    rintro M ⟨⟨a, b⟩, ⟨⟨K, hKMem, c1, c2⟩, -⟩, d⟩ k B h u
    obtain ⟨W, hW⟩ := hUniformWitnessBound (shiftOdd φ) (Nat.pair k) 0 fun e => (tot k e).imp fun w v => (satisfies_odd_reindex_interleave ℂ φ _ 0 e).2 ((hφ (k, w) e).1 v)
    refine a (numeral M k) B (numeral M (W + 1)) ⟨u, h _, ?_⟩
    rw [b, d K hKMem, satisfies_uniform_bound_iff, ← satisfies_uniform_bound_iff _ φ k _ 0, satisfies_zero_iff_complex hFormulaNormalForm, satisfies_uniform_bound_iff]
    exact fun e => (hW e).imp fun w v => ⟨Nat.lt_succ_of_le v.1, (satisfies_odd_reindex_interleave ℂ φ _ 0 e).1 v.2⟩))
  refine ⟨G, g, fun k e => by_contra fun n => hG k (G k + 1) (fun j h => (congrArg (fun x : ℕ => x < G k + 1) (numeral_standard j)).mpr (Nat.lt_succ_of_le h)) ((congrArg (noEarlierHalt · (G k + 1)) (numeral_standard k)).mpr fun W h v => n ?_)⟩
  obtain ⟨w, hWitnessMem, hWitnessBound⟩ := (satisfies_uniform_bound_iff ℂ φ k W 0).1 v e
  exact ⟨w, by omega, (hφ (k, w) e).2 hWitnessBound⟩
end Complexes.EffectiveFieldBounds
