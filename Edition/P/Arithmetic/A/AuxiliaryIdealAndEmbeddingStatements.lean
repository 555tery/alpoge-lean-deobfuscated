/- Reading edition
States propositions that Frobenius-lifted relations lie in their ideal, that coordinate
embeddings respect ideals, lifts and weights, and that certain polynomial cancellation and
interpolation identities hold.
-/

module
public import P.Arithmetic.C.CopiedWittRelationPolynomials

@[expose] public section

noncomputable section
namespace ArithmeticCore.Gadget.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.Gadget

def frobeniusRelationsMembership : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m k : ℕ)
    (ρ : Fin 5 → MvPolynomial (Constraint r) (WittVector p K)) (j : Fin 5), 1 ≤ k →
    wittFrobeniusSubstitution p (auxVarDepth r m) K (map (frobeniusRootMatrix p K m) (ρ j)) ∈ relationSubmodule2 p K r m k ρ

def copyEmbeddingProperties : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m k : ℕ)
    (ρ : Fin d → Fin 5 → MvPolynomial (Constraint r) (WittVector p K)) (i : Fin d),
    (relationSubmodule2 p K r m k (ρ i)).map (embedCopy p K d r m i).toLinearMap ≤ productRelationSpace p K d r m k ρ ∧
    (∀ f : MvPolynomial (Constraint r) K,
      embedCopy p K d r m i (wittFrobeniusSubstitution p (auxVarDepth r m) K f) = wittFrobeniusSubstitution p (constraintDepth d r m) K (rename (fun y => (y, i)) f)) ∧
    ∀ (τ : Constraint r → ℝ) (x : ℝ) (Q : CoordPolynomial K (auxVarDepth r m)), Q ∈ weightAtMost p (auxVarDepth r m) K τ x →
      embedCopy p K d r m i Q ∈ weightAtMost p (constraintDepth d r m) K (fun y => τ y.1) x

def boundedMonomialDecomposition : Prop :=
  ∀ (K : Type) [Field K] (d r : ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ) (c : K) (i : Fin d),
    h i ≠ 0 → (h i).IsHomogeneous (δ i) → c ≠ 0 →
    ∃ Q₁ Q₂ Q₃ : MvPolynomial (Constraint r × Fin d) K,
      Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ i ∧ Q₃.totalDegree ≤ 2 * G + δ i ∧
      C c ^ G * X (Constraint.denominatorVar, i) ^ δ i =
        evalCopyForm K d r h i * Q₁ + X (Constraint.denominatorVar, i) ^ G * Q₂ + copiedBezoutRelation K d r c i * Q₃

def finalInterpolatedProductFormula : Prop :=
  ∀ (K : Type) [Field K] (d r baseDegree2 : ℕ) (E : ℕ → ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ),
    stageProduct2 K d r baseDegree2 E h δ d = ∏ i, X (Constraint.denominatorVar, i) ^ finalNumeratorExponent d baseDegree2 E δ i

end ArithmeticCore.Gadget.MonicPolynomialData
