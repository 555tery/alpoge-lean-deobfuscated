/- Reading edition
Defines the coordinate derivations, logarithmic Jacobian formula, homogenization and
counting estimates used to reduce a plane radical bound to the pair height conjecture.
-/

module
public import P.Consequences.P.PairHeightToNTermAbcReductions
public import P.Consequences.P.PairHeightConsequencesAndReductions

@[expose] public section

namespace ArithmeticResults.PairHeightReductions

open StatementData MvPolynomial Module

def PlaneCoordinateDerivationBasis : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (ψ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] K),
    IsFunctionFieldPresentation ⊥ ψ → ∃ shiftDerivation : Basis (Fin 2) K (Derivation ℚ K K),
      ∀ a b, shiftDerivation a (ψ (X b)) = if a = b then 1 else 0

def PlaneDerivationBasisReduction : Prop :=
  FractionFieldDerivationExtension → DerivationVanishesOnAdjoin → FunctionFieldGeneratedByCoordinates →
    PlaneCoordinateDerivationBasis

def LinearRatioJacobianIsLogForm : Prop :=
  ∀ (Q : Pair) (q : ℕ) (l : Fin q → Fin (Q.M + 1) → ℤ),
    (∀ j, Q.g j = ∏ i, ∑ k, C (l i k) * X k) → (∀ i, ∑ k, (l i k : Q.K) * Q.x k ≠ 0) →
    ∀ u : Fin Q.n → Fin q × Fin q, Q.IsLogForm2 1 0 (Q.logJacobian2 fun a =>
      (∑ k, (l (u a).1 k : Q.K) * Q.x k) / ∑ k, (l (u a).2 k : Q.K) * Q.x k)

def TruncCountLeLogRadicalOfLinearForms : Prop :=
  ∀ (Q : Pair) (q : ℕ) (l : Fin q → Fin (Q.M + 1) → ℤ) (y : Fin (Q.M + 1) → ℤ),
    (∀ j, Q.g j = ∏ i, ∑ k, C (l i k) * X k) → Nonempty (Fin Q.r) → y 0 ≠ 0 →
    Finset.univ.gcd y = 1 → (∀ i, ∑ k, l i k * y k ≠ 0) →
    Q.truncCount2 (fun k => (y k : ℚ) / y 0) ≤ Real.log (abcRadical (∏ i, ∑ k, l i k * y k).natAbs)

def PlaneLinearRatioLogDetFormula : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (s t : K) (shiftDerivation : Basis (Fin 2) K (Derivation ℚ K K)),
    (∀ a, shiftDerivation a s = if a = 0 then 1 else 0) → (∀ a, shiftDerivation a t = if a = 1 then 1 else 0) →
    ∀ a b c : Fin 3 → ℤ, (a 0 + a 1 * s + a 2 * t : K) ≠ 0 → (b 0 + b 1 * s + b 2 * t : K) ≠ 0 →
      (c 0 + c 1 * s + c 2 * t : K) ≠ 0 →
      logDerivativeMinor shiftDerivation ![(b 0 + b 1 * s + b 2 * t : K) / (a 0 + a 1 * s + a 2 * t),
          (c 0 + c 1 * s + c 2 * t : K) / (a 0 + a 1 * s + a 2 * t)] id =
        ((Matrix.of ![a, b, c]).det : K) /
          ((a 0 + a 1 * s + a 2 * t) * (b 0 + b 1 * s + b 2 * t) * (c 0 + c 1 * s + c 2 * t))

def IntegralPlaneHomogenization : Prop :=
  ∀ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 → ∃ (H : MvPolynomial (Fin 3) ℤ) (e : ℕ), H ≠ 0 ∧
    H.IsHomogeneous e ∧ ∀ x : Fin 3 → ℤ, x 0 ≠ 0 → eval x H ≠ 0 →
      eval ![(x 1 : ℚ) / x 0, (x 2 : ℚ) / x 0] G ≠ 0

def PlaneRadicalBoundReduction : Prop :=
  FunctionFieldPresentationExists → FunctionFieldGeneratedByCoordinates → GenericSubalgebraSpecialization → PlaneCoordinateDerivationBasis →
    LinearRatioJacobianIsLogForm → TruncCountLeLogRadicalOfLinearForms → PlaneLinearRatioLogDetFormula → IntegralPlaneHomogenization →
    Heights7.IntegerVectorHeightFormula → Heights7.PairHeightImpliesRadicalBound

end ArithmeticResults.PairHeightReductions
