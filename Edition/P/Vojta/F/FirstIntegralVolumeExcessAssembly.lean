/- Reading edition
Defines local volume and rational product formula hypotheses and combines determinant
comparisons, Jacobian defect estimates and local volume bounds to obtain the first
integral volume excess result.
-/

module
public import P.Vojta.P.PrimeSelectionArithmeticFoundations
public import P.Vojta.V.ValuationExtensionAndJacobianBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AbcCriteria.FirstIntegralHeightBound
open NumberField Filter TensorValuationExtension Assumptions2

def LocalVolumeProperties : Prop := ∀ (𝒮 : ProductCompatibility) (X : ScaledEmbedding 𝒮) (Φ : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.RepresentsWithOpposite Φ → X.IndependentVerticalDerivations v → ∃ C : ℝ, ∀ᶠ i in 𝒮.U,
    (∀ w, 0 < X.localVolume Φ (X.logDerivVector v) i w ∧
      (∃ f : Fin r → X.K, (∀ k, f k ∈ Φ ∧ X.admissibleTermAssignment i w (f k)) ∧ logJacobianDet v f ≠ 0 ∧
        X.localVolume Φ (X.logDerivVector v) i w = placeNorm w (𝒮.𝔸.val i (X.ι (logJacobianDet v f)))) ∧
      ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ ∧ X.admissibleTermAssignment i w (f k)) →
        placeNorm w (𝒮.𝔸.val i (X.ι (logJacobianDet v f))) ≤ X.localVolume Φ (X.logDerivVector v) i w) ∧
    (Function.support fun w => Real.log (X.localVolume Φ (X.logDerivVector v) i w)).Finite ∧
    |∑ᶠ w, Real.log (X.localVolume Φ (X.logDerivVector v) i w)| ≤ C * 𝒮.J i

def RationalProductFormulaAndHeight : Prop := ∀ x : ℚ, x ≠ 0 → (Function.support fun w => Real.log (placeNorm w x)).Finite ∧
  ∑ᶠ w, Real.log (placeNorm w x) = 0 ∧ ∑ᶠ w, |Real.log (placeNorm w x)| ≤ 2 * StatementData.ht x

def LogJacobianBasisAndDualExistence : Prop := ∀ (𝒮 : ProductCompatibility) (X : ScaledEmbedding 𝒮),
  (∀ ξ : Fin X.s → X.K, logJacobianDet X.D ξ ≠ 0 → IsTranscendenceBasis X.κ ξ ∧ ∃ E, relativeDerivationSpace X.κ E ξ) ∧
    ∀ (b : ℕ) (t : Fin b → X.K), AlgebraicIndependent X.κ t → ∃ D, LogJacobianBounds.IsDualDerivationFamily X.κ D t

def SquaredLogJacobianMinorIdentity : Prop := ∀ (𝒮 : ProductCompatibility) (X : ScaledEmbedding 𝒮) (b r : ℕ) (t : Fin b → X.K)
  (D : Fin b → Derivation ℚ X.K X.K) (v : Fin r → Derivation ℚ X.K X.K), b + r = X.s → LogJacobianBounds.IsDualDerivationFamily X.κ D t →
  X.IndependentVerticalDerivations v → (∀ a k, v a (t k) = 0) → ∃ Δ : X.K, Δ ≠ 0 ∧ ∀ (ξ : Fin X.s → X.K) (E : Fin X.s → Derivation ℚ X.K X.K),
    relativeDerivationSpace X.κ E ξ → ∀ B : Fin b → Fin X.s, Function.Injective B → ∃ B' : Fin r → Fin X.s, ∀ τ : Fin b → X.K,
      (∀ a, τ a ∈ adjoinParameters X.κ t) →
      (logJacobianDet D τ * logJacobianDet v (ξ ∘ B')) ^ 2 = (Δ * logJacobianDet X.D ξ * logJacobianDet (E ∘ B) τ) ^ 2

open Classical in
def AdjoinedCoordinateLogJacobianSumBound : Prop := ∀ (𝒮 : ProductCompatibility) (X : ScaledEmbedding 𝒮) (b : ℕ) (t : Fin b → X.K) (D : Fin b → Derivation ℚ X.K X.K),
  AlgebraicIndependent X.κ t → LogJacobianBounds.IsDualDerivationFamily X.κ D t → ∀ 𝒯 : Finset (Fin b → X.K),
  (∀ τ ∈ 𝒯, ∀ a, τ a ∈ adjoinParameters X.κ t) → ∀ ε > (0 : ℝ), ∀ᶠ i in 𝒮.U, ∀ τ : Option Nat.Primes → Fin b → X.K,
    (∀ w, τ w ∈ 𝒯 ∧ logJacobianDet D (τ w) ≠ 0) →
    ∑ᶠ w, (Real.log (placeNorm w (𝒮.𝔸.val i (X.ι (logJacobianDet D (τ w))))) -
      w.elim 0 fun q => if ∃ k, placeNorm w (𝒮.𝔸.val i (X.ι (τ w k))) ≠ 1 then Real.log (q : ℕ) else 0) ≤ ε * 𝒮.J i

open Classical in
def LocalFirstIntegralVolumeComparison : Prop := ∀ (𝒮 : ProductCompatibility) (X : ScaledEmbedding 𝒮) (Φ : Finset X.K) (b r : ℕ) (t : Fin b → X.K)
  (D : Fin b → Derivation ℚ X.K X.K) (v : Fin r → Derivation ℚ X.K X.K), X.RepresentsWithOpposite Φ → b + r = X.s →
  AlgebraicIndependent X.κ t → LogJacobianBounds.IsDualDerivationFamily X.κ D t → X.IndependentVerticalDerivations v → (∀ a k, v a (t k) = 0) →
  ∃ (Δ : X.K) (𝒯 : Finset (Fin b → X.K)) (P : Finset (Option Nat.Primes)) (C : ℝ), Δ ≠ 0 ∧
    (∀ τ ∈ 𝒯, ∀ a, τ a ∈ adjoinParameters X.κ t) ∧ ∀ᶠ i in 𝒮.U, ∀ w, ∃ τ ∈ 𝒯, logJacobianDet D τ ≠ 0 ∧
      Real.log (X.localVolume Φ (X.logDerivVector X.D) i w) + Real.log (placeNorm w (𝒮.𝔸.val i (X.ι Δ))) ≤
        Real.log (X.localVolume Φ (X.logDerivVector v) i w) + (Real.log (placeNorm w (𝒮.𝔸.val i (X.ι (logJacobianDet D τ)))) -
          w.elim 0 fun q => if ∃ k, placeNorm w (𝒮.𝔸.val i (X.ι (τ k))) ≠ 1 then Real.log (q : ℕ) else 0) +
        (w.elim 0 fun q => if q ∈ 𝒮.E i then Real.log (q : ℕ) else 0) + if w ∈ P then C else 0

def LocalVolumePropertiesStep : Prop := PlaceResidueProperties → DerivationBasisExpansion → RationalProductFormulaAndHeight → LocalVolumeProperties
def DerivationDetCriterionStep : Prop := LogJacobianBounds.DualDerivationsExist2 → LogJacobianBasisAndDualExistence
def JacobianComparisonStep : Prop := DerivationBasisExpansion → SquaredLogJacobianMinorIdentity
def JacobianDefectSumStep : Prop := DualDerivationsExist → DualDerivationEmbeddingCompatibility → JacobianDefectAsymptotics → AdjoinedCoordinateLogJacobianSumBound
def LocalVolumeComparisonStep : Prop :=
  PlaceResidueProperties → FiniteSetPointRealization → LocalVolumeProperties → LogJacobianBasisAndDualExistence → SquaredLogJacobianMinorIdentity → UniformLogJacobianLowerBound → LocalFirstIntegralVolumeComparison
def VolumeExcessOfFirstIntegralsReduction : Prop := PlaceResidueProperties → LocalVolumeProperties → RationalProductFormulaAndHeight → LogJacobianBasisAndDualExistence → AdjoinedCoordinateLogJacobianSumBound → LocalFirstIntegralVolumeComparison → FirstIntegralHeightBound

theorem volume_excess_of_first_integrals (dual : LogJacobianBounds.DualDerivationsExist2) (derivation7 : DualDerivationsExist) (values : PlaceResidueProperties) (points : FiniteSetPointRealization)
    (expansion : DerivationBasisExpansion) (bound33 : DualDerivationEmbeddingCompatibility) (primal : UniformLogJacobianLowerBound) (gate : JacobianDefectAsymptotics)
    (product : RationalProductFormulaAndHeight) (volume : LocalVolumePropertiesStep) (hDualDerivations : DerivationDetCriterionStep) (split : JacobianComparisonStep)
    (sub : JacobianDefectSumStep) (loc : LocalVolumeComparisonStep) (sum : VolumeExcessOfFirstIntegralsReduction) : FirstIntegralHeightBound :=
  sum values (volume values expansion product) product (hDualDerivations dual) (sub derivation7 bound33 gate)
    (loc values points (volume values expansion product) (hDualDerivations dual) (split expansion) primal)

end ArithmeticCore.V.AbcCriteria.FirstIntegralHeightBound
