/- Reading edition
Defines logarithmic Jacobian replacement ratios and formulates valuation, algebraic size
and absolute value bounds sufficient for the kernel series expansion reduction.
-/

module
public import P.Vojta.H.HeightTransferAndDerivationBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.LogJacobianRatios
open NumberField ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.TensorValuationExtension ArithmeticCore.V.AbcCriteria ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.HeightTransfer2
open Fintype (card)

def logJacobianRatio {M : Type} [Field M] [CharZero M] {s : ℕ} (D : Fin s → Derivation ℚ M M) (τ : Fin s → M) (b : Fin s)
    (f : M) : M :=
  logJacobianDet D (Function.update τ b f) / logJacobianDet D τ

def RatioValuationBound {M : Type} [Field M] (O : ValuationSubring M) (strict : Prop) (r f : M) : Prop :=
  O.valuation r ≤ 1 ∧ (strict → O.valuation f = 1 → O.valuation r < 1)

variable (G H : ℕ → ℕ)

def AlgClosedRatioValuationBound : Prop := ∀ (E : IndependentParameterField) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g s : ℕ) (γ : Type) [Fintype γ]
  (c : γ → E.K) (D : Fin s → Derivation ℚ E.K E.K) (τ : Fin s → E.K) (b : Fin s), (∀ q : ℚ, (q : E.K) ∈ O) →
  E.StructuralData g c → logJacobianDet D τ ≠ 0 → ∀ strict : Prop,
  (∀ f ∈ gen c, AlgOfSize2 (G g) E.y f → RatioValuationBound O strict (logJacobianRatio D τ b f) f) →
    ∀ x, IsAlgebraic (gen c) x → AlgOfSize2 g E.y x → RatioValuationBound O strict (logJacobianRatio D τ b x) x

def ClosureRatioValuationBound : Prop := ∀ (E : IndependentParameterField) (g s : ℕ) (γ : Type) [Fintype γ] (c : γ → E.K)
  (D : Fin s → Derivation ℚ E.K E.K) (τ : Fin s → E.K) (b : Fin s), E.StructuralData g c → logJacobianDet D τ ≠ 0 →
  ∀ O : ValuationSubring (AlgebraicClosure E.K), (∀ q : ℚ, (q : AlgebraicClosure E.K) ∈ O) → ∀ strict : Prop,
  (∀ f ∈ gen c, AlgOfSize2 (G g) E.y f →
    RatioValuationBound O strict (algebraMap E.K _ (logJacobianRatio D τ b f)) (algebraMap E.K _ f)) →
    ∀ x, IsAlgebraic (gen c) x → AlgOfSize2 g E.y x →
      RatioValuationBound O strict (algebraMap E.K _ (logJacobianRatio D τ b x)) (algebraMap E.K _ x)

def LogJacobianSizeBound : Prop := ∀ (E : IndependentParameterField) (g s : ℕ) (D : Fin s → Derivation ℚ E.K E.K) (u : Fin s → E.K),
  card E.τ ≤ g → s ≤ g → (∀ a i, AlgOfSize2 g E.y (D a (E.y i))) → (∀ a, AlgOfSize2 g E.y (u a)) →
    AlgOfSize2 (G g) E.y (logJacobianDet D u) ∧ AlgOfSize2 (G g) E.y (logJacobianDet D u)⁻¹

def BoundedRatioTupleExists : Prop := ∀ (E : IndependentParameterField) (g s : ℕ) (γ : Type) [Fintype γ] (c : γ → E.K) (D : Fin s → Derivation ℚ E.K E.K)
  (τ₀ : Fin s → E.K), E.StructuralData g c → s ≤ g → (∀ a i, AlgOfSize2 g E.y (D a (E.y i))) →
  (∀ a, τ₀ a ∈ gen c ∧ AlgOfSize2 (H g) E.y (τ₀ a)) → ∀ (F : Type) [Field F] (z : RationalPoint2 E.K F)
  (w : AbsoluteValue F ℝ), ContainsAlgebraicElementsOfSize (G g) E.y z → z.val (logJacobianDet D τ₀) ≠ 0 →
    ∃ τ : Fin s → E.K, (∀ a, τ a ∈ gen c ∧ AlgOfSize2 (H g) E.y (τ a)) ∧ logJacobianDet D τ ≠ 0 ∧
      z.val (logJacobianDet D τ) ≠ 0 ∧ ∀ b, ∀ f ∈ gen c, AlgOfSize2 (H g) E.y f →
        w (z.val (logJacobianRatio D τ b f)) ≤ 1 ∧
          (w (z.val f) = 1 → w (z.val (τ b)) ≠ 1 → w (z.val (logJacobianRatio D τ b f)) < 1)

def RatioAbsoluteValueTransfer : Prop := ∀ (E : IndependentParameterField) (g s : ℕ) (γ : Type) [Fintype γ] (c : γ → E.K)
  (D : Fin s → Derivation ℚ E.K E.K) (τ : Fin s → E.K) (b : Fin s), E.StructuralData g c → s ≤ g →
  (∀ a i, AlgOfSize2 g E.y (D a (E.y i))) → (∀ a, τ a ∈ gen c ∧ AlgOfSize2 (H g) E.y (τ a)) → logJacobianDet D τ ≠ 0 →
  ∀ (F : Type) [Field F] [CharZero F] (z : RationalPoint2 E.K F) (w : AbsoluteValue F ℝ), ContainsAlgebraicElementsOfSize (G g) E.y z →
  z.val (logJacobianDet D τ) ≠ 0 → (∀ f ∈ gen c, AlgOfSize2 (H g) E.y f → w (z.val (logJacobianRatio D τ b f)) ≤ 1 ∧
    (w (z.val f) = 1 → w (z.val (τ b)) ≠ 1 → w (z.val (logJacobianRatio D τ b f)) < 1)) →
  ∀ x, IsAlgebraic (gen c) x → AlgOfSize2 g E.y x →
    (∃ N : ℕ, 0 < N ∧ N ≤ G g ∧ w (N : F) * w (z.val (logJacobianRatio D τ b x)) ≤ archimedeanFactor2 w (G g)) ∧
      (IsNonarchimedean w → w ((G g).factorial : F) = 1 → w (z.val x) = 1 → w (z.val (τ b)) ≠ 1 →
        w (z.val (logJacobianRatio D τ b x)) < 1)

def RatioBoundOfDerivativeGrowth : Prop := ∀ G, AlgebraicDerivativeGrowthBound G → AlgClosedRatioValuationBound G
def ClosureRatioBoundOfAlgClosed : Prop := DerivationStatement → ∀ G, AlgClosedRatioValuationBound G → ClosureRatioValuationBound G
def LogJacobianSizeOfBoxEstimates : Prop := ∀ G, Good G → Size2.BoxEstimates G → LogJacobianSizeBound G^[4]
def RatioTupleOfUnitMaximizer : Prop := UnitPreferredMaximizer → ∀ G, Good G → Size2.BoxEstimates G → BoundedAlgebraicElementCount G → LogJacobianSizeBound G^[4] → BoundedRatioTupleExists G^[12] G
def RatioTransferOfValuationBounds : Prop := ∀ G, Good G → Size2.BoxEstimates G → BoundedAlgebraicElementCount G → ValuationToAbsoluteValueTransfer G → ClosureRatioValuationBound G →
  LogJacobianSizeBound G^[4] → RatioAbsoluteValueTransfer G^[12] G

def KernelSeriesReductionOfRatios : Prop := RatioBoundOfDerivativeGrowth → ClosureRatioBoundOfAlgClosed → LogJacobianSizeOfBoxEstimates → RatioTupleOfUnitMaximizer → RatioTransferOfValuationBounds → KernelSeriesExpansionReduction

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.LogJacobianRatios
