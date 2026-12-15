/- Reading edition
Defines derivative order bounds, two boundary conditions, and finite rooted complexes of
dyadic valuations with quadratic corrections, together with existence and transfer
hypotheses.
-/

import P.Arithmetic.F.FourTermValuationAndSymbolConditions
import P.Arithmetic.C.CubicTransferAndDiagonalCurveReductions

noncomputable section
namespace ArithmeticCore.DiophantineExamples
open ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D)

def IsDerivativeControlParameter2 (t : F) : Prop := IsApproximateSquareBasis S.projectedUnitValuation t ∧
    ∀ g, S.projectedUnitValuation (D g * t) ≤ S.projectedUnitValuation g * S.projectedUnitValuation (D t)
def HasAdaptedDerivativeParameter (X : Set S.Dir) : Prop := ∃ t, IsDerivativeControlParameter2 S t ∧ D t ≠ 0 ∧
    ∀ g, g ≠ 0 → S.projectedUnitValuation (D g * t) = S.projectedUnitValuation g * S.projectedUnitValuation (D t) →
  ∀ d, secondaryOrder (S.w d g) - 1 ≤ secondaryOrder (S.w d (D g)) ∧ (0 ≤ secondaryOrder (S.w d g) → 0 ≤ secondaryOrder (S.w d (D g))) ∧
    (d ∈ X → secondaryOrder (S.w d g) ≤ secondaryOrder (S.w d (D g)))
def HasStableBoundarySubalgebra (q : F → F) (base : Set F) (d : S.Dir) : Prop :=
  ∃ R : Subalgebra K F, (∀ g ∈ base, g ∈ R ∧ g⁻¹ ∈ R) ∧
    ∀ g ∈ R, D g ∈ R ∧ S.δ d g ∈ R ∧ q g ∈ R ∧ 0 ≤ secondaryOrder (S.w d g)
def HasCompatibleBoundaryPlace (q : F → F) (pairing_radical_bound : Set F) (d : S.Dir) : Prop :=
  ∃ v : Valuation F Γ, IsGeometricValuation K v ∧ (∃ t, secondaryOrder (v t) = 1) ∧
    (∀ g, D g ≠ 0 → (0 ≤ secondaryOrder (v g) → 0 ≤ secondaryOrder (v (D g))) ∧ -1 ≤ secondaryOrder (v (D g)) - secondaryOrder (v g)) ∧
    (∀ g, v (S.δ d g) ≤ v g ∧ v (q g) ≤ v g ^ 2) ∧
    ∀ g ∈ pairing_radical_bound, secondaryOrder (S.w d g) = secondaryOrder (v g) ∧ (S.w d g ≤ 1 → v g ≤ 1)

variable (D) in
structure SquareStepGraph (base : Set F) (T : (F → F) → (F → F) → Set F) where
  V : Type
  finite : Finite V
  root : V
  S : V → DirectionalValuationSystem 2 K F D
  q : ∀ x, (S x).Dir → F → F
  frob : ∀ x d, QuadraticCorrectionBounds ((S x).w d) ((S x).δ d) (q x d)
  Edge : (Σ x, (S x).Dir) → (Σ x, (S x).Dir) → Prop
  symm : ∀ e e', Edge e e' → Edge e' e
  kinds : ∀ x d, (∃ e', Edge ⟨x, d⟩ e') ∨ HasStableBoundarySubalgebra (S x) (q x d) base d ∨
    HasCompatibleBoundaryPlace (S x) (q x d) (T ((S x).δ d) (q x d)) d
  edge : ∀ e e', Edge e e' → (S e.1).δ e.2 = (S e'.1).δ e'.2 ∧ q e.1 e.2 = q e'.1 e'.2 ∧ ∃ len : ℝ, 0 < len ∧
    ∀ g ∈ T ((S e.1).δ e.2) (q e.1 e.2), secondaryOrder ((S e'.1).w e'.2 g) = -secondaryOrder ((S e.1).w e.2 g) ∧
      size2 ((S e'.1).w e'.2 g) = size2 ((S e.1).w e.2 g) - len * secondaryOrder ((S e.1).w e.2 g) ∧
      ((S e.1).w e.2 g ≤ 1 ↔ (S e'.1).w e'.2 g ≤ 1)
  conn : ∀ x, Relation.ReflTransGen (fun y z => ∃ d d', Edge ⟨y, d⟩ ⟨z, d'⟩) root x
  reductionDefect : ∀ x, Set (S x).Dir
  height : V → ℕ
  localSpec : ∀ x, HasAdaptedDerivativeParameter (S x) (reductionDefect x)
  side : ∀ e e', Edge e e' → e.2 ∈ reductionDefect e.1 ∨ (reductionDefect e'.1 = {e'.2} ∧ height e'.1 < height e.1)
  full : ∀ g ∈ base, ∀ h ∈ base, D (g / h) ≠ 0 → ∃ x d, (S x).w d g < (S x).w d h
  marks : ∀ v, IsGeometricValuation K v → (∃ g ∈ base, secondaryOrder (v g) ≠ 0) →
    ∃ x d, ValuationResidueCompatibility 2 K (T ((S x).δ d) (q x d)) ((S x).w d) ((S x).δ d) v

variable (D) in
def DyadicComplexExistence : Prop := ∀ (base : Set F) (T : (F → F) → (F → F) → Set F), base.Finite → (∀ δ q, (T δ q).Finite) →
  Nonempty (SquareStepGraph D base T)

def DyadicFlowAndComplexTransfer : Prop := PadicModelTransfer fun p _ _ _ _ D => p = 2 →
    RegularDerivationWithConstantKernel D ∧ DyadicComplexExistence D

end ArithmeticCore.DiophantineExamples
