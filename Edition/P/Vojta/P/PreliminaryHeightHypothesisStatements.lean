/- Reading edition
Defines the preliminary hypotheses on derivations, monomials and volumes, including a
Wronskian criterion, an auxiliary vanishing lemma, volume bounds and Jacobian comparisons,
together with implications that lift each from growth G to G'.
-/

module
public import P.Vojta.E.ExplicitIntermediateStatements
public import P.Vojta.R.RationalExtensionAndRelationReductions
public import P.Vojta.H.HeightTransferAndDerivationBounds
public import P.Vojta.F.FirstIntegralsFromBoundedRowsAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.Main9
open StatementData Module ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.AbcCriteria ArithmeticCore.V.AbcCriteria.Assumptions2 ArithmeticCore.V.Main7.stages2 ArithmeticCore.V.TensorValuationExtension
open ArithmeticCore.V.AbcCriteria.stages2 (ProductFormulaProperties)
open ArithmeticCore.V.AbcCriteria.Main9 (generated_app power2 IndependentOverConstants WeightedLeadingTermExpansion WronskianCriterion2)
open Fintype (card)
variable (G : ℕ → ℕ)

def CommutingFrameExists : Prop := ∀ (X : GaussianRayAgreement) (r g e : ℕ) (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), g ≤ e →
  X.Admissible4 g (G e) J → X.InvolutiveVerticalDerivations g v → ∃ v' : Fin r → Derivation ℚ X.K X.K, X.IndependentVerticalDerivations (G g) v' ∧
    Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v) ∧ (∀ a b, ⁅v' a, v' b⁆ = 0) ∧
    ∀ E Φ Λ, X.RepresentsWithOpposite e Φ → X.HasBoundedRowTransform E Φ v Λ → X.HasBoundedRowTransform E Φ v' Λ

def GeneralizedWronskianCriterion : Prop := ∀ (K : Type) [Field K] [CharZero K] (r : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ]
  (v : Fin r → Derivation ℚ K K) (x : τ → K), IndependentOverConstants v x →
    ∃ (m : τ → ℕ) (a : ∀ b, Fin (m b) → Fin r), (∀ b, m b < card τ) ∧
      (Matrix.of fun b l => generated_app (v ∘ a b) (x l)).det ≠ 0

def IteratedDerivationSizeBound : Prop := ∀ (X : GaussianRayAgreement) (g m : ℕ) (u : Fin m → Derivation ℚ X.K X.K) (x : X.K), X.Size2 g → m ≤ g →
  (∀ a, (∀ y ∈ X.κ, u a y = 0) ∧ ∀ i, AlgOfSize2 g X.y (u a (X.T i))) → AlgOfSize2 g X.y x →
    AlgOfSize2 (G g) X.y (generated_app u x)

def FirstIntegralsOrMonomialIndependence : Prop := ∀ (X : GaussianRayAgreement) (r g k : ℕ) (v : Fin r → Derivation ℚ X.K X.K), X.Size2 g →
  X.IndependentVerticalDerivations g v → k ≤ g → X.HasIndependentFirstIntegrals (G g) v ∨
    ∃ i : Fin (r + 1) → Fin X.s, IndependentOverConstants v (power2 (k := k) (X.T ∘ i))

def DerivativeMonomialPolynomialModel : Prop := ∀ (X : GaussianRayAgreement) (r g : ℕ) (v : Fin r → Derivation ℚ X.K X.K), X.Size2 g → X.IndependentVerticalDerivations g v →
  ∃ (N : ℕ) (u : Fin N → X.K), N ≤ G g ∧ (∀ l, AlgOfSize2 (G g) X.y (u l)) ∧
    ∀ (n k m : ℕ) (i : Fin n → Fin X.s) (a : Fin m → Fin r) (b : Fin n → Fin k), ∃ P : MvPolynomial (Fin N) ℤ,
      P.totalDegree ≤ n * k + G g * m ∧ Bounded2 (G (g + n + k + m)) P ∧
        MvPolynomial.aeval u P = generated_app (v ∘ a) (power2 (X.T ∘ i) b)

def SiegelAuxiliaryVanishing : Prop := ∀ g : ℕ, ∃ k ≤ G g, 0 < k ∧ ∀ (X : GaussianRayAgreement) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
  (i : Fin (r + 1) → Fin X.s) (J : ℝ), X.Admissible4 g (G g) J → X.IndependentVerticalDerivations g v → (∀ a b, ⁅v a, v b⁆ = 0) →
    ∃ y : (Fin (r + 1) → Fin k) → ℚ, y ≠ 0 ∧ (∀ w b, placeNorm w (y b) ≤ bound (k * J) w) ∧
      ∀ m < g * k, ∀ a : Fin m → Fin r, ∑ b, y b * X.z.val (generated_app (v ∘ a) (power2 (X.T ∘ i) b)) = 0

def VolumeUpperBoundFromRowTransform : Prop := ∀ (X : GaussianRayAgreement) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (Λ J : ℝ), X.Admissible4 g (G g) J → X.RepresentsWithOpposite g Φ → X.IndependentVerticalDerivations g v →
    X.HasBoundedRowTransform E Φ v Λ → X.volume3 E Φ v ≤ r * Λ + G r

def LocalDerivativeVolumeControl : Prop := ∀ (X : GaussianRayAgreement) (E : Finset Nat.Primes) (Φ S : Finset X.K) (r m g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.Admissible4 g (G g) J → X.RepresentsWithOpposite g Φ → X.IndependentVerticalDerivations g v → IsAdmissible8 g X.y S → m ≤ g →
    ∃ Φ' : Finset X.K, X.RepresentsWithOpposite (G g) Φ' ∧ Φ ⊆ Φ' ∧ ∀ w, ∃ (f : Fin r → X.K) (c : Matrix (Fin r) (Fin r) X.K),
      (∀ k, f k ∈ Φ ∧ X.admissibleTermAssignment E w (f k)) ∧ c * (Matrix.of fun a k => v a (f k) / f k) = 1 ∧
      ∀ x ∈ S, placeNorm w (X.z.val x) ≤ 1 → ∀ a : Fin m → Fin r,
        placeNorm w (X.z.val (generated_app (fun j => ∑ b, c (a j) b • v b) x)) * X.localVolume E Φ v w ^ 2 ^ m ≤
          X.localVolume E Φ' v w ^ 2 ^ m

def LeadingTermLeibnizIdentity : Prop := ∀ (K τ : Type) [Field K] [CharZero K] [Fintype τ] (z : RationalPoint2 K ℚ) (r m : ℕ)
  (v : Fin r → Derivation ℚ K K) (c : Fin m → Fin r → K) (h : K) (x : τ → K) (y : τ → ℚ),
  (∀ n ≤ m, ∀ a : Fin n → Fin r, generated_app (v ∘ a) h ∈ z.A ∧ (∀ j b, generated_app (v ∘ a) (c j b) ∈ z.A) ∧
    ∀ l, generated_app (v ∘ a) (x l) ∈ z.A) →
  (∀ n < m, ∀ a : Fin n → Fin r, ∑ l, y l * z.val (generated_app (v ∘ a) (x l)) = 0) →
    ∑ l, y l * z.val (generated_app (fun j => ∑ b, c j b • v b) (h * x l)) =
      z.val h * ∑ a : Fin m → Fin r, (∏ j, z.val (c j (a j))) * ∑ l, y l * z.val (generated_app (v ∘ a) (x l))

def VanishingOrderVolumeBound : Prop := ∀ (X : GaussianRayAgreement) (E : Finset Nat.Primes) (Φ : Finset X.K) (r n k m g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (i : Fin n → Fin X.s) (y : (Fin n → Fin k) → ℚ) (Λ h J : ℝ), X.Admissible4 g (G g) J →
  X.RepresentsWithOpposite g Φ → X.IndependentVerticalDerivations g v → n + k + m ≤ g → (∀ j, ht (X.z.val (X.T j)) ≤ h * J) → X.HasBoundedRowTransform E Φ v (-Λ) →
  (∀ w b, placeNorm w (y b) ≤ bound (k * J) w) →
  (∀ j < m, ∀ a : Fin j → Fin r, ∑ b, y b * X.z.val (generated_app (v ∘ a) (power2 (X.T ∘ i) b)) = 0) →
  (∃ a : Fin m → Fin r, ∑ b, y b * X.z.val (generated_app (v ∘ a) (power2 (X.T ∘ i) b)) ≠ 0) →
    ∃ Φ', X.RepresentsWithOpposite (G g) Φ' ∧ Φ ⊆ Φ' ∧ m * Λ ≤ k * (1 + n * h) * J + 2 ^ m * (X.volume3 E Φ' v - X.volume3 E Φ v) + G g

def DerivationDetCriterion : Prop := ∀ (X : GaussianRayAgreement) (g : ℕ), X.Size2 g →
  (∀ ξ : Fin X.s → X.K, (∀ i, AlgOfSize2 g X.y (ξ i)) → logJacobianDet X.D ξ ≠ 0 → ∃ D, relativeDerivationSpace X.κ D ξ ∧ X.IndependentVerticalDerivations (G g) D) ∧
    ∀ (b : ℕ) (t : Fin b → X.K), (∀ k, AlgOfSize2 g X.y (t k)) → AlgebraicIndependent X.κ t →
      ∃ D, LogJacobianBounds.IsDualDerivationFamily X.κ D t ∧ X.IndependentVerticalDerivations (G g) D

def JacobianDeterminantComparison : Prop := ∀ (X : GaussianRayAgreement) (b r g : ℕ) (t : Fin b → X.K) (D : Fin b → Derivation ℚ X.K X.K)
  (v : Fin r → Derivation ℚ X.K X.K), X.Size2 g → b + r = X.s → LogJacobianBounds.IsDualDerivationFamily X.κ D t → X.IndependentVerticalDerivations g D → X.IndependentVerticalDerivations g v →
  (∀ a k, v a (t k) = 0) → ∃ Δ : X.K, Δ ≠ 0 ∧ AlgOfSize2 (G g) X.y Δ ∧ ∀ (ξ : Fin X.s → X.K)
    (D' : Fin X.s → Derivation ℚ X.K X.K), relativeDerivationSpace X.κ D' ξ → ∀ B : Fin b → Fin X.s, Function.Injective B →
      ∃ B' : Fin r → Fin X.s, ∀ τ : Fin b → X.K, (∀ a, τ a ∈ adjoinParameters X.κ t) →
        (logJacobianDet D τ * logJacobianDet v (ξ ∘ B')) ^ 2 = (Δ * logJacobianDet X.D ξ * logJacobianDet (D' ∘ B) τ) ^ 2

open Classical in
def placeJacobianDefect (X : GaussianRayAgreement) {b : ℕ} (D : Fin b → Derivation ℚ X.K X.K) (τ : Fin b → X.K) (w : Option Nat.Primes) : ℝ :=
  Real.log (placeNorm w (X.z.val (logJacobianDet D τ))) -
    w.elim 0 fun q => if ∃ k, placeNorm w (X.z.val (τ k)) ≠ 1 then Real.log (q : ℕ) else 0

def JacobianDefectSumBound : Prop := ∀ (X : GaussianRayAgreement) (b g : ℕ) (t : Fin b → X.K) (D : Fin b → Derivation ℚ X.K X.K) (J : ℝ)
  (τ : Option Nat.Primes → Fin b → X.K), X.StronglyAdmissible G g J → AlgebraicIndependent X.κ t → (∀ k, AlgOfSize2 g X.y (t k)) →
  LogJacobianBounds.IsDualDerivationFamily X.κ D t → (∀ w, logJacobianDet D (τ w) ≠ 0 ∧ ∀ k, τ w k ∈ adjoinParameters X.κ t ∧ AlgOfSize2 g X.y (τ w k)) →
    (Function.support fun w => placeJacobianDefect X D (τ w) w).Finite ∧ ∑ᶠ w, placeJacobianDefect X D (τ w) w ≤ J / (g + 1)

def LocalVolumeComparison : Prop := ∀ (X : GaussianRayAgreement) (E : Finset Nat.Primes) (Φ : Finset X.K) (b r g : ℕ) (t : Fin b → X.K)
  (D : Fin b → Derivation ℚ X.K X.K) (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.Admissible4 g (G g) J → X.RepresentsWithOpposite g Φ →
  b + r = X.s → AlgebraicIndependent X.κ t → (∀ k, AlgOfSize2 g X.y (t k)) → LogJacobianBounds.IsDualDerivationFamily X.κ D t → X.IndependentVerticalDerivations g D →
  X.IndependentVerticalDerivations g v → (∀ a k, v a (t k) = 0) → ∃ Δ : ℚ, Δ ≠ 0 ∧ ∀ w, ∃ τ : Fin b → X.K, logJacobianDet D τ ≠ 0 ∧
    (∀ k, τ k ∈ adjoinParameters X.κ t ∧ AlgOfSize2 (G g) X.y (τ k)) ∧
      Real.log (X.localVolume E Φ X.D w) + Real.log (placeNorm w Δ) ≤ Real.log (X.localVolume E Φ v w) + placeJacobianDefect X D τ w +
        w.elim (G g : ℝ) fun q => (if q ∈ E then Real.log (q : ℕ) else 0) + if (q : ℕ) ≤ G g then (G g : ℝ) else 0

def CommutingFrameStep : Prop := DerivationBasisExpansion → ∀ G G', Lift G G' → Size2.BoxEstimates G → PlaceResidueProperties G → BoundedDerivationFacts G →
  CommutingFrameExists G'
def WronskianCriterionStep : Prop := WronskianCriterion2 → GeneralizedWronskianCriterion
def IteratedSizeStep : Prop := ∀ G G', IteratedLift 1 G G' → Size2.BoxEstimates G → IteratedDerivationSizeBound G'
def FirstIntegralsDichotomyStep : Prop := DerivationBasisExpansion → GeneralizedWronskianCriterion → ∀ G G', Lift G G' → Size2.BoxEstimates G →
  IteratedDerivationSizeBound G → FirstIntegralsOrMonomialIndependence G'
def MonomialModelStep : Prop := ∀ G G', Lift G G' → Size2.BoxEstimates G → BoundedDerivationFacts G → DerivativeMonomialPolynomialModel G'
def SiegelVanishingStep : Prop := ∀ G G', Lift G G' → PlaceResidueProperties G → BoundedDerivationFacts G → DerivativeMonomialPolynomialModel G → SiegelAuxiliaryVanishing G'
def VolumeUpperBoundStep : Prop := ProductFormulaProperties → LimitInequalityTransfer → ∀ G G', Lift G G' → LocalVolumeFacts G → VolumeUpperBoundFromRowTransform G'
def LocalDerivativeVolumeStep : Prop := ProductFormulaProperties → ExistsRepresentingFamily → ∀ G G', Lift G G' → Size2.BoxEstimates G → PlaceResidueProperties G → BoundedDerivationFacts G →
  LocalVolumeFacts G → IteratedDerivationSizeBound G → LocalDerivativeVolumeControl G'
def VanishingOrderStep : Prop := ProductFormulaProperties → LeadingTermLeibnizIdentity → ∀ G G', Lift G G' → Size2.BoxEstimates G → PlaceResidueProperties G → BoundedDerivationFacts G →
  LocalVolumeFacts G → IteratedDerivationSizeBound G → LocalDerivativeVolumeControl G → VanishingOrderVolumeBound G'
def FirstIntegralsFromRowTransformsStep : Prop := GeneralizedWronskianCriterion → ∀ G G', IteratedLift 1 G G' → Size2.BoxEstimates G → PlaceResidueProperties G → LocalVolumeFacts G →
  IteratedDerivationSizeBound G → CommutingFrameExists G → FirstIntegralsOrMonomialIndependence G → SiegelAuxiliaryVanishing G → VolumeUpperBoundFromRowTransform G → VanishingOrderVolumeBound G →
  FirstIntegralCriterion G'
def DerivationDetCriterionStep : Prop := LogJacobianBounds.DualDerivationsExist2 → DerivationBasisExpansion → ∀ G G', Lift G G' → Size2.BoxEstimates G → DerivationDetCriterion G'
def JacobianComparisonStep : Prop := DerivationBasisExpansion → ∀ G G', Lift G G' → Size2.BoxEstimates G → JacobianDeterminantComparison G'
def JacobianDefectSumStep : Prop := AdmissibleSpecializationTransfer → DualDerivationsExist → DualDerivationEmbeddingCompatibility → RationalFinitePlacePrimeEquivalence → ∀ G G', Lift G G' → Size2.BoxEstimates G →
  PlaceResidueProperties G → HeightTransfer2.BoundedAlgebraicElementCount G → SubstMap.AuxPolynomialForTranscendenceBasis G → ChartTransferStatement G → JacobianDefectSumBound G'
def LocalVolumeComparisonStep : Prop := ∀ G G', Lift G G' → Size2.BoxEstimates G → PlaceResidueProperties G → BoundedDerivationFacts G → LocalVolumeFacts G →
  DerivationDetCriterion G → JacobianDeterminantComparison G → HeightTransfer2.LocalLogJacobianLowerBound G → LocalVolumeComparison G'
def GlobalHeightBoundReduction : Prop := AdmissibleSpecializationTransfer → ProductFormulaProperties → ∀ G G', Lift G G' → PlaceResidueProperties G → LocalVolumeFacts G → DerivationDetCriterion G →
  JacobianDefectSumBound G → LocalVolumeComparison G → FirstIntegralHeightBound G'

end ArithmeticCore.V.Main7.Main9
