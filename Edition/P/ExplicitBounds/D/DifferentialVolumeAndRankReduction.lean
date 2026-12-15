/- Reading edition
Defines local specialization conditions, logarithmic derivative volumes, bounded changes
of basis, and the rank reduction and induction statements used to control volume
differences.
-/

import P.Vojta.E.ExceptionalHeightBoundStatements
import P.ExplicitBounds.R.RationalPlacesProductFormula
import P.Vojta.E.EffectiveAlgebraicSizeReductions
import P.ExplicitBounds.F.FieldSpecialisationStatements
import P.Vojta.D.DiophantineHeightBoundStatements

noncomputable section
namespace ArithBounds.DifferentialSpecialization
open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.GaussianRayBounds _root_.StatementData NumberField
    MvPolynomial Module Matrix ArithmeticCore.V.Vojta
  RationalHeights
open RationalHeights.RationalPlaces (stageFactor)
open Fintype (card)

def IsLocalPoint {K F : Type} [Field K] [Field F] (z : ArithmeticCore.V.RationalPoint2 K F) : Prop :=
  ∀ f ∈ z.A, z.val f ≠ 0 → f⁻¹ ∈ z.A

def ContainsBoundedElements (e : ℕ) {τ K F : Type} [Field K] [Field F] (y : τ → K)
    (z : ArithmeticCore.V.RationalPoint2 K F) : Prop :=
  ∀ f, AlgOfSize2 e y f → f ∈ z.A

structure GaussianRayAgreement : Type 1 extends TranscendenceDerivationData where
  γ : Type
  ι : Type
  [fintypeGamma : Fintype γ]
  [fintypeIota : Fintype ι]
  c : γ → K
  w : ι → K
  m : ℕ
  j : Fin m → γ
  z : ArithmeticCore.V.RationalPoint2 K ℚ
  isLocal : IsLocalPoint z
  mem : (∀ k, c k ∈ z.A) ∧ (∀ l, w l ∈ z.A) ∧ ∀ i, T i ∈ z.A

attribute [instance] GaussianRayAgreement.fintypeGamma GaussianRayAgreement.fintypeIota

def bound (Λ : ℝ) (w : Option Nat.Primes) : ℝ := w.elim (Real.exp Λ) fun _ => 1

def mass2 (E : Finset Nat.Primes) : ℝ := ∑ q ∈ E, Real.log (q : ℕ)

namespace GaussianRayAgreement
variable (X : GaussianRayAgreement)

def y : Fin X.m ⊕ Fin X.s → X.K := Sum.elim (X.c ∘ X.j) X.T

def IsBounded3 (g : ℕ) : Prop :=
  EffectiveChain.Field.BoundedPresentation g X.toTranscendenceDerivationData X.y X.c X.w

def CoordinateHeightBound (g : ℕ) (J : ℝ) : Prop := (∀ l, ht (X.z.val (X.w l)) ≤ g * J) ∧ ∀ i,
    ht (X.z.val (X.T i)) ≤ g * J

def PolynomialBound (N : ℕ) (J : ℝ) : Prop := N ≤ J ∧ ∀ k, N * ht (X.z.val (X.c k)) ≤ J

def ExceptionalOrLowHeightRelation (e : ℕ) (r : ℝ) : Prop := HasSmallPolynomialRelation e (X.z.val ∘ X.y) ∨
    hasSmallHeightRelation e r (X.z.val
    ∘ X.T)

def AdmissibleSpecialization (G : ℕ → ℕ) (g : ℕ) (J : ℝ) : Prop :=
  X.IsBounded3 g ∧ X.CoordinateHeightBound g J ∧ ∃ g' ≥ g, X.PolynomialBound (G g') J ∧
      ¬ X.ExceptionalOrLowHeightRelation (G g) (J / (g' + 1))

def SizeAndSpecializationBounds (g e : ℕ) (J : ℝ) : Prop := X.IsBounded3 g ∧ X.CoordinateHeightBound g J ∧
    X.PolynomialBound e J ∧ ContainsBoundedElements e X.y X.z

def RepresentsWithOpposite (g : ℕ) (Φ : Finset X.K) : Prop :=
  ArithmeticCore.V.Vojta.Field.SmallAlgSet g X.y Φ ∧ (∀ f ∈ Φ, f ≠ 0) ∧ ∀ i, X.T i ∈ Φ ∧ 1 + X.T i ∈ Φ ∧ 1 +
      (X.T i)⁻¹ ∈ Φ

def BoundedIndependentDerivations (g : ℕ) {κ : Type} (v : κ → Derivation ℚ X.K X.K) : Prop :=
  (∀ a, ∀ x ∈ X.κ, v a x = 0) ∧ LinearIndependent X.K v ∧ ∀ a i, AlgOfSize2 g X.y (v a (X.T i))

def BoundedInvolutiveDerivations (g : ℕ) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  X.BoundedIndependentDerivations g v ∧ ∀ a b, ⁅v a, v b⁆ ∈ Submodule.span X.K (Set.range v)

def admissibleTermAssignment (E : Finset Nat.Primes) (w : Option Nat.Primes) (f : X.K) : Prop :=
  ∀ q, w = some q → q ∉ E → RationalHeights.ratPlaceAbs w (X.z.val f) = 1

def row {κ : Type} (v : κ → Derivation ℚ X.K X.K) (f : X.K) : κ → ℚ :=
    fun a => X.z.val (v a f / f)

open Classical in
def localVolume (E : Finset Nat.Primes) (Φ : Finset X.K) {κ : Type} [Fintype κ] [DecidableEq κ]
    (v : κ → Derivation ℚ X.K X.K) (w : Option Nat.Primes) : ℝ :=
  RationalHeights.maximalMinorSup (RationalHeights.RationalPlaces.stageFactor w)
      fun f : Φ => if X.admissibleTermAssignment E w f then X.row v f else 0

def volume3 (E : Finset Nat.Primes) (Φ : Finset X.K) {κ : Type} [Fintype κ] [DecidableEq κ]
    (v : κ → Derivation ℚ X.K X.K) : ℝ := ∑ᶠ w, Real.log (X.localVolume E Φ v w)

def volumeDeficit (E : Finset Nat.Primes) (Φ : Finset X.K) {r : ℕ}
    (v : Fin r → Derivation ℚ X.K X.K) : ℝ :=
  X.volume3 E Φ X.D - X.volume3 E Φ v

def HasBoundedRowTransform (E : Finset Nat.Primes) (Φ : Finset X.K) {r : ℕ}
    (v : Fin r → Derivation ℚ X.K X.K) (Λ : ℝ) : Prop :=
  ∃ e : Matrix (Fin r) (Fin r) ℚ, e.det ≠ 0 ∧
    ∀ w, ∀ f ∈ Φ, X.admissibleTermAssignment E w f → ∀ a, RationalHeights.ratPlaceAbs w ((e *ᵥ X.row v f) a) ≤ bound Λ w

def HasSmallCommonRowCombination (E : Finset Nat.Primes) (Φ : Finset X.K) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K)
    (Λ : ℝ) : Prop :=
  ∃ θ : Fin r → ℚ, θ ≠ 0 ∧ ∀ w, ∃ (f : Fin r → X.K) (c : Fin r → ℚ),
    (∀ k, f k ∈ Φ ∧ X.admissibleTermAssignment E w (f k) ∧ RationalHeights.ratPlaceAbs w (c k) ≤ bound (-Λ) w) ∧ logWronskian v
        f ≠ 0 ∧
      ∀ a, θ a = ∑ k, c k * X.row v (f k) a

def HasIndependentFirstIntegrals (g : ℕ) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  ∃ (b : ℕ) (t : Fin b → X.K), b + r = X.s ∧ AlgebraicIndependent X.κ t ∧
    (∀ k, AlgOfSize2 g X.y (t k)) ∧ ∀ a k, v a (t k) = 0

structure Embedding3 (X X' : GaussianRayAgreement) where
  j : X.K →+* X'.K
  e : Fin X.s ↪ Fin X'.s
  coord : ∀ i, X'.T (e i) = j (X.T i)
  const : ∀ x ∈ X.κ, j x ∈ X'.κ
  size : ∀ g x, AlgOfSize2 g X.y x → AlgOfSize2 g X'.y (j x)
  val : ∀ x ∈ X.z.A, j x ∈ X'.z.A ∧ X'.z.val (j x) = X.z.val x

def Embedding3.RealizesDifferentialGenerators {X X' : GaussianRayAgreement} (ε : Embedding3 X X') {τ : Type} (ω : τ → ℚ) : Prop :=
  ∃ a : τ → X'.ι, (∀ t, X'.z.val (X'.w (a t)) = ω t) ∧ ∀ u : Derivation ℚ X'.K X'.K,
    (∀ x ∈ X'.κ, u x = 0) → (∀ x, u (ε.j x) = 0) → (∀ t, u (X'.w (a t)) = 0) → u = 0

def HasAdmissibleExtension (G : ℕ → ℕ) {τ : Type} (ω : τ → ℚ) (g e : ℕ) (J : ℝ) : Prop :=
  ∃ (X' : GaussianRayAgreement) (ε : Embedding3 X X') (g₁ : ℕ), ε.RealizesDifferentialGenerators ω ∧ g ≤ g₁ ∧
      g₁ ≤ e ∧ X'.AdmissibleSpecialization G g₁ J
end GaussianRayAgreement

variable (G G' : ℕ → ℕ)

def SpecializationGrowthTransfer : Prop := ∀ (G G' : ℕ → ℕ) (X : GaussianRayAgreement) (g g₁ k : ℕ) (J : ℝ), Good G → g ≤ g₁ → g₁ ≤
  G^[k] g → (∀ b ≥ g, G^[k + 3] b ≤ G' b) → X.AdmissibleSpecialization G' g J → X.AdmissibleSpecialization G g₁ J

def SpecializationHeightBounds : Prop := ∀ (X : GaussianRayAgreement) (g : ℕ) (J : ℝ), (X.AdmissibleSpecialization G g J →
    X.SizeAndSpecializationBounds g g J) ∧
  (X.SizeAndSpecializationBounds g (G g) J → ∀ f, AlgOfSize2 g X.y f → (f ≠ 0 → X.z.val f ≠ 0) ∧ ht (X.z.val f) ≤ G g *
      J ∧
    (f ∈ X.κ → ht (X.z.val f) ≤ G g * (1 + ∑ k, ht (X.z.val (X.c k)))))

def _root_.ArithmeticCore.V.GaussianRayBounds.BoundedRationalExtension : Prop :=
  ∀ (X : GaussianRayAgreement) (g : ℕ) (J : ℝ) (τ : Type) [Fintype τ] (ω : τ → ℚ), card τ ≤ g →
  (∀ t, ht (ω t) ≤ g * J) → X.AdmissibleSpecialization G' g J → X.HasAdmissibleExtension G ω g (G' g) J

def DerivationBoundDichotomy : Prop := ∀ (X : GaussianRayAgreement) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (Λ J : ℝ), X.SizeAndSpecializationBounds g (G g) J → X.RepresentsWithOpposite g Φ →
      X.BoundedIndependentDerivations g v →
    X.HasSmallCommonRowCombination E Φ v Λ ∨ X.HasBoundedRowTransform E Φ v (Λ + G g)

def VolumeExcessSubsetBound : Prop := ∀ (X : GaussianRayAgreement) (E : Finset Nat.Primes) (Φ Φ' : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.SizeAndSpecializationBounds g (G g) J → X.RepresentsWithOpposite g Φ →
      X.RepresentsWithOpposite g Φ' →
    Φ ⊆ Φ' → X.BoundedIndependentDerivations g v → X.volumeDeficit E Φ v ≤ X.volumeDeficit E Φ' v + G g

def VolumeExcessRankReduction : Prop := ∀ (X : GaussianRayAgreement) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (Λ J : ℝ), X.AdmissibleSpecialization G' g J → X.RepresentsWithOpposite g Φ →
      X.BoundedInvolutiveDerivations g v →
    -(g * J) ≤ Λ → X.HasSmallCommonRowCombination E Φ v Λ →
      ∃ (X' : GaussianRayAgreement) (Φ' : Finset X'.K) (r' g₁ : ℕ) (v' : Fin r' → Derivation ℚ X'.K X'.K), r' < r ∧
        g ≤ g₁ ∧ X'.AdmissibleSpecialization G g₁ J ∧ X'.RepresentsWithOpposite g₁ Φ' ∧ X'.BoundedInvolutiveDerivations g₁ v' ∧
            X.volumeDeficit E Φ v + min Λ (r * Λ) ≤ X'.volumeDeficit E Φ' v' + J / (g + 1)

def FirstIntegralsOfRowTransforms : Prop := ∀ (X : GaussianRayAgreement) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.SizeAndSpecializationBounds g (G g) J → X.RepresentsWithOpposite g Φ →
    X.BoundedInvolutiveDerivations g v → (∀ Φ', X.RepresentsWithOpposite (G g) Φ' → Φ ⊆ Φ' →
        X.HasBoundedRowTransform E Φ' v (-(J / (g + 1)))) → X.HasIndependentFirstIntegrals (G g) v

def VolumeExcessOfFirstIntegrals : Prop := ∀ (X : GaussianRayAgreement) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.AdmissibleSpecialization G g J → X.RepresentsWithOpposite g Φ →
      X.BoundedIndependentDerivations g v →
    X.HasIndependentFirstIntegrals g v → X.volumeDeficit E Φ v ≤ mass2 E + J / (g + 1)

def VolumeExcessBelowRank (n : ℕ) : Prop := ∀ (X : GaussianRayAgreement) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), r < n → X.AdmissibleSpecialization G g J → X.RepresentsWithOpposite g Φ →
    X.BoundedInvolutiveDerivations g v → X.volumeDeficit E Φ v ≤ mass2 E + J / (g + 1)

def _root_.ArithmeticCore.V.GaussianRayBounds.CoordinateRowTransformBound (q : ℕ → Prop) : Prop :=
  ∀ (X : GaussianRayAgreement) (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) (J : ℝ), q X.s →
    X.AdmissibleSpecialization G g J → X.RepresentsWithOpposite g Φ → X.HasBoundedRowTransform E Φ X.D (mass2 E + J / (g + 1))

def ExceptionalOfLargeTangentScore : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) ≤ g → (∀ i, Bounded2 g (ρ i)) →
        ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
    ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (a : InfinitePlace F → σ → σ ⊕ ν)
      (b : FinitePlace F → σ → σ ⊕ ν), ArithmeticCore.V.Vojta.IsRegularSystemWithTangentFrame ρ x v → G g ≤ ∑ l, ht (x l) →
          (∀ w, ArithmeticCore.V.Vojta.tangentLogMinor x v (a w) ≠ 0) → (∀ w, ArithmeticCore.V.Vojta.tangentLogMinor
              x v (b w) ≠ 0) →
      (1 / (g + 1) : ℝ) * ∑ l, Height.logHeight₁ (x l) + Real.log |(discr F : ℝ)| <
        ArithmeticCore.V.localHeightSum (ArithmeticCore.V.Vojta.tangentLogMinor x v)
            (fun I s => x (I s)) a b → HasSmallPolynomialRelation (G g) (x ∘ .inl)

def TwoStageGrowthLift (G G₁ H G' : ℕ → ℕ) : Prop := Lift G G₁ ∧ (∀ b, G₁ b ≤ H b) ∧ Lift H G'

def iteratedJumpBound (G : ℕ → ℕ) (b : ℕ) : ℕ := diagonal3^[4 * b + 8] G b

def PlacePropertiesOfBoxEstimates : Prop := ∀ G G', Lift G G' → IsBounded3.BoxEstimates G → ArithmeticCore.V.Vojta.QuotientHeightBound G →
    SpecializationHeightBounds G'
def VolumeExcessInductionStep : Prop := SpecializationGrowthTransfer → ∀ n G G₁ H G', TwoStageGrowthLift G G₁ H G' →
    SpecializationHeightBounds G → DerivationBoundDichotomy G →
  VolumeExcessSubsetBound G → FirstIntegralsOfRowTransforms G → VolumeExcessOfFirstIntegrals G →
      VolumeExcessRankReduction G H → VolumeExcessBelowRank G n →
      VolumeExcessBelowRank G' (n + 1)
def RowTransformOfVolumeInduction : Prop := SpecializationGrowthTransfer →
    RationalHeights.ArithmeticFoundations.DerivationBasisExpansion → ∀ n G G₁ H G',
  TwoStageGrowthLift G G₁ H G' → SpecializationHeightBounds G → DerivationBoundDichotomy G →
      VolumeExcessRankReduction G H → VolumeExcessBelowRank G n →
    ArithmeticCore.V.GaussianRayBounds.CoordinateRowTransformBound G' (· ≤ n)
def UniformRowTransformGrowth : Prop := SpecializationGrowthTransfer → ∀ G, Good G → Good (iteratedJumpBound G) ∧
    (∀ b, G b ≤ iteratedJumpBound G b) ∧
  ((∀ n, ArithmeticCore.V.GaussianRayBounds.CoordinateRowTransformBound (diagonal3^[4 * n + 4] G) (· ≤ n)) →
      HoldsAbove (iteratedJumpBound G) fun G' =>
      ArithmeticCore.V.GaussianRayBounds.CoordinateRowTransformBound G' fun _ => True)
def SharpHeightBoundReduction : Prop := ∀ e C, chartBoundsStatement e C → SharpDiscriminantPairHeightBound

end ArithBounds.DifferentialSpecialization
