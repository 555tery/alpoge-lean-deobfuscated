/- Reading edition
Defines valuation conditions for logarithmic pluriforms and formulates implications
linking smooth models, derivation minors, weighted sections, hyperbolicity and finiteness
of projective points.
-/

import P.Hyperbolicity.W.WeightEnvelopesAndPeriodFrames
import P.Hyperbolicity.F.FinitenessStatementsForProjectiveSets

noncomputable section

open MvPolynomial ArithmeticCore.V.SchemeSetting2 Filter CategoryTheory AlgebraicGeometry

namespace ArithmeticCore.Hyperbolic2.Log2

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n N s : ℕ}

def OffBoundary2 (g : Fin s → MvPolynomial (Fin N) k) (d : ℕ) (x : Fin N → K) (O : ValuationSubring K) : Prop :=
  ∀ b, x b ≠ 0 → (∀ i, x i / x b ∈ O) → ∃ l, 1 ≤ O.valuation (aeval x (g l) / x b ^ d)

def IsLogOn2 (g : Fin s → MvPolynomial (Fin N) k) (d : ℕ) (x : Fin N → K) (O : ValuationSubring K) {p m : ℕ}
    (ω : PluriForm2 k K p m) : Prop := ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin p → K), (∀ a, c a ∈ O) ∧
  (∀ a e i, z a e i ≠ 0 ∧ (OffBoundary2 g d x O → O.valuation (z a e i) = 1)) ∧
    ω = ∑ a, (c a / ∏ e, ∏ i, z a e i) • (PiTensorProduct.tprod K fun e => wedgeD2 k p (z a e) : PluriForm2 k K p m)

def IsLogGeneralType2 (g : Fin s → MvPolynomial (Fin N) k) (d : ℕ) (x : Fin N → K) (n : ℕ) : Prop := HasTrdeg2 k K n ∧
  ∃ (m : ℕ) (ω : Fin (n + 1) → PluriForm2 k K n m), IndependentRatios2 k n m ω ∧
    ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) → IsLogOn2 g d x O (ω i)

def ValuativeFormsOfChainSeparation : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (Y : ImportedModel k K)
  (n s d e : ℕ) (g : Fin s → MvPolynomial (Fin (Y.M + 1)) k) (G : MvPolynomial (Fin (Y.M + 1)) k), 0 < n →
  HasTrdeg2 k K n → (∀ l, (g l).IsHomogeneous d) → (∃ l, aeval Y.x (g l) ≠ 0) → G.IsHomogeneous e → aeval Y.x G ≠ 0 →
  importedHyperbolicModulo {y : ComplexVec (Y.M + 1) | ImportedLogarithmicSpecialAck.IsPointOf2 Y y ∧ ∃ l, aeval y (g l) ≠ 0} {y | aeval y G = 0} →
    IsLogGeneralType2 g d Y.x n

def importedLangVojtaGenerated : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y : ImportedModel k K)
  (n s d : ℕ) (g : Fin s → MvPolynomial (Fin (Y.M + 1)) k), 0 < n → (⊤ : IntermediateField ℚ k).FG →
  (∀ l, (g l).IsHomogeneous d) → (∃ l, aeval Y.x (g l) ≠ 0) → IsLogGeneralType2 g d Y.x n →
    ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), G.IsHomogeneous e ∧ aeval Y.x G ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra k F] (T : Finset F), (⊤ : IntermediateField k F).FG →
        {y : Projectivization F (Fin (Y.M + 1) → F) | ImportedLogarithmicSpecialAck.IsPointOf2 Y y.rep ∧ aeval y.rep G ≠ 0 ∧
          ∀ O : ValuationSubring F, (∀ c ∈ T, c ∈ O) → OffBoundary2 g d y.rep O}.Finite

def IntegralPointFiniteness : Prop := ∀ (k : Type) [Field k] [CharZero k] [Algebra k ℂ] (N s d : ℕ)
  (G H : Set (MvPolynomial (Fin N) k)) (g : Fin s → MvPolynomial (Fin N) k), (⊤ : IntermediateField ℚ k).FG →
  (∀ f ∈ G ∪ H, ∃ e, f.IsHomogeneous e) → (∀ l, (g l).IsHomogeneous d) →
  importedHyperbolicModulo {y : ComplexVec N | y ≠ 0 ∧ (∀ f ∈ G, aeval y f = 0) ∧ ∃ l, aeval y (g l) ≠ 0} {y | ∀ h ∈ H, aeval y h = 0} →
  ∀ (F : Type) [Field F] [Algebra k F] [FiniteDimensional k F] (T : Finset F),
    {x : Projectivization F (Fin N → F) | (∀ f ∈ G, aeval x.rep f = 0) ∧ (∃ h ∈ H, aeval x.rep h ≠ 0) ∧
      ∀ O : ValuationSubring F, (∀ c ∈ T, c ∈ O) → OffBoundary2 g d x.rep O}.Finite

def SchemeGeometryWitnessExistence : Prop := ∃ R : SchemeGeometry.ResolutionRule.{0}, SchemeGeometry.isStrongResolution R

def ExistsRegularLift : Prop := ∀ (k : Type) [Field k] [CharZero k] (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of k))
  [Smooth f] [QuasiCompact f] [IsIntegral X] (J : X.IdealSheafData), J ≠ ⊥ → ∃ t : SchemeGeometry.BlowupSequence2 X,
    Nonempty t.top ∧ Smooth (t.finalMap ≫ f) ∧ SchemeGeometry.isEffectiveCartierIdeal (J.comap t.finalMap) ∧
      SchemeGeometry.hasSimpleNormalCrossings (SchemeGeometry.preimageVanishingIdeal t.finalMap J.support)

def isModelChartCover (Y : ImportedModel k K) {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of k)) (η : Spec (CommRingCat.of K) ⟶ X) :
    Prop := ∃ ι : ∀ b, Spec (CommRingCat.of (Y.chart2 b)) ⟶ X,
  (∀ b, IsOpenImmersion (ι b) ∧ ι b ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (Y.chart2 b))) ∧
    Spec.map (CommRingCat.ofHom (Y.chart2 b).val.toRingHom) ≫ ι b = η) ∧ (∀ x : X, ∃ b q, (ι b).base q = x) ∧
  ∀ b c (q : PrimeSpectrum (Y.chart2 b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
    (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.chart2 b) ∉ q.asIdeal

def ModelChartCoverRefinement : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : ImportedModel k K) (X : Scheme.{0})
  (f : X ⟶ Spec (CommRingCat.of k)) (η : Spec (CommRingCat.of K) ⟶ X) (t : SchemeGeometry.BlowupSequence2 X), isModelChartCover Y f η →
    Nonempty t.top → ∃ (Y' : ImportedModel k K) (η' : Spec (CommRingCat.of K) ⟶ t.top), isModelChartCover Y' (t.finalMap ≫ f) η' ∧
      η' ≫ t.finalMap = η ∧ ∀ b', ∃ b, Y.chart2 b ≤ Y'.chart2 b'

def isSmoothMonomialModel (Y₀ Y : ImportedModel k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d n : ℕ) : Prop := ∀ b,
  Algebra.Smooth k (Y.chart2 b) ∧ ∃ b₀, Y₀.chart2 b₀ ≤ Y.chart2 b ∧ ∀ q : PrimeSpectrum (Y.chart2 b), q.asIdeal.IsMaximal →
    ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin s), (∀ i, z i ∈ Y.localRing2 b q ∧ z i ≠ 0 ∧
        ∀ w ∈ Y.localRing2 b q, w * (∏ j ∈ Finset.univ.erase i, z j) / z i ∈ Y.localRing2 b q → w / z i ∈ Y.localRing2 b q) ∧
      (∀ w ∈ Y.localRing2 b q, ∃ c : Fin n → K, (∀ i, c i ∈ Y.localRing2 b q) ∧
        KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (z i)) ∧
      aeval Y₀.x (g l) ≠ 0 ∧ (∏ i, z i ^ a i) / (aeval Y₀.x (g l) / Y₀.x b₀ ^ d) ∈ Y.localRing2 b q ∧
        ∀ l', aeval Y₀.x (g l') / Y₀.x b₀ ^ d / ∏ i, z i ^ a i ∈ Y.localRing2 b q

def ExistsModelForHomogeneousFamily : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y₀ : ImportedModel k K) (n s d : ℕ)
  (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k), HasTrdeg2 k K n → (∀ l, (g l).IsHomogeneous d) →
    (∃ l, aeval Y₀.x (g l) ≠ 0) → ∃ Y, isSmoothMonomialModel Y₀ Y g d n

def CommonTwistedChartGenerators : Prop := ∀ (k K W : Type) [Field k] [Field K] [Algebra k K] [AddCommGroup W] [Module K W]
  (Y : ImportedModel k K) (M : ∀ b, Submodule (Y.chart2 b) W), (∀ b, (M b).FG) →
  (∀ b c, ∀ w ∈ M b, ∃ e : ℕ, (Y.x b / Y.x c) ^ e • w ∈ M c) → ∃ (R e : ℕ) (ν : Fin R → W),
    ∀ b, M b = Submodule.span (Y.chart2 b) (Set.range fun i => (Y.x b ^ e)⁻¹ • ν i)

def EventualHomogeneousSpanExpansion : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : ImportedModel k K) (s d e : ℕ)
  (g : Fin s → K) (w : K), (∀ b, w / Y.x b ^ (d + e) ∈ Submodule.span (Y.chart2 b) (Set.range fun l => g l / Y.x b ^ d)) →
    ∀ᶠ t : ℕ in atTop, ∀ b, ∃ A : Fin s → MvPolynomial (Fin (Y.M + 1)) k, (∀ l, (A l).IsHomogeneous (e + t)) ∧
      Y.x b ^ t * w = ∑ l, aeval Y.x (A l) * g l

def representsDerivations [Algebra k ℂ] {M : ℕ} (x : Fin (M + 1) → K) (C : Pair (M + 1) n)
    (ω : Fin C.P → Derivation k K K →ₗ[K] K) (ε : Fin C.P → K) : Prop := IsHomogeneousRelationLocus (k := k) x C.periodPoints2 ∧
  ∃ (σ : Fin C.R → Fin (M + 1) → MvPolynomial (Fin (M + 1)) k) (θ : Fin C.R → Fin C.P → MvPolynomial (Fin (M + 1)) k)
    (u : Fin C.P → MvPolynomial (Fin (M + 1)) k), (∀ i l, C.field i l = map (algebraMap k ℂ) (σ i l)) ∧
    (∀ i a, C.value i a = map (algebraMap k ℂ) (θ i a)) ∧ (∀ a, C.euler a = map (algebraMap k ℂ) (u a) ∧ ε a = aeval x (u a)) ∧
      ∀ D : Derivation k K K, ∃ c : Fin C.R → K, (∀ l, ∑ i, c i * aeval x (σ i l) = D (x l)) ∧
        ∀ a, ∑ i, c i * aeval x (θ i a) = ω a D

def derivationValueFrame {P : ℕ} (ω : Fin P → Derivation k K K →ₗ[K] K) (ε : Fin P → K) (D : Fin n → Derivation k K K) :
    Fin (n + 1) → Fin P → K := Fin.cons ε fun j a => ω a (D j)

def hasIntegralDerivationMinors (Y₀ Y : ImportedModel k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d n r : ℕ) {P : ℕ}
    (ω : Fin P → Derivation k K K →ₗ[K] K) (ε : Fin P → K) : Prop :=
  (∀ D : Fin n → Derivation k K K, LinearIndependent K D → ∃ α, columnMinor (derivationValueFrame ω ε D) α ≠ 0) ∧
  ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) → ∀ b, (∀ i, Y.x i / Y.x b ∈ O) → ∃ z : Fin n → K,
    (∀ i, z i ≠ 0 ∧ (OffBoundary2 g d Y₀.x O → O.valuation (z i) = 1)) ∧ ∀ α, ∃ c ∈ O, ∀ D : Fin n → Derivation k K K,
      columnMinor (derivationValueFrame ω ε D) α = c * Y.x b ^ r * ImportedLogarithmicSpecialAck.logJacobian4 D z

def PairExistenceFromMonomialModel : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (Y₀ Y : ImportedModel k K) (n s d : ℕ)
  (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k), HasTrdeg2 k K n → (∀ l, (g l).IsHomogeneous d) → isSmoothMonomialModel Y₀ Y g d n →
  ∃ (C : Pair (Y.M + 1) n) (ω : _) (ε : _), representsDerivations Y.x C ω ε ∧ hasIntegralDerivationMinors Y₀ Y g d n ((n + 1) * (C.k + 1)) ω ε ∧
    ∀ y ∈ C.openLocus, ∃ (a : Fin (Y₀.M + 1) → MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ) (c : K),
      (∀ i, (a i).IsHomogeneous e ∧ aeval Y.x (a i) = c * Y₀.x i) ∧ (fun i => aeval y (a i)) ≠ 0 ∧
        ∃ l, aeval (fun i => aeval y (a i)) (g l) ≠ 0

def IsDominatingMinorSystem {P : ℕ} (x : Fin N → K) (ω : Fin P → Derivation k K K →ₗ[K] K) (ε : Fin P → K) (ξ : Fin n → K)
    (D : Fin n → Derivation k K K) (l : Fin (n + 1) → Fin N → (Fin (n + 1) → Fin P) → k) (ζ : K) : Prop :=
  IsTranscendenceBasis k ξ ∧ (∀ i j, D j (ξ i) = if i = j then 1 else 0) ∧ ζ ≠ 0 ∧
    (∀ i, partner_orientation_spec (fun a α => algebraMap k K (l i a α)) x (derivationValueFrame ω ε D) = (Fin.cons 1 ξ : Fin (n + 1) → K) i * ζ) ∧
      ∀ a α, Dominates2 k (fun i => (Fin.cons 1 ξ : Fin (n + 1) → K) i * ζ) (x a * columnMinor (derivationValueFrame ω ε D) α)

def DominatingMinorsAndLogPluriforms : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y₀ Y : ImportedModel k K)
  (n s d r P : ℕ) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (ω : Fin P → Derivation k K K →ₗ[K] K) (ε : Fin P → K),
  HasTrdeg2 k K n → hasIntegralDerivationMinors Y₀ Y g d n r ω ε → ∃ (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K),
    IsDominatingMinorSystem Y.x ω ε ξ D l ζ ∧ ∀ (m j : ℕ) (w : K), j < m → w ≠ 0 → CoordinateDomination k Y.x ξ ((r + 1) * m) j w →
      IsLogGeneralType2 g d Y₀.x n

def RepresentsModelCoordinates [Algebra k ℂ] {M : ℕ} (x : Fin (M + 1) → K) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k)
    {C : Pair (M + 1) n} {Z : PeriodRepresentation n} (u : PeriodFrame C Z) : Prop := IsPrimitiveElementRepresentation ξ t Δ Z ∧
  ∀ i, ∃ S : Polynomial (MvPolynomial (Fin n) k), u.num i = complexifyPolynomial S ∧ evalPolynomialAtParams ξ t S = aeval ξ Δ * x i

def PeriodFrameAvoidingZeroLocus : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : ImportedModel k K)
  (C : Pair (Y.M + 1) n) (ω : _) (ε : _) (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K)
  (h : MvPolynomial (Fin (Y.M + 1)) k), representsDerivations Y.x C ω ε → IsDominatingMinorSystem Y.x ω ε ξ D l ζ → aeval Y.x h ≠ 0 →
    ∃ (t : K) (Δ : MvPolynomial (Fin n) k) (Z : PeriodRepresentation n) (u : PeriodFrame C Z), RepresentsModelCoordinates Y.x ξ t Δ u ∧
      ∀ p ∈ Z.periodPoints2, aeval (Z.ratio_const_of_sq_eq u.num 1 p) h ≠ 0

def GenericLowerLengthBoundOfSection : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : ImportedModel k K)
  (C : Pair (Y.M + 1) n) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : PeriodRepresentation n) (u : PeriodFrame C Z)
  (m j : ℕ) (w : K) (δ : ℝ), IsHomogeneousRelationLocus (k := k) Y.x C.periodPoints2 → RepresentsModelCoordinates Y.x ξ t Δ u → 0 < m → (j : ℝ) ≤ (1 + δ) * m →
    w ≠ 0 → CoordinateDomination k Y.x ξ (((n + 1) * (C.k + 1) + 1) * m) j w →
      ∃ h : MvPolynomial (Fin n) ℂ, h ≠ 0 ∧ ∀ p ∈ Z.periodPoints2, eval p.1 h ≠ 0 → C.LowerBoundCondition δ (Z.ratio_const_of_sq_eq u.num 1 p)

def QuantitativeMatrixDescent : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n M : ℕ) (x : Fin (M + 1) → K)
  (C : Pair (M + 1) n) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : PeriodRepresentation n) (u : PeriodFrame C Z)
  (E j r : ℕ) (S : Fin r → Polynomial (MvPolynomial (Fin n) ℂ)), RepresentsModelCoordinates x ξ t Δ u → LinearIndependent ℂ S →
  (∀ i, (S i).natDegree < Z.eqn.natDegree ∧ ∃ B : ℝ, ∀ p ∈ Z.periodPoints2,
    ‖evalAt4 (S i) p‖ ^ 2 * normSq2 (Z.ratio_const_of_sq_eq u.num 1 p) ^ E ≤ B * (1 + normSq2 p.1) ^ j) →
  ∃ w : Fin r → K, LinearIndependent k w ∧ ∀ a, CoordinateDomination k x ξ E j (w a)

def SectionExistenceFromTangentBounds : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : ImportedModel k K)
  (C : Pair (Y.M + 1) n) (ω : _) (ε : _) (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K)
  (h : MvPolynomial (Fin (Y.M + 1)) k), 0 < n → representsDerivations Y.x C ω ε → IsDominatingMinorSystem Y.x ω ε ξ D l ζ → aeval Y.x h ≠ 0 →
    (∀ y ∈ C.openLocus, aeval y h ≠ 0 → ∃ B, ∀ᶠ x in nhds y, C.hasTangentGrowthBound x B) →
      ∃ (m j : ℕ) (w : K), j < m ∧ w ≠ 0 ∧ CoordinateDomination k Y.x ξ (((n + 1) * (C.k + 1) + 1) * m) j w

end ArithmeticCore.Hyperbolic2.Log2
