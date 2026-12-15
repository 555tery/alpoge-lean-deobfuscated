/- Reading edition
Defines projective finiteness and valuative form criteria together with conditions
connecting scheme models, derivations, polynomial representations, valuation bounds and
analytic growth estimates.
-/

import P.Hyperbolicity.P.ProjectiveDiscChainSeparation
import P.Vojta.G.GeneralTypeDegeneracyStatements
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

noncomputable section

open MvPolynomial ArithmeticCore.V.SchemeSetting2 Filter CategoryTheory AlgebraicGeometry

namespace ArithmeticCore.Hyperbolic2

def HyperbolicFinite2 : Prop := ∀ (k : Type) [Field k] [NumberField k] [Algebra k ℂ] (N : ℕ)
  (G : Set (MvPolynomial (Fin N) k)), (∀ g ∈ G, ∃ e, g.IsHomogeneous e) →
  (∀ f : ℂ → Fin N → ℂ, Differentiable ℂ f → (∀ z, f z ≠ 0 ∧ ∀ g ∈ G, aeval (f z) g = 0) →
    ∀ z w i j, f z i * f w j = f z j * f w i) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F],
    {x : Projectivization F (Fin N → F) | ∀ g ∈ G, aeval x.rep g = 0}.Finite

def ValuativeFormsOfConstantCurves : Prop := ∀ (k : Type) [Field k] [Algebra k ℂ] (V : ImportedProjVariety k) (n : ℕ), 0 < n →
  HasTrdeg2 k V.functionField2 n → NoEntireCurve2 {y : ComplexVec (V.M + 1) | V.IsPoint2 y} →
    HasValuativeForms k V.functionField2 n

def ValuativeFormsOfChainSeparation : Prop := ∀ (k : Type) [Field k] [Algebra k ℂ] (V : ImportedProjVariety k) (n e : ℕ)
  (G : MvPolynomial (Fin (V.M + 1)) k), 0 < n → HasTrdeg2 k V.functionField2 n → G.IsHomogeneous e → G ∉ V.ideal →
    importedHyperbolicModulo {y : ComplexVec (V.M + 1) | V.IsPoint2 y} {y | aeval y G = 0} →
      HasValuativeForms k V.functionField2 n

def InfiniteProjectiveSubsetExtraction : Prop := ∀ (F : Type) [Field F] (M : ℕ) (P : Set (Projectivization F (Fin (M + 1) → F))), P.Infinite →
  ∃ (V : ImportedProjVariety F) (h : V.M = M) (n : ℕ) (Q : Set (Projectivization F (Fin (M + 1) → F))), 0 < n ∧
    HasTrdeg2 F V.functionField2 n ∧ Q ⊆ P ∧ ∀ (g : MvPolynomial (Fin (M + 1)) F) (e : ℕ), g.IsHomogeneous e →
      ((∀ x ∈ Q, aeval x.rep g = 0) ↔ rename (Fin.cast (congrArg (· + 1) h.symm)) g ∈ V.ideal) ∧
        ({x ∈ Q | aeval x.rep g = 0}.Infinite → ∀ x ∈ Q, aeval x.rep g = 0) ∧ Q.Infinite

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

def IsChartCover (Y : ImportedModel k K) {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  ∃ (ι : ∀ b, Spec (CommRingCat.of (Y.chart2 b)) ⟶ X) (η : Spec (CommRingCat.of K) ⟶ X),
    (∀ b, IsOpenImmersion (ι b) ∧ ι b ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (Y.chart2 b))) ∧
      Spec.map (CommRingCat.ofHom (Y.chart2 b).val.toRingHom) ≫ ι b = η) ∧
    (∀ x : X, ∃ b q, (ι b).base q = x) ∧
    ∀ b c (q : PrimeSpectrum (Y.chart2 b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
      (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.chart2 b) ∉ q.asIdeal

def ModelSchemeExistence : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : ImportedModel k K),
  ∃ (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of k)), IsChartCover Y f

def CommonDegreeIdealGenerators : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : ImportedModel k K)
  (J : ∀ b, Ideal (Y.chart2 b)), (∀ b c (a : Y.chart2 b), a ∈ J b → ∃ (e : ℕ) (a' : Y.chart2 c), a' ∈ J c ∧
    (a' : K) = a * (Y.x b / Y.x c) ^ e) → ∃ (R e : ℕ) (g : Fin R → K) (a : ∀ b, Fin R → Y.chart2 b),
      ∀ b, (∀ l, (a b l : K) = g l / Y.x b ^ e) ∧ J b = Ideal.span (Set.range (a b))

def ModelRealizationAfterModification : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : ImportedModel k K) (X X' : Scheme.{0})
  (f : X ⟶ Spec (CommRingCat.of k)) (π : X' ⟶ X) (J : X.IdealSheafData), IsChartCover Y f → SchemeGeometry.isBlowup π J →
    Nonempty X' → ∃ Y' : ImportedModel k K, IsChartCover Y' (π ≫ f)

def SmoothModelExists : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], Nonempty (ImportedModel k K) →
  ∃ Y : ImportedModel k K, ∀ b, Algebra.Smooth k (Y.chart2 b)

def IsHomogeneousRelationLocus [Algebra k ℂ] {N : ℕ} (x : Fin N → K) (S : Set (ComplexVec N)) : Prop := ∀ y, y ∈ S ↔ y ≠ 0 ∧
  ∀ (G : MvPolynomial (Fin N) k) (e : ℕ), G.IsHomogeneous e → aeval x G = 0 → aeval y G = 0

def ConeOfSmoothModel : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : ImportedModel k K),
  HasTrdeg2 k K n → (∀ b, Algebra.Smooth k (Y.chart2 b)) → ∃ C : Cone (Y.M + 1) n, IsHomogeneousRelationLocus (k := k) Y.x C.periodPoints2

def Birational2 : Prop := ∀ (k : Type) [Field k] [Algebra k ℂ] (V : ImportedProjVariety k) (Y : ImportedModel k V.functionField2)
  (S : Set (ComplexVec (Y.M + 1))) (G : MvPolynomial (Fin (V.M + 1)) k) (g : ℕ), IsHomogeneousRelationLocus (k := k) Y.x S →
  G.IsHomogeneous g → G ∉ V.ideal → IsPuncturedClosedCone {y : ComplexVec (V.M + 1) | V.IsPoint2 y} ∧
  ∃ (e e' : ℕ) (a : Fin (V.M + 1) → MvPolynomial (Fin (Y.M + 1)) k) (b : Fin (Y.M + 1) → MvPolynomial (Fin (V.M + 1)) k)
    (h : MvPolynomial (Fin (Y.M + 1)) k), 0 < e ∧ (∀ i, (b i).IsHomogeneous e) ∧ (∀ i, (a i).IsHomogeneous e') ∧
      aeval Y.x (h * aeval a G) ≠ 0 ∧ ∀ y ∈ S,
      (fun i => aeval y (a i)) ∈ insert 0 {y : ComplexVec (V.M + 1) | V.IsPoint2 y} ∧
        ∀ l, aeval (fun i => aeval y (a i)) (b l) = aeval y h * y l

variable (k) in
def Dominates2 {κ : Type} (g : κ → K) (f : K) : Prop :=
  ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) → ∃ j, O.valuation f ≤ O.valuation (g j)

variable (k) in
def CoordinateDomination {N : ℕ} (x : Fin N → K) (ξ : Fin n → K) (E j : ℕ) (s : K) : Prop :=
  ∀ b, Dominates2 k (fun i => (Fin.cons 1 ξ : Fin (n + 1) → K) i ^ j) (s * x b ^ E)

def derivationFrame {N : ℕ} (x : Fin N → K) (D : Fin n → Derivation k K K) : Fin (n + 1) → Fin N → K :=
  Fin.cons x fun j i => D j (x i)

def IsDominatingMinorSystem {N : ℕ} (x : Fin N → K) (ξ : Fin n → K) (D : Fin n → Derivation k K K)
    (l : Fin (n + 1) → Fin N → (Fin (n + 1) → Fin N) → k) (ζ : K) : Prop :=
  IsTranscendenceBasis k ξ ∧ (∀ i j, D j (ξ i) = if i = j then 1 else 0) ∧ ζ ≠ 0 ∧
    (∀ i, partner_orientation_spec (fun a α => algebraMap k K (l i a α)) x (derivationFrame x D) = (Fin.cons 1 ξ : Fin (n + 1) → K) i * ζ) ∧
      ∀ a α, Dominates2 k (fun i => (Fin.cons 1 ξ : Fin (n + 1) → K) i * ζ) (x a * columnMinor (derivationFrame x D) α)

def ExistsDominatingTranscendenceBasisRatios : Prop := ∀ (k K ι : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype ι] (n : ℕ)
  (z : ι → K) (a : ι), HasTrdeg2 k K n → z a ≠ 0 → IntermediateField.adjoin k (Set.range fun i => z i / z a) = ⊤ →
  ∃ ζ : Fin (n + 1) → K, (∀ i, ζ i ∈ Submodule.span k (Set.range z)) ∧ ζ 0 ≠ 0 ∧
    IsTranscendenceBasis k (fun i : Fin n => ζ i.succ / ζ 0) ∧ ∀ i, Dominates2 k ζ (z i)

def DominatingMinorSystemExistence : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (Y : ImportedModel k K),
  HasTrdeg2 k K n → ∃ (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K), IsDominatingMinorSystem Y.x ξ D l ζ

def ValuativeFormsOfLowDegreeSection : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ)
  (Y : ImportedModel k K) (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K), IsDominatingMinorSystem Y.x ξ D l ζ →
    ∀ (m j : ℕ) (s : K), j < m → s ≠ 0 → CoordinateDomination k Y.x ξ ((n + 2) * m) j s → HasValuativeForms k K n

def SectionExistenceAndDimensionBound : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (Y : ImportedModel k K)
  (ξ : Fin n → K), 0 < n → IsTranscendenceBasis k ξ → (∀ E, ∃ j s, s ≠ 0 ∧ CoordinateDomination k Y.x ξ E j s) ∧
    ∃ C : ℕ, ∀ (E j i r : ℕ) (s : Fin r → K), (∀ t, CoordinateDomination k Y.x ξ E j t → t = 0) → LinearIndependent k s →
      (∀ a, CoordinateDomination k Y.x ξ E (j + i) (s a)) → r ≤ C * i * (j + i + 1) ^ (n - 1)

def evalPolynomialAtParams (ξ : Fin n → K) (t : K) (S : Polynomial (MvPolynomial (Fin n) k)) : K :=
  S.eval₂ (aeval ξ : MvPolynomial (Fin n) k →ₐ[k] K).toRingHom t

def DominationIffBoundedMonicRelation : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n j : ℕ) (ξ : Fin n → K) (w : K),
  AlgebraicIndependent k ξ → (Dominates2 k (fun i => (Fin.cons 1 ξ : Fin (n + 1) → K) i ^ j) w ↔
    ∃ Q : Polynomial (MvPolynomial (Fin n) k), Q.Monic ∧ Irreducible Q ∧ evalPolynomialAtParams ξ w Q = 0 ∧
      ∀ r, (Q.coeff r).totalDegree ≤ j * (Q.natDegree - r))

def complexifyPolynomial [Algebra k ℂ] (S : Polynomial (MvPolynomial (Fin n) k)) : Polynomial (MvPolynomial (Fin n) ℂ) :=
  S.map (MvPolynomial.map (algebraMap k ℂ))

def IsPrimitiveElementRepresentation [Algebra k ℂ] (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : PeriodRepresentation n) : Prop :=
  Z.additional_joint_input_proof = map (algebraMap k ℂ) Δ ∧ (∃ P : Polynomial (MvPolynomial (Fin n) k), Z.eqn = complexifyPolynomial P ∧
    (∃ a b, a * P + b * P.derivative = Polynomial.C Δ) ∧ ∀ S, evalPolynomialAtParams ξ t S = 0 ↔ P ∣ S) ∧
      ∀ s : K, ∃ (S : Polynomial (MvPolynomial (Fin n) k)) (h : MvPolynomial (Fin n) k), h ≠ 0 ∧
        s * aeval ξ h = evalPolynomialAtParams ξ t S

def ExistsPeriodRepresentationWithDenominator : Prop := ∀ (k K ι : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] [Finite ι] (n : ℕ)
  (ξ : Fin n → K) (u : ι → K), Nonempty (ImportedModel k K) → IsTranscendenceBasis k ξ →
    ∃ (t : K) (Δ : MvPolynomial (Fin n) k) (Z : PeriodRepresentation n), IsPrimitiveElementRepresentation ξ t Δ Z ∧
      ∀ i, ∃ S : Polynomial (MvPolynomial (Fin n) k), evalPolynomialAtParams ξ t S = aeval ξ Δ * u i

def BranchDerivativeCompatibility : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (ξ : Fin n → K)
  (t : K) (Δ : MvPolynomial (Fin n) k) (Z : PeriodRepresentation n) (D : Derivation k K K) (j : Fin n) (s : K)
  (S S' : Polynomial (MvPolynomial (Fin n) k)), IsPrimitiveElementRepresentation ξ t Δ Z → (∀ i, D (ξ i) = if i = j then 1 else 0) →
    evalPolynomialAtParams ξ t S = aeval ξ Δ * s → evalPolynomialAtParams ξ t S' = aeval ξ Δ * D s → ∀ U τ, Z.IsLocalSection U τ → ∀ y ∈ U,
      fderiv ℂ (fun z => evalAt4 (complexifyPolynomial S) (z, τ z) / eval z Z.additional_joint_input_proof) y (restrictToVar j) =
        evalAt4 (complexifyPolynomial S') (y, τ y) / eval y Z.additional_joint_input_proof

def EvaluationBoundOfDomination : Prop := ∀ (k K κ : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] [Fintype κ] (n : ℕ)
  (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : PeriodRepresentation n) (F : Polynomial (MvPolynomial (Fin n) k))
  (G : κ → Polynomial (MvPolynomial (Fin n) k)), IsPrimitiveElementRepresentation ξ t Δ Z →
    Dominates2 k (fun j => evalPolynomialAtParams ξ t (G j)) (evalPolynomialAtParams ξ t F) →
      ∃ B : ℝ, ∀ p ∈ Z.periodPoints2, ‖evalAt4 (complexifyPolynomial F) p‖ ^ 2 ≤ B * normSq2 fun j => evalAt4 (complexifyPolynomial (G j)) p

def PrincipalOpenApproximation : Prop := ∀ (k A ι : Type) [Field k] [Algebra k ℂ] [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] [Finite ι] (h : A) (a : ι → A) (z : A →ₐ[k] ℂ), h ≠ 0 → ∀ ε > (0 : ℝ),
    ∃ z' : A →ₐ[k] ℂ, z' h ≠ 0 ∧ ∀ i, ‖z' (a i) - z (a i)‖ < ε

def DominationOfLinearCombinationBound : Prop := ∀ (k K κ ι : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] [Fintype κ]
  [Nonempty κ] [Fintype ι] (n : ℕ) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : PeriodRepresentation n) (c : ι → ℂ)
  (F : ι → Polynomial (MvPolynomial (Fin n) k)) (G : κ → Polynomial (MvPolynomial (Fin n) k)) (B : ℝ),
  IsPrimitiveElementRepresentation ξ t Δ Z → LinearIndependent k c → (∀ p ∈ Z.periodPoints2, ‖∑ a, c a * evalAt4 (complexifyPolynomial (F a)) p‖ ^ 2 ≤
    B * normSq2 fun j => evalAt4 (complexifyPolynomial (G j)) p) → ∀ a, Dominates2 k (fun j => evalPolynomialAtParams ξ t (G j)) (evalPolynomialAtParams ξ t (F a))

def RepresentsModelCoordinates [Algebra k ℂ] {M : ℕ} (x : Fin (M + 1) → K) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k)
    {C : Cone (M + 1) n} {Z : PeriodRepresentation n} (u : PeriodFrame C Z) : Prop := IsPrimitiveElementRepresentation ξ t Δ Z ∧ u.e = 1 ∧
  ∀ i, ∃ S : Polynomial (MvPolynomial (Fin n) k), u.num 0 i = complexifyPolynomial S ∧ evalPolynomialAtParams ξ t S = aeval ξ Δ * x i

def PeriodFrameAvoidingZeroLocus : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : ImportedModel k K)
  (C : Cone (Y.M + 1) n) (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K)
  (h : MvPolynomial (Fin (Y.M + 1)) k), IsHomogeneousRelationLocus (k := k) Y.x C.periodPoints2 → IsDominatingMinorSystem Y.x ξ D l ζ → aeval Y.x h ≠ 0 →
    ∃ (t : K) (Δ : MvPolynomial (Fin n) k) (Z : PeriodRepresentation n) (u : PeriodFrame C Z), RepresentsModelCoordinates Y.x ξ t Δ u ∧
      ∀ p ∈ Z.periodPoints2, aeval (u.trivialAbelianVariety p) h ≠ 0

def GenericLowerLengthBoundOfSection : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : ImportedModel k K)
  (C : Cone (Y.M + 1) n) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : PeriodRepresentation n) (u : PeriodFrame C Z)
  (m j : ℕ) (s : K) (δ : ℝ), IsHomogeneousRelationLocus (k := k) Y.x C.periodPoints2 → RepresentsModelCoordinates Y.x ξ t Δ u → 0 < m → (j : ℝ) ≤ (1 + δ) * m →
    s ≠ 0 → CoordinateDomination k Y.x ξ ((n + 2) * m) j s →
      ∃ h : MvPolynomial (Fin n) ℂ, h ≠ 0 ∧ ∀ p ∈ Z.periodPoints2, eval p.1 h ≠ 0 → C.LowerBoundCondition δ (u.trivialAbelianVariety p)

def QuantitativeMatrixDescent : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n M : ℕ) (x : Fin (M + 1) → K)
  (C : Cone (M + 1) n) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : PeriodRepresentation n) (u : PeriodFrame C Z)
  (E j r : ℕ) (S : Fin r → Polynomial (MvPolynomial (Fin n) ℂ)), RepresentsModelCoordinates x ξ t Δ u → LinearIndependent ℂ S →
  (∀ i, (S i).natDegree < Z.eqn.natDegree ∧ ∃ B : ℝ, ∀ p ∈ Z.periodPoints2,
    ‖evalAt4 (S i) p‖ ^ 2 * normSq2 (u.trivialAbelianVariety p) ^ E ≤ B * (1 + normSq2 p.1) ^ j) →
  ∃ s : Fin r → K, LinearIndependent k s ∧ ∀ a, CoordinateDomination k x ξ E j (s a)

def ValuativeFormsOfLocalDiscBounds : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : ImportedModel k K)
  (C : Cone (Y.M + 1) n) (h : MvPolynomial (Fin (Y.M + 1)) k), 0 < n → HasTrdeg2 k K n → IsHomogeneousRelationLocus (k := k) Y.x C.periodPoints2 →
    aeval Y.x h ≠ 0 → (∀ y ∈ C.periodPoints2, aeval y h ≠ 0 → ∃ D, ∀ᶠ x in nhds y, C.hasTangentGrowthBound x D) →
      HasValuativeForms k K n

end ArithmeticCore.Hyperbolic2
