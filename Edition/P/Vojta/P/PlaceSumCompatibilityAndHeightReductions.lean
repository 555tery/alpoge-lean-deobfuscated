/- Reading edition
Formulates tower lifts, comparisons of logarithmic determinant sums, and reductions
connecting rational row estimates and cutoff bounds to tangent, tuple, and period height
inequalities.
-/

module
public import P.Vojta.P.PreliminaryHeightHypothesisStatements
public import P.Vojta.E.ExplicitHeightBoundImplications

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.Compatibility
open StatementData NumberField Height MvPolynomial Module Matrix ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs ArithmeticCore.V.AbcCriteria.Compatibility
open ArithmeticCore.V.Main7.HeightTransfer2 ArithmeticCore.V.Main7.SubstMap
open Fintype (card)
variable (G : ℕ → ℕ)

def MinpolyCoefficientHeightBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (k : ℕ),
  ht ((minpoly ℚ x).coeff k) ≤ finrank ℚ F * (ht x + 1)

def SimpleRootTowerLift : Prop := ∀ (X : GaussianRayAgreement) (g : ℕ) (μ F : Type) [Fintype μ] [Field F] [CharZero F] (x : μ → F)
  (f : μ → MvPolynomial (X.ι ⊕ Unit) ℤ), X.Size2 g → (∀ l, Bounded2 g (f l)) →
  (∀ l, aeval (Sum.elim (fun k => (X.z.val (X.w k) : F)) fun _ => x l) (f l) = 0 ∧
    aeval (Sum.elim (fun k => (X.z.val (X.w k) : F)) fun _ => x l) (pderiv (.inr ()) (f l)) ≠ 0) → card μ ≤ g →
    ∃ (K₁ : Type) (_ : Field K₁) (_ : CharZero K₁) (_ : Algebra X.K K₁) (𝒯 : TowerConstants2 X.K K₁ X.s) (x' : μ → K₁)
      (z : RationalPoint2 K₁ F), TowerMatchesFrame X 𝒯 ∧ (∀ a y, 𝒯.D a (algebraMap X.K K₁ y) = algebraMap X.K K₁ (X.D a y)) ∧
      (∀ l, AlgOfSize2 (G g) (algebraMap X.K K₁ ∘ X.y) (x' l) ∧ z.val (x' l) = x l) ∧
      (∀ y ∈ X.z.A, algebraMap X.K K₁ y ∈ z.A ∧ z.val (algebraMap X.K K₁ y) = X.z.val y) ∧
      ∀ e ≥ g, Exceptional2 (G e) (X.z.val ∘ X.y) ∨ ContainsAlgebraicElementsOfSize e (algebraMap X.K K₁ ∘ X.y) z

def TowerPlaceSumComparison : Prop := ∀ (X : GaussianRayAgreement) (g : ℕ) (K₁ : Type) [Field K₁] [CharZero K₁] [Algebra X.K K₁]
  (𝒯 : TowerConstants2 X.K K₁ X.s) (K₀ μ : Type) [Field K₀] [CharZero K₀] [Fintype μ] (ι : K₀ →+* K₁) (x : μ → K₀) (n : ℕ)
  (shiftDerivation : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (B : Type) [Fintype B] (u : B → Fin n → K₀), X.Size2 g → TowerMatchesFrame X 𝒯 →
  gen x = ⊤ → n + card μ + card B ≤ g → (∀ l, AlgOfSize2 g (algebraMap X.K K₁ ∘ X.y) (ι (x l))) →
  (∀ β i, AlgOfSize2 g (algebraMap X.K K₁ ∘ X.y) (ι (u β i))) →
  (∀ β, logJacobianDet shiftDerivation (u β) ≠ 0 ∧ AlgOfSize2 g (algebraMap X.K K₁ ∘ X.y) (ι (logJacobianDet shiftDerivation (u β)))) →
    ∃ (n' : ℕ) (B' : Type) (_ : Fintype B') (t : Fin n' → μ) (u' : B' → Fin n' → K₁)
      (A : B' → Matrix (Fin n') (Fin n') K₁), n' ≤ card μ ∧ LinearIndependent K₁ (fun k a => 𝒯.D a (ι (x (t k)))) ∧
      (∀ β, (A β).det ≠ 0 ∧ ∀ k, u' β k ≠ 0 ∧ AlgOfSize2 g (algebraMap X.K K₁ ∘ X.y) (u' β k) ∧
        (∀ l, AlgOfSize2 (G g) (algebraMap X.K K₁ ∘ X.y) (A β l k)) ∧
        ∀ a, 𝒯.D a (u' β k) / u' β k = ∑ l, 𝒯.D a (ι (x (t l))) * A β l k) ∧
      ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 K₁ F), ContainsAlgebraicElementsOfSize (G g) (algebraMap X.K K₁ ∘ X.y) z → ∀ a b,
        ∃ a' b', placeLogSum (fun β => z.val (ι (logJacobianDet shiftDerivation (u β)))) (fun β k => z.val (ι (u β k))) a b ≤
          placeLogSum (fun β => z.val (A β).det) (fun β k => z.val (u' β k)) a' b' +
            finrank ℚ F * (G g * (1 + ∑ k, ht (z.val (algebraMap X.K K₁ (X.c k)))))

def RationalRowTransformBound : Prop := ∀ (X : GaussianRayAgreement) (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) (J : ℝ), X.StronglyAdmissible G g J →
  IsAdmissible8 g X.y Φ → (∀ f ∈ Φ, f ≠ 0) → ∃ e : Matrix (Fin X.s) (Fin X.s) ℚ, e.det ≠ 0 ∧
    RationalRowValuationBounds E (mass2 E + J / (g + 1)) (fun f : Φ => X.z.val f) fun (f : Φ) a => (e *ᵥ X.row X.D f) a

def KernelSeriesPlaceSumBound : Prop := ∀ (n N : ℕ) (F B Φ : Type) [Field F] [NumberField F] [Fintype B] [Fintype Φ]
  (j : B → F) (u : B → Fin n → F) (ℓ : B → Matrix (Fin n) (Fin n) F) (c : F) (f : Φ → ℚ) (m : Φ → Fin n → ℚ)
  (E : Finset Nat.Primes) (Λ : ℝ), 0 < N → c ≠ 0 →
    (∀ β, j β ≠ 0 ∧ (∀ k, u β k ≠ 0) ∧ c * j β = (ℓ β).det) → (∀ φ, f φ ≠ 0) →
    (∀ q : Nat.Primes, (q : ℕ) ∣ N → q ∈ E) → RationalRowValuationBounds E Λ f m →
    (∀ β k, LocalCoefficientRepresentationBounds N (u β k) (fun a => ℓ β a k) (fun φ => (f φ : F)) fun φ a => (m φ a : F)) →
    ∀ a b, placeLogSum j u a b ≤ Real.log |(discr F : ℝ)| + finrank ℚ F * (n * Λ + G (n + N + card Φ))

def CutoffBound : Prop := ∀ (X : GaussianRayAgreement) (g : ℕ) (J : ℝ) (K₁ : Type) [Field K₁] [CharZero K₁] [Algebra X.K K₁]
  (𝒯 : TowerConstants2 X.K K₁ X.s) (K₀ μ : Type) [Field K₀] [CharZero K₀] [Fintype μ] (ι : K₀ →+* K₁) (x : μ → K₀) (n : ℕ)
  (shiftDerivation : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (B : Type) [Fintype B] (u : B → Fin n → K₀), X.StronglyAdmissible G g J →
  TowerMatchesFrame X 𝒯 → (∀ a y, 𝒯.D a (algebraMap X.K K₁ y) = algebraMap X.K K₁ (X.D a y)) → gen x = ⊤ →
  n + card μ + card B ≤ g → (∀ l, AlgOfSize2 g (algebraMap X.K K₁ ∘ X.y) (ι (x l))) →
  (∀ β i, AlgOfSize2 g (algebraMap X.K K₁ ∘ X.y) (ι (u β i))) →
  (∀ β, logJacobianDet shiftDerivation (u β) ≠ 0 ∧ AlgOfSize2 g (algebraMap X.K K₁ ∘ X.y) (ι (logJacobianDet shiftDerivation (u β)))) →
  ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 K₁ F), ContainsAlgebraicElementsOfSize (G g) (algebraMap X.K K₁ ∘ X.y) z →
    (∀ y ∈ X.z.A, z.val (algebraMap X.K K₁ y) = X.z.val y) → ∀ a b,
      placeLogSum (fun β => z.val (ι (logJacobianDet shiftDerivation (u β)))) (fun β k => z.val (ι (u β k))) a b ≤
        Real.log |(discr F : ℝ)| + finrank ℚ F * (J / (g + 1))

def RationalTangentPlaceSumBound : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) + card κ ≤ g →
    (∀ i, Bounded2 g (ρ i)) → (∀ k, Bounded2 g (p k) ∧ Bounded2 g (q k)) →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
    ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (u : κ → F) (v' : σ → κ → F),
      IsTangentData ρ x v → (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k = ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      Exceptional2 (G g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → κ) (b : FinitePlace F → σ → κ),
        (∀ w, tangentLogMinor u v' (a w) ≠ 0) → (∀ w, tangentLogMinor u v' (b w) ≠ 0) →
        placeLogSum (tangentLogMinor u v') (fun I s => u (I s)) a b ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) +
          Real.log |(discr F : ℝ)| + G g

def AdmissiblePairPlaceSumBound : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
  (u : B → Fin P.n → P.K), PairBounded2 g P T → IsAdmissiblePair2 P T → card B ≤ g → (∀ β i, QuotOfSize2 g P.x (u β i)) →
  (∀ β, P.logJacobian2 (u β) ≠ 0) → ∃ 𝒢 : Finset P.K, IsAdmissible8 (G g) (P.x ∘ T) 𝒢 ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 P.K F), finrank ℚ F ≤ g → (∀ f ∈ 𝒢, f ∈ z.A) →
      (Exceptional2 (G g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
        placeLogSum (fun β => z.val (P.logJacobian2 (u β))) (fun β i => z.val (u β i)) a b ≤
          (1 / (g + 1) : ℝ) * logHeight (fun i => z.val (P.x i)) + Real.log |(discr F : ℝ)| + G g

def AdmissiblePeriodHeightBound : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : importedCharts.PeriodRepresentation P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), IsAdmissiblePair2 P T → PairBounded2 g P T → PeriodRepresentationSized g 𝒞 →
    (∀ i, Bounded2 g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g → ∀ y : Fin (P.M + 1) → F, Specialises2 P.x y →
      Exceptional2 (G g) (y ∘ T) ∨ logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤
        m * (P.truncCount2 y + Real.log |(discr F : ℝ)| / finrank ℚ F) +
          (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + G g

def SimpleRootTowerLiftReduction : Prop := DualDerivationsExist → LogJacobianBounds.DerivationBasisExtensionality → RegularSystemExtension → ∀ G G', Lift G G' → Size2.BoxEstimates G →
  AlgebraicRootSizeBound G → SimpleRootTowerLift G'
def TowerPlaceSumComparisonReduction : Prop := DualDerivationsExist → LogJacobianBounds.DerivationBasisExtensionality → SmallHeight.numberFieldTransferStatement → ∀ G G', Lift G G' →
  Size2.BoxEstimates G → QuotientHeightBound G → ChartLiftStatement G → TowerPlaceSumComparison G'
def RationalRowTransformReduction : Prop := AdmissibleSpecializationTransfer → LogJacobianBounds.DerivationBasisExtensionality → AbcCriteria.stages2.ProductFormulaProperties → stages2.ExistsRepresentingFamily →
  ∀ G G₁ H G', TwoStageLift G G₁ H G' → Size2.BoxEstimates G → PlaceResidueProperties G → (CoordinateRowTransformBound G fun _ => True) → RationalExtensionExistence G₁ H →
    RationalRowTransformBound G'
def KernelSeriesPlaceSumReduction : Prop := FinitePlaceRamificationDiscriminantBounds → NonarchimedeanDetRankOneUpdateBound → ∀ G G', Lift G G' → KernelSeriesPlaceSumBound G'
def CutoffBoundOfGrowth : Prop := AdmissibleSpecializationTransfer → ∀ G G', Lift G G' → Size2.BoxEstimates G → PlaceResidueProperties G → TowerPlaceSumComparison G →
  UniformKernelSeriesExpansion G → RationalRowTransformBound G → KernelSeriesPlaceSumBound G → CutoffBound G'
def TangentExceptionalnessOfCutoff : Prop := AdmissibleSpecializationTransfer → ExistsUniversallyAdmissibleSpecialization → MinpolyCoefficientHeightBound → CharZeroFieldReduction → ∀ G G₁ H G', TwoStageLift G G₁ H G' →
  Size2.BoxEstimates G → TangentUniquenessAndQuotientBounds G → SimpleRootTowerLift G → CutoffBound G → RationalExtensionExistence G₁ H → ExceptionalOfLargePlaceLogJacobianSum G'
def TangentSumOfExceptionalness : Prop := SmallHeight.PlaceLogJacobianBound → ∀ G G', Lift G G' → QuotientHeightBound G → TangentUniquenessAndQuotientBounds G → ExceptionalOfLargePlaceLogJacobianSum G →
  DegreeBoundStatement G' G'
def RationalTangentSumOfTangentSum : Prop := ∀ G G', Lift G G' → QuotientHeightBound G → DegreeBoundStatement G G → RationalTangentPlaceSumBound G'
def TupleHeightOfRationalTangentSum : Prop := ∀ G G', Lift G G' → RationalTangentPlaceSumBound G → EffectiveHeightBound G' G'
def PairPlaceSumOfTangentSum : Prop := ∀ G G', Lift G G' → Size2.BoxEstimates G → finiteSetHeightStatement G → DegreeBoundStatement G G →
  AdmissiblePairPlaceSumBound G'
def PeriodHeightOfPairPlaceSum : Prop := importedCharts.HeightBoundFromLocalEstimates → importedCharts.TruncatedCountProperties → ∀ G G', Lift G G' → Size2.BoxEstimates G →
  finiteFamilyBounds G → PeriodChartSpecializationBound G → AdmissiblePairPlaceSumBound G → AdmissiblePeriodHeightBound G'
def PeriodHeightOfAdmissibleCase : Prop := DualDerivationsExist → LogJacobianBounds.DerivationBasisExtensionality → ∀ G, AdmissiblePeriodHeightBound G → chartBoundsStatement G G

end ArithmeticCore.V.Main7.Compatibility
