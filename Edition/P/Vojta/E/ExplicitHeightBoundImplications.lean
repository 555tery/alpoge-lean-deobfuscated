/- Reading edition
Defines quantitative statements and their logical dependencies for tangent systems,
exceptional relations, homogeneous polynomial maps, period representations and
specialization heights.
-/

module
public import P.Vojta.E.EffectiveFieldReductionStatements
public import P.Vojta.B.BlockHeightBoundAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V.Vojta.Field ArithmeticCore.V.CenteredGaussianCombinations ArithmeticCore.V.importedCharts
open Fintype (card)
variable (G : ℕ → ℕ)

def TwoVarietyStatement : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) + card κ ≤ g →
    (∀ i, Bounded2 g (ρ i)) → (∀ k, Bounded2 g (p k) ∧ Bounded2 g (q k)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (u : κ → F) (v' : σ → κ → F),
      IsTangentData ρ x v → (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k = ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      Exceptional2 (G g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → κ) (b : FinitePlace F → σ → κ),
        (∀ w, tangentLogMinor u v' (a w) ≠ 0) → (∀ w, tangentLogMinor u v' (b w) ≠ 0) →
        placeLogSum (tangentLogMinor u v') (fun I s => u (I s)) a b ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) +
          G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def SystemReduction : Prop := ∀ (S : System) (lead : S.B → S.σ), S.IsCompatibleLead lead →
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.satisfiesStageHypotheses x v →
    S.isNormalized lead x → ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.frameLogJacobian lead x v (a w) ≠ 0) ∧ (∀ w, S.frameLogJacobian lead x v (b w) ≠ 0) ∧
      logHeight (S.restrictedTuple v) ≤ placeLogSum (S.frameLogJacobian lead x v) (S.frameRatio2 lead x) a b +
        ∑ s, HeightFunctions.blockLogHeight S.β x (S.β (.inl s)) + G (card (S.σ ⊕ S.ν)) * finrank ℚ F

def ExceptionalOfGridBoundaryExceptional : Prop := ∀ (S : System) (lead : S.B → S.σ) (g : ℕ), S.IsCompatibleLead lead → card S.σ ≤ g →
  ∀ (F : Type) [Field F] (x : S.σ ⊕ S.ν → F), S.isNormalized lead x →
    (Exceptional2 g fun t : S.GridBoundary lead => x (.inl t)) → S.Exceptional2 (G g) x

def NormalizedSystemHeightBound : Prop := ∀ (S : System) (lead : S.B → S.σ) (n : ℕ), S.IsCompatibleLead lead → card (S.σ ⊕ S.ν) ≤ n →
  (∀ i, HeightFunctions.Small2 S.β n (S.ρ i)) → S.SystemHeightBound lead (1 / (n + 1)) (G n) fun d => G (n + d)

def UniformBoundsOfCompatibleLeads : Prop := ∀ (S : System) (ε : ℝ) (e : ℕ) (C : ℕ → ℝ), 0 < ε → 1 ≤ e → (∀ d, 0 ≤ C d) →
  (∀ lead, S.IsCompatibleLead lead → S.SystemHeightBound lead ε e C) → S.UniformCoordinateBounds ε e C

def polynomialFamilyBounds : Prop := ∀ (g m : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι ℤ),
  card ι + card κ + m ≤ g → (∀ k, (f k).IsHomogeneous m ∧ Bounded2 g (f k)) →
  (∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) →
    ∃ (M R : ℕ) (a : ι → κ → MvPolynomial ι ℤ), 0 < R ∧ R ≤ G g ∧
      ∀ i, (∀ k, (a i k).IsHomogeneous M ∧ Bounded2 (G g) (a i k)) ∧ ∑ k, a i k * f k = C (R : ℤ) * X i ^ (M + m)

def PolynomialSystemEstimate : Prop := ∀ (g m : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι ℤ),
  card ι + card κ + m ≤ g → (∀ k, (f k).IsHomogeneous m ∧ Bounded2 g (f k)) →
  (∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) →
    ∀ (F : Type) [Field F] [NumberField F] (x : ι → F),
      m * logHeight x ≤ logHeight (fun k => aeval x (f k)) + G g * finrank ℚ F

def IsAdmissiblePair2 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) : Prop := ∀ i j, P.shiftDerivation j (P.x (T i)) = if i = j then 1 else 0

def SpecialisedFrameBound : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
  (u : B → Fin P.n → P.K), PairBounded2 g P T → IsAdmissiblePair2 P T → card B ≤ g → (∀ β i, QuotOfSize2 g P.x (u β i)) →
  (∀ β, P.logJacobian2 (u β) ≠ 0) → ∃ 𝒢 : Finset P.K, IsAdmissible8 (G g) (P.x ∘ T) 𝒢 ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 P.K F), (∀ f ∈ 𝒢, f ∈ z.A) →
      (Exceptional2 (G g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
        placeLogSum (fun β => z.val (P.logJacobian2 (u β))) (fun β i => z.val (u β i)) a b ≤
          (1 / (g + 1) : ℝ) * logHeight (fun i => z.val (P.x i)) + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def PeriodChartSpecializationBound : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
  (𝒞 : importedCharts.PeriodRepresentation P m k f), f ≠ 0 → PairBounded2 g P T → IsAdmissiblePair2 P T → PeriodRepresentationSized g 𝒞 →
  ∃ (n R : ℕ) (u : Fin n → Fin P.n → P.K) (𝒢 : Finset P.K), n + R ≤ G g ∧ IsAdmissible8 (G g) (P.x ∘ T) 𝒢 ∧ (∀ i, f i ∈ 𝒢) ∧
    0 < R ∧ (∀ a i, QuotOfSize2 g P.x (u a i)) ∧ (∀ a, P.logJacobian2 (u a) ≠ 0) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 P.K F), (∀ y ∈ 𝒢, y ∈ z.A) →
      (fun i => z.val (f i)) ≠ 0 ∧ (∀ a, z.val (P.logJacobian2 (u a)) ≠ 0) ∧ (∀ a i, z.val (u a i) ≠ 0) ∧
      (∃ j, aeval (fun b => z.val (P.x b)) (P.g j) ≠ 0) ∧
      ∃ (infiniteIdx : Fin m → InfinitePlace F → Fin n) (finiteIdx : Fin m → FinitePlace F → Fin n),
        LocalChartBounds k R (fun i => z.val (f i)) (fun b => z.val (P.x b)) (fun a => z.val (P.logJacobian2 (u a)))
          (fun a i => z.val (u a i)) (IsBadFinitePlace P fun b => z.val (P.x b)) infiniteIdx finiteIdx

def SpecialisedPolynomialHeightBound : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : importedCharts.PeriodRepresentation P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), IsAdmissiblePair2 P T → PairBounded2 g P T → PeriodRepresentationSized g 𝒞 →
    (∀ i, Bounded2 g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises2 P.x y → Exceptional2 (G g) (y ∘ T) ∨
      logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.truncCount2 y + (k + 1 / (g + 1) : ℝ) *
        (logHeight y / finrank ℚ F) + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def TangentBoundOfLocalEstimates : Prop := SmallHeight.PlaceLogJacobianBound → ∀ G G', Lift G G' → QuotientHeightBound G → TangentUniquenessAndQuotientBounds G → TangentExceptionalBound G →
  TangentMinorHeightBound G' (growthValue G')
def QuotientJacobianOfTangentBound : Prop := ∀ G G', Lift G G' → QuotientHeightBound G → TangentMinorHeightBound G (growthValue G) → TwoVarietyStatement G'
def FrameHeightBoundOfLift : Prop := ∀ G G', Lift G G' → SystemReduction G'
def SystemExceptionOfBoundaryException : Prop := ∀ G G', Lift G G' → ExceptionalOfGridBoundaryExceptional G'
def SystemHeightOfFrameBounds : Prop := IsCenteredGaussian → ∀ G G', Lift G G' → TwoVarietyStatement G → SystemReduction G →
  ExceptionalOfGridBoundaryExceptional G → NormalizedSystemHeightBound G'
def EliminationOfSystemHeight : Prop := UniformBoundsOfCompatibleLeads → ∀ G G', Lift G G' → NormalizedSystemHeightBound G → HeightFunctions.EliminationBound G' (growthValue G')
def TupleHeightOfQuotientJacobian : Prop := ∀ G G', Lift G G' → TwoVarietyStatement G → TupleHeightConductorBound G' (growthValue G')
def PrimitiveSumOfTupleHeight : Prop := ∀ G G', Lift G G' → TupleHeightConductorBound G (growthValue G) → AbcRadicalBound G' G'
def HomogeneousRelationsOfBoxEstimates : Prop := ∀ G G', Lift G G' → Size2.BoxEstimates G → polynomialFamilyBounds G'
def MapHeightOfHomogeneousRelations : Prop := ∀ G G', Lift G G' → polynomialFamilyBounds G → PolynomialSystemEstimate G'
def HomogeneousBoundOfElimination : Prop := ∀ G G', Lift G G' → PolynomialSystemEstimate G → HeightFunctions.EliminationBound G (growthValue G) →
  HomogeneousHypersurfaceHeightBound G' (growthValue G')
def SpecializedJacobianOfTangentBound : Prop := ∀ G G', Lift G G' → Size2.BoxEstimates G → finiteSetHeightStatement G → TangentMinorHeightBound G (growthValue G) →
  SpecialisedFrameBound G'
def PeriodChartBoundOfBoxEstimates : Prop := ∀ G G', Lift G G' → Size2.BoxEstimates G → PeriodChartSpecializationBound G'
def DualPeriodHeightOfChartBounds : Prop := HeightBoundFromLocalEstimates → TruncatedCountProperties → ∀ G G', Lift G G' → Size2.BoxEstimates G → finiteFamilyBounds G →
  PeriodChartSpecializationBound G → SpecialisedFrameBound G → SpecialisedPolynomialHeightBound G'
def PeriodHeightOfDualBasisBound : Prop := DualDerivationsExist → LogJacobianBounds.DerivationBasisExtensionality → ∀ G, SpecialisedPolynomialHeightBound G → PeriodHeightTruncatedCountBound G (growthValue G)

end ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs
