/- Reading edition
Defines non-unit place log-norms, logarithmic derivative frames, sharp and uniform pair
local-sum inequalities, and the transfer propositions connecting pair-level bounds to
atlas inequalities.
-/

module
public import P.Arithmetic.A.AtlasHeightInequalities
public import P.Arithmetic.L.LocalAndAffineFrameStatements
public import P.Vojta.L.LogJacobianSpecializationFramework

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2
open StatementData NumberField Height Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.HeightTransfer2 ArithmeticCore.V.SchemeSetting2 Variety2

def ProductFormulaProperties : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ (w : IndexSet F) (x y : F), w.norm (x * y) = w.norm x * w.norm y ∧ w.norm x⁻¹ = (w.norm x)⁻¹ ∧ 0 ≤ w.norm x ∧
    (w.norm x = 0 ↔ x = 0) ∧ w.norm (x + y) ≤ w.bound 2 * max (w.norm x) (w.norm y)) ∧
  (∀ (w : IndexSet F) (N N' : ℕ+), 1 ≤ w.bound N ∧ w.bound (N * N') = w.bound N * w.bound N' ∧ 0 ≤ w.logNorm2 ∧
    (w.bound N ≠ 1 → w.logNorm2 ≤ Real.log (w.bound N))) ∧
  (∀ x : F, x ≠ 0 → {w : IndexSet F | w.norm x ≠ 1}.Finite ∧ ∑ᶠ w : IndexSet F, Real.log (w.norm x) = 0) ∧
  (∀ N : ℕ+, ∑ᶠ w : IndexSet F, Real.log (w.bound N) = 2 * finrank ℚ F * Real.log (N : ℕ)) ∧
  ∀ (ι : Type) [Fintype ι] (x : ι → F), x ≠ 0 → logHeight x = ∑ᶠ w : IndexSet F, Real.log (⨆ i, w.norm (x i))

open Classical in
def nonUnitLogNorm {F ι : Type} [Field F] [NumberField F] (w : IndexSet F) (u : ι → F) : ℝ :=
  if ∃ i, w.norm (u i) ≠ 1 then w.logNorm2 else 0

def HasLogDerivFrame {K ι : Type} [Field K] [CharZero K] {n : ℕ} (g : ℕ) (τ : Fin n → K) (shiftDerivation : Fin n → Derivation ℚ K K)
    (t : ι → K) (b : K) : Prop := ∀ O : ValuationSubring K, ContainsCoords O t →
  ∃ u : Fin n → K, (∀ i, AlgOfSize2 g τ (u i)) ∧ 1 ≤ O.valuation (b * (Matrix.of fun i j => shiftDerivation j (u i) / u i).det)

def PairLocalSumInequality (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)),
  PairBounded2 g P T → ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 P T → ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 P.K F),
    ContainsAlgebraicElementsOfSize (e g (finrank ℚ F)) (P.x ∘ T) z → Exceptional2 (e g (finrank ℚ F)) (z.val ∘ P.x ∘ T) ∨
    ∀ ℓ : IndexSet F → ℝ, ℓ.support.Finite → (∀ w : IndexSet F, ∃ u : Fin P.n → P.K, (∀ i, AlgOfSize2 g (P.x ∘ T) (u i)) ∧
      P.logJacobian2 u ≠ 0 ∧ ℓ w ≤ Real.log (w.norm (z.val (P.logJacobian2 u))) - nonUnitLogNorm w (z.val ∘ u) +
        Real.log (w.bound (factorialPNat g))) →
      ∑ᶠ w, ℓ w ≤ 1 / (g + 1) * logHeight (z.val ∘ P.x) + err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

variable (G : ℕ → ℕ)

def SharpPairInequality : Prop := PairLocalSumInequality (growthValue G) fun g d L => L + G (g + d)
def UniformPairInequality : Prop := PairLocalSumInequality (fun g _ => G g) fun g d L => G (g + d) * (1 + L)

def ValuationToNormLowerBound : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (α β : Type) [Fintype α] [Fintype β] (a : α → E.K) (b : β → E.K),
  E.StructuralData g a → E.StructuralData g b → (∀ O : ValuationSubring E.K, ContainsCoords O a → ∃ j, 1 ≤ O.valuation (b j)) →
  ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 E.K F) (w : IndexSet F), ContainsAlgebraicElementsOfSize (G g) E.y z →
    (∀ i, w.norm (z.val (a i)) ≤ w.bound (factorialPNat g)) → ∃ j, 1 ≤ w.bound (factorialPNat (G g)) * w.norm (z.val (b j))

def LogJacobianWitnessTransfer : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (s : ℕ) (t : Fin s → P.K) (b : P.K),
  PairBounded2 g P T → ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 P T → s ≤ g → (∀ j, AlgOfSize2 g (P.x ∘ T) (t j)) → AlgOfSize2 g (P.x ∘ T) b →
  HasLogDerivFrame g (P.x ∘ T) P.shiftDerivation t b → ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 P.K F) (w : IndexSet F),
    ContainsAlgebraicElementsOfSize (G g) (P.x ∘ T) z → (∀ j, w.norm (z.val (t j)) ≤ w.bound (factorialPNat g)) →
      ∃ u : Fin P.n → P.K, (∀ i, AlgOfSize2 g (P.x ∘ T) (u i)) ∧ P.logJacobian2 u ≠ 0 ∧ -Real.log (w.norm (z.val b)) ≤
        Real.log (w.norm (z.val (P.logJacobian2 u))) + Real.log (w.bound (factorialPNat (G g)))

def PlaceTruncatedLogJacobianBound : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (s : ℕ) (t : Fin s → P.K) (b : P.K),
  PairBounded2 g P T → ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 P T → s ≤ g → (∀ j, AlgOfSize2 g (P.x ∘ T) (t j)) → AlgOfSize2 g (P.x ∘ T) b →
  (∀ O : ValuationSubring P.K, ContainsCoords O t → ∃ I : Fin P.n → Fin s, 1 ≤ O.valuation (b * jacobianDet4 P.shiftDerivation (t ∘ I))) →
  ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 P.K F) (w : IndexSet F),
    ContainsAlgebraicElementsOfSize (G g) (P.x ∘ T) z → (∀ j, w.norm (z.val (t j)) ≤ w.bound (factorialPNat g)) →
      ∃ u : Fin P.n → P.K, (∀ i, AlgOfSize2 (G g) (P.x ∘ T) (u i)) ∧ P.logJacobian2 u ≠ 0 ∧ -Real.log (w.norm (z.val b)) ≤
        Real.log (w.norm (z.val (P.logJacobian2 u))) - nonUnitLogNorm w (z.val ∘ u) + Real.log (w.bound (factorialPNat (G g)))

def ParameterHeightFromSections : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (q s m : ℕ) (t : Fin q → Fin s → P.K)
  (a : Fin q → P.K) (σ : Fin (P.n + 1) → P.K), PairBounded2 g P T → s ≤ g → 0 < m → m ≤ g →
  (∀ i j, AlgOfSize2 g (P.x ∘ T) (t i j)) → (∀ i, a i ≠ 0 ∧ AlgOfSize2 g (P.x ∘ T) (a i)) →
  (∀ l, AlgOfSize2 g (P.x ∘ T) (σ l)) → σ 0 ≠ 0 → (AlgebraicIndependent ℚ fun l : Fin P.n => σ l.succ / σ 0) →
  (∀ i (O : ValuationSubring P.K), ContainsCoords O (t i) → ∀ l, σ l * a i ^ m ∈ O) →
  ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 P.K F), ContainsAlgebraicElementsOfSize (G g) (P.x ∘ T) z →
    Exceptional2 (G g) (z.val ∘ P.x ∘ T) ∨ ∀ c : IndexSet F → Fin q,
      (∀ (w : IndexSet F) j, w.norm (z.val (t (c w) j)) ≤ w.bound (factorialPNat g)) → logHeight (z.val ∘ P.x) ≤
        G g * ((∑ᶠ w : IndexSet F, -Real.log (w.norm (z.val (a (c w))))) + finrank ℚ F * G g)

def CoordinateExistence : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety2 k) (q s : ℕ) (𝒜 : V.Atlas2 q s)
  (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.RationalPoint2 F), P.pt ∈ (𝒜.U 0).1 → ∃ z : RationalPoint2 V.K F,
    z.val = P.value2 ∧ ∀ g, 𝒜.Size2 g → Exceptional2 (G g) (P.value2 ∘ 𝒜.τ) ∨ ContainsAlgebraicElementsOfSize g 𝒜.τ z

def AtlasLogDerivFrame : Prop := ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : Variety2 k) (q s : ℕ) (𝒜 : V.Atlas2 q s)
  (shiftDerivation : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) (K D : V.Divisor2) (φ κ h : V.K) (i : Fin (q + 1)), 𝒜.Size2 g →
  (∀ a b, shiftDerivation b (𝒜.τ a) = if a = b then 1 else 0) → (∃ x, x ∈ (𝒜.U i).1) → K.IsDivisorOf2 (φ • wedge2 𝒜.τ) →
  K.IsEquationOn2 (𝒜.U i) κ → D.IsNormalCrossings2 → 𝒜.IsEquation2 g D i h → HasLogDerivFrame (G g) 𝒜.τ shiftDerivation (𝒜.t i) (κ / φ * h)

def DualBasisAndAlgebraicRelations : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety2 k) (τ : Fin V.dim → V.K),
  AlgebraicIndependent ℚ τ → (∀ f, ∃ g, AlgOfSize2 g τ f) ∧
    ∃ shiftDerivation : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K), ∀ a b, shiftDerivation b (τ a) = if a = b then 1 else 0

def ValuationTransferReduction : Prop := ProductFormulaProperties → ∀ G G', Lift G G' → Size2.BoxEstimates G → ValuationToAbsoluteValueTransfer G → ValuationToNormLowerBound G'
def PairInequalityTransfer : Prop := ProductFormulaProperties → ∀ G G', Lift G G' → Size2.BoxEstimates G → BoundedAlgebraicElementCount G →
  (Compatibility.AdmissiblePairPlaceSumBound G → SharpPairInequality G') ∧ (ExplicitBoundsAndTwoVarietyInputs.SpecialisedFrameBound G → UniformPairInequality G')
def LogJacobianWitnessAssembly : Prop := ProductFormulaProperties → ∀ G G', Lift G G' → Size2.BoxEstimates G → BoundedAlgebraicElementCount G → ValuationToNormLowerBound G → LogJacobianWitnessTransfer G'
def TruncatedLogJacobianTransfer : Prop := ProductFormulaProperties → ∀ G G', Lift G G' → Size2.BoxEstimates G → ValuationToNormLowerBound G → PlaceTruncatedLogJacobianBound G'
def ParameterHeightAssembly : Prop := ProductFormulaProperties → ∀ G G', Lift G G' → Size2.BoxEstimates G → ValuationToNormLowerBound G → Lang2.PolynomialSectionHeightBound G →
  ParameterHeightFromSections G'
def PointSpecializationTransfer : Prop := ∀ G G', Lift G G' → Size2.BoxEstimates G → CoordinateExistence G'
def AtlasLogDerivFrameReduction : Prop := AffineNormalCrossingFrame → KaehlerRankEqDim → DetPairingExists →
  ∀ G G', IteratedLift 1 G G' → Size2.BoxEstimates G → AtlasLogDerivFrame G'
def DualDerivationBasisReduction : Prop := KaehlerRankEqDim → DerivationBasisExists → LogJacobianBounds.DualDerivationsExist2 → DualBasisAndAlgebraicRelations
def SmallPointBoundAssembly : Prop := ProductFormulaProperties → ValuativeCenterExists → ∀ G G', Lift G G' → Size2.BoxEstimates G → ValuationToNormLowerBound G →
  CoordinateExistence G → AtlasCoordinateBound G'
def AtlasInequalityTransfer : Prop := ProductFormulaProperties → DualBasisAndAlgebraicRelations → KaehlerRankEqDim → DetPairingExists → AffineCanonicalFormIntegral →
  ∀ G G', Lift G G' → Size2.BoxEstimates G → CoordinateExistence G → AtlasCoordinateBound G → AtlasLogDerivFrame G → LogJacobianWitnessTransfer G →
    PlaceTruncatedLogJacobianBound G → ParameterHeightFromSections G →
      (SharpPairInequality G → SharpAtlasInequality G') ∧ (UniformPairInequality G → UniformAtlasInequality G')

end ArithmeticCore.Complete2
