/- Reading edition
Defines the step statements of the height argument, covering unit improvement at
valuations, local unit and form height inequalities, specialisation lifting and global
height bounds, plus implications transporting them along bound lifts.
-/

module
public import P.Arithmetic.L.LangVojtaExplicitInequalities
public import P.Arithmetic.T.TranscendenceBasisValuationInputs

@[expose] public section

noncomputable section
namespace ArithmeticCore.ProofSteps
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.HeightTransfer2
open ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Complete2 ArithmeticCore.EffectiveHeights Real

def isUnitStepSetup (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e : ℕ) {s : ℕ} (t : Fin s → P.K) (b : P.K) : Prop :=
  PairBounded2 g P T ∧ ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 P T ∧ s ≤ g ∧ e ≤ g ∧ (∀ j, AlgOfSize2 g (P.x ∘ T) (t j)) ∧
    AlgOfSize2 g (P.x ∘ T) b ∧ b ≠ 0 ∧ ∀ O : ValuationSubring P.K, IsDivisorial2 ℚ P.n O → ContainsCoords O t →
      ∃ u : Fin P.n → P.K, (∀ l, O.valuation (u l) = 1) ∧ 1 ≤ O.valuation (b * P.logJacobian2 u ^ e)

def IsFrame2 (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (u : Fin P.n → P.K) : Prop :=
  (∀ l, AlgOfSize2 g (P.x ∘ T) (u l)) ∧ P.logJacobian2 u ≠ 0

open Classical in
def chartPlaceLogWeight (P : Pair) {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) (w : IndexSet F) : ℝ :=
  if ∃ v, w = .inr v ∧ importedCharts.IsBadFinitePlace P y v then w.logNorm2 else 0

variable (G : ℕ → ℕ)

def ValuationUnitImprovement : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e s : ℕ) (t : Fin s → P.K) (b : P.K)
  (O : ValuationSubring P.K) (u : Fin P.n → P.K), isUnitStepSetup g P T e t b → ContainsCoords O t → IsFrame2 g P T u →
  (∀ l, O.valuation (u l) = 1) → 1 ≤ O.valuation (b * P.logJacobian2 u ^ e) ∨ ∃ u', IsFrame2 (G g) P T u' ∧
    (∀ l, O.valuation (u' l) = 1) ∧ O.valuation (P.logJacobian2 u) < O.valuation (P.logJacobian2 u')

def FinitePlaceValuationRing : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (F : Type) [Field F] [NumberField F] (z : RationalPoint2 E.K F) (w : FinitePlace F),
  Fintype.card E.τ ≤ g → ContainsAlgebraicElementsOfSize (G g) E.y z → IndexSet.bound (.inr w) (factorialPNat (G g)) = 1 →
    ∃ O : ValuationSubring E.K, (∀ q : ℚ, (q : E.K) ∈ O) ∧ ∀ x, AlgOfSize2 g E.y x →
      (x ∈ O ↔ w (z.val x) ≤ 1) ∧ (O.valuation x < 1 ↔ w (z.val x) < 1)

def UnitFrameImprovement (Q : ℕ → Prop) : Prop := ∀ (g L : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e s : ℕ) (t : Fin s → P.K)
  (b : P.K) (u : Fin P.n → P.K), Q L → L ≤ g → isUnitStepSetup g P T e t b → IsFrame2 g P T u →
  ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 P.K F) (w : FinitePlace F), ContainsAlgebraicElementsOfSize (G g) (P.x ∘ T) z →
    IndexSet.bound (.inr w) (factorialPNat (G g)) = 1 → (∀ j, w (z.val (t j)) ≤ 1) → (∀ l, w (z.val (u l)) = 1) →
      ∃ u', IsFrame2 (G g) P T u' ∧ (∀ l, w (z.val (u' l)) = 1) ∧
        (1 ≤ w (z.val b) * w (z.val (P.logJacobian2 u')) ^ e ∨
          exp (L * IndexSet.logNorm2 (.inr w)) * w (z.val (P.logJacobian2 u)) ≤ w (z.val (P.logJacobian2 u')))

def LocalUnitHeightInequality : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e s : ℕ) (t : Fin s → P.K) (b : P.K),
  isUnitStepSetup g P T e t b → ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 P.K F) (w : IndexSet F),
    ContainsAlgebraicElementsOfSize (G g) (P.x ∘ T) z → (∀ j, w.norm (z.val (t j)) ≤ 1) → ∃ u, IsFrame2 (G g) P T u ∧
      -log (w.norm (z.val b)) ≤ e * (log (w.norm (z.val (P.logJacobian2 u))) - nonUnitLogNorm w (z.val ∘ u)) +
        log (w.bound (factorialPNat (G g))) +
          (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (g + 1)

def LocalFormHeightInequality : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K),
  FormsBounded2 g P T m k f → ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 P T → (∀ i, IsDivisorialForm2 P m k (f i)) → f ≠ 0 →
  ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 P.K F) (w : IndexSet F), ContainsAlgebraicElementsOfSize (G g) (P.x ∘ T) z →
    ∃ u, IsFrame2 (G g) P T u ∧ log (⨆ i, w.norm (z.val (f i))) - k * log (⨆ b, w.norm (z.val (P.x b))) ≤
      m * (log (w.norm (z.val (P.logJacobian2 u))) - nonUnitLogNorm w (z.val ∘ u) + chartPlaceLogWeight P (z.val ∘ P.x) w) +
        log (w.bound (factorialPNat (G g))) +
          (∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (g + 1)

def PointSpecialisationLift : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)), PairBounded2 g P T →
  ∀ (F : Type) [Field F] (y : Fin (P.M + 1) → F), Specialises2 P.x y → Exceptional2 (G g) (y ∘ T) ∨
    ∃ z : RationalPoint2 P.K F, ContainsAlgebraicElementsOfSize g (P.x ∘ T) z ∧ z.val ∘ P.x = y

def FiniteAuxiliarySum : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K),
  FormsBounded2 g P T m k f → ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 P T → (∀ i, AlgOfSize2 (G g) (P.x ∘ T) (f i)) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 P.K F), ContainsAlgebraicElementsOfSize (G g) (P.x ∘ T) z →
      let c := fun w : IndexSet F =>
        ∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))
      c.support.Finite ∧ ∑ᶠ w, c w ≤ G g * (finrank ℚ F + logHeight (z.val ∘ P.x))

def GlobalHeightInequality2 : Prop := ∀ e err, PairLocalSumInequality e err → ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ)
  (f : Fin N → P.K), FormsBounded2 g P T m k f → ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 P T → (∀ i, IsDivisorialForm2 P m k (f i)) → f ≠ 0 →
  ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 P.K F), ContainsAlgebraicElementsOfSize (e (G g) (finrank ℚ F) + G g) (P.x ∘ T) z →
    Exceptional2 (e (G g) (finrank ℚ F)) (z.val ∘ P.x ∘ T) ∨ logHeight (z.val ∘ f) / finrank ℚ F ≤
      m * P.truncCount2 (z.val ∘ P.x) + (k + 1 / (g + 1) : ℝ) * (logHeight (z.val ∘ P.x) / finrank ℚ F) +
        (m * err (G g) (finrank ℚ F) (log |(discr F : ℝ)|) / finrank ℚ F + G g)

def ValuationJacobianBound : Prop := DerivationDetCriterion → ∀ G G', Lift G G' → Size2.BoxEstimates G → ScalarExtensionEquiv G → BoundedTensorSublattice G → ValuationUnitImprovement G'
def PlacewiseReduction : Prop := ∀ G G', Lift G G' → Size2.BoxEstimates G → BoundedAlgebraicElementCount G → ValuationToNormLowerBound G → FinitePlaceValuationRing G'
def UnitHeightStep : Prop := ∀ G G', Lift G G' → Size2.BoxEstimates G → FinitePlaceValuationRing G → ValuationUnitImprovement G → UnitFrameImprovement G' (· = 1)
def PlacewiseRegularityBound : Prop := ProductFormulaProperties → ∀ G G', IteratedLift 1 G G' → UnitFrameImprovement G (· = 1) → UnitFrameImprovement G' fun _ => True
def LocalUnitHeightStep : Prop := ProductFormulaProperties → ∀ G G', Lift G G' → Size2.BoxEstimates G → IdealSheafHeightBounds.BoundedPlaceJacobianWitness G →
  UnitFrameImprovement G (fun _ => True) → LocalUnitHeightInequality G'
def LocalFormBoundStep : Prop := ProductFormulaProperties → ∀ G G', Lift G G' → Size2.BoxEstimates G → FiniteAuxiliarySum G → IdealSheafHeightBounds.BoundedPlaceJacobianWitness G →
  LocalUnitHeightInequality G → LocalFormHeightInequality G'
def SpecialisationStep : Prop := ∀ G G', Lift G G' → Size2.BoxEstimates G → BoundedAlgebraicElementCount G → Field.finiteFamilyBounds G →
  PointSpecialisationLift G'
def BasisSizeBound : Prop := ProductFormulaProperties → ∀ G G', Lift G G' → Size2.BoxEstimates G → QuotientHeightBound G → FiniteAuxiliarySum G'
def GlobalHeightSum : Prop := ProductFormulaProperties → importedCharts.TruncatedCountProperties → ∀ G G', Lift G G' → Size2.BoxEstimates G → FiniteAuxiliarySum G →
  LocalFormHeightInequality G → GlobalHeightInequality2 G'
def LiftedPairHeightBounds : Prop := ∀ G G', Lift G G' → Size2.BoxEstimates G → FiniteAuxiliarySum G → PointSpecialisationLift G → GlobalHeightInequality2 G →
  (UniformPairInequality G → ImportedPairHeightWith G') ∧ (SharpPairInequality G → chartBoundsStatement G')
def LiftedLangVojtaBounds : Prop := ∀ G G', Lift G G' → Lang2.PolynomialSectionHeightBound G →
  (ImportedPairHeightWith G → ImportedLangVojtaWith G') ∧ (chartBoundsStatement G → ImportedSharpLangVojtaWith G')
def LangVojtaToBombieriLang : Prop := TrdegOverRational → RationalDerivationBasis → PluriFormEvaluation → IdealSheafHeightBounds.DivisorialOverNumberField →
  ∀ G G', Lift G G' → Size2.BoxEstimates G → ImportedLangVojtaWith G → SchemeSetting2.ImportedBombieriLangWith G'

end ArithmeticCore.ProofSteps
