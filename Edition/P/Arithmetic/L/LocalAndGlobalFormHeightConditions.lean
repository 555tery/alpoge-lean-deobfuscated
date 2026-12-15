/- Reading edition
Defines valuation transfer and frame estimates for specialized points, local and global
height inequalities for divisorial forms, and implications connecting these conditions.
-/

module
public import P.Arithmetic.M.MainExplicitBoundStatements
public import P.Arithmetic.E.EffectiveValuationAndModelConditions

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveTranscendence
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Complete2
open ArithmeticCore.EffectiveHeights ArithmeticCore.ProofSteps Real

structure PointHeightTransfer2 (s : ℕ) (N : ℕ+) (E : ℝ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) {F : Type} [Field F] [NumberField F]
    (z : RationalPoint2 P.K F) : Prop where
  generic2 : ContainsAlgebraicElementsOfSize s (P.x ∘ T) z
  transfer : ∀ A B : Set P.K, (∀ x ∈ A ∪ B, AlgOfSize2 s (P.x ∘ T) x) →
    (∀ O : ValuationSubring P.K, ContainsCoords O (fun x : A => (x : P.K)) → ∃ b ∈ B, 1 ≤ O.valuation b) →
    ∀ w : IndexSet F, (∀ x ∈ A, w.norm (z.val x) ≤ 1) → ∃ b ∈ B, 1 ≤ w.bound N * w.norm (z.val b)
  frames : ∀ (N' : ℕ+) (ℓ : IndexSet F → ℝ), ℓ.support.Finite → (∀ w, ∃ u, IsFrame2 s P T u ∧
    ℓ w ≤ log (w.norm (z.val (P.logJacobian2 u))) - nonUnitLogNorm w (z.val ∘ u) + log (w.bound N')) →
      ∑ᶠ w, ℓ w ≤ 1 / (s + 1) * logHeight (z.val ∘ P.x) + E + 2 * finrank ℚ F * log (N' : ℕ)

variable (a : ℕ) (G : ℕ → ℕ)

def UnitFrameImprovement : Prop := ∀ (g L s : ℕ) (N : ℕ+) (E : ℝ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e r : ℕ)
  (t : Fin r → P.K) (b : P.K) (u : Fin P.n → P.K), IsBoundedCoordinateBasis a P T → isUnitStepSetup g P T e t b → IsFrame2 g P T u →
  G^[L] g ≤ s → ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 P.K F) (w : FinitePlace F), PointHeightTransfer2 s N E P T z →
    IndexSet.bound (.inr w) N = 1 → (∀ j, w (z.val (t j)) ≤ 1) → (∀ l, w (z.val (u l)) = 1) →
      ∃ u', IsFrame2 s P T u' ∧ (∀ l, w (z.val (u' l)) = 1) ∧ (1 ≤ w (z.val b) * w (z.val (P.logJacobian2 u')) ^ e ∨
        exp (L * IndexSet.logNorm2 (.inr w)) * w (z.val (P.logJacobian2 u)) ≤ w (z.val (P.logJacobian2 u')))

def LocalFrameProductLowerBound : Prop := ∀ (g s : ℕ) (N : ℕ+) (E : ℝ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e r n : ℕ)
  (t : Fin r → P.K) (b : Fin n → P.K), IsBoundedCoordinateBasis a P T → DivisorialJacobianSetup g P T e t b → G g ≤ s →
  ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 P.K F) (w : IndexSet F), PointHeightTransfer2 s N E P T z →
    (∀ j, w.norm (z.val (t j)) ≤ 1) → ∃ u i, IsFrame2 s P T u ∧ z.val (b i) ≠ 0 ∧ z.val (P.logJacobian2 u) ≠ 0 ∧
      1 ≤ w.bound N * (w.norm (z.val (b i)) * w.norm (z.val (P.logJacobian2 u)) ^ e)

def LocalUnitHeightInequality : Prop := ∀ (g j s : ℕ) (N : ℕ+) (E : ℝ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e r : ℕ)
  (t : Fin r → P.K) (b : P.K), IsBoundedCoordinateBasis a P T → isUnitStepSetup g P T e t b → G^[j + 1] g ≤ s →
  ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 P.K F) (w : IndexSet F), PointHeightTransfer2 s N E P T z →
    (∀ i, w.norm (z.val (t i)) ≤ 1) → ∃ u, IsFrame2 s P T u ∧
      -log (w.norm (z.val b)) ≤ e * (log (w.norm (z.val (P.logJacobian2 u))) - nonUnitLogNorm w (z.val ∘ u)) +
        (e + 1) * log (w.bound N) +
          (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (j + 1)

def LocalFormHeightInequality : Prop := ∀ (g j s : ℕ) (N : ℕ+) (E : ℝ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k r : ℕ)
  (f : Fin r → P.K), IsBoundedCoordinateBasis a P T → FormsBounded2 g P T m k f → ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 P T →
  (∀ i, IsDivisorialForm2 P m k (f i)) → f ≠ 0 → G^[j + 1] g ≤ s →
  ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 P.K F) (w : IndexSet F), PointHeightTransfer2 s N E P T z →
    ∃ u, IsFrame2 s P T u ∧ log (⨆ i, w.norm (z.val (f i))) - k * log (⨆ b, w.norm (z.val (P.x b))) ≤
      m * (log (w.norm (z.val (P.logJacobian2 u))) - nonUnitLogNorm w (z.val ∘ u) + chartPlaceLogWeight P (z.val ∘ P.x) w) +
        (m + 1) * log (w.bound N) +
          (∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (j + 1)

def FiniteAuxiliarySum : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k r : ℕ) (f : Fin r → P.K),
  IsBoundedCoordinateBasis a P T → FormsBounded2 g P T m k f → ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 P T → (∀ i, AlgOfSize2 (G g) (P.x ∘ T) (f i)) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 P.K F), ContainsAlgebraicElementsOfSize (G g) (P.x ∘ T) z →
      let c := fun w : IndexSet F =>
        ∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))
      c.support.Finite ∧ ∑ᶠ w, c w ≤ G g * (finrank ℚ F + logHeight (z.val ∘ P.x))

def GlobalFormHeightInequality : Prop := ∀ (g j s : ℕ) (N : ℕ+) (E : ℝ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k r : ℕ)
  (f : Fin r → P.K), IsBoundedCoordinateBasis a P T → FormsBounded2 g P T m k f → ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 P T →
  (∀ i, IsDivisorialForm2 P m k (f i)) → f ≠ 0 → G^[(j + 1) * G g] g ≤ s →
  ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 P.K F), PointHeightTransfer2 s N E P T z → logHeight (z.val ∘ f) / finrank ℚ F ≤
    m * P.truncCount2 (z.val ∘ P.x) + (k + 1 / (j + 1) : ℝ) * (logHeight (z.val ∘ P.x) / finrank ℚ F) +
      (m * E / finrank ℚ F + (4 * m + 2) * log (N : ℕ) + 1)

def HeightBoundOfIndependentRatios : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (f : Fin (P.n + 1) → P.K), IsBoundedCoordinateBasis a P T →
  PairBounded2 g P T → (∀ i, AlgOfSize2 g (P.x ∘ T) (f i)) → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
  ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 P.K F), ContainsAlgebraicElementsOfSize (G g) (P.x ∘ T) z →
    logHeight (z.val ∘ P.x) ≤ G g * (finrank ℚ F + logHeight (z.val ∘ f))

def Core (g s : ℕ) : Prop := ∃ G, ShiftChainCondition (g + 1) G ∧ FiniteAuxiliarySum (g + 1) G ∧ GlobalFormHeightInequality (g + 1) G ∧ HeightBoundOfIndependentRatios (g + 1) G ∧
  G^[(2 * G (G g) + 1) * G g] g ≤ s

def SpecializationOrPointHeightTransfer (s : ℕ → ℕ) (N : ℕ → ℕ+) (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)), IsBoundedCoordinateBasis (g + 1) P T → PairBounded2 g P T → ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 P T →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises2 P.x y →
      Exceptional2 (e g (finrank ℚ F)) (y ∘ T) ∨ ∃ z : RationalPoint2 P.K F, z.val ∘ P.x = y ∧
        PointHeightTransfer2 (s g) (N g) (err g (finrank ℚ F) (log |(discr F : ℝ)|)) P T z

def PlacewiseRegularityBound : Prop := ∀ a G G', ForwardStep a G G' → ValuationUnitImprovement a G → UnitFrameImprovement a G'
def UnitPowerHeightStep : Prop := ProductFormulaProperties → ∀ a G G', ForwardStep a G G' → BoundedFrameJacobianCriterion a G → LocalFrameProductLowerBound a G'
def LocalUnitHeightStep : Prop := ProductFormulaProperties → ∀ a G G', ForwardStep a G G' → LocalFrameProductLowerBound a G → UnitFrameImprovement a G → LocalUnitHeightInequality a G'
def LocalFormBoundStep : Prop := ProductFormulaProperties → ∀ a G G', ForwardStep a G G' → FiniteAuxiliarySum a G → LocalFrameProductLowerBound a G → LocalUnitHeightInequality a G →
  LocalFormHeightInequality a G'
def BasisSizeBound : Prop := ProductFormulaProperties → ∀ a G G', ForwardStep a G G' → FiniteAuxiliarySum a G'
def SpecializedDivisorialStep : Prop := ProductFormulaProperties → importedCharts.TruncatedCountProperties → ∀ a G G', ForwardStep a G G' → FiniteAuxiliarySum a G →
  LocalFormHeightInequality a G → GlobalFormHeightInequality a G'
def IndependentSpecializationStep : Prop := ∀ a G G', ForwardStep a G G' → HeightBoundOfIndependentRatios a G'
def LiftedPairHeightBounds : Prop := TranscendenceBasisAlgSize → ∀ s N e err, (∀ g, Core g (s g)) → (∀ g d L, 0 ≤ L → 0 ≤ err g d L) →
  SpecializationOrPointHeightTransfer s N e err → DivisorialFormHeightBound e fun g m d L => m * err g d L / d + (4 * g + 2) * log (N g : ℕ) + 1
def LiftedLangVojtaBounds : Prop := TranscendenceBasisAlgSize → ∀ s N e err, (∀ g, Core g (s g)) → (∀ g d L, 0 ≤ L → 0 ≤ err g d L) →
  SpecializationOrPointHeightTransfer s N e err → LangBound2 (fun _ P m f => ∀ i, IsDivisorialForm2 P m 0 (f i)) s e
    fun g d L => s g * (err g d L / d + log (N g : ℕ) + 1)
def SpecializationHeightDichotomy : Prop := TrdegOverRational → RationalDerivationBasis → PluriFormEvaluation → IdealSheafHeightBounds.DivisorialOverNumberField →
  ∀ A e err, LangBound2 (fun _ P m f => ∀ i, IsDivisorialForm2 P m 0 (f i)) A e err →
    ProjectiveHeightBound3 (fun g => e ((g + 2) ^ 2)) fun g => err ((g + 2) ^ 2)

end ArithmeticCore.EffectiveTranscendence
