/- Reading edition
Defines bounded form families, Gaussian rank witnesses, effective height and counting
statements, and the implications connecting their ordinary and sharp discriminant
variants.
-/

module
public import P.Vojta.E.ExplicitAckermannArithmeticBounds
public import P.AdditionalResults.L.LogFormHeightCountingBound

@[expose] public section

namespace ArithmeticCore.EffectiveHeights
def weakAckermannJump : ℕ → ℕ := V.Vojta.jump2 V.Main7.weakAckermannBound
def sharpHeightConstant : ℕ → ℕ := V.Vojta.jump2 V.Main7.strongAckermannBound
end ArithmeticCore.EffectiveHeights

noncomputable section
namespace ArithmeticCore.EffectiveHeights
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7

def IsGaussianWitness (P : Pair) (m k : ℕ) {t N : ℕ} (u : Fin t → P.K) (f : Fin N → P.K) : Prop :=
  ∀ (O : ValuationSubring P.K) (b : Fin (P.M + 1)), (∀ q : ℚ, (q : P.K) ∈ O) → (∀ i, P.x i / P.x b ∈ O) →
    ∃ I : Fin P.n → Fin t, P.logJacobian2 (u ∘ I) ≠ 0 ∧ (∀ i, f i / (P.x b ^ k * P.logJacobian2 (u ∘ I) ^ m) ∈ O) ∧
      ((∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1) → ∀ l, O.valuation (u (I l)) = 1)

def FormsBounded2 (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) : Prop :=
  PairBounded2 g P T ∧ m + k + N ≤ g ∧ ∀ i, QuotOfSize2 g P.x (f i / P.logJacobian2 (P.x ∘ T) ^ m)

def HasBoundedGaussianWitness (g : ℕ) (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) : Prop :=
  ∃ t ≤ g, ∃ u : Fin t → P.K, (∀ l, QuotOfSize2 g P.x (u l)) ∧ IsGaussianWitness P m k u f

def PairHeightBoundWith (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), FormsBounded2 g P T m k f → HasBoundedGaussianWitness g P m k f →
    (∀ i, Bounded2 g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises2 P.x y →
      Exceptional2 (e g (finrank ℚ F)) (y ∘ T) ∨ logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.truncCount2 y +
        (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + err g m (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def LangBound2 (Q : ℕ → ∀ (P : Pair) (_ : ℕ), (Fin (P.n + 1) → P.K) → Prop) (A : ℕ → ℕ) (e : ℕ → ℕ → ℕ)
    (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K), FormsBounded2 g P T m 0 f →
    Q g P m f → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises2 P.x y →
      Exceptional2 (e g (finrank ℚ F)) (y ∘ T) ∨
        logHeight y / finrank ℚ F ≤ A g * P.truncCount2 y + err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def Regular2 (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) : Prop := (∃ j, P.g j = 1) ∧ ∀ i, P.IsLogForm2 m k (f i)

variable (G : ℕ → ℕ)

def ImportedPairHeightWith : Prop := PairHeightBoundWith (fun g _ => G g) fun g _ d L => G (g + d) * (1 + L)
def chartBoundsStatement : Prop := PairHeightBoundWith (growthValue G) fun g m d L => m * (L / d) + G (g + d)
def ImportedLangVojtaWith : Prop :=
  LangBound2 (fun g P m f => HasBoundedGaussianWitness g P m 0 f) G (fun g _ => G g) fun g d L => G (g + d) * (1 + L)
def ImportedSharpLangVojtaWith : Prop :=
  LangBound2 (fun g P m f => HasBoundedGaussianWitness g P m 0 f) G (growthValue G) fun g d L => G g * (L / d) + G (g + d)
def ImportedBombieriLangWith : Prop :=
  LangBound2 (fun _ P m f => Regular2 P m 0 f) (fun _ => 0) (fun g _ => G g) fun g d L => G (g + d) * (1 + L)
def NonexceptionalPointCountWith : Prop :=
  ∀ (g b : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K), FormsBounded2 g P T m 0 f →
    HasBoundedGaussianWitness g P m 0 f ∨ Regular2 P m 0 f → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ b → |discr F| ≤ b →
      {y : Fin (P.M + 1) → F | Specialises2 P.x y ∧ ¬ Exceptional2 (G g) (y ∘ T) ∧ P.truncCount2 y ≤ b}.encard ≤ G (g + b)

def BoundedGaussianCharts : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K),
  f ≠ 0 → ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 P T → FormsBounded2 g P T m k f → HasBoundedGaussianWitness g P m k f →
  ∃ (n R : ℕ) (u : Fin n → Fin P.n → P.K) (𝒢 : Finset P.K), n + R ≤ G g ∧ Field.IsAdmissible8 (G g) (P.x ∘ T) 𝒢 ∧ (∀ i, f i ∈ 𝒢) ∧
    0 < R ∧ (∀ a i, QuotOfSize2 g P.x (u a i)) ∧ (∀ a, P.logJacobian2 (u a) ≠ 0) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 P.K F), (∀ y ∈ 𝒢, y ∈ z.A) →
      (fun i => z.val (f i)) ≠ 0 ∧ (∀ a, z.val (P.logJacobian2 (u a)) ≠ 0) ∧ (∀ a i, z.val (u a i) ≠ 0) ∧
      (∃ j, aeval (fun b => z.val (P.x b)) (P.g j) ≠ 0) ∧
      ∃ (infiniteIdx : Fin m → InfinitePlace F → Fin n) (finiteIdx : Fin m → FinitePlace F → Fin n),
        importedCharts.LocalChartBounds k R (fun i => z.val (f i)) (fun b => z.val (P.x b)) (fun a => z.val (P.logJacobian2 (u a)))
          (fun a i => z.val (u a i)) (importedCharts.IsBadFinitePlace P fun b => z.val (P.x b)) infiniteIdx finiteIdx

def NormalizedPointCountWith : Prop := ∀ (g M : ℕ) (F : Type) [Field F] [NumberField F], M + finrank ℚ F ≤ g →
  {y : Fin (M + 1) → F | y 0 = 1 ∧ logHeight y ≤ g}.encard ≤ G g

def RegularGaussianRankBound : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), Regular2 P m k f →
  HasBoundedGaussianWitness (2 * (P.M + 1) ^ 2) P m k f
def LogFormBoundedPresentation : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.IsLogForm2 m k (f i)) →
  ∃ g T, FormsBounded2 g P T m k f ∧ HasBoundedGaussianWitness g P m k f
def GaussianChartsFromTransfer : Prop := ∀ G G', Lift G G' → Size2.BoxEstimates G → HeightTransfer2.BoundedAlgebraicElementCount G → HeightTransfer2.ValuationToAbsoluteValueTransfer G →
  BoundedGaussianCharts G'
def LiftedPairHeightBounds : Prop := ∀ G G', Lift G G' → Size2.BoxEstimates G → Field.finiteFamilyBounds G → BoundedGaussianCharts G →
  (ExplicitBoundsAndTwoVarietyInputs.SpecialisedFrameBound G → ImportedPairHeightWith G') ∧ (Compatibility.AdmissiblePairPlaceSumBound G → chartBoundsStatement G')
def LiftedLangVojtaBounds : Prop := ∀ G G', Lift G G' → Lang2.PolynomialSectionHeightBound G →
  (ImportedPairHeightWith G → ImportedLangVojtaWith G') ∧ (chartBoundsStatement G → ImportedSharpLangVojtaWith G')
def LangVojtaToBombieriLang : Prop := RegularGaussianRankBound → ∀ G G', Lift G G' → ImportedLangVojtaWith G → ImportedBombieriLangWith G'
def LiftedNormalizedPointCount : Prop := ∀ G G', Lift G G' → NormalizedPointCountWith G'
def LiftedNonexceptionalPointCount : Prop := ∀ G G', Lift G G' → NormalizedPointCountWith G → ImportedLangVojtaWith G → ImportedBombieriLangWith G → NonexceptionalPointCountWith G'
def HeightBoundSpecialization : Prop := LogFormBoundedPresentation → ∀ G, (ImportedPairHeightWith G → UniformModelPairHeightConjecture) ∧ (Good G → chartBoundsStatement G → SharpDiscriminantPairHeightBound) ∧
  (ImportedLangVojtaWith G → LogFormHeightCountingBound)

def ComputableHeightAndCountBounds : Prop := Computable weakAckermannJump ∧ ImportedPairHeightWith weakAckermannJump ∧ ImportedLangVojtaWith weakAckermannJump ∧
  ImportedBombieriLangWith weakAckermannJump ∧ NonexceptionalPointCountWith weakAckermannJump
def AbcCriteria : Prop := Computable sharpHeightConstant ∧ chartBoundsStatement sharpHeightConstant ∧ ImportedSharpLangVojtaWith sharpHeightConstant
def HeightBoundReduction : Prop := HeightTransfer2.AlgebraicSizeCountReduction → HeightTransfer2.AbsoluteValueTransferReduction → Lang2.CoordinateHeightReduction2 → GrowthAmplificationComputable →
  RegularGaussianRankBound → GaussianChartsFromTransfer → LiftedPairHeightBounds → LiftedLangVojtaBounds → LangVojtaToBombieriLang → LiftedNormalizedPointCount → LiftedNonexceptionalPointCount →
    (WeakExplicitBoundStatement → ComputableHeightAndCountBounds) ∧ (StrongExplicitBoundStatement → AbcCriteria)

end ArithmeticCore.EffectiveHeights
