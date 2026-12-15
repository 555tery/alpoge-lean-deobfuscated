/- Reading edition
Formulates quantitative bounds for normalized tangent determinants, homogeneous polynomial
maps, logarithmic Jacobians and period representations, including height inequalities for
specializations outside exceptional sets.
-/

import P.ExplicitBounds.E.EffectiveGrowthAndHeightReductionChain
import P.ExplicitBounds.F.FieldSpecialisationStatements
import P.ExplicitBounds.M.MultihomogeneousTangentHeightReductions
import P.Vojta.D.DiophantineHeightBoundStatements

noncomputable section

namespace ArithBounds.EffectiveChain

open _root_.StatementData NumberField Height MvPolynomial Module
open Fintype (card)

variable (G : ℕ → ℕ)

def _root_.ArithmeticCore.V.Vojta.Gaussian2.TwoVarietyHeightBound : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ),
    card (σ ⊕ ν) + card κ ≤ g → (∀ i, ArithmeticCore.V.Vojta.Bounded2 g (ρ i)) →
    (∀ k, ArithmeticCore.V.Vojta.Bounded2 g (p k) ∧ ArithmeticCore.V.Vojta.Bounded2 g (q k)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (u : κ → F)
      (v' : σ → κ → F), ArithmeticCore.V.Vojta.IsRegularSystemWithTangentFrame ρ x v →
      (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k =
        ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      ArithmeticCore.V.Vojta.HasSmallPolynomialRelation (G g) (x ∘ .inl) ∨
      ∀ (a : InfinitePlace F → σ → κ) (b : FinitePlace F → σ → κ),
        (∀ w, ArithmeticCore.V.Vojta.tangentLogMinor u v' (a w) ≠ 0) → (∀ w, ArithmeticCore.V.Vojta.tangentLogMinor u v' (b w) ≠ 0) →
        ArithmeticCore.V.localHeightSum (ArithmeticCore.V.Vojta.tangentLogMinor u v') (fun I s => u (I s)) a b ≤
          (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) +
            G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def _root_.ArithmeticCore.V.Vojta.Gaussian2.ExplicitPlacewiseHeightBound : Prop :=
  ∀ (S : CenteredGaussianCombinations.System) (lead : S.B → S.σ), S.IsLeadSection lead →
    ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
      S.IsTangentSolution x v → S.isNormalizedAt lead x →
      ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
        (∀ w, S.frameLogJacobian2 lead x v (a w) ≠ 0) ∧
        (∀ w, S.frameLogJacobian2 lead x v (b w) ≠ 0) ∧
        logHeight (S.maximalMinors v) ≤
          ArithmeticCore.V.localHeightSum (S.frameLogJacobian2 lead x v) (S.frameRatio lead x) a b +
          ∑ s, Arithmetic4.blockLogHeight S.β x (S.β (.inl s)) + G (card (S.σ ⊕ S.ν)) * finrank ℚ F

def _root_.ArithmeticCore.V.Vojta.Gaussian2.ExceptionalLift : Prop :=
  ∀ (S : CenteredGaussianCombinations.System) (lead : S.B → S.σ) (g : ℕ), S.IsLeadSection lead → card S.σ ≤ g →
    ∀ (F : Type) [Field F] (x : S.σ ⊕ S.ν → F), S.isNormalizedAt lead x →
      (ArithmeticCore.V.Vojta.HasSmallPolynomialRelation g fun t : S.GridBoundary lead => x (.inl t)) →
          S.HasSmallPolynomialRelation (G g) x

def normalizedTangentHeightBound : Prop :=
  ∀ (S : CenteredGaussianCombinations.System) (lead : S.B → S.σ) (n : ℕ), S.IsLeadSection lead → card (S.σ ⊕ S.ν) ≤ n →
    (∀ i, Arithmetic4.Small2 S.β n (S.ρ i)) → S.HeightBoundOrExceptional lead (1 / (n + 1)) (G n) fun d => G (n + d)

def _root_.ArithmeticCore.V.Vojta.Gaussian2.EffectiveNullstellensatz3 : Prop :=
  ∀ (g m : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι ℤ),
    card ι + card κ + m ≤ g → (∀ k, (f k).IsHomogeneous m ∧ ArithmeticCore.V.Vojta.Bounded2 g (f k)) →
    (∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) →
      ∃ (M R : ℕ) (a : ι → κ → MvPolynomial ι ℤ), 0 < R ∧ R ≤ G g ∧
        ∀ i, (∀ k, (a i k).IsHomogeneous M ∧ ArithmeticCore.V.Vojta.Bounded2 (G g) (a i k)) ∧
          ∑ k, a i k * f k = C (R : ℤ) * X i ^ (M + m)

def _root_.ArithmeticCore.V.Vojta.Gaussian2.HomogeneousHeightLowerBound : Prop :=
  ∀ (g m : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι ℤ),
    card ι + card κ + m ≤ g → (∀ k, (f k).IsHomogeneous m ∧ ArithmeticCore.V.Vojta.Bounded2 g (f k)) →
    (∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) →
      ∀ (F : Type) [Field F] [NumberField F] (x : ι → F),
        m * logHeight x ≤ logHeight (fun k => aeval x (f k)) + G g * finrank ℚ F

def _root_.ArithmeticCore.V.Vojta.Gaussian2.IsDualFrame (P : Pair) (T : Fin P.n → Fin (P.M + 1)) : Prop :=
  ∀ i j, P.derivBasis j (P.x (T i)) = if i = j then 1 else 0

def _root_.ArithmeticCore.V.Vojta.Gaussian2.FrameHeightBound : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
    (u : B → Fin P.n → P.K), ArithmeticCore.V.Vojta.PairBounded2 g P T → ArithmeticCore.V.Vojta.Gaussian2.IsDualFrame P T →
    card B ≤ g → (∀ β i, ArithmeticCore.V.Vojta.QuotOfSize2 g P.x (u β i)) → (∀ β, P.logWronskian (u β) ≠ 0) →
    ∃ 𝒢 : Finset P.K, ArithmeticCore.V.Vojta.Field.SmallAlgSet (G g) (P.x ∘ T) 𝒢 ∧
      ∀ (F : Type) [Field F] [NumberField F] (z : ArithmeticCore.V.RationalPoint2 P.K F), (∀ f ∈ 𝒢, f ∈ z.A) →
        (ArithmeticCore.V.Vojta.HasSmallPolynomialRelation (G g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
          ArithmeticCore.V.localHeightSum (fun β => z.val (P.logWronskian (u β))) (fun β i => z.val (u β i)) a b ≤
            (1 / (g + 1) : ℝ) * logHeight (fun i => z.val (P.x i)) +
              G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def boundedPeriodFrameConstruction : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (𝒞 : ArithmeticCore.V.importedCharts.ChartPresentation P m k f), f ≠ 0 → ArithmeticCore.V.Vojta.PairBounded2 g P T →
    ArithmeticCore.V.Vojta.Gaussian2.IsDualFrame P T → ArithmeticCore.V.Vojta.PeriodRepresentationSized g 𝒞 →
    ∃ (n R : ℕ) (u : Fin n → Fin P.n → P.K) (𝒢 : Finset P.K), n + R ≤ G g ∧
      ArithmeticCore.V.Vojta.Field.SmallAlgSet (G g) (P.x ∘ T) 𝒢 ∧ (∀ i, f i ∈ 𝒢) ∧ 0 < R ∧
      (∀ a i, ArithmeticCore.V.Vojta.QuotOfSize2 g P.x (u a i)) ∧
      (∀ a, P.logWronskian (u a) ≠ 0) ∧
      ∀ (F : Type) [Field F] [NumberField F] (z : ArithmeticCore.V.RationalPoint2 P.K F), (∀ y ∈ 𝒢, y ∈ z.A) →
        (fun i => z.val (f i)) ≠ 0 ∧ (∀ a, z.val (P.logWronskian (u a)) ≠ 0) ∧
        (∀ a i, z.val (u a i) ≠ 0) ∧ (∃ j, aeval (fun b => z.val (P.x b)) (P.g j) ≠ 0) ∧
        ∃ (infSelector : Fin m → InfinitePlace F → Fin n) (finSelector : Fin m → FinitePlace F → Fin n),
          ArithmeticCore.V.importedCharts.LocalChartBounds k R (fun i => z.val (f i)) (fun b => z.val (P.x b))
            (fun a => z.val (P.logWronskian (u a))) (fun a i => z.val (u a i))
            (ArithmeticCore.V.importedCharts.IsBadPlace2 P fun b => z.val (P.x b)) infSelector finSelector

def specializedPeriodHeightBound : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (𝒞 : ArithmeticCore.V.importedCharts.ChartPresentation P m k f) (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K),
    ArithmeticCore.V.Vojta.Gaussian2.IsDualFrame P T → ArithmeticCore.V.Vojta.PairBounded2 g P T →
        ArithmeticCore.V.Vojta.PeriodRepresentationSized g 𝒞 →
    (∀ i, ArithmeticCore.V.Vojta.Bounded2 g (p i)) →
    (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), ArithmeticCore.V.Vojta.Specialises2 P.x y →
      ArithmeticCore.V.Vojta.HasSmallPolynomialRelation (G g) (y ∘ T) ∨
        logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.truncCount2 y +
          (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
            G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def _root_.ArithmeticCore.V.Vojta.Derivative2.RootHeightBound : Prop :=
  ∀ (g : ℕ) (F τ : Type) [Field F] [NumberField F] [Fintype τ] (w : τ → F) (x : F)
    (R : Polynomial (MvPolynomial τ ℤ)), ArithmeticCore.V.Vojta.UnivariateCoefficientBound g R →
    (∃ k, aeval w (R.coeff k) ≠ 0) →
    R.eval₂ (aeval w).toRingHom x = 0 → ht x ≤ G g * (1 + ∑ l, ht (w l))

def _root_.ArithmeticCore.V.Vojta.Derivative2.SpecialisationHeightBound : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (f : Fin (P.n + 1) → P.K),
    ArithmeticCore.V.Vojta.PairBounded2 g P T → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, ArithmeticCore.V.Vojta.QuotOfSize2 g P.x (f i / f 0)) →
    ∃ (p : Fin (P.n + 1) → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K),
      (∀ i, ArithmeticCore.V.Vojta.Bounded2 (G g) (p i) ∧ q * f i = aeval P.x (p i)) ∧
      ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), ArithmeticCore.V.Vojta.Specialises2 P.x y →
        ArithmeticCore.V.Vojta.HasSmallPolynomialRelation (G g) (y ∘ T) ∨
          logHeight y ≤ G g * (finrank ℚ F + logHeight fun i => aeval y (p i))

def _root_.ArithmeticCore.V.Vojta.Derivative2.ExceptionalOrHeightBound (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K)
    (𝒞 : ArithmeticCore.V.importedCharts.ChartPresentation P m 0 f), ArithmeticCore.V.Vojta.PairBounded2 g P T →
        ArithmeticCore.V.Vojta.PeriodRepresentationSized g 𝒞 →
    (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, ArithmeticCore.V.Vojta.QuotOfSize2 g P.x (f i / f 0)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), ArithmeticCore.V.Vojta.Specialises2 P.x y →
      ArithmeticCore.V.Vojta.HasSmallPolynomialRelation (e g) (y ∘ T) ∨
        logHeight y / finrank ℚ F ≤
          e g * P.truncCount2 y + C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def _root_.ArithmeticCore.V.Vojta.Derivative2.DiscriminantHeightBound3 (A e : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K)
    (𝒞 : ArithmeticCore.V.importedCharts.ChartPresentation P m 0 f), ArithmeticCore.V.Vojta.PairBounded2 g P T →
        ArithmeticCore.V.Vojta.PeriodRepresentationSized g 𝒞 →
    (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, ArithmeticCore.V.Vojta.QuotOfSize2 g P.x (f i / f 0)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), ArithmeticCore.V.Vojta.Specialises2 P.x y →
      ArithmeticCore.V.Vojta.HasSmallPolynomialRelation (e (g + finrank ℚ F)) (y ∘ T) ∨ logHeight y / finrank ℚ F ≤
        A g * (P.truncCount2 y + Real.log |(discr F : ℝ)| / finrank ℚ F) + e (g + finrank ℚ F)

end ArithBounds.EffectiveChain
