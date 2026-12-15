/- Reading edition
Defines intermediate arithmetic and geometric statements and combines them with three
additional hypotheses to exclude polynomial bijections from ℚ² to ℚ.
-/

module
public import Mathlib

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.RationalValues2
open Polynomial IntermediateField

def NoPolynomialRationalPairing : Prop := ∀ f : MvPolynomial (Fin 2) ℚ,
  ¬ Function.Bijective fun z : ℚ × ℚ => MvPolynomial.eval ![z.1, z.2] f

def OddPowerInjectionAbove (N : ℕ) : Prop := ∀ n : ℕ, Odd n → N < n → Function.Injective fun z : ℚ × ℚ => z.1 ^ n + 3 * z.2 ^ n

abbrev BivariateRatPolynomial : Type := ℚ[X][X]

def ev (f : BivariateRatPolynomial) (z : ℚ × ℚ) : ℚ := f.evalEval z.1 z.2

structure TwoVariableDifferentialCoordinates (K : Type) [Field K] [CharZero K] where
  x : K
  y : K
  D₁ : Derivation ℚ K K
  D₂ : Derivation ℚ K K
  independent : AlgebraicIndependent ℚ ![x, y]
  logDeriv6 : ∀ z : K, IsAlgebraic ℚ⟮x, y⟯ z
  dual : D₁ x = 1 ∧ D₁ y = 0 ∧ D₂ x = 0 ∧ D₂ y = 1

section Defs
variable {K : Type} [Field K] [CharZero K]

def TwoVariableDifferentialCoordinates.jacobian4 (P : TwoVariableDifferentialCoordinates K) (u v : K) : K := P.D₁ u * P.D₂ v - P.D₂ u * P.D₁ v

def TwoVariableDifferentialCoordinates.evalPolynomial (P : TwoVariableDifferentialCoordinates K) (g : BivariateRatPolynomial) : K := aevalAeval P.x P.y g

def HasTranscendentalResidue2 (O : ValuationSubring K) (z : K) : Prop := ∀ p : ℚ[X], p ≠ 0 → O.valuation (aeval z p) = 1

def IsNontrivialWithTranscendentalResidue (O : ValuationSubring K) : Prop := O ≠ ⊤ ∧ ∃ z, HasTranscendentalResidue2 O z

def TwoVariableDifferentialCoordinates.RegularAt2 (P : TwoVariableDifferentialCoordinates K) (O : ValuationSubring K) (m : ℕ) (φ : K) : Prop :=
  ∃ u ∈ O, ∃ v ∈ O, ∃ c ∈ O, φ = c * P.jacobian4 u v ^ m

def TwoVariableDifferentialCoordinates.HasSmallLogJacobianExpansion (P : TwoVariableDifferentialCoordinates K) (O : ValuationSubring K) (φ : K) : Prop := ∃ (n : ℕ) (c u v : Fin n → K),
  (∀ i, O.valuation (c i) < 1) ∧ φ = ∑ i, c i * (P.jacobian4 (u i) (v i) / (u i * v i))
end Defs

def partialX (G : BivariateRatPolynomial) : BivariateRatPolynomial := ∑ n ∈ G.support, monomial n (derivative (G.coeff n))

def IsSmoothPlaneCurve (G : BivariateRatPolynomial) : Prop := ∃ p q r : BivariateRatPolynomial, p * partialX G + q * derivative G + r * G = 1

def FiberDifferentialAtInfinity (G A : BivariateRatPolynomial) : Prop := A.natDegree < G.natDegree ∧ ∀ (Ω : Type) [Field Ω] [CharZero Ω]
  (O : ValuationSubring Ω) (x ρ : Ω), (∀ q : ℚ, (q : Ω) ∈ O) → x ∉ O → aevalAeval x ρ G = 0 →
    O.valuation (x * aevalAeval x ρ A / aevalAeval x ρ (derivative G)) < 1

def Good (f : BivariateRatPolynomial) (a : ℚ) : Prop := IsSmoothPlaneCurve (f - C (C a)) ∧ ∃ A₁ A₂ : BivariateRatPolynomial, FiberDifferentialAtInfinity (f - C (C a)) A₁ ∧
  FiberDifferentialAtInfinity (f - C (C a)) A₂ ∧ ∃ (Ω : Type) (_ : Field Ω) (_ : CharZero Ω) (x ρ : Ω), aevalAeval x ρ f = (a : Ω) ∧
    Transcendental ℚ (aevalAeval x ρ A₂ / aevalAeval x ρ A₁)

abbrev E : Type := FractionRing BivariateRatPolynomial

def ι (g : BivariateRatPolynomial) : E := algebraMap BivariateRatPolynomial E g

def IsRelativelyAlgebraicallyClosed (f : BivariateRatPolynomial) : Prop := ∀ z : E, IsAlgebraic ℚ⟮ι f⟯ z → z ∈ ℚ⟮ι f⟯

def IsGenericPlaceAtInfinity (f : BivariateRatPolynomial) (O : ValuationSubring E) : Prop := (∀ c ∈ ℚ⟮ι f⟯, c ∈ O) ∧ ι (C X) ∉ O

def IsIndependentFamilyBoundedAtInfinity (f : BivariateRatPolynomial) (φ : Fin f.natDegree → BivariateRatPolynomial) : Prop := LinearIndependent ℚ⟮ι f⟯ (fun i => ι (φ i)) ∧
  (∃ i, φ i = C X) ∧ ∀ i O, IsGenericPlaceAtInfinity f O → ι (φ i) / ι (C X) ∈ O

def GenericDifferentialAtInfinity (f A : BivariateRatPolynomial) : Prop := ∀ O, IsGenericPlaceAtInfinity f O → O.valuation (ι (C X) * ι A / ι (derivative f)) < 1

def CubeTwistFiniteness (f : BivariateRatPolynomial) (a b : ℚ) (H : BivariateRatPolynomial) : Prop := ∀ c : ℚ, c ≠ 0 →
  {z : ℚ × ℚ | ev H z ≠ 0 ∧ ∃ s : ℚ, c * s ^ 3 * (ev f z - b) = ev f z - a}.Finite

def RegularFormsPointFiniteness : Prop := ∀ (K : Type) [Field K] [CharZero K] (P : TwoVariableDifferentialCoordinates K) (s : K) (m : ℕ) (φ : Fin 3 → K),
  ℚ⟮P.x, P.y, s⟯ = ⊤ → AlgebraicIndependent ℚ ![φ 1 / φ 0, φ 2 / φ 0] →
  (∀ i O, IsNontrivialWithTranscendentalResidue O → P.RegularAt2 O m (φ i)) → ∃ H : BivariateRatPolynomial, H ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F],
    {p : Fin 3 → F | (∀ R : MvPolynomial (Fin 3) ℚ, MvPolynomial.aeval ![P.x, P.y, s] R = 0 →
      MvPolynomial.aeval p R = 0) ∧ aevalAeval (p 0) (p 1) H ≠ 0}.Finite

def LogDerivativeIntegralityUnderAlgebraicity : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (O : ValuationSubring M)
  (K₀ : IntermediateField ℚ M) (D : Derivation ℚ M M), (∀ q : ℚ, (q : M) ∈ O) → (∀ g ∈ K₀, D g / g ∈ O) →
    ∀ z : M, IsAlgebraic K₀ z → D z / z ∈ O

def FunctionFieldIntegralDichotomy : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (x : K), Transcendental k x →
  FiniteDimensional k⟮x⟯ K → (∀ z : K, IsAlgebraic k z → ∃ c : k, algebraMap k K c = z) →
  (∃ φ : Fin (Module.finrank k⟮x⟯ K) → K, LinearIndependent k φ ∧ (∃ i, φ i = x) ∧ ∀ i,
    IsIntegral (Algebra.adjoin k {x}) (φ i) ∧ IsIntegral (Algebra.adjoin k {x⁻¹}) (φ i / x)) ∨
  ∃ α : Fin 2 → K, LinearIndependent k α ∧ ∀ i, (∀ g : K, IsIntegral (Algebra.adjoin k {x}) g →
    (Algebra.trace k⟮x⟯ K (α i * g) : K) ∈ Algebra.adjoin k {x}) ∧ ∀ O : ValuationSubring K,
      (∀ c : k, algebraMap k K c ∈ O) → x ∉ O → O.valuation (x * α i) < 1

def PrimitiveSumRadicalBound (A : ℕ) : Prop := ∀ (r : ℕ) (x : Fin r → ℤ), r = 3 ∨ r = 4 → ∑ i, x i = 0 →
  (∀ I : Finset (Fin r), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, x i ≠ 0) → Finset.univ.gcd x = 1 →
    ∀ i, |(x i : ℝ)| ≤ Real.exp A * (∏ p ∈ (∏ j, x j).natAbs.primeFactors, (p : ℝ)) ^ 4

def RadicalToPowerInjectivity : Prop := ∀ A : ℕ, PrimitiveSumRadicalBound A → OddPowerInjectionAbove (24 + 2 * A)

def Estimates5 : Prop := ∀ f : MvPolynomial (Fin 2) ℚ, (Function.Bijective fun z : ℚ × ℚ => MvPolynomial.eval ![z.1, z.2] f) →
  ∃ g : BivariateRatPolynomial, g.Monic ∧ 2 ≤ g.natDegree ∧ Function.Bijective (ev g)

def LocalRootSeriesApproximation : Prop := ∀ R : BivariateRatPolynomial, R.Monic → (R.map (evalRingHom 0)).Separable →
  ∃ η : Fin R.natDegree → PowerSeries ℂ, (∀ i, aevalAeval PowerSeries.X (η i) R = 0) ∧ ∀ M : ℕ, ∃ B δ : ℝ, 0 < δ ∧
    ∀ s θ : ℂ, ‖s‖ ≤ δ → aevalAeval s θ R = 0 → ∃ i, ‖θ - (PowerSeries.trunc M (η i)).eval s‖ ≤ B * ‖s‖ ^ M ∧
      ∀ θ' : ℂ, aevalAeval s θ' R = 0 → ‖θ' - θ‖ ≤ δ → θ' = θ

def ShortIntervalApproximationBound : Prop := ∀ (η : PowerSeries ℂ) (e D W : ℕ), 0 < D → (∃ j, e < j ∧ PowerSeries.coeff j η ≠ 0) →
  ∃ M₀ : ℕ, ∀ M, M₀ ≤ M → ∀ B : ℝ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ T ⊆ Finset.Icc n (n + W), (∀ l ∈ T, ∃ m : ℤ,
    ‖(m : ℂ) / (D * l ^ e) - (PowerSeries.trunc M η).eval (1 / l : ℂ)‖ ≤ B * (1 / l : ℝ) ^ M) → T.card ≤ e + 1

def InfiniteRootlessSpecializations : Prop := ∀ R : BivariateRatPolynomial, R.Monic → (∀ q : ℚ[X], R.eval q ≠ 0) → {s : ℚ | ∀ θ, R.evalEval s θ ≠ 0}.Infinite

def RootlessSpecializationReduction : Prop := LocalRootSeriesApproximation → ShortIntervalApproximationBound → InfiniteRootlessSpecializations

def SurjectivityToClosedReduction : Prop := InfiniteRootlessSpecializations → ∀ f : BivariateRatPolynomial, Function.Surjective (ev f) → IsRelativelyAlgebraicallyClosed f

def GenericFiberDichotomy : Prop := ∀ f : BivariateRatPolynomial, f.Monic → 1 ≤ f.natDegree → IsRelativelyAlgebraicallyClosed f → (∃ φ, IsIndependentFamilyBoundedAtInfinity f φ) ∨
  ∃ A : Fin 2 → BivariateRatPolynomial, LinearIndependent ℚ⟮ι f⟯ (fun i => ι (A i)) ∧ ∀ i, GenericDifferentialAtInfinity f (A i)

def IntegralToGenericFiberDichotomy : Prop := FunctionFieldIntegralDichotomy → GenericFiberDichotomy

def WronskianCriterion : Prop := ∀ (K : Type) [Field K] [CharZero K] (D : Derivation ℚ K K) (n : ℕ) (φ : Fin n → K),
  (∀ c : Fin n → K, (∀ i, D (c i) = 0) → ∑ i, c i * φ i = 0 → c = 0) ↔
    (Matrix.of fun j i : Fin n => D^[j] (φ i)).det ≠ 0

def GenericFiberDerivation : Prop := ∀ f : BivariateRatPolynomial, 1 ≤ f.natDegree → IsRelativelyAlgebraicallyClosed f → ∃ D : Derivation ℚ E E, D (ι (C X)) = 1 ∧
  (∀ g, D (ι g) * ι (derivative f) = ι (partialX g * derivative f - derivative g * partialX f)) ∧ ∀ z, D z = 0 ↔ z ∈ ℚ⟮ι f⟯

def SeparatingWronskianCoefficientsExist : Prop := ∀ (K : Type) [Field K] [CharZero K] (D : Derivation ℚ K K) (k : IntermediateField ℚ K) (n : ℕ)
  (φ : Fin (n + 1) → K), (∀ z, D z = 0 ↔ z ∈ k) → LinearIndependent k φ → ∃ c : Fin (n + 1) → K,
    (∀ j < n, ∑ i, c i * D^[j] (φ i) = 0) ∧ ∑ i, c i * D^[n] (φ i) ≠ 0 ∧ ∀ (Ω : Type) [Field Ω] [Algebra K Ω]
      (γ : Fin (n + 1) → Ω), γ ≠ 0 → (∀ i, IsAlgebraic k (γ i)) → ∑ i, algebraMap K Ω (c i) * γ i ≠ 0

def WronskianToSeparatingCoefficients : Prop := WronskianCriterion → SeparatingWronskianCoefficientsExist

def AlgebraicResidueAtInfinity : Prop := ∀ (f φ : BivariateRatPolynomial), f.Monic → 1 ≤ f.natDegree → (∀ O, IsGenericPlaceAtInfinity f O → ι φ / ι (C X) ∈ O) →
  ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra E Ω] (O : ValuationSubring Ω) (x ρ : Ω),
    (∀ c : E, algebraMap E Ω c ∈ O) → x ∉ O → aevalAeval x ρ f = algebraMap E Ω (ι f) →
      ∃ γ : Ω, IsAlgebraic ℚ⟮ι f⟯ γ ∧ O.valuation (aevalAeval x ρ φ / x - γ) < 1

def IntersectionRankAtInfinity : Prop := ∀ (K : Type) [Field K] [CharZero K] (F Φ : K[X][X]), F.Monic →
  (∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra K Ω] (O : ValuationSubring Ω) (x ρ : Ω),
    (∀ c : K, algebraMap K Ω c ∈ O) → x ∉ O → aevalAeval x ρ F = 0 → O.valuation (aevalAeval x ρ Φ / x) = 1) →
  Module.finrank K (K[X][X] ⧸ Ideal.span {F, Φ}) = F.natDegree

def DerivationTaylorHomExists : Prop := ∀ (K : Type) [Field K] [CharZero K] (D : Derivation ℚ K K), ∃ τ : K →+* PowerSeries K,
  ∀ z n, PowerSeries.coeff n (τ z) = D^[n] z / n.factorial

def SecondPointFromIntersectionRank : Prop := ∀ (K : Type) [Field K] (F Φ : K[X][X]) (x : K) (η : PowerSeries K) (n : ℕ),
  aevalAeval (PowerSeries.C x + PowerSeries.X) η F = 0 →
  (derivative F).evalEval x (PowerSeries.constantCoeff η) ≠ 0 →
  (aevalAeval (PowerSeries.C x + PowerSeries.X) η Φ).order = n →
  Module.finrank K (K[X][X] ⧸ Ideal.span {F, Φ}) = n + 1 →
  ∃ x' y' : K, F.evalEval x' y' = 0 ∧ (x', y') ≠ (x, PowerSeries.constantCoeff η)

def NoninjectivityOfBoundedFamily : Prop := ∀ (f : BivariateRatPolynomial) (φ : Fin f.natDegree → BivariateRatPolynomial), f.Monic → IsRelativelyAlgebraicallyClosed f → IsIndependentFamilyBoundedAtInfinity f φ →
  ¬ Function.Injective (ev f)

def BoundedFamilyReduction : Prop := GenericFiberDerivation → SeparatingWronskianCoefficientsExist → AlgebraicResidueAtInfinity → IntersectionRankAtInfinity → DerivationTaylorHomExists → SecondPointFromIntersectionRank → NoninjectivityOfBoundedFamily

def FiniteSingularFibers : Prop := ∀ f : BivariateRatPolynomial, {a : ℚ | ¬ IsSmoothPlaneCurve (f - C (C a))}.Finite

def MonicSmoothDerivativeBezout : Prop := ∀ G : BivariateRatPolynomial, G.Monic → IsSmoothPlaneCurve G → ∃ (w : ℚ[X]) (p q : BivariateRatPolynomial), w ≠ 0 ∧ p * G + q * derivative G = C w

def FiniteExceptionalDifferentialFibers : Prop := ∀ f A : BivariateRatPolynomial, f.Monic → 1 ≤ f.natDegree → GenericDifferentialAtInfinity f A →
  {a : ℚ | ¬ FiberDifferentialAtInfinity (f - C (C a)) (A %ₘ (f - C (C a)))}.Finite

def CofiniteGoodFibers : Prop := ∀ (f : BivariateRatPolynomial) (A : Fin 2 → BivariateRatPolynomial), f.Monic → 1 ≤ f.natDegree → IsRelativelyAlgebraicallyClosed f →
  LinearIndependent ℚ⟮ι f⟯ (fun i => ι (A i)) → (∀ i, GenericDifferentialAtInfinity f (A i)) → {a : ℚ | ¬ Good f a}.Finite

def GoodFiberReduction : Prop := GenericFiberDerivation → FiniteSingularFibers → MonicSmoothDerivativeBezout → FiniteExceptionalDifferentialFibers → CofiniteGoodFibers

def Lift : Prop := ∀ (K : Type) [Field K] [CharZero K] (P : TwoVariableDifferentialCoordinates K) (O : ValuationSubring K),
  ∃ (P' : TwoVariableDifferentialCoordinates (AlgebraicClosure K)) (O' : ValuationSubring (AlgebraicClosure K)), P'.x = algebraMap K _ P.x ∧
    P'.y = algebraMap K _ P.y ∧ O'.comap (algebraMap K _) = O ∧ ∀ z, P'.D₁ (algebraMap K _ z) = algebraMap K _ (P.D₁ z) ∧
      P'.D₂ (algebraMap K _ z) = algebraMap K _ (P.D₂ z)

def UniformizerWithAlgebraicGenerationExists : Prop := ∀ (K : Type) [Field K] [CharZero K] (P : TwoVariableDifferentialCoordinates K) (O : ValuationSubring K) (z : K),
  FiniteDimensional ℚ⟮P.x, P.y⟯ K → O ≠ ⊤ → HasTranscendentalResidue2 O z → ∃ π : K, π ≠ 0 ∧ O.valuation π < 1 ∧
    (∀ w, O.valuation w < 1 → w / π ∈ O) ∧ ∀ w : K, IsAlgebraic ℚ⟮π, z⟯ w

def Frame : Prop := ∀ (K : Type) [Field K] [CharZero K] (P : TwoVariableDifferentialCoordinates K) (O : ValuationSubring K),
  FiniteDimensional ℚ⟮P.x, P.y⟯ K → IsNontrivialWithTranscendentalResidue O → ∃ u ∈ O, ∃ v ∈ O, ∃ (P' : TwoVariableDifferentialCoordinates (AlgebraicClosure K))
    (O' : ValuationSubring (AlgebraicClosure K)), P'.x = algebraMap K _ P.x ∧ P'.y = algebraMap K _ P.y ∧
      O'.comap (algebraMap K _) = O ∧ ∀ φ : K, P'.HasSmallLogJacobianExpansion O' (algebraMap K _ φ) → ∃ c ∈ O, φ = c * P.jacobian4 u v

def ValuationFrameReduction : Prop := LogDerivativeIntegralityUnderAlgebraicity → Lift → UniformizerWithAlgebraicGenerationExists → Frame

def VerticalLogJacobianExpansion : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (P : TwoVariableDifferentialCoordinates M) (O : ValuationSubring M)
  (G A : BivariateRatPolynomial), G.Monic → IsSmoothPlaneCurve G → FiberDifferentialAtInfinity G A → (∀ q : ℚ, (q : M) ∈ O) → ¬ HasTranscendentalResidue2 O P.x → P.HasSmallLogJacobianExpansion O (P.evalPolynomial A / P.evalPolynomial G)

def VerticalExpansionReduction : Prop := MonicSmoothDerivativeBezout → VerticalLogJacobianExpansion

def HorizontalLogJacobianExpansion : Prop := ∀ (M : Type) [Field M] [CharZero M] (P : TwoVariableDifferentialCoordinates M) (O : ValuationSubring M) (G A : BivariateRatPolynomial),
  G.Monic → IsSmoothPlaneCurve G → FiberDifferentialAtInfinity G A → O ≠ ⊤ → HasTranscendentalResidue2 O P.x → 1 ≤ O.valuation (P.evalPolynomial G) → P.HasSmallLogJacobianExpansion O (P.evalPolynomial A / P.evalPolynomial G)

def HorizontalExpansionReduction : Prop := MonicSmoothDerivativeBezout → HorizontalLogJacobianExpansion

def CubicCoverRegularity : Prop := ∀ (K : Type) [Field K] [CharZero K] (P : TwoVariableDifferentialCoordinates K) (s : K) (f A₁ A₂ B : BivariateRatPolynomial) (a b : ℚ),
  FiniteDimensional ℚ⟮P.x, P.y⟯ K → f.Monic → a ≠ b → s ^ 3 * (P.evalPolynomial f - b) = P.evalPolynomial f - a → IsSmoothPlaneCurve (f - C (C a)) →
  IsSmoothPlaneCurve (f - C (C b)) → FiberDifferentialAtInfinity (f - C (C a)) A₁ → FiberDifferentialAtInfinity (f - C (C a)) A₂ → FiberDifferentialAtInfinity (f - C (C b)) B →
  ∀ O, IsNontrivialWithTranscendentalResidue O → P.RegularAt2 O 3 (P.evalPolynomial (A₁ * A₂ * B) / ((P.evalPolynomial f - a) ^ 2 * (P.evalPolynomial f - b)))

def CubicCoverRegularityReduction : Prop := MonicSmoothDerivativeBezout → Frame → VerticalLogJacobianExpansion → HorizontalLogJacobianExpansion → CubicCoverRegularity

def GenericCubicCoverExists : Prop := ∀ (f : BivariateRatPolynomial) (a b : ℚ), f.Monic → 1 ≤ f.natDegree → a ≠ b → IsSmoothPlaneCurve (f - C (C a)) →
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (P : TwoVariableDifferentialCoordinates K) (s : K), ℚ⟮P.x, P.y, s⟯ = ⊤ ∧
    FiniteDimensional ℚ⟮P.x, P.y⟯ K ∧ s ^ 3 * (P.evalPolynomial f - b) = P.evalPolynomial f - a ∧ ∀ (F : Type) [Field F] [CharZero F]
      (p : Fin 3 → F), p 2 ^ 3 * (aevalAeval (p 0) (p 1) f - b) = aevalAeval (p 0) (p 1) f - a →
        ∀ R : MvPolynomial (Fin 3) ℚ, MvPolynomial.aeval ![P.x, P.y, s] R = 0 → MvPolynomial.aeval p R = 0

def IndependenceFromTranscendentalRatio : Prop := ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [CharZero Ω] (P : TwoVariableDifferentialCoordinates K) (x ρ : Ω)
  (U V W : BivariateRatPolynomial), U ≠ 0 → aevalAeval x ρ U = 0 → Transcendental ℚ (aevalAeval x ρ V / aevalAeval x ρ W) →
    AlgebraicIndependent ℚ ![P.evalPolynomial U / P.evalPolynomial W, P.evalPolynomial V / P.evalPolynomial W]

def CubeTwistFinitenessOfGoodFibers : Prop := ∀ (f : BivariateRatPolynomial) (a b : ℚ), f.Monic → 1 ≤ f.natDegree → a ≠ b → Good f a → Good f b →
  ∃ H : BivariateRatPolynomial, H ≠ 0 ∧ CubeTwistFiniteness f a b H

def CubeTwistFinitenessReduction : Prop := RegularFormsPointFiniteness → CubicCoverRegularity → GenericCubicCoverExists → IndependenceFromTranscendentalRatio → CubeTwistFinitenessOfGoodFibers

def CurveImageTrichotomy : Prop := ∀ (f G : BivariateRatPolynomial) (a b : ℚ), Irreducible G → a ≠ b → (ev f '' {z | ev G z = 0}).Finite ∨
  (ev f '' {z | ev G z = 0})ᶜ.Finite ∨ ∃ R : BivariateRatPolynomial, R.Monic ∧ Irreducible R ∧ 2 ≤ R.natDegree ∧
    {z | ev G z = 0 ∧ ∀ θ, R.evalEval ((ev f z - a) / (ev f z - b)) θ ≠ 0}.Finite

def CubicSubstitutionRigidity : Prop := ∀ (R : BivariateRatPolynomial) (c c' : ℚ) (q q' : ℚ[X]), R.Monic → Irreducible R → 2 ≤ R.natDegree → c ≠ 0 →
  c' ≠ 0 → aevalAeval (C c * X ^ 3) q R = 0 → aevalAeval (C c' * X ^ 3) q' R = 0 → ∃ r : ℚ, c = c' * r ^ 3

def CubeTwistFinitenessToNonbijectivity : Prop := ∀ (f H : BivariateRatPolynomial) (a b : ℚ), a ≠ b → H ≠ 0 → CubeTwistFiniteness f a b H → ¬ Function.Bijective (ev f)

def CubeTwistObstructionReduction : Prop := InfiniteRootlessSpecializations → CurveImageTrichotomy → CubicSubstitutionRigidity → CubeTwistFinitenessToNonbijectivity

structure RationalValuesReductionInputs : Prop where
  monic_bijection_reduction : Estimates5
  local_root_approx : LocalRootSeriesApproximation
  short_interval_approximation_bound : ShortIntervalApproximationBound
  rootless_specialization : RootlessSpecializationReduction
  surjectivity_to_closed : SurjectivityToClosedReduction
  integral_to_generic_fiber_dichotomy : IntegralToGenericFiberDichotomy
  wronskian_criterion3 : WronskianCriterion
  generic_fiber_derivation : GenericFiberDerivation
  separating_coeffs_of_wronskian : WronskianToSeparatingCoefficients
  algebraic_residue_at_infinity : AlgebraicResidueAtInfinity
  intersection_rank_at_infinity : IntersectionRankAtInfinity
  taylor : DerivationTaylorHomExists
  second_point_from_intersection_rank : SecondPointFromIntersectionRank
  bounded_family_reduction2 : BoundedFamilyReduction
  finite_singular_fibers : FiniteSingularFibers
  simple : MonicSmoothDerivativeBezout
  finite_exceptional_differential_fibers : FiniteExceptionalDifferentialFibers
  good_fiber_reduction : GoodFiberReduction
  lift : Lift
  exists_uniformizer_with_algebraic_generation : UniformizerWithAlgebraicGenerationExists
  matAct : ValuationFrameReduction
  vertical_expansion : VerticalExpansionReduction
  horizontal_expansion_reduction : HorizontalExpansionReduction
  cubic_cover_regularity_reduction : CubicCoverRegularityReduction
  cover : GenericCubicCoverExists
  independent : IndependenceFromTranscendentalRatio
  cube_twist_finiteness_reduction : CubeTwistFinitenessReduction
  curve_image_trichotomy : CurveImageTrichotomy
  cubic_substitution_rigidity : CubicSubstitutionRigidity
  nonbijectivity_reduction : CubeTwistObstructionReduction

theorem RationalValuesReductionInputs.top (h : RationalValuesReductionInputs) (L : RegularFormsPointFiniteness) (I : LogDerivativeIntegralityUnderAlgebraicity) (R : FunctionFieldIntegralDichotomy) : NoPolynomialRationalPairing := by
  intro f hf
  obtain ⟨g, hm, hd, hb⟩ := h.monic_bijection_reduction f hf
  have hd' : 1 ≤ g.natDegree := by omega
  have hH := h.rootless_specialization h.local_root_approx h.short_interval_approximation_bound
  have hc := h.surjectivity_to_closed hH g hb.2
  rcases h.integral_to_generic_fiber_dichotomy R g hm hd' hc with ⟨φ, hφ⟩ | ⟨A, hA, hA'⟩
  · exact h.bounded_family_reduction2 h.generic_fiber_derivation (h.separating_coeffs_of_wronskian h.wronskian_criterion3) h.algebraic_residue_at_infinity h.intersection_rank_at_infinity h.taylor h.second_point_from_intersection_rank
      g φ hm hc hφ hb.1
  · have hfin := h.good_fiber_reduction h.generic_fiber_derivation h.finite_singular_fibers h.simple h.finite_exceptional_differential_fibers g A hm hd' hc hA hA'
    obtain ⟨a, ha⟩ := hfin.exists_notMem
    obtain ⟨b, hb'⟩ := (hfin.insert a).exists_notMem
    simp only [Set.mem_insert_iff, Set.mem_setOf_eq, not_or, not_not] at ha hb'
    obtain ⟨H, h0, hHReal⟩ := h.cube_twist_finiteness_reduction L (h.cubic_cover_regularity_reduction h.simple (h.matAct I h.lift h.exists_uniformizer_with_algebraic_generation)
      (h.vertical_expansion h.simple) (h.horizontal_expansion_reduction h.simple)) h.cover h.independent g a b hm hd' (Ne.symm hb'.1) ha hb'.2
    exact h.nonbijectivity_reduction hH h.curve_image_trichotomy h.cubic_substitution_rigidity g H a b (Ne.symm hb'.1) h0 hHReal hb

end ArithmeticCore.Deduction2.RationalValues2
