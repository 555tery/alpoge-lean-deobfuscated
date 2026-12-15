/- Reading edition
Defines the arithmetic and geometric hypotheses for reducing a uniform height bound for
nondegenerate zero-sum quadruples to polynomial estimates and exceptional configurations.
-/

import P.Arithmetic.O.OddRadicalFrameAndPowerBoundReductions
import P.Arithmetic.Q.QuadrilateralProofDependencies

noncomputable section
namespace ArithmeticCore.DiophantineExamples.Field
open Classical MvPolynomial ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth ArithmeticCore.DiophantineExamples.ExplicitInequalities2 IntermediateField NumberField Height Module
open IsDedekindDomain GaussNorm

section Inputs
def TupleHeightConductorBound (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, n ≤ g → ∀ (F : Type) [Field F] [NumberField F] (x : Fin n → F),
    (∃ H : MvPolynomial (Fin n) ℤ, H ≠ 0 ∧ Bounded2 (e g) H ∧ aeval x H = 0) ∨
    logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ (1 + 1 / (g + 1) : ℝ) *
      (∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) + C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)
def ht {F : Type} [Field F] [NumberField F] (x : F) : ℝ := logHeight₁ x / finrank ℚ F
def primeLogNormSum {F : Type} [Field F] [NumberField F] (P : HeightOneSpectrum (𝓞 F) → Prop) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : P v), Real.log (Ideal.absNorm v.asIdeal)
def LinearDiscriminantPolynomialBound (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : Polynomial ℤ, (f.map (Int.castRingHom ℚ)).Separable → ∀ H d n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F,
      Polynomial.aeval x (f.map (Int.castRingHom ℚ)) ≠ 0 →
      (((f.map (Int.castRingHom ℚ)).natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * ht x ≤
        (primeLogNormSum fun v : HeightOneSpectrum (𝓞 F) => 1 < v.valuation F x ∨
          v.valuation F (Polynomial.aeval x (f.map (Int.castRingHom ℚ))) < 1) / finrank ℚ F +
        (A f.natDegree H d n : ℝ) * (1 + Real.log |(discr F : ℝ)|)
def HeightInvariantUnderEmbedding2 : Prop := ∀ (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M] (i : F →+* M) (x : F),
  ht (i x) = ht x
def BoundedCommonExtension (G : ℕ → ℕ) : Prop := ∀ (m : ℕ) (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E],
  finrank ℚ F * finrank ℚ E ≤ m → ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : F →+* M) (_ : E →+* M),
    DegreeDiscriminantBounded m (G m * (1 + Real.log |(discr F : ℝ)| + Real.log |(discr E : ℝ)|)) M
end Inputs

def smallOrderCount {F : Type} [Field F] [NumberField F] (s : Fin 4 → F) : ℝ := primeLogNormSum fun v : HeightOneSpectrum (𝓞 F) =>
  ∃ i j, (∀ k, v.valuation F (s k) ≤ v.valuation F (s j)) ∧ v.valuation F (s i / s j) < 1 ∧
    WithZero.exp (-7 : ℤ) < v.valuation F (s i / s j)
def bound (k n d : ℕ) (G G' : ℕ → ℕ) (A : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ :=
  5 * k + d * (2 * quadraticDegreeBound n * ((Finset.range (6 * n ^ 2 + 1) ×ˢ Finset.range (d * scaledGrowthBound G n + 1)).sup fun p =>
    A p.1 (coeffHeightBound2 n) p.2 (2 * quadraticDegreeBound n)) * (1 + G' (d * scaledGrowthBound G n) * (1 + scaledGrowthBound G n)) + (scaledGrowthBound G n + auxDegreeBound3 n) ^ 7)
def HeightBoundStatement2 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (G G' : ℕ → ℕ) (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (s : Fin 4 → F), NondegenerateZeroSum s →
    (OctavicParametrization fun i => algebraMap F (AlgebraicClosure F) (s i)) ∨ logHeight s ≤ (2 * quadraticDegreeBound ((e 3 + 3) ^ 3) : ℕ) * smallOrderCount s +
      bound (C 3 (finrank ℚ F)) ((e 3 + 3) ^ 3) (finrank ℚ F) G G' A * (1 + Real.log |(discr F : ℝ)|)

section
variable (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) {k : Type} [Field k]
structure Frame (s : Fin 4 → k) (b x y : k) : Prop where
  size : Bounded2 n Ψ ∧ ∀ i j, (c i j).natAbs ≤ 2 ^ n
  exists_torsion_mul_eval_ne_zero : Irreducible (map (Int.castRingHom ℚ) Ψ)
  inf : (top Ψ).natDegree = Ψ.totalDegree ∧ (top Ψ).Separable ∧ ∀ i, IsCoprime (top Ψ) (ratio_scalar_descends c 0 1 Polynomial.X i)
  sum : ∀ j, ∑ i, c i j = 0
  jet_block_map_eq_top : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = ratio_scalar_descends c z x y
  point : NondegenerateZeroSum s ∧ (∀ i, s i = b * ratio_scalar_descends c 1 x y i) ∧ aeval ![x, y] Ψ = 0
def IsBoundedSeparablePolynomial : Prop := (f.map (Int.castRingHom ℚ)).Separable ∧ f.natDegree ≤ 6 * n ^ 2 ∧ ∀ i, |f.coeff i| ≤ coeffHeightBound2 n
variable (Φ : MvPolynomial (Fin 2) k) (Q : k → Prop)
def SingularRootsCondition : Prop := ∀ x y : k, eval ![x, y] Φ = 0 → (eval ![x, y] (pderiv 1 Φ) = 0 ∨ ∃ i, ratio_scalar_descends c 1 x y i = 0) →
  Polynomial.aeval x f = 0
structure IsPlaneCurveModel (L : Type) [Field L] [Algebra k L] (x y : L) : Prop where
  exists_torsion_mul_eval_ne_zero : Irreducible Φ ∧ Φ.totalDegree ≤ n
  inf : ∀ t : Polynomial k, t = aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) →
    t.natDegree = Φ.totalDegree ∧ t.Separable ∧ ∀ i, IsCoprime t (ratio_scalar_descends c 0 1 Polynomial.X i)
  jet_block_map_eq_top : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = ratio_scalar_descends c z x y
  cover : IsBoundedSeparablePolynomial n f ∧ SingularRootsCondition c f Φ
  field : IsCurveFunctionField k L ∧ Transcendental k x ∧ k⟮x, y⟯ = ⊤ ∧ aeval ![x, y] Φ = 0 ∧ NondegenerateZeroSum (ratio_scalar_descends c 1 x y)
def PlaceCountInequality {L : Type} [Field L] [Algebra k L] (x y : L) : Prop := ∃ (T : Finset (Valuation L Γ))
  (cl : _ → Fin 4 × Fin 7), (∀ v, v ∈ T ↔ IsGeometricValuation k v ∧ (∃ t, secondaryOrder (v t) = 1) ∧ v (Polynomial.aeval x f) < 1) ∧
  (∀ v ∈ T, (cl v).2 = 0 ∨ secondaryOrder (v (ratio_scalar_descends c 1 x y (cl v).1)) = (cl v).2) ∧
  ∑ v ∈ T, 84 / branchExponent (cl v).2 + 168 * Φ.totalDegree < 84 * Φ.totalDegree * f.natDegree
def IntegralWithBoundedCoeffs (P : MvPolynomial (Fin 2) k) : Prop := withinBounds n k Q P ∧ ∃ r : Fin n → Polynomial k,
  (∀ j, withinBounds n k Q (Polynomial.aeval (X 0) (r j))) ∧
    Φ ∣ P ^ n + ∑ j, Polynomial.aeval (X 0) (r j) * P ^ (j : ℕ) * (up f k ^ (2 * n ^ 2)) ^ (n - j)
def ExistsIntegralCertificate : Prop := ∃ (π g h A U : MvPolynomial (Fin 2) k) (r : Polynomial k)
    (E : Fin 4 → Fin 7 → Fin 7 → MvPolynomial (Fin 2) k),
  let F := up f k; let φ := F ^ (2 * n ^ 2); let Z := fun P => Φ ∣ P
  (∀ P ∈ [π, g, h], IntegralWithBoundedCoeffs n f Φ Q P) ∧ (∀ i a j, IntegralWithBoundedCoeffs n f Φ Q (E i a j)) ∧ withinBounds n k Q A ∧ withinBounds n k Q U ∧
  A.totalDegree + 2 * quadraticDegreeBound n < quadraticDegreeBound n * f.natDegree ∧ r.Monic ∧ withinBounds n k Q (Polynomial.aeval (X 0) r) ∧
  Z (U * A - Polynomial.aeval (X 0) r) ∧ Z (π ^ n - F * g * φ ^ (n - 1)) ∧ Z (∑ i, ∑ a, E i a 0 - φ - F * h) ∧
  ∀ i a, (a ≠ 0 → Z (E i a 0 * ratio_scalar_descends c 1 (X 0) (X 1) i * φ - π * E i a 1 - F * E i a 2 * φ) ∧
      Z (E i a 0 * π ^ (a : ℕ) - (ratio_scalar_descends c 1 (X 0) (X 1) i * E i a 3 + F ^ 7 * E i a 4) * φ ^ (a : ℕ))) ∧
    Z ((E i a 0 * A - F ^ quadraticDegreeBound n * E i a 6) * φ ^ (quadraticDegreeBound n / branchExponent a) - π ^ (quadraticDegreeBound n / branchExponent a) * E i a 5)
def HasBoundedFactorization (P : MvPolynomial (Fin 2) k → Prop) : Prop := ∃ r ≤ n, ∃ Φ : Fin r → MvPolynomial (Fin 2) k,
  ∏ j, Φ j = map (Int.castRingHom k) Ψ ∧ ∀ j, P (Φ j)
end

def ForallFrames (P : ∀ {F : Type} [Field F] [NumberField F], ℕ → MvPolynomial (Fin 2) ℤ → (Fin 4 → Fin 3 → ℤ) →
    (Fin 4 → F) → F → F → Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] n Ψ c (s : Fin 4 → F) b x y, Frame n Ψ c s b x y → P n Ψ c s x y

def BoundedRelationOrHeightBound : Prop := ∀ e C, TupleHeightConductorBound e C → ∀ (F : Type) [Field F] [NumberField F] (s : Fin 4 → F), NondegenerateZeroSum s →
  (∃ H : MvPolynomial (Fin 2) ℤ, H ≠ 0 ∧ Bounded2 (e 3) H ∧ aeval ![s 1 / s 0, s 2 / s 0] H = 0) ∨
    logHeight s ≤ 5 * smallOrderCount s + 5 * C 3 (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) + finrank ℚ F * 20
def FrameExistence3 : Prop := ∀ (F : Type) [Field F] [NumberField F] m (H : MvPolynomial (Fin 2) ℤ) (s : Fin 4 → F), H ≠ 0 →
  Bounded2 m H → aeval ![s 1 / s 0, s 2 / s 0] H = 0 → NondegenerateZeroSum s → ∃ Ψ c b x y, Frame ((m + 3) ^ 3) Ψ c s b x y
def ExistsSmallCoverPolynomial : Prop := ForallFrames fun n Ψ c _ _ _ => ∃ f, IsBoundedSeparablePolynomial n f ∧ SingularRootsCondition c f (map (Int.castRingHom ℂ) Ψ)
def ExistsComplexCurveModel : Prop := ForallFrames fun n Ψ c _ _ _ => ∀ f, IsBoundedSeparablePolynomial n f → SingularRootsCondition c f (map (Int.castRingHom ℂ) Ψ) →
  HasBoundedFactorization n Ψ fun Φ : MvPolynomial (Fin 2) ℂ => ∃ (L : Type) (_ : Field L) (_ : Algebra ℂ L) (x y : L), IsPlaneCurveModel n c f Φ L x y
def ApproximationDichotomy : Prop := ∀ n c f (Φ : MvPolynomial (Fin 2) ℂ) (L : Type) [Field L] [Algebra ℂ L] (x y : L),
  IsPlaneCurveModel n c f Φ L x y → PlaceCountInequality c f Φ x y ∨ OctavicParametrization fun i => algebraMap L (AlgebraicClosure L) (ratio_scalar_descends c 1 x y i)
def GrowthParametersOfFewOptimal : Prop := ∀ n c f (Φ : MvPolynomial (Fin 2) ℂ) (L : Type) [Field L] [Algebra ℂ L] (x y : L),
  IsPlaneCurveModel n c f Φ L x y → PlaceCountInequality c f Φ x y → ExistsIntegralCertificate n c f Φ fun _ => True
def GenericRelationSpecialization : Prop := ForallFrames fun {F} _ _ _ Ψ c s _ _ => ∀ (L : Type) [Field L] [CharZero L] (x y : L),
  Transcendental ℚ x → aeval ![x, y] Ψ = 0 → OctavicParametrization (ratio_scalar_descends c 1 x y) → OctavicParametrization fun i => algebraMap F (AlgebraicClosure F) (s i)
def BoundedGrowthParameterDescent : Prop := ForallFrames fun n Ψ c _ _ _ => ∀ G f, BoundedNumberFieldZero G → IsBoundedSeparablePolynomial n f →
  (HasBoundedFactorization n Ψ fun Φ : MvPolynomial (Fin 2) ℂ => ExistsIntegralCertificate n c f Φ fun _ => True) →
  ∃ (E : Type) (_ : Field E) (_ : NumberField E), DegreeDiscriminantBounded (scaledGrowthBound G n) (scaledGrowthBound G n) E ∧
    HasBoundedFactorization n Ψ fun Φ : MvPolynomial (Fin 2) E => ExistsIntegralCertificate n c f Φ fun q => logHeight₁ q ≤ scaledGrowthBound G n
def GrowthParametersMap : Prop := ∀ n c f (E M : Type) [Field E] [Field M] (i : E →+* M) Φ (Q : E → Prop) (Q' : M → Prop),
  (∀ q, Q q → Q' (i q)) → ExistsIntegralCertificate n c f Φ Q → ExistsIntegralCertificate n c f (map i Φ) Q'
def NormalizedCountUnderEmbedding : Prop := ∀ (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M] (i : F →+* M) (s : Fin 4 → F),
  (∀ k, s k ≠ 0) → smallOrderCount (i ∘ s) / finrank ℚ M ≤ smallOrderCount s / finrank ℚ F
def FrameCountHeightInequality : Prop := ForallFrames fun {F} _ _ n _ c s x y => ∀ (J : ℕ) f Φ, IsBoundedSeparablePolynomial n f → eval ![x, y] Φ = 0 →
  (ExistsIntegralCertificate n c f Φ fun q => ht q ≤ J) → Polynomial.aeval x f ≠ 0 → ht x ≤ (J + auxDegreeBound3 n) ^ 3 ∨
    quadraticDegreeBound n * (primeLogNormSum fun v : HeightOneSpectrum (𝓞 F) => 1 < v.valuation F x ∨
        v.valuation F (Polynomial.aeval x f) < 1) / finrank ℚ F + (quadraticDegreeBound n + 1) * ht x ≤
      quadraticDegreeBound n * smallOrderCount s / finrank ℚ F + (J + auxDegreeBound3 n) ^ 6 + quadraticDegreeBound n * f.natDegree * ht x
def FrameHeightBounds : Prop := ForallFrames fun {F} _ _ n _ _ s x _ => logHeight s ≤ logHeight₁ x + finrank ℚ F * (3 * n + 2) ∧
  ∀ f, IsBoundedSeparablePolynomial n f → Polynomial.aeval x f = 0 → ht x ≤ auxDegreeBound3 n

def ReductionImplication : Prop := Specialization3 → LowGenusModelExistence → QuadrilateralBound.LowGenusQuadrilateralConclusion → ApproximationDichotomy
def UniformCountReduction : Prop := ∀ e C G G' A, TupleHeightConductorBound e C → LinearDiscriminantPolynomialBound A → BoundedNumberFieldZero G → BoundedCommonExtension G' → HeightInvariantUnderEmbedding2 → BoundedRelationOrHeightBound → FrameExistence3 →
  ExistsSmallCoverPolynomial → ExistsComplexCurveModel → ApproximationDichotomy → GrowthParametersOfFewOptimal → GenericRelationSpecialization → BoundedGrowthParameterDescent → GrowthParametersMap → NormalizedCountUnderEmbedding → FrameCountHeightInequality → FrameHeightBounds → HeightBoundStatement2 e C G G' A

end ArithmeticCore.DiophantineExamples.Field
