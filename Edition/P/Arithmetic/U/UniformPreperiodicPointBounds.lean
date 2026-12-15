/- Reading edition
Formulates uniform bounds on preperiodic points of binary form maps over number fields,
with cross ratio height inputs, and assembles them into per field and degree uniform
statements, including torsion bounds for elliptic curves.
-/

module
public import P.AdditionalResults.G.GeneralizedAbcAndLogarithmicPairBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.PreperiodicPoints
open NumberField Height IsDedekindDomain Real Module MvPolynomial
variable {F : Type} [Field F]

def bracket3 (x y : Fin 2 → F) : F := x 0 * y 1 - x 1 * y 0
def crossRatio (a b c u : Fin 2 → F) : F := bracket3 a u * bracket3 b c / (bracket3 a b * bracket3 u c)
def PairwiseProjectivelyDistinct {k : ℕ} (x : Fin k → Fin 2 → F) : Prop := ∀ i j, i ≠ j → bracket3 (x i) (x j) ≠ 0
def indexedCrossRatio {k : ℕ} (x : Fin k → Fin 2 → F) (q : Fin 4 ↪ Fin k) : F := crossRatio (x (q 0)) (x (q 1)) (x (q 2)) (x (q 3))
def inverseCyclicBracketProduct {k : ℕ} (x : Fin k → Fin 2 → F) (σ : Equiv.Perm (Fin k)) : F :=
  (∏ i, bracket3 (x (σ i)) (x (σ (finRotate k i))))⁻¹

structure HomogeneousMap2 (F : Type) [Field F] (δ : ℕ) where
  form : Fin 2 → MvPolynomial (Fin 2) F
  homogeneous : ∀ e, (form e).IsHomogeneous δ
  coprime : ∀ x : Fin 2 → AlgebraicClosure F, (∀ e, aeval x (form e) = 0) → x = 0
namespace HomogeneousMap2
variable {δ : ℕ} (f : HomogeneousMap2 F δ)
def lift (x : Fin 2 → F) : Fin 2 → F := fun e => eval x (f.form e)
def isPreperiodic (x : Fin 2 → F) : Prop := x ≠ 0 ∧ ∃ i j : ℕ, i < j ∧ bracket3 (f.lift^[i] x) (f.lift^[j] x) = 0
def PreperiodicCardBound (B : ℕ) : Prop := {P : Projectivization F (Fin 2 → F) | f.isPreperiodic P.rep}.encard ≤ B
variable [NumberField F]
def size : ℝ := logHeight (fun p : Fin 2 × Fin (δ + 1) =>
  (f.form p.1).coeff (Finsupp.single (0 : Fin 2) (p.2 : ℕ) + Finsupp.single (1 : Fin 2) (δ - (p.2 : ℕ)))) + finrank ℚ F
def IsConjugateBy2 (g : HomogeneousMap2 F δ) (M : GL (Fin 2) F) : Prop := ∀ x, g.lift (M.val.mulVec x) = M.val.mulVec (f.lift x)
def IsNormalized2 : Prop := f.isPreperiodic ![0, 1] ∧ f.isPreperiodic ![1, 1] ∧ f.isPreperiodic ![1, 0]
def IsMinimalNormalized : Prop := f.IsNormalized2 ∧ ∀ g M, f.IsConjugateBy2 g M → g.IsNormalized2 → f.size ≤ g.size
def MatchedGenerated : Prop := f.IsMinimalNormalized ∧ IntermediateField.adjoin ℚ {t : F | f.isPreperiodic ![t, 1]} = ⊤
end HomogeneousMap2

def UniformDegreeBound2 : Prop := ∀ δ, 2 ≤ δ → ∀ d, ∃ B, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ f : HomogeneousMap2 F δ, f.PreperiodicCardBound B
def FixedFieldPreperiodicBound : Prop := ∀ δ, 2 ≤ δ → ∀ (F : Type) [Field F] [NumberField F], ∃ B,
    ∀ f : HomogeneousMap2 F δ, f.PreperiodicCardBound B
def EllipticTorsionBoundPerField : Prop := ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F], ∃ B : ℕ,
  ∀ (E : WeierstrassCurve F) [E.IsElliptic], {P : E.toAffine.Point | IsOfFinAddOrder P}.encard ≤ B
def EllipticTorsionDegreeUniform : Prop := ∀ d, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F], finrank ℚ F = d →
  ∀ (E : WeierstrassCurve F) [E.IsElliptic], {P : E.toAffine.Point | IsOfFinAddOrder P}.encard ≤ B

variable [NumberField F] {k : ℕ}
def crossRatioRadical (x : Fin k → Fin 2 → F) : ℝ := ∑ᶠ (v : HeightOneSpectrum (𝓞 F))
  (_ : ∃ q, v.valuation F (indexedCrossRatio x q) ≠ 1), log (Ideal.absNorm v.asIdeal)
def crossRatioHeightSum (x : Fin k → Fin 2 → F) : ℝ := ∑ q, logHeight₁ (indexedCrossRatio x q)
def IsNonzeroMultihomogeneous (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) : Prop :=
  G ≠ 0 ∧ ∀ i, G.IsWeightedHomogeneous (fun p => if p.1 = i then 1 else 0) e

def SharpDiscriminantCyclicHeightBound : Prop := ∀ k, 4 ≤ k → ∀ d, ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ)
    (e : ℕ) (C : ℝ), IsNonzeroMultihomogeneous G e ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, PairwiseProjectivelyDistinct x →
    aeval (fun p => x p.1 p.2) G ≠ 0 →
    logHeight (inverseCyclicBracketProduct x) ≤ crossRatioRadical x + ε * crossRatioHeightSum x + log |(discr F : ℝ)| + C
def CyclicHeightBound : Prop := ∀ k, 4 ≤ k → ∀ d, ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e :
    ℕ) (C : ℝ), IsNonzeroMultihomogeneous G e ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, PairwiseProjectivelyDistinct x →
    aeval (fun p => x p.1 p.2) G ≠ 0 →
    logHeight (inverseCyclicBracketProduct x) ≤ crossRatioRadical x + ε * crossRatioHeightSum x + C * (1 + log |(discr F : ℝ)|)
def CrossRatioHeightSumBound : Prop := ∀ k, 13 ≤ k → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (x : Fin k → Fin 2 → F),
  PairwiseProjectivelyDistinct x → crossRatioHeightSum x ≤ 3 * k * (k - 1) ^ 2 * (logHeight
      (inverseCyclicBracketProduct x) - crossRatioRadical x) +
    10 * k ^ 2 * crossRatioRadical x + C * finrank ℚ F
def MatchedGeneratedToUniformBound : Prop := (∀ δ, 2 ≤ δ → ∀ d, ∃ B, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ f : HomogeneousMap2 F δ, f.MatchedGenerated → f.PreperiodicCardBound B) → UniformDegreeBound2
def MinimalMapReduction : Prop := ∀ (F : Type) [Field F] [NumberField F] (δ B : ℕ), 2 ≤ B →
  (∀ f : HomogeneousMap2 F δ, f.IsMinimalNormalized → f.PreperiodicCardBound B) → ∀ f : HomogeneousMap2 F δ, f.PreperiodicCardBound B
def PreperiodicHeightBound : Prop := ∀ δ, 2 ≤ δ → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (f : HomogeneousMap2 F δ) x,
  f.isPreperiodic x → logHeight x ≤ C * f.size
def DiscriminantBoundOfGeneratorHeights : Prop := ∀ d, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (S : Set F) (J : ℝ), 1 ≤ J → (∀ t ∈ S, logHeight₁ t ≤ J) → IntermediateField.adjoin ℚ S = ⊤ → log |(discr F : ℝ)| ≤ C * J
def PreperiodicRadicalBound2 : Prop := ∀ δ, 2 ≤ δ → ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j → ∀ (F : Type) [Field F] [NumberField F]
    (f : HomogeneousMap2 F δ)
  (x : Fin (δ ^ j) → Fin 2 → F), PairwiseProjectivelyDistinct x → (∀ i, f.isPreperiodic (x i)) →
      crossRatioRadical x ≤ C * δ ^ j * j * f.size
def choice {δ : ℕ} (f : HomogeneousMap2 F δ) (u : Fin k → Fin 2 → F) (s : Fin k → Bool) : Fin k → Fin 2 → F :=
  fun i => if s i then f.lift (u i) else u i
def UniformSeparationLowerBound : Prop := ∀ δ, 2 ≤ δ → ∃ c > (0 : ℝ), ∀ k, 8 * δ ≤ k → ∀ (F : Type) [Field F]
    [NumberField F] (f : HomogeneousMap2 F δ),
  f.IsMinimalNormalized → (finrank ℚ F : ℝ) ≤ c * f.size → ∀ u : Fin k → Fin 2 → F, (∀ i, f.isPreperiodic (u i)) →
    (∀ s, PairwiseProjectivelyDistinct (choice f u s)) → ∃ s, c * k ^ 4 * f.size ≤ crossRatioHeightSum (choice f u s)
def PreperiodicPolynomialAvoidance : Prop := ∀ δ, 1 ≤ δ → ∀ k e, ∃ B, ∀ G : MvPolynomial (Fin k × Fin 2) ℤ,
    IsNonzeroMultihomogeneous G e →
  ∀ (F : Type) [Field F] [NumberField F] (f : HomogeneousMap2 F δ), ¬ f.PreperiodicCardBound B → ∃ u : Fin k → Fin 2 → F,
    (∀ i, f.isPreperiodic (u i)) ∧ ∀ s, PairwiseProjectivelyDistinct (choice f u s) ∧ aeval (fun p => choice f u s p.1 p.2) G ≠ 0
def BoundedHeightFiniteness2 : Prop := ∀ (d : ℕ) (J : ℝ), ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  {t : F | logHeight₁ t ≤ J}.encard ≤ B
def ConditionalUniformBoundReduction : Prop := SharpDiscriminantCyclicHeightBound → CrossRatioHeightSumBound →
    MatchedGeneratedToUniformBound → PreperiodicHeightBound → DiscriminantBoundOfGeneratorHeights →
    PreperiodicRadicalBound2 → UniformSeparationLowerBound → PreperiodicPolynomialAvoidance →
  BoundedHeightFiniteness2 → UniformDegreeBound2
def FixedFieldMainAssembly : Prop := CyclicHeightBound → CrossRatioHeightSumBound → MinimalMapReduction →
    PreperiodicHeightBound → PreperiodicRadicalBound2 → UniformSeparationLowerBound → PreperiodicPolynomialAvoidance →
  BoundedHeightFiniteness2 → FixedFieldPreperiodicBound
def PairHeightToCyclicHeightReduction : Prop := (StatementData.SharpDiscriminantPairHeightBound →
    SharpDiscriminantCyclicHeightBound) ∧ (StatementData.PairHeightConjecture → CyclicHeightBound)
def TorsionFromDegreeFourBound : Prop := ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F] (B : ℕ),
  (∀ f : HomogeneousMap2 F 4, f.PreperiodicCardBound B) → ∀ (E : WeierstrassCurve F) [E.IsElliptic],
    {P : E.toAffine.Point | IsOfFinAddOrder P}.encard ≤ (2 * B : ℕ)
end ArithmeticCore.PreperiodicPoints
