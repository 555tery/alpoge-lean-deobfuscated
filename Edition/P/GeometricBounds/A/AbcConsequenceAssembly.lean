/- Reading edition
Defines root factorizations, discriminant, height, ramification, and binary form
hypotheses as propositions, then assembles reduction steps into root separation, Roth
type, and Thue type conclusions.
-/

import P.GeometricBounds.R.RootDifferenceHeightStatements
import P.AbelianHeights.D.DifferentIdealAndRootDiscriminant

noncomputable section

open NumberField Height Module Polynomial

namespace ArithmeticCore.MilnorWood2.ArithmeticModel

def IsRootFactorization {R K : Type} [CommRing R] [Field K] [Algebra R K] (f : R[X]) {d : ℕ} (α : Fin d → K) : Prop :=
  f.map (algebraMap R K) = C (algebraMap R K f.leadingCoeff) * ∏ i, (X - C (α i))

def absoluteDiameter {K : Type} [Field K] {d : ℕ} (w : AbsoluteValue K ℝ) (α : Fin d → K) : ℝ :=
  ⨆ p : Fin d × Fin d, w (α p.1 - α p.2)

def four_point_height_bound {F : Type} (L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (S : Set (FinitePlace F)) : Set (FinitePlace L) :=
  {v | ∃ w ∈ S, v.maximalIdeal.asIdeal.under (𝓞 F) = w.maximalIdeal.asIdeal}

def DiscrRootFormula : Prop := ∀ (R K : Type) [CommRing R] [Field K] [CharZero K] [Algebra R K] [FaithfulSMul R K]
  (f : R[X]) (d : ℕ) (α : Fin d → K), f ≠ 0 → IsRootFactorization f α → f.natDegree = d ∧ algebraMap R K f.discr =
    algebraMap R K f.leadingCoeff ^ (2 * d - 2) * ∏ i, ∏ j ∈ Finset.Ioi i, (α i - α j) ^ 2

def HeightBaseChange2 : Prop := ∀ (F E ι : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [Finite ι] (x : ι → F), logHeight (algebraMap F E ∘ x) = finrank F E * logHeight x

def FinitePlaceFacts : Prop :=
  (∀ (F : Type) [Field F] [NumberField F] (S T : Set (FinitePlace F)),
    0 ≤ primeSum2 S ∧ (T.Finite → S ⊆ T → primeSum2 S ≤ primeSum2 T)) ∧
  (∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (y : Fin d → F), Function.Injective y → (collisionPlaces y).Finite) ∧
  (∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L],
    four_point_height_bound L (Set.univ : Set (FinitePlace F)) = Set.univ ∧ (∀ S : Set (FinitePlace F), S.Finite → (four_point_height_bound L S).Finite) ∧
    ∀ (w : FinitePlace F) (v : FinitePlace L), v ∈ four_point_height_bound L {w} → ∀ x : F,
      (v (algebraMap F L x) ≤ 1 ↔ w x ≤ 1) ∧ (v (algebraMap F L x) = 1 ↔ w x = 1)) ∧
  ∀ m : ℤ, m ≠ 0 → {w : FinitePlace ℚ | w m < 1}.Finite ∧ primeSum2 {w : FinitePlace ℚ | w m < 1} = Real.log (radical3 m)

def DiscriminantRamificationBound : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [IsGalois F L] (S : Set (FinitePlace F)), S.Finite →
  (∀ w ∉ S, Algebra.IsUnramifiedIn (𝓞 L) w.maximalIdeal.asIdeal) →
    Real.log |(NumberField.discr L : ℝ)| + primeSum2 (four_point_height_bound L S) ≤
      finrank F L * (Real.log |(NumberField.discr F : ℝ)| + primeSum2 S) + finrank ℚ L * Real.log (finrank F L)

def GoodReductionRootFacts : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (d : ℕ)
  (f : F[X]) (α : Fin d → L), f ≠ 0 → IsRootFactorization f α → Function.Injective α → {w | ¬ HasGoodReductionAt4 f w}.Finite ∧
    ∀ w, HasGoodReductionAt4 f w → ∃ a b : F, a ≠ 0 ∧ ∀ v ∈ four_point_height_bound L {w}, ∀ i, v ((α i - algebraMap F L b) / algebraMap F L a) ≤ 1 ∧
      ∀ j, i ≠ j → v ((α i - α j) / algebraMap F L a) = 1

def UnramifiedOfIntegralRoots : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [IsGalois F L] (d : ℕ) (β : Fin d → L) (w : FinitePlace F), IntermediateField.adjoin F (Set.range β) = ⊤ →
  (∀ (σ : L ≃ₐ[F] L) i, σ (β i) ∈ Set.range β) →
  (∀ v ∈ four_point_height_bound L {w}, ∀ i, v (β i) ≤ 1 ∧ ∀ j, i ≠ j → v (β i - β j) = 1) →
    Algebra.IsUnramifiedIn (𝓞 L) w.maximalIdeal.asIdeal

def NonarchDiscrBounds : Prop := ∀ (K : Type) [Field K] [CharZero K] (w : AbsoluteValue K ℝ) (f : ℤ[X]) (d : ℕ) (α : Fin d → K),
  IsNonarchimedean w → 2 ≤ d → f ≠ 0 → IsRootFactorization f α →
    w f.discr ≤ absoluteDiameter w α ^ (d * (d - 1)) ∧ w f.discr ≤ (w f.leadingCoeff * absoluteDiameter w α) ^ 2 ∧
      ∀ l : ℕ, l.Prime → w l < 1 → w (d * f.leadingCoeff) = 1 → absoluteDiameter w α < 1 → w f.discr ≤ w l ^ (d - 1)

def ComplexSeparationBound : Prop := ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ (f : ℤ[X]) (N : ℕ) (q : ℚ), f.natDegree = d →
  f.discr ≠ 0 → 0 < N → q ≠ 0 → (∀ (K : Type) [Field K] [NumberField K] (α : Fin d → K) (w : FinitePlace K),
    IsRootFactorization f α → w (q : K) ≤ absoluteDiameter w.1 α ^ N) → ∀ α ∈ f.rootSet ℂ, ∀ β ∈ f.rootSet ℂ,
      ‖α - β‖ ≤ B * radical3 (f.leadingCoeff * f.discr) ^ (1 + ε) * |(q : ℝ)| ^ (N : ℝ)⁻¹

def IntegerPolynomialSizeBounds : Prop :=
  (∀ m : ℤ, 1 ≤ radical3 m ∧ (m ≠ 0 → radical3 m ≤ |(m : ℝ)|) ∧ ∀ m' : ℤ, radical3 (m * m') ≤ radical3 m * radical3 m') ∧
  ∀ d : ℕ, ∃ c ≥ (1 : ℝ), ∀ f : ℤ[X], f ≠ 0 → f.natDegree = d → 1 ≤ size f ∧ (∀ i, |(f.coeff i : ℝ)| ≤ size f) ∧
    |(f.discr : ℝ)| ≤ c * size f ^ (2 * d - 2) ∧ (∀ α ∈ f.rootSet ℂ, ‖α‖ ≤ c * size f) ∧
    (∀ α : Fin d → ℂ, IsRootFactorization f α → |(f.leadingCoeff : ℝ)| * ∏ i, max 1 ‖α i‖ ≤ c * size f) ∧
    ∀ x y : ℤ, |(MvPolynomial.eval ![x, y] (f.homogenize d) : ℝ)| ≤ c * size f * max |(x : ℝ)| |(y : ℝ)| ^ d

def BinaryFormTransform : Prop := ∀ (f : ℤ[X]) (d : ℕ) (x y V : ℤ) (α : Fin d → ℂ), f.natDegree = d → IsRootFactorization f α → IsCoprime x y →
  V = MvPolynomial.eval ![x, y] (f.homogenize d) → V ≠ 0 → (V : ℂ) = f.leadingCoeff * ∏ i, (x - α i * y) ∧
    ∃ (g : ℤ[X]) (β : Fin d → ℂ), g.natDegree = d ∧ g.leadingCoeff = V ∧ g.discr = f.discr ∧
      (∀ i, β i ∈ g.rootSet ℂ) ∧ ∀ i j, β i - β j = (α i - α j) / ((x - α i * y) * (x - α j * y))

def RootPairProductBound : Prop := ∀ d : ℕ, 2 ≤ d → ∃ c ≥ (0 : ℝ), ∀ (α : Fin d → ℂ) (x y : ℂ), (∀ i, x - α i * y ≠ 0) → ∃ a b,
  max ‖x‖ ‖y‖ ^ (d - 2) * ∏ i, ∏ j ∈ Finset.Ioi i, ‖α i - α j‖ ≤ c * (∏ i, max 1 ‖α i‖) ^ (d - 2) *
    (∏ i, ‖x - α i * y‖) * ‖(α a - α b) / ((x - α a * y) * (x - α b * y))‖

def SquarefreeBinaryFormShear : Prop := ∀ d : ℕ, ∃ c ≥ (1 : ℝ), ∀ (G : MvPolynomial (Fin 2) ℤ) (L : ℝ), G.IsHomogeneous d →
  Squarefree (MvPolynomial.map (Int.castRingHom ℚ) G) → (∀ s, |(G.coeff s : ℝ)| ≤ L) →
    ∃ (f : ℤ[X]) (t : ℕ), t ≤ d ∧ f ≠ 0 ∧ f.natDegree = d ∧ f.discr ≠ 0 ∧ size f ≤ c * L ∧
      ∀ x y : ℤ, MvPolynomial.eval ![x, y - t * x] (f.homogenize d) = MvPolynomial.eval ![x, y] G

def DiscBoundReduction : Prop := AbelianHeights2.notDvdDifferentOfNotMem → FinitePlaceFacts → DiscriminantRamificationBound
def GoodReductionReduction : Prop := DiscrRootFormula → FinitePlaceFacts → GoodReductionRootFacts
def DifferenceHeightReduction : Prop := HeightBaseChange2 → FinitePlaceFacts → DiscriminantRamificationBound → GoodReductionRootFacts → UnramifiedOfIntegralRoots → PointBounds2 →
  PolynomialRootsHeightBound
def IntegerDifferencesRadicalReduction : Prop := FinitePlaceFacts → PointBounds2 → IntegerDifferencesRadicalBound
def NonarchBoundReduction : Prop := DiscrRootFormula → NonarchDiscrBounds
def ComplexBoundReduction : Prop := DiscrRootFormula → FinitePlaceFacts → PolynomialRootsHeightBound → ComplexSeparationBound
def CodeSizeBoundsStatement : Prop := DiscrRootFormula → IntegerPolynomialSizeBounds
def RootSeparationReduction : Prop := DiscrRootFormula → IntegerPolynomialSizeBounds → NonarchDiscrBounds → ComplexSeparationBound → RootSeparationUpperBound
def MonicSeparationReduction : Prop := IntegerPolynomialSizeBounds → RootSeparationUpperBound → MonicRootSeparationBound
def TransformReduction : Prop := DiscrRootFormula → BinaryFormTransform
def RothTypeReduction : Prop := IntegerPolynomialSizeBounds → BinaryFormTransform → RootSeparationUpperBound → RootApproximationLowerBound
def BinaryRadicalReduction : Prop := DiscrRootFormula → IntegerPolynomialSizeBounds → BinaryFormTransform → RootPairProductBound → RootSeparationUpperBound → BinaryFormValueRadicalBound
def BinaryFormShearOfDiscrRootFormula : Prop := DiscrRootFormula → SquarefreeBinaryFormShear
def ThueHeightBoundReduction : Prop := IntegerPolynomialSizeBounds → SquarefreeBinaryFormShear → BinaryFormValueRadicalBound → BinaryFormRadicalBound2

def MainConclusions : Prop := PolynomialRootsHeightBound ∧ IntegerDifferencesRadicalBound ∧ RootSeparationUpperBound ∧ MonicRootSeparationBound ∧ RootApproximationLowerBound ∧ BinaryFormValueRadicalBound ∧ BinaryFormRadicalBound2

theorem main_conclusions_of_reductions (not_dvd_different_of_not_mem : AbelianHeights2.notDvdDifferentOfNotMem) (discr : DiscrRootFormula) (ext : HeightBaseChange2)
    (hFacts : FinitePlaceFacts) (sharp_inequalities_and_all_degrees : DiscBoundReduction) (good : GoodReductionReduction) (hRootBound2 : UnramifiedOfIntegralRoots)
    (divisors : DifferenceHeightReduction) (integers : IntegerDifferencesRadicalReduction) (loc : NonarchBoundReduction) (complex : ComplexBoundReduction) (size : CodeSizeBoundsStatement)
    (degreeBound5 : RootSeparationReduction) (monic : MonicSeparationReduction) (transform : TransformReduction) (secondInput : RothTypeReduction) (coefficientBound2 : RootPairProductBound)
    (discriminantTransform : BinaryRadicalReduction) (shearMatrix : BinaryFormShearOfDiscrRootFormula) (pointInput : ThueHeightBoundReduction) (points : PointBounds2) : MainConclusions :=
  have hd := divisors ext hFacts (sharp_inequalities_and_all_degrees not_dvd_different_of_not_mem hFacts) (good discr hFacts) hRootBound2 points
  have hs := size discr
  have hw := degreeBound5 discr hs (loc discr) (complex discr hFacts hd)
  have ht := discriminantTransform discr hs (transform discr) coefficientBound2 hw
  ⟨hd, integers hFacts points, hw, monic hs hw, secondInput hs (transform discr) hw, ht, pointInput hs (shearMatrix discr) ht⟩

end ArithmeticCore.MilnorWood2.ArithmeticModel
