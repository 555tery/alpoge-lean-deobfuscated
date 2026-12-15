/- Reading edition
Defines tangent system reduction, zero parameter height bounds, nonzero coordinate
extensions and growth estimates, together with implications linking them to rational
height gaps.
-/

module
public import P.Vojta.R.RationalTangentSystemHypotheses
public import P.Vojta.L.LogarithmicMinorHeightBounds
public import P.Vojta.Q.QuantitativeDescentImplications
public import P.Vojta.S.SharpDiscriminantHeightCompatibility

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open MvPolynomial NumberField StatementData Height ArithmeticCore.V.Vojta ArithmeticCore.One
open Fintype (card)
variable (a : ℕ) (G : ℕ → ℕ)

def TangentParameterReduction : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : RationalPolynomialData σ r) (x : σ ⊕ Fin r → ℚ) V A
  (h : ℝ), card σ ≤ a → 𝓛.Size2 g → 𝓛.FieldInequalityAt x V A → (HasBoundedRelation g h fun i => x (.inl (𝓛.e i))) →
    ∃ (extendedLattice : RationalPolynomialData σ r) (A' : _), extendedLattice.Size2 (G g) ∧ extendedLattice.FieldInequalityAt x V A' ∧ extendedLattice.s < 𝓛.s ∧ extendedLattice.height2 ≤ 𝓛.height2 + G g * h ∧
      ∀ i f, 𝓛.ρ i = rename .inr f → extendedLattice.ρ i = rename .inr f

def ZeroParameterHeightBound : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : RationalPolynomialData σ r) (x : σ ⊕ Fin r → ℚ) V A,
  card σ + r ≤ a → 𝓛.Size2 g → 𝓛.FieldInequalityAt x V A → 𝓛.s = 0 → ∑ l, logHeight₁ (x l) ≤ G g * 𝓛.height2

def TangentRelationFromHeightGap : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r K k δ l y g : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (x : σ ⊕ Fin r → ℚ) (v : σ → σ ⊕ Fin r → ℚ), 0 < r → 0 < k → card σ + r ≤ K →
  (∀ i, (ρ i).totalDegree ≤ 2 ^ δ ∧ Bounded2 g (ρ i)) → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y →
  100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a → (∀ l, x l ≠ 0) → IsTangentData ρ x v →
  (2 ^ G^[3 * K + 3] g ^ (2 * K + 2) : ℕ) ≤ ∑ l, logHeight₁ (x l) →
  HasHeightGap x (Matrix.of v) ((∑ l, logHeight₁ (x l)) / k) → Exceptional2 (2 ^ G^[3 * K + 3] g) (x ∘ .inl)

def TangentMinorHeightBound2 : Prop := ∀ (σ ι ι' : Type) [Fintype σ] [DecidableEq σ] [Fintype ι] (x : ι → ℚ) (v : σ → ι → ℚ)
  (x' : ι' → ℚ) (v' : σ → ι' → ℚ) (f : ι → ι') (a : InfinitePlace ℚ → σ → ι) (b : FinitePlace ℚ → σ → ι),
  (∀ l, x l ≠ 0 → x' (f l) = x l ∧ ∀ s, v' s (f l) = v s l) → (∀ w, tangentLogMinor x v (a w) ≠ 0) →
  (∀ w, tangentLogMinor x v (b w) ≠ 0) →
    HasHeightGap x' (Matrix.of v') (placeLogSum (tangentLogMinor x v) (fun I s => x (I s)) a b - card σ ^ 2)

def NonzeroTangentExtension : Prop := ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ), 0 < g → (∀ i, Bounded2 g (ρ i)) → IsTangentData ρ x v →
  (∀ s, x (.inl s) ≠ 0) → ∃ (ρ' : Fin (card ν + 1) → MvPolynomial (σ ⊕ Fin (card ν + 1)) ℤ) (x' : _ → ℚ) (v' : σ → _ → ℚ)
    (f : σ ⊕ ν → σ ⊕ Fin (card ν + 1)), (∀ i, (ρ' i).totalDegree ≤ g ∧ Bounded2 (2 * g) (ρ' i)) ∧ IsTangentData ρ' x' v' ∧
      (∀ l, x' l ≠ 0) ∧ x' ∘ .inl = x ∘ .inl ∧ ∑ l, logHeight₁ (x' l) = ∑ l, logHeight₁ (x l) ∧
      ∀ l, x l ≠ 0 → x' (f l) = x l ∧ ∀ s, v' s (f l) = v s l

def IteratedGrowthTripleTowerBound : Prop := ∀ g : ℕ, let Z := ((baseGrowth (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g)
  2 ^ Z ^ (2 * g + 5) ≤ expTower 3 (10 ^ 15 * (g + 1) ^ 5)

def TangentReductionFromWeightCutout : Prop := QuantitativeMatrixDescent.CutOutInWeight2 → ∀ a G G', ForwardStep a G G' → TangentParameterReduction a G'
def ZeroParameterBoundFromRelations : Prop := ∀ a G G', ForwardStep a G G' → Lang2.ImplicitDerivativeHeightBound G → boundedAlgebraicRelation a G → ZeroParameterHeightBound a G'
def HeightGapRelationFromReduction : Prop := ∀ a G, IsGrowthFunction a G → (AuxiliaryOrTangentAlternative a G fun g => 2 ^ G g) → TangentHeightAuxiliaryBound a G → TangentParameterReduction a G →
  ZeroParameterHeightBound a G → TangentRelationFromHeightGap a G
def TangentBoundFromDetBound : Prop := AbcCriteria.Assumptions2.RationalFinitePlacePrimeEquivalence → AbcCriteria.Compatibility.NonarchimedeanDetRankOneUpdateBound → TangentMinorHeightBound2
def rationalHeightGapBound : Prop := GrowthIterationProperties → SmallHeight.PlaceLogJacobianBound → holdsAfterForwardStep QuotientHeightBound → holdsAfterForwardStep TangentUniquenessAndQuotientBounds → TangentMinorHeightBound2 → NonzeroTangentExtension →
  IteratedGrowthTripleTowerBound → (∀ a, TangentRelationFromHeightGap a (baseGrowth a)^[9 ^ 9]) → explicitLogMinorBound
def ConsequenceOfRationalHeightGap : Prop := explicitLogMinorBound → explicitTowerBoundPair

end ArithmeticCore.V.FourPointHypotheses
