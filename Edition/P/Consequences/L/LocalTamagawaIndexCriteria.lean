/- Reading edition
Defines p-adic reduction tests, weighted covers and conditional local index bounds for
Weierstrass curves across the Kodaira types, including a proposed Tamagawa product
computation.
-/

module
public import P.Consequences.T.TamagawaConductorStatements

@[expose] public section

namespace ArithmeticResults

open ArithmeticResults.ConductorCount2 WeierstrassCurve

section BoundCalc

variable {p : ℕ} [Fact p.Prime]

def HasSingularReduction (W : WeierstrassCurve ℤ_[p]) (x y : ℚ_[p]) : Prop :=
  ‖x‖ ≤ 1 ∧ ‖2 * y + W.a₁ * x + W.a₃‖ < 1 ∧ ‖W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)‖ < 1

theorem some_mem_iff_not_singular_reduction (W : WeierstrassCurve ℤ_[p]) {x y : ℚ_[p]}
    (h : (W.baseChange ℚ_[p]).toAffine.Nonsingular x y) :
    Affine.Point.some x y h ∈ importedNonsingularPoints W ↔ ¬ HasSingularReduction W x y := by
  refine ⟨fun hP => hP x y h rfl, fun hP x' y' h' hExpandEq => ?_⟩
  obtain ⟨rfl, rfl⟩ := Affine.Point.some.inj hExpandEq
  exact hP

theorem zero_mem_nonsingular_points (W : WeierstrassCurve ℤ_[p]) : 0 ∈ importedNonsingularPoints W :=
  fun _ _ _ h => nomatch h

def IsPointReducingToOrigin (W : WeierstrassCurve ℤ_[p]) (x y : ℤ_[p]) : Prop :=
  W.toAffine.Equation x y ∧ (p : ℤ_[p]) ∣ x ∧ (p : ℤ_[p]) ∣ y

theorem origin_on_prime_linear_model : IsPointReducingToOrigin (⟨0, 0, 0, p, 0⟩ : WeierstrassCurve ℤ_[p]) 0 0 :=
  ⟨by simp [Affine.equation_iff], dvd_zero _, dvd_zero _⟩

def IsSingleCosetCriterion (W : WeierstrassCurve ℤ_[p]) (A : Set ℤ_[p]) : Prop :=
  ∀ x₁ y₁ x₂ y₂ : ℤ_[p], IsPointReducingToOrigin W x₁ y₁ → IsPointReducingToOrigin W x₂ y₂ → x₁ ∈ A → x₂ ∈ A →
    ∃ k : ℕ, (p : ℤ_[p]) ^ k ∣ y₁ + y₂ + W.a₁ * x₁ + W.a₃ ∧
      ¬ (p : ℤ_[p]) ^ (k + 1) ∣
        x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₂

def IsPairedCosetCriterion (W : WeierstrassCurve ℤ_[p]) (B : Set ℤ_[p]) : Prop :=
  ∃ k : ℕ, ∀ x y : ℤ_[p], IsPointReducingToOrigin W x y → x ∈ B →
    (p : ℤ_[p]) ^ k ∣ x ∧ ¬ (p : ℤ_[p]) ^ (k + 1) ∣ 2 * y + W.a₁ * x + W.a₃

def HasWeightedReductionCover (W : WeierstrassCurve ℤ_[p]) (m : ℕ) : Prop :=
  ∃ S T : List (Set ℤ_[p]), (∀ A ∈ S, IsSingleCosetCriterion W A) ∧ (∀ B ∈ T, IsPairedCosetCriterion W B) ∧
    (∀ x y : ℤ_[p], IsPointReducingToOrigin W x y → (∃ A ∈ S, x ∈ A) ∨ ∃ B ∈ T, x ∈ B) ∧
    S.length + 2 * T.length ≤ m

def IsMultiplicativeNormalForm (W : WeierstrassCurve ℤ_[p]) : Prop :=
  IsUnit W.b₂ ∧ W.b₈ ∣ W.b₄ ∧ W.b₈ ∣ W.b₆ ∧ (p : ℤ_[p]) ∣ W.b₈ ∧ W.b₈ ≠ 0

theorem prime_constant_model_normal_form : IsMultiplicativeNormalForm (⟨1, 0, 0, 0, p⟩ : WeierstrassCurve ℤ_[p]) := by
  have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp [IsMultiplicativeNormalForm, b₂, b₄, b₆, b₈, hp]

end BoundCalc

def WeightedCosetIndexBound : Prop :=
  ∀ (G : Type) [AddCommGroup G] (H : AddSubgroup G) (S T : List (Set G)),
    (∀ A ∈ S, ∀ x ∈ A, ∀ y ∈ A, x - y ∈ H) → (∀ B ∈ T, ∀ x ∈ B, ∀ y ∈ B, x - y ∈ H ∨ x + y ∈ H) →
    (∀ g : G, g ∈ H ∨ (∃ A ∈ S, g ∈ A) ∨ ∃ B ∈ T, g ∈ B) →
    1 ≤ H.index ∧ H.index ≤ 1 + S.length + 2 * T.length

def PadicProductDivisibility : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (y c : ℤ_[p]) (k : ℕ), (p : ℤ_[p]) ^ (k + 1) ∣ c →
    (p : ℤ_[p]) ^ (2 * k + 1) ∣ y * (y + c) → (p : ℤ_[p]) ^ (k + 1) ∣ y

def SingularReductionStableInX : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (x₀ y₀ x y : ℚ_[p]),
    (W.baseChange ℚ_[p]).toAffine.Equation x₀ y₀ → (W.baseChange ℚ_[p]).toAffine.Equation x y →
    HasSingularReduction W x₀ y₀ → ‖x - x₀‖ < 1 → HasSingularReduction W x y

open Classical in
def SingularAddNonsingular : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p])
    (P Q : (W.baseChange ℚ_[p]).toAffine.Point),
    P ∉ importedNonsingularPoints W → Q ∈ importedNonsingularPoints W → P + Q ∉ importedNonsingularPoints W

def SingularStabilityImpliesAdd : Prop := SingularReductionStableInX → SingularAddNonsingular

def SingularAddImpliesClosure : Prop := SingularAddNonsingular → NonsingularPointsSubgroup

def VariableChangePreservesReduction : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (C : VariableChange ℤ_[p])
    (x y X Y : ℚ_[p]), X = ((C.u : ℤ_[p]) : ℚ_[p]) ^ 2 * x + C.r →
    Y = ((C.u : ℤ_[p]) : ℚ_[p]) ^ 3 * y + ((C.u : ℤ_[p]) : ℚ_[p]) ^ 2 * C.s * x + C.t →
    (((C • W).baseChange ℚ_[p]).toAffine.Equation x y ↔
      (W.baseChange ℚ_[p]).toAffine.Equation X Y) ∧
    (HasSingularReduction (C • W) x y ↔ HasSingularReduction W X Y)

def ReductionChangeImplication : Prop :=
  VariableChangePointEquivalence → SingularReductionStableInX → VariableChangePreservesReduction → TamagawaIndexInvariant

def GoodReductionIndexOne : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), ¬ (p : ℤ_[p]) ∣ W.Δ → importedLocalIndex W = 1

def NonTypeINormalization : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbol2), IsTateForm2 W κ →
    (∀ n, κ ≠ .importedTypeI n) → ∃ C : VariableChange ℤ_[p],
      HasCoefficientOrders2 (C • W) 1 1 1 1 1 ∧ IsTateForm2 (C • W) κ

def SingularCoordinatesSmall : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (x y : ℚ_[p]),
    HasCoefficientOrders2 W 1 1 1 1 1 → (W.baseChange ℚ_[p]).toAffine.Equation x y →
    HasSingularReduction W x y → ‖x‖ < 1 ∧ ‖y‖ < 1

def SmallCoordinatesImpliesSumCriterion : Prop := SingularCoordinatesSmall → SumLandsInNonsingular

def LocalIndexBoundOfCover : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (m : ℕ),
    HasCoefficientOrders2 W 1 1 1 1 1 → HasWeightedReductionCover W m →
    1 ≤ importedLocalIndex W ∧ importedLocalIndex W ≤ m + 1

def CoverIndexBoundImplication : Prop := WeightedCosetIndexBound → SingularCoordinatesSmall → SumLandsInNonsingular → LocalIndexBoundOfCover

def TypesIIIIIIVCoverBounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), HasCoefficientOrders2 W 1 1 1 1 1 →
    (IsTateForm2 W .importedTypeII → HasWeightedReductionCover W 0) ∧ (IsTateForm2 W .importedTypeIII → HasWeightedReductionCover W 1) ∧
      (IsTateForm2 W .importedTypeIV → HasWeightedReductionCover W 2)

def ExceptionalStarCoverBounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]),
    (IsTateForm2 W .importedTypeIVStar → HasWeightedReductionCover W 2) ∧
      (IsTateForm2 W .importedTypeIIIStar → HasWeightedReductionCover W 1) ∧
      (IsTateForm2 W .importedTypeIIStar → HasWeightedReductionCover W 0)

def ExceptionalStarCoversOfDivisibility : Prop := PadicProductDivisibility → ExceptionalStarCoverBounds

def TypeIZeroStarCoverBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]),
    IsTateForm2 W (.importedTypeIStar 0) → HasWeightedReductionCover W 3

def ZeroStarCoverOfDivisibility : Prop := PadicProductDivisibility → TypeIZeroStarCoverBound

def PositiveStarCoordinateDivisibility : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), 1 ≤ n → HasStarOrders2 W n →
    ∀ x y : ℤ_[p], IsPointReducingToOrigin W x y → (p : ℤ_[p]) ^ 2 ∣ y ∧
      ((p : ℤ_[p]) ^ 2 ∣ x + W.a₂ ∨ (p : ℤ_[p]) ^ ((n + 3) / 2) ∣ x)

def StarCoordinatesOfDivisibility : Prop := PadicProductDivisibility → PositiveStarCoordinateDivisibility

def StarShiftedSingleCosetCriterion : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), 1 ≤ n → HasStarOrders2 W n →
    IsSingleCosetCriterion W {x | (p : ℤ_[p]) ^ 2 ∣ x + W.a₂}

def ShiftedCriterionOfStarCoordinates : Prop := PositiveStarCoordinateDivisibility → StarShiftedSingleCosetCriterion

def OddTypeIStarCoverBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), Odd n →
    IsTateForm2 W (.importedTypeIStar n) → HasWeightedReductionCover W 3

def OddStarCoverOfCoordinateCriteria : Prop := PositiveStarCoordinateDivisibility → StarShiftedSingleCosetCriterion → OddTypeIStarCoverBound

def PositiveEvenTypeIStarCoverBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), Even n → 1 ≤ n →
    IsTateForm2 W (.importedTypeIStar n) → HasWeightedReductionCover W 3

def EvenStarCoverOfCoordinateCriteria : Prop := PadicProductDivisibility → PositiveStarCoordinateDivisibility → StarShiftedSingleCosetCriterion → PositiveEvenTypeIStarCoverBound

def MultiplicativeNormalization : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), W.Δ ≠ 0 → (p : ℤ_[p]) ∣ W.Δ →
    ¬ (p : ℤ_[p]) ∣ W.c₄ → ∃ C : VariableChange ℤ_[p],
      IsMultiplicativeNormalForm (C • W) ∧ Associated (C • W).b₈ W.Δ

def MultiplicativeSingularXSmall : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (x y : ℚ_[p]), IsMultiplicativeNormalForm W →
    (W.baseChange ℚ_[p]).toAffine.Equation x y → HasSingularReduction W x y → ‖x‖ < 1

def OddB8ValuationXLowerBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (x y : ℚ_[p]), IsMultiplicativeNormalForm W →
    Odd W.b₈.valuation → (W.baseChange ℚ_[p]).toAffine.Equation x y → ‖W.b₈‖ < ‖x‖ ^ 2

def OddB8BoundOfDivisibility : Prop := PadicProductDivisibility → OddB8ValuationXLowerBound

open Classical in
def MultiplicativeCosetCriteria : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p])
    (P Q : (W.baseChange ℚ_[p]).toAffine.Point), IsMultiplicativeNormalForm W →
    (‖P.xRep 0‖ = ‖Q.xRep 0‖ → P - Q ∈ importedNonsingularPoints W ∨ P + Q ∈ importedNonsingularPoints W) ∧
      (‖P.xRep 0‖ ^ 2 ≤ ‖W.b₈‖ → ‖Q.xRep 0‖ ^ 2 ≤ ‖W.b₈‖ → P - Q ∈ importedNonsingularPoints W)

def MultiplicativeCosetImplication : Prop := TruncatedXAdditionLaw → MultiplicativeSingularXSmall → MultiplicativeCosetCriteria

def MultiplicativeIndexBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), IsMultiplicativeNormalForm W →
    1 ≤ importedLocalIndex W ∧ importedLocalIndex W ≤ W.b₈.valuation

def MultiplicativeIndexOfCosetCriteria : Prop := WeightedCosetIndexBound → MultiplicativeSingularXSmall → OddB8ValuationXLowerBound → MultiplicativeCosetCriteria → MultiplicativeIndexBound

def ExampleTamagawaProductFive : Prop := importedTamagawaProduct (⟨0, -1, 1, -10, -20⟩ : WeierstrassCurve ℤ) = 5

def ExampleProductOfLocalCriteria : Prop := NonsingularPointsSubgroup → MultiplicativeTamagawaBound → ExampleTamagawaProductFive

end ArithmeticResults
