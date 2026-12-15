/- Reading edition
Defines explicit growth functions and formulates reductions connecting arithmetic size
estimates, shift chains, specialization and logarithmic Jacobian bounds to period and
height estimates.
-/

import P.Arithmetic.L.LocalAndGlobalFormHeightConditions
import P.Vojta.E.ExplicitNumberFieldHeightInequalities
import P.Vojta.A.AlgebraicSizeArithmeticReduction

noncomputable section
namespace ArithmeticCore.EffectiveTranscendence
open StatementData NumberField MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.AtlasAssembly ArithmeticCore.EffectiveHeights ArithmeticCore.ProofSteps Real

def card_weightLevel_sqrt_growth (a b : ℕ) : ℕ := (b + 2) ^ 2 ^ (10 ^ 5 * (a + 1))
def depth (g : ℕ) : ℕ := expTower 2 (10 ^ 24 * (g + 2) ^ 2)
def auxiliarySizeBound2 (g : ℕ) : ℕ := size (depth g + endpointCutWeight (g + 1) 2)
def count2 (g : ℕ) : ℕ := 2 ^ (auxiliarySizeBound2 g + 1)
def specializationTransferCost (g : ℕ) : ℕ+ := transferCost 1 (size (count2 g + endpointCutWeight (count2 g) 4))
def powerDegreeTowerBound (g : ℕ) : ℕ := expTower 3 (10 ^ 15 * (powerDegreeBound (FourPointHypotheses.baseGrowth 0)^[9] (g + 1) (auxiliarySizeBound2 g) + 1) ^ 5)

def PolynomialArithmeticSizeBounds : Prop := Size2.ArithmeticSizeBounds fun g => (g + 2) ^ 200
def ExplicitFieldSizeBounds : Prop := ∀ (a : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K),
  IsTranscendenceBasis ℚ z → n ≤ a → AlgSizeClosureProperties a (card_weightLevel_sqrt_growth a) z
def IteratedShiftChainCondition : Prop := ∀ a i, 0 < i → ShiftChainCondition a (card_weightLevel_sqrt_growth a)^[i]
def IterateTowerBound : Prop := ∀ g, let G := (card_weightLevel_sqrt_growth (g + 1))^[99 ^ 9 * (2 * (g + 1) + 1)]
  G^[(2 * G (G g) + 1) * G g] g ≤ size (depth g)
def SpecialisationPointExists : Prop := ∀ (K F ι : Type) [Field K] [CharZero K] [Field F] [CharZero F] (x : ι → K) (y : ι → F),
  gen x = ⊤ → Specialises2 x y → ∃ z : RationalPoint2 K F, (∀ b, x b ∈ z.A) ∧ z.val ∘ x = y ∧ Main7.InvMemOfValNeZero z ∧
    Subfield.closure (z.A : Set K) = ⊤
def PlaceSumToLeftBaseCondition : Prop := ∀ e err, GermLogJacobianPlaceSumBound e err → SpecializationOrPointHeightTransfer (fun g => size (depth g)) specializationTransferCost
  (fun g d => e (g + 1) (auxiliarySizeBound2 g) d + size (count2 g + 1)) fun g => err (g + 1) (auxiliarySizeBound2 g)
def CutoffBound : Prop := ∀ g d, let c := size (depth g) * (size (count2 g + 1) + Nat.log 2 (specializationTransferCost g) + 3)
  c * powerDegreeTowerBound g ≤ mainExponent g ∧ c * tangentMinorTowerBound (g + 1 + d) (auxiliarySizeBound2 g) ≤ mainExponent (g + d) ∧
    4 * g + 2 ≤ size (depth g) ∧ mainExponent ((g + 2) ^ 2) ≤ degreeExponent3 g

def ArithmeticSizeBoundReduction : Prop := Size2.ElementaryAlgebraicSizeBounds → Size2.ScaledMonicRelationBound → Size2.CharacteristicPolynomialBound → Size2.MonicRootAddMulBound →
  Size2.AlgOfSizeFromScaledMonicRelation → PolynomialArithmeticSizeBounds
def SizedElementClosure : Prop := SizedClosureProperties → ExplicitFieldSizeBounds
def ShiftChainConditionReduction2 : Prop := FourPointHypotheses.GrowthIterationProperties → PolynomialArithmeticSizeBounds → ExplicitFieldSizeBounds → Lang2.ImplicitDerivativeHeightBound (FourPointHypotheses.baseGrowth 0)^[9] →
  QuotientHeightBound (FourPointHypotheses.baseGrowth 0)^[9] → IteratedShiftChainCondition
def CutoffBoundOfGrowth : Prop := FourPointHypotheses.GrowthIterationProperties → CutoffBound
def GermAssembly : Prop := GermBasicProperties → SizedMembershipOfGenerators → AtlasAssembly.ValuationToNormLowerBound → EffectiveTranscendence.BoundedAlgebraicElementCount → SpecialisationPointExists →
  PlaceSumToLeftBaseCondition
def ExplicitPeriodBounds : Prop := CutoffBound →
  let e := fun g _ : ℕ => powerDegreeTowerBound g + size (count2 g + 1)
  let err := fun (g d : ℕ) (L : ℝ) => powerDegreeTowerBound g * (d * (1 + log d) ^ powerDegreeTowerBound g + L) + d
  ((DivisorialFormHeightBound e fun g m d L => m * err g d L / d + (4 * g + 2) * log (specializationTransferCost g : ℕ) + 1) → MainPeriodBound) ∧
    ((LangBound2 (fun _ P m f => ∀ i, IsDivisorialForm2 P m 0 (f i)) (fun g => size (depth g)) e
      fun g d L => size (depth g) * (err g d L / d + log (specializationTransferCost g : ℕ) + 1)) → MainLangBound) ∧
    ((ProjectiveHeightBound3 (fun g _ => mainExponent ((g + 2) ^ 2)) fun g d L => logPowerErrorBound (mainExponent ((g + 2) ^ 2)) d L) →
      MainProjectiveBound)
def TangentMinorDerivedBounds : Prop := CutoffBound →
  let e := fun g d : ℕ => tangentMinorTowerBound (g + 1 + d) (auxiliarySizeBound2 g) + size (count2 g + 1)
  let err := fun (g d : ℕ) (L : ℝ) => L + tangentMinorTowerBound (g + 1 + d) (auxiliarySizeBound2 g)
  ((DivisorialFormHeightBound e fun g m d L => m * err g d L / d + (4 * g + 2) * log (specializationTransferCost g : ℕ) + 1) → MainPeriodSpecializationBound) ∧
    ((LangBound2 (fun _ P m f => ∀ i, IsDivisorialForm2 P m 0 (f i)) (fun g => size (depth g)) e
      fun g d L => size (depth g) * (err g d L / d + log (specializationTransferCost g : ℕ) + 1)) → MainSharpLangVojta) ∧
    ((ProjectiveHeightBound3 (fun g => growthValue mainExponent ((g + 2) ^ 2)) fun g d L =>
      mainExponent ((g + 2) ^ 2) * (L / d) + mainExponent ((g + 2) ^ 2 + d)) → MainDegreeAdjustedBound)

end ArithmeticCore.EffectiveTranscendence
