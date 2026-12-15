/- Reading edition
Defines Frobenius factor witnesses and norm height bounds, bundles all auxiliary
statements as parameters, and combines them through growth iterates to bound a place sum.
-/

module
public import P.Arithmetic.W.WittEvaluationAndDescentOperators
public import P.Arithmetic.W.WittPolynomialHeightBoundStatements
public import P.Vojta.E.EffectiveHeightTransferStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module StatementData ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.TransferCertificate
open ArithmeticCore.V.QuotientClosure (HouseBoundsStatement IdealLogApproximation SmallHeightExistence)
open ArithmeticCore.UniformSelection.SplitGadget (JetCoeffIndex QuantitativeInputs)
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)
open Fintype (card)

def hasFrobeniusFactor {ι : Type} (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ) (u : ι) (k : ℕ) (τ : ι → ℝ)
    (γ : ℝ) : Prop := ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ x₀ : CoordinateFamily p ι (PrimeCoordinates.PrimeFieldClosure p), isNondegenerateWittPoint S D x₀ →
  ∃ P R : JetCoeffIndex (PrimeCoordinates.PrimeFieldClosure p) 2 ι, P ∈ weightAtMost p _ _ τ γ ∧ P ∈ weightAtMost p _ _ 1 k ∧ R ∈ weightAtMost p _ _ 1 k ∧
    ev (PrimeCoordinates.PrimeFieldClosure p) _ x₀ P ≠ 0 ∧ ∀ x : CoordinateFamily p ι (PrimeCoordinates.PrimeFieldClosure p), isNondegenerateWittPoint S D x →
      ev (PrimeCoordinates.PrimeFieldClosure p) _ x P = (x u).coeff 0 ^ p * ev (PrimeCoordinates.PrimeFieldClosure p) _ x R

variable (G : ℕ → ℕ)

def normHeightBoundSharp : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : AlgebraicPresentation ι) (u : ι) (g : ℕ), 𝒟.Bounds19 g →
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g → ∀ (J γ : ℝ) (x : ι → 𝓞 F) (τ : ι → ℝ),
    G g * onePlusLogAbsDiscriminant F ≤ J → IsCommonZero2 (Set.range 𝒟.rel) x → aeval x 𝒟.E ≠ 0 → (∀ l, logHouse (x l) ≤ τ l * J ∧ τ l ≤ g) → 0 ≤ γ →
    hasFrobeniusFactor (Set.range 𝒟.rel) 𝒟.E u g τ γ → integerLogHeight (Algebra.norm ℤ (x u)) < (finrank ℚ F * γ + 1 / g) * J

def normHeightBoundGeneral : Prop := ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] (S : Set (MvPolynomial (ι ⊕ ι') ℤ))
  (u : ι) (g : ℕ), card ι + card ι' ≤ g → allBounded g S →
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g → ∀ (J γ : ℝ) (x : ι → 𝓞 F) (t : ι' → F) (τ : ι → ℝ),
    G g * onePlusLogAbsDiscriminant F ≤ J → IsCommonZero2 S (Sum.elim (fun l => (x l : F)) t) → (∀ l, logHouse (x l) ≤ τ l * J ∧ τ l ≤ g) → 0 ≤ γ →
    WeightedWittFactorCondition (Ideal.span S) u g τ γ → integerLogHeight (Algebra.norm ℤ (x u)) < (finrank ℚ F * γ + 1 / g) * J

def IsWittGluingLogBound : Prop :=
  ∀ (ι ζ φ : Type) [Fintype ι] [Fintype ζ] [Fintype φ] (S : Set (MvPolynomial ι ℤ)) (z : φ → ζ → ι) (β : φ → ι)
    (g : ℕ), card ι + card ζ + card φ ≤ g → allBounded g S → WittGluingCondition (Ideal.span S) z β g →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
      ∀ (J : ℝ) (t : ι → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ), G g * onePlusLogAbsDiscriminant F ≤ J → IsCommonZero2 S t →
        (∀ f i, ht (t (z f i)) ≤ g * J) → (∀ f, t (β f) ≠ 0 ∧ ht (t (β f)) ≤ g * J) →
        (∀ (w : FinitePlace F) i, w (t (z (b w) i)) ≤ 1) →
        (∀ (v : InfinitePlace F) i, G g * Real.log (v (t (z (a v) i))) ≤ J) →
        g * negativeLocalLogSum (fun f => t (β f)) a b < J

def sharpNormBoundStep : Prop := HouseBoundsStatement → QuantitativeInputs → wittEvalProperties → ∀ G G', Lift G G' → wittEvaluationVanishing G →
  SpecializationDegreeAndLogHouseBounds G → descentDataBounds G → BoundedNonvanishingDescent G → liftedRelationBound G → normHeightBoundSharp G'
def generalNormBoundStep : Prop := HouseBoundsStatement → ∀ G G', Lift G G' → projectionLiftAll G → sharpWitnessExists G →
  normHeightBoundSharp G → normHeightBoundGeneral G'
def placeSumBoundStep : Prop := HouseBoundsStatement → QuantitativeInputs → ∀ G G', Lift G G' → AuxiliaryLinearCombinationNormBound G → normHeightBoundGeneral G →
  IsWittGluingLogBound G'
def finalReductionStep : Prop := HouseBoundsStatement → ∀ G, Good G → IsWittGluingLogBound G → LocalLogSumBound

structure AuxiliaryParameterEstimates : Prop where
  additionLawsExistIff : GrowthClosureProperties
  house : HouseBoundsStatement
  jump_iterate_property : QuantitativeInputs
  hIndependent2 : IdealLogApproximation
  denominator : SmallHeightExistence
  dual : UniformSelection.Core.latticeIndependence
  wide : relationToWittVanishing
  specialize : liftedSpecializationHeightBound
  transferCert : latticeToResiduesAndSmallRows
  merge : residueToUnitAdjustment
  power : pseudoDivisionBound
  extract : algebraicOfExceptional
  root : henselLiftStatement
  matrix3 : remainderBoundFromLift
  determinant : MonicEliminationOfPseudoDivision
  transfer18 : SimpleRootWitnessOfLift
  transfer : AlgebraicityEraseOfElimination
  unmatched_card_bound_of_mixing : finiteCountFromLift
  step : PresentationDichotomyOfElimination
  chart2 : SharpWitnessOfPresentationDichotomy
  reduction11 : OptionProjectionLiftsOfHensel
  projection : projectionGeneralization
  components : wittEvalProperties
  simple : nullstellensatzSimpleRoots
  reduced : reducedRemainderZero
  polynomial_action : descentBoundsFromLift
  retraction : operatorFromEval
  one : derivativeReductionStep
  zero : remainderReductionStep
  normal : WittNullstellensatzOfReductions
  kill : DescentOfOperatorAndNullstellensatz
  algebra : liftedRelationStep
  diagonal : sharpNormBoundStep
  integral : generalNormBoundStep
  point : placeSumBoundStep

theorem iterated_lift_and_lift_jump_iterates (additionLawsExistIff : GrowthClosureProperties) {G : ℕ → ℕ} (hG : Good G) (i j : ℕ) :
    IteratedLift 1 (jump2^[i] G) (jump2^[1 + j + i] G) ∧ Lift (jump2^[i] G) (jump2^[1 + j + i] G) := by
  have good : ∀ i, Good (jump2^[i] G) := fun i => by
    induction i with
    | zero => exact hG
    | succ i ih => rw [Function.iterate_succ_apply']; exact (additionLawsExistIff _ ih).2.2.1
  have h : IteratedLift 1 (jump2^[i] G) (jump2^[1 + j + i] G) := by
    rw [Function.iterate_add_apply]
    exact (additionLawsExistIff _ (good i)).2.2.2.2.2.2.2.2.2.1 1 j
  exact ⟨h, ((additionLawsExistIff _ (good i)).2.2.2.2.2.2.2.2.2.2 0 _ h).1⟩

theorem place_sum_bound_iterate (s : AuxiliaryParameterEstimates) {G : ℕ → ℕ} (hG : Good G) (hBase47 : EffectivePrimeSelectionBound G) :
    IsWittGluingLogBound (jump2^[7] G) := by
  have L := fun i j => (iterated_lift_and_lift_jump_iterates s.additionLawsExistIff hG i j).2
  have J := fun i j => (iterated_lift_and_lift_jump_iterates s.additionLawsExistIff hG i j).1
  have det := s.determinant s.power _ _ (L 0 0)
  have left_combined_of_linear_input := s.transfer18 _ _ (L 0 0)
  have unmatched_card_bound_of_mixing := s.unmatched_card_bound_of_mixing _ _ (L 0 0)
  have tensorEval := fun j => s.polynomial_action _ _ (L 0 j)
  have form := s.normal s.components s.root s.simple s.reduced _ _ (L 2 0) (tensorEval 1)
    (s.one s.components _ _ (L 1 0) (tensorEval 0)) (s.zero s.components s.power _ _ (L 1 0) (tensorEval 0))
  have kill := s.kill s.components (s.retraction s.components) _ _ (L 3 0) (tensorEval 2) form
  have diag := s.diagonal s.house s.jump_iterate_property s.components _ _ (L 4 0) (s.wide _ _ (L 0 3) hBase47)
    (s.specialize _ _ (L 0 3)) (tensorEval 3) kill (s.algebra s.jump_iterate_property s.components _ _ (L 0 3))
  have chart2 := s.chart2 s.extract _ _ (J 2 2) (s.transfer _ _ (L 1 0) det left_combined_of_linear_input) (s.step _ _ (L 1 0) det left_combined_of_linear_input unmatched_card_bound_of_mixing)
  have proj := s.projection _ _ (J 2 2)
    (s.reduction11 s.root _ _ (L 1 0) (s.matrix3 s.power _ _ (L 0 0)) det left_combined_of_linear_input unmatched_card_bound_of_mixing)
  exact s.point s.house s.jump_iterate_property _ _ (L 6 0)
    (s.merge s.hIndependent2 s.denominator _ _ (L 1 4) (s.transferCert s.dual _ _ (L 0 0)).1)
    (s.integral s.house _ _ (L 5 0) proj chart2 diag)

end ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
