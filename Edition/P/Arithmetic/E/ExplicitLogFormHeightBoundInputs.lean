/- Reading edition
Defines two explicit logarithmic form height bounds and states how estimates for integral
generators, specialization, differential forms and pair heights contribute to their
derivation.
-/

module
public import P.Arithmetic.M.MainExplicitBoundStatements
public import P.Vojta.E.EffectiveLogFormSchemeBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.VarietyHeights
open StatementData MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.SchemeSetting2
    ArithmeticCore.ProofSteps ArithmeticCore.EffectiveTranscendence

def ExplicitSharpLogFormHeightBound : Prop := SharpLogFormHeightBound degreeExponent3

def ExplicitLogFormHeightBound : Prop := LogFormHeightBoundWith (fun g _ => degreeExponent3 g) fun g r L _ =>
  degreeExponent3 g * (L / r + (1 + Real.log (g * r)) ^ degreeExponent3 g)

def cubicExpBound (g : ℕ) : ℕ := 2 ^ (3 * (g + 2) ^ 3)

def SubalgebraRelationTransfer : Prop := ∀ (g : ℕ) (K τ : Type) [Field K] [CharZero K] (t : τ → K) (θ : K), AlgebraicIndependent ℚ t →
  IsAlgebraic ℚ θ → AlgOfSize2 g t θ → Exceptional2 g fun _ : Unit => θ

def BoundedSpecialization : Prop := ∀ (g : ℕ) (K F : Type) [Field K] [CharZero K] [Field F] (n s : ℕ) (x : Fin s → K)
  (T : Fin n → Fin s) (p : MvPolynomial (Fin s) ℤ) (y : Fin s → F), s ≤ g → gen x = ⊤ → AlgebraicIndependent ℚ (x ∘ T) →
  (∀ b, AlgOfSize2 g (x ∘ T) (x b)) → Bounded2 g p → aeval x p ≠ 0 → Specialises2 x y → aeval y p = 0 →
    Exceptional2 (expTower 2 (10 ^ 6 * (g + 1))) (y ∘ T)

def ExplicitIntegralGeneratorBounds : Prop := IntegralGeneratorBounds cubicExpBound
def PairHeightCountFromGeneratorBounds : Prop := ∀ G, IntegralGeneratorBounds G → PairHeightCountComparison fun g => g * G g
def LogFormHeightBoundsFromInputs : Prop := DetPairingExists → NonvanishingFormAtPoint → TopFormLogEstimate →
  (∀ (P : Pair) (k : ℕ) (f : P.K), P.IsLogForm2 1 k f → IsDivisorialForm2 P 1 k f) → SubalgebraRelationTransfer → BoundedSpecialization →
  ExplicitIntegralGeneratorBounds → (PairHeightCountComparison fun g => g * cubicExpBound g) →
    (MainPeriodSpecializationBound → ExplicitSharpLogFormHeightBound) ∧ (MainPeriodBound → ExplicitLogFormHeightBound)

end ArithmeticCore.VarietyHeights
