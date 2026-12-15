/- Reading edition
Defines the intermediate descent implications and combines two successive growth lifts to
derive the tangent exception bound from regular state reduction and descent alternatives.
-/

module
public import P.Vojta.E.EffectiveHeightBoundsFromPrimeSelection

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.QuantitativeMatrixDescent
open StatementData NumberField MvPolynomial Module

def CutOutInWeight2 : Prop := ∀ (ι R F : Type) [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [CharZero F] [Algebra R F]
  (T : Finset ι) (ρ : ι → MvPolynomial ι R) (x : ι → F) (μ : MvPolynomial T R), IsRegularSystemAt T ρ x →
  map (algebraMap R F) μ ≠ 0 → aeval (fun t : T => x t) μ = 0 → ∃ (ℓ : List T) (j : T), ℓ.length ≤ μ.totalDegree ∧
    IsRegularSystemAt (T.erase j) (Function.update ρ j (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) μ))) x

def recursiveStep (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ)
    (S : SumProductState σ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Bounded2 g (ρ i)) → S.Size2 g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' → 1 ≤ g' * r →
      ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), IsTangentData ρ x v → S.FieldInequalityAt c (x ∘ .inl) →
          IsExceptionalPoint g x v →
        G g' * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) → (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
        Exceptional2 (G g) (x ∘ .inl) ∨ ∃ (S' : SumProductState σ) (c' : S'.γ → F), S'.Size2 (G g) ∧ S'.FieldInequalityAt c' (x ∘ .inl) ∧
          (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card

def StateReductionOfWeightCut : Prop := CutOutInWeight2 → StateReductionOfLift
def RecursiveStepOfRegularDescent : Prop := ∀ G G', IteratedLift 1 G G' → RegularStateReduction G →
    RegularStateDescentAlternatives G → recursiveStep G'
def TangentExceptionOfRecursiveStep : Prop := ∀ G G', IteratedLift 1 G G' → recursiveStep G → TangentExceptionalBound G'

theorem tangent_exception_of_state_descent (additionLawsExistIff : GrowthClosureProperties) (level :
    RecursiveStepOfRegularDescent) (final : TangentExceptionOfRecursiveStep) : TangentExceptionOfStateDescent :=
  fun G _ h next step => final _ _ ((additionLawsExistIff G h.1).2.2.2.2.2.2.2.2.2.2 1 _ h).2
    (level G _ ⟨h.1, fun _ => le_rfl⟩ next step)

end ArithmeticCore.V.Vojta.QuantitativeMatrixDescent
