/- Reading edition
Defines hypotheses for selecting independent parameters and comparing polynomial
coefficients, then formulates reductions from bounded coordinate representations and basis
changes to effective span bounds.
-/

module
public import P.Vojta.A.AlgebraicSizeEstimateAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Size2
open MvPolynomial

def IndependentParameterSelection : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (γ : Type) [Fintype γ] (c : γ →
    E.K), (∀ i, AlgOfSize2 g E.y (c i)) →
  ∃ (s : Finset γ) (t : Finset E.τ), s.card + t.card = Fintype.card E.τ ∧
    AlgebraicIndependent ℚ (Sum.elim (fun i : s => c i) (fun i : t => E.y i)) ∧
    AlgebraicIndependent (gen c) (fun i : t => E.y i)

def CoordinateRelationIffCoeffRelations : Prop := ∀ (K : Type) [Field K] [CharZero K] (τ γ κ ι : Type) [Fintype κ] [Fintype ι]
  (u : τ → K) (c : γ → K) (e : κ → K) (Q : MvPolynomial (τ ⊕ γ) ℤ) (P : Option ι → κ → MvPolynomial (τ ⊕ γ) ℤ)
  (v : Option ι → K) (b : ι → K), AlgebraicIndependent (gen c) u → LinearIndependent (gen (Sum.elim u c)) e →
  aeval (Sum.elim u c) Q ≠ 0 → (∀ m, aeval (Sum.elim u c) Q * v m = ∑ k, aeval (Sum.elim u c) (P m k) * e k) →
  (∀ j, b j ∈ gen c) → ((∑ j, b j * v (some j) = v none) ↔ ∀ (k : κ) (β : τ →₀ ℕ),
    ∑ j, b j * aeval c ((sumAlgEquiv ℤ τ γ (P (some j) k)).coeff β) = aeval c ((sumAlgEquiv ℤ τ γ (P none k)).coeff β))

section
variable (G : ℕ → ℕ)

def ScalarExtensionEquiv : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (τ' : Type) [Fintype τ'] (y' : τ' → E.K) (x : E.K),
  Fintype.card τ' = Fintype.card E.τ → E.StructuralData g y' → AlgOfSize2 g E.y x → AlgOfSize2 (G g) y' x

def BoundedCommonDenominatorSpanStatement : Prop := ∀ (E : IndependentParameterField) (g : ℕ) (γ κ μ : Type)
    [Fintype γ] [Fintype κ] [Fintype μ]
  (w : γ → E.K) (e : κ → E.K) (v : μ → E.K), (∀ i, E.y i ∈ gen w) → E.StructuralData g w → E.StructuralData g e → Fintype.card μ ≤ g →
  (∀ m, AlgOfSize2 g E.y (v m) ∧ v m ∈ Submodule.span (gen w) (Set.range e)) →
    ∃ (Q : MvPolynomial γ ℤ) (P : μ → κ → MvPolynomial γ ℤ), Bounded2 (G g) Q ∧ (∀ m k, Bounded2 (G g) (P m k)) ∧
      aeval w Q ≠ 0 ∧ ∀ m, aeval w Q * v m = ∑ k, aeval w (P m k) * e k

end

def ScalarExtensionEquivOfTranscendenceBound : Prop := ∀ G, HasTranscendenceBound G → ScalarExtensionEquiv fun g => G (g + 1)

def SmallHeightExistenceStep : Prop := GrowthClosureProperties → PolynomialBoundProperties → ∀ G, Good G →
    SpanBoundOverParameterExtension G → Quot G → BoundedCommonDenominatorSpanStatement G^[4]

def SpanBoundStep : Prop := GrowthClosureProperties → PolynomialBoundProperties → IndependentParameterSelection →
    CoordinateRelationIffCoeffRelations → ∀ G, Good G →
  ScalarExtensionEquiv (fun g => G (g + 1)) → BoundedCommonDenominatorSpanStatement G^[4] → QuotientClosure G →
      BoundedLinearSystemSolution G → Span G^[10]

def GridExtensionOfVanishingStep : Prop := GrowthClosureProperties → PolynomialBoundProperties →
    IndependentParameterSelection → CoordinateRelationIffCoeffRelations → ScalarExtensionEquivOfTranscendenceBound →
  SmallHeightExistenceStep → SpanBoundStep → SpanOfLiftAndSizeBounds

end ArithmeticCore.V.Vojta.Size2
