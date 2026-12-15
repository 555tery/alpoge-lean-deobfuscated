/- Reading edition
Combines Taylor operator properties, inverse identities, coefficient and derivative bounds
to show every denominator and numerator family yields a polynomial map modulo a
stabilizer, then feeds quantitative inputs into a final bound.
-/

module
public import P.Arithmetic.T.TaylorOperatorBoundStatements
public import P.Arithmetic.T.TaylorSpanAndHomogeneousAnnihilator

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.IsSplitGadget
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.SplitGadget ArithmeticCore.UniformSelection.Core

theorem polynomial_map_of_taylor_properties (hE : HasTruncatedInverseIdentity) (hD : HasInverseNumeratorWeightBounds) (hR : RelationCoeffWeightBound) (hW : HasWittProductCoeffBound)
    (hC : QuotientCoeffBoundOfWeightBounds) (hT : TaylorVanishingOfInverseIdentity) (hP : HasTaylorPullbackLinearity) (h1 : HasTaylorValueAtOne)
    (hDerivations4 : TaylorOperatorReduction) (hRT : TaylorThickeningOfCoeffBounds) :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)), DenominatorClearingOperator p K n den num := by
  intro p _ K _ _ n α β _ _ den num c t hn ht hden hnum hDenNe5
  exact ⟨taylorOperator2 p K n den num t, fun N A => hP p K n α β den num t N A, h1 p K n α β den num t hn ht,
    fun τ t₀ γ A h0 hτ hA => hDerivations4 hD hR p K n α β den num c t hn hden hnum τ t₀ γ A h0 hτ hA,
    fun b A hb hA hV => hRT (hT hE) (hC hD hR hW) hR p K n α β den num c t hn ht hden hnum hDenNe5 b A hb hA hV⟩

theorem assemble_quantitative_inputs
    (hR : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)), DenominatorClearingOperator p K n den num)
    (hT : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), HasRelationDerivativeBound p K n) (hB : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), HasPowerDerivativeBounds p K n) (hP : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), HasInjectivePullbackProperties p K n)
    (hC : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), HomogenizationProperty p K n) : QuantitativeInputs :=
  fun p _ K _ _ n => ⟨fun α β _ _ den num => hR p K n α β den num, hT p K n, hB p K n, hP p K n, hC p K n⟩

theorem quantitative_bound_of_inputs (hRE : RelationWittPolynomialDegreeBound) (hTaylorSpan : TaylorSpanWeightBounds) (hLocalDiv : LocalDivisibilityByLift)
    (hSC : PulledDerivativesInSpan) (hAnnihilator2 : HomogeneousAnnihilatorExists) (hWittDescent : ArithmeticCore.UniformSelection.HasSmallRelation3.TaylorSpanEstimate) (hT : QuantitativeInputs)
    (s n k a κ : ℕ) (hn : 0 < n) (hκ : BoundedFrobeniusLiftInDerivativeIdeal (s * (n - 1)) ((a + wittDimensionBound s n) * k) κ)
    (p : ℕ) [Fact p.Prime] (hp : κ < p) (K : Type) [Field K] [CharP K p] [Infinite K] (α β σ φ : Type)
    [Fintype α] [Fintype β] [Fintype σ] [Nonempty σ] (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : φ → α) (P : JetCoeffIndex K n (α ⊕ β))
    (hs : Fintype.card σ ≤ s) (he : Function.Injective e) (hden : den.totalDegree ≤ k)
    (hnum : ∀ l, (num l).totalDegree ≤ k) (hDenNe5 : denominatorFrobeniusPower p K n (β := β) den ≠ 0)
    (hIn : WittPolynomialConditions p K n den num e u k P) :
    ∃ 𝒳, WittSubspaceConditions p K n den num e u a ((2 * k + n * k + 1) * wittDimensionBound s n) κ (pullbackExponent n k (wittDimensionBound s n) a + clearedExponent2 n k (wittDimensionBound s n) a)
      (taylorSpanBound n k (wittDimensionBound s n) a + clearedDegree n k (wittDimensionBound s n) a + taylorSpanWeight n k (wittDimensionBound s n) a + k * (pullbackExponent n k (wittDimensionBound s n) a + clearedExponent2 n k (wittDimensionBound s n) a) + κ) P 𝒳 := by
  have hθ : 0 < wittDimensionBound s n := Nat.succ_pos _
  obtain ⟨T, hTPow, hFirst, hStepAux, hTLeT⟩ := (hT p K n).1 α β den num k (wittDimensionBound s n) hn hθ hden hnum hDenNe5
  have hspec : TaylorOperatorSpec p K n den num T k (wittDimensionBound s n) := ⟨hTPow, hFirst, hStepAux, hTLeT⟩
  obtain ⟨hSpecAux, hDegreeAux⟩ := hTaylorSpan p K n α β den num T k (wittDimensionBound s n) a P hspec hIn.deg
  obtain ⟨Q, γ, A, j, hj, hTopIndex, hQ, hγ, hA, hV⟩ := hIn.top
  refine ⟨iterateTransform p K n T (wittDimensionBound s n) a P, ⟨hSpecAux _ (((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans
      (Nat.le_add_right _ _)), fun τ t₀ γ' h0 hτ hγ' hP => hDegreeAux τ t₀ γ' h0 hτ hγ' hP, ?_, ?_⟩⟩
  · intro f X hX
    obtain ⟨R, hR, hLocalRelation⟩ := hIn.loc f
    exact hLocalDiv n k (wittDimensionBound s n) a p K α β den num T P R (u f) hRE hT hWittDescent hn hθ hden hnum hDenNe5 hspec hIn.deg hR hLocalRelation _ _
      (Nat.le_add_right _ _) ((Nat.add_le_add_right ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) _).trans
        (Nat.le_add_right _ _)) X hX
  · exact hAnnihilator2 s n k (wittDimensionBound s n) a κ hκ p hp K α β den num σ e _ _ _ _ Q γ hn hs le_rfl he (hT p K n).2.2.2.1 hTopIndex hQ hγ
      le_rfl fun I hI => hSC n k (wittDimensionBound s n) a p K α β den num σ e T P Q γ A j hRE hT hWittDescent hn hθ he hden hnum hDenNe5 hspec
        hIn.deg hj hQ hγ hA hV _ _ _ (Nat.le_add_left _ _)
        (Nat.add_le_add_right ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) _) (Nat.le_add_right _ _) I hI

theorem main_statement_of_inputs (hRE : RelationWittPolynomialDegreeBound) (hTaylorSpan : TaylorSpanWeightBounds) (hLocalDiv : LocalDivisibilityByLift)
    (hSC : PulledDerivativesInSpan) (hAnnihilator2 : HomogeneousAnnihilatorExists) (hWittDescent : ArithmeticCore.UniformSelection.HasSmallRelation3.TaylorSpanEstimate) : wittSubspaceFromQuantitativeInputs := by
  intro hT s n k hn
  refine ⟨(2 * k + n * k + 1) * wittDimensionBound s n, fun a => ?_⟩
  obtain ⟨κ, hκ⟩ := exists_bounded_homogeneous_lift (s * (n - 1)) ((a + wittDimensionBound s n) * k)
  exact ⟨κ, _, _, fun p _ hp K _ _ _ α β σ φ _ _ _ _ den num e u P hs he hden hnum hDenNe5 hIn =>
    quantitative_bound_of_inputs hRE hTaylorSpan hLocalDiv hSC hAnnihilator2 hWittDescent hT s n k a κ hn hκ p hp K α β σ φ den num e u P hs he hden hnum hDenNe5 hIn⟩

end ArithmeticCore.UniformSelection.IsSplitGadget
