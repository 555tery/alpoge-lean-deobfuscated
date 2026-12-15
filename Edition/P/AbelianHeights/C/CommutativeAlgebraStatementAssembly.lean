/- Reading edition
Collects short implications that combine component algebra statements into the final
statements. These cover integral closure, ideal localization, heights of associated
primes, regular elements, generic base change, and integrality of localizations.
-/

module
public import P.AbelianHeights.I.IntegralClosureFinitenessStatements
public import P.AbelianHeights.I.IntegralOverIdealLocalizationStatements
public import P.AbelianHeights.A.AssociatedPrimesRegularPairs
public import P.AbelianHeights.K.KrullDimensionStatements
public import P.AbelianHeights.G.GenericRegularityStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.Growth4

open TensorProduct

theorem integral_closure_statement_of_parts (h₁ : integralClosureFiniteStatement)
    (h₂ : integralClosureNormalOfFiniteStatement) : integralClosureFiniteNormalStatement := by
  intro k S K L _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact ⟨h₁ k S K L, h₂ k S K L (h₁ k S K L)⟩

theorem localization_span_statement_of_parts (h₁ : integralOverIdealRadicalStatement)
    (h₂ : localizationSpanTopOfRadicalStatement) : localizationSpanTopOfIntegralStatement := by
  intro A _ ι φ σ θ W χ e ch hch hχ hint
  exact h₂ A θ W χ e ch hch hχ fun s a => h₁ A _ _ (hint s a)

theorem height_one_statement_of_parts (h₁ : PrincipalMaximalOfAssociated)
    (h₂ : AssociatedHeightOneOfPrincipal) : AssociatedPrimeHeightOne :=
  h₂ h₁

theorem regular_element_statement_of_parts (h₁ : AssociatedPrimeHeightOne)
    (h₂ : PrimeAvoidanceRegular) (h₃ : SubspaceAvoidance) : RegularElementInSpan := by
  intro k A _ _ _ _ _ _ _ σ χ hFieldProp factor hch₁ hPowNeZero
  have hV : ∀ P ∈ associatedPrimes A (A ⧸ Ideal.span {factor}),
      ¬ ((Submodule.span k (Set.range χ) : Submodule k A) : Set A) ⊆ P := by
    intro P hP hPProp
    have hP1 : P.height = 1 := h₁ A factor P hPowNeZero hP
    have hprime : P.IsPrime := IsAssociatedPrime.isPrime hP
    have hle : Ideal.span (Set.range χ) ≤ P :=
      Ideal.span_le.mpr fun x hx => hPProp (Submodule.subset_span hx)
    have h2 := hFieldProp P hprime hle
    rw [hP1] at h2
    exact absurd h2 (by decide)
  obtain ⟨F, hF, hreg⟩ := h₂ k A (A ⧸ Ideal.span {factor}) _ hV
  have hbot : Submodule.span k (Set.range χ) ≠ ⊥ := fun h =>
    hPowNeZero ((Submodule.mem_bot k).mp (h ▸ hch₁))
  obtain ⟨c, hcMem, hc0, hcF⟩ := h₃ k A _ F hbot hF
  exact ⟨F, hF, hreg, c, hcMem, hc0, hreg c hcMem hcF⟩

theorem localization_integrality_of_parts (h₁ : RegularPairDivisibility)
    (h₂ : LocalizationIntersectionOfDivisibility) : RegularPairLocalizationIntersection := by
  intro A _ a b ha hb hab
  exact h₂ A a b ha hb (h₁ A a b ha hab)

theorem height_two_statement_of_parts (h₁ : HypersurfaceKrullDim)
    (h₂ : IntegralExtensionKrullDim) (h₃ : HeightOneCodimOfPrereqs)
    (h₄ : HeightTwoOfPrereqs) : IntegralExtensionHeightTwo :=
  h₄ (h₃ h₁ h₂) h₂

theorem generic_regular_pair_of_parts (h₁ : GenericFlatness) (h₂ : GenericNonZeroDivisor)
    (h₃ : GenericRegularSequence) (h : GenericRegularPairOfFlatness) : GenericRegularPair :=
  h h₁ h₂ h₃

theorem generic_localization_of_parts (h₁ : GenericRegularPair) (h₂ : RegularPairLocalizationIntersection) :
    GenericLocalizationIntersection := by
  intro D K A _ _ _ _ _ _ _ _ _ _ a b ha hb hab
  obtain ⟨f, hf, hF⟩ := h₁ D K A a b ha hb hab
  refine ⟨f, hf, fun F _ _ hu => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hF F hu
  exact h₂ (F ⊗[D] A) _ _ h1 h2 h3

end ArithmeticCore.AbelianHeights2.Growth4
