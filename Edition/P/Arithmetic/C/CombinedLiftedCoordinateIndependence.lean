/- Reading edition
Reindexes the combined lifted coordinates injectively into the free lifted variables and
original independent coordinates to establish algebraic independence over the rationals.
-/

module
public import P.Arithmetic.R.RegularLiftExtensionCriteria

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.RegularSystemPrimeLifting
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.SubstMap

open Classical in
private theorem inl_mem_free_of_not_in_range (X : GaussianRayAgreement) {τ : Type} [Fintype τ] (S : SumProductState (Fin X.s ⊕ τ)) (a : Fin X.m → S.γ)
    (j : S.U) (h : ¬∃ k, a k = j.1) : (Sum.inl j.1 : S.γ ⊕ τ) ∈ freeCoordinates2 X S a := by
  push Not at h
  simp [freeCoordinates2, Finset.mem_disjSum, Finset.mem_filter, j.2, h]

private theorem inr_mem_free_of_mem_basis (X : GaussianRayAgreement) {τ : Type} [Fintype τ] (S : SumProductState (Fin X.s ⊕ τ)) (a : Fin X.m → S.γ)
    (t : τ) (h : (Sum.inr t : Fin X.s ⊕ τ) ∈ S.T) : (Sum.inr t : S.γ ⊕ τ) ∈ freeCoordinates2 X S a := by
  simp [freeCoordinates2, Finset.mem_disjSum, Finset.mem_filter, h]

open Classical in
private def freeIndexMap (X : GaussianRayAgreement) {τ : Type} [Fintype τ] (S : SumProductState (Fin X.s ⊕ τ)) (a : Fin X.m → S.γ) :
    S.U ⊕ S.T → freeCoordinates2 X S a ⊕ (Fin X.m ⊕ Fin X.s)
  | .inl j => if h : ∃ k, a k = j.1 then .inr (.inl h.choose) else .inl ⟨.inl j.1, inl_mem_free_of_not_in_range X S a j h⟩
  | .inr ⟨.inl i, _⟩ => .inr (.inr i)
  | .inr ⟨.inr t, ht⟩ => .inl ⟨.inr t, inr_mem_free_of_mem_basis X S a t ht⟩

private theorem freeIndexMap_injective (X : GaussianRayAgreement) {τ : Type} [Fintype τ] (S : SumProductState (Fin X.s ⊕ τ))
    (a : Fin X.m → S.γ) : Function.Injective (freeIndexMap X S a) := by
  rintro (j | ⟨i | t, hi⟩) (j' | ⟨i' | t', hi'⟩) he <;> simp only [freeIndexMap] at he
  · by_cases h : ∃ k, a k = j.1 <;> by_cases h' : ∃ k, a k = j'.1 <;> simp only [h, h', dite_true, dite_false,
      reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq, Subtype.mk.injEq] at he
    · exact congrArg Sum.inl (Subtype.ext (h.choose_spec.symm.trans (he ▸ h'.choose_spec)))
    · exact congrArg Sum.inl (Subtype.ext he)
  · by_cases h : ∃ k, a k = j.1 <;> simp [h] at he
  · by_cases h : ∃ k, a k = j.1 <;> simp [h] at he
  · by_cases h' : ∃ k, a k = j'.1 <;> simp [h'] at he
  · simp only [Sum.inr.injEq] at he
    subst he; rfl
  · simp at he
  · by_cases h' : ∃ k, a k = j'.1 <;> simp [h'] at he
  · simp at he
  · simp only [Sum.inl.injEq, Subtype.mk.injEq, Sum.inr.injEq] at he
    subst he; rfl

theorem combined_lifted_independence : CombinedLiftedIndependence := by
  intro X g τ _ S a K' _ _ _ x' hX _ _ heq hind
  have hy : AlgebraicIndependent ℚ X.y := hX.indep
  have hsum := AlgebraicIndependent.sumElim_comp hy hind
  have hcomp := hsum.comp (freeIndexMap X S a) (freeIndexMap_injective X S a)
  convert hcomp using 1
  funext l
  rcases l with j | ⟨i | t, hi⟩
  · by_cases h : ∃ k, a k = j.1
    · have hnot : Sum.inl j.1 ∉ freeCoordinates2 X S a := by
        intro hm
        simp only [freeCoordinates2, Finset.inl_mem_disjSum, Finset.mem_filter] at hm
        obtain ⟨k, hk⟩ := h
        exact hm.2 k hk
      have h0 := heq _ hnot
      simp only [extensionEquations, Sum.elim_inl, Sum.elim_inr, h, dite_true, map_sub, aeval_X,
        Function.comp_apply, GaussianRayAgreement.y, sub_eq_zero] at h0
      simpa [combinedLiftedCoordinates, liftedFreeParameters, freeIndexMap, h, GaussianRayAgreement.y] using h0
    · simp [combinedLiftedCoordinates, liftedFreeParameters, freeIndexMap, h]
  · simp [combinedLiftedCoordinates, combinedPoint2, freeIndexMap, GaussianRayAgreement.y]
  · simp [combinedLiftedCoordinates, combinedPoint2, freeIndexMap]

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.RegularSystemPrimeLifting
