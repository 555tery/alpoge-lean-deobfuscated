/- Reading edition
Uses polynomial specialization and Jacobian estimates to bound lifted coordinates over the
selected parameter family and the combined family of free coordinates.
-/

module
public import P.Arithmetic.R.RegularLiftExtensionCriteria
public import P.Arithmetic.R.RegularityOfCombinedPolynomialSystems
public import P.Arithmetic.A.AlgebraicBoundsForCombinedSystems

@[expose] public section

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.RegularSystemPrimeLifting
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.SubstMap
open ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Field.DerivationFrame ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Field.DerivationFrame.CombinedSystemSize
open Fintype (card)

private theorem val_eq_phi_of_mem18 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {y : K} (h : y ∈ z.A) :
    z.val y = z.φ ⟨y, h⟩ :=
  dif_pos h

private theorem aeval_mem_and_val_aeval29 {ι K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) (w : ι → K)
    (hw : ∀ i, w i ∈ z.A) (f : MvPolynomial ι ℤ) :
    aeval w f ∈ z.A ∧ z.val (aeval w f) = aeval (z.val ∘ w) f := by
  let w₀ : ι → z.A := fun i => ⟨w i, hw i⟩
  have key : ((aeval w₀ f : z.A) : K) = aeval w f := comp_aeval_apply w₀ z.A.subtype.toIntAlgHom f
  rw [← key]
  refine ⟨(aeval w₀ f).2, ?_⟩
  rw [val_eq_phi_of_mem18 z (aeval w₀ f).2]
  have hφ := comp_aeval_apply w₀ z.φ.toIntAlgHom f
  have hWitness : (fun i => z.φ.toIntAlgHom (w₀ i)) = z.val ∘ w := funext fun i => (val_eq_phi_of_mem18 z (hw i)).symm
  rw [hWitness] at hφ
  exact hφ

private theorem specialises_of_mem_and_val {ι K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) (w : ι → K) (t : ι → F)
    (h : ∀ i, w i ∈ z.A ∧ z.val (w i) = t i) : Specialises2 w t := by
  intro f hf
  have hz := (aeval_mem_and_val_aeval29 z w (fun i => (h i).1) f).2
  have h0 : z.val (0 : K) = 0 := by
    rw [val_eq_phi_of_mem18 z z.A.zero_mem]
    exact map_zero z.φ
  have ht : z.val ∘ w = t := funext fun i => (h i).2
  rw [hf, h0, ht] at hz
  exact hz.symm

theorem lifted_coordinate_size_bounds : LiftedCoordinateSizeBounds := by
  classical
  intro etale G hG X g τ _ ω S c a K' _ _ _ x' z' hcard hS hApprox hT ha hVal2 hx' heq
  let W : S.γ ⊕ ((Fin X.s ⊕ τ) ⊕ Empty) → K' :=
    Sum.elim (x' ∘ .inl) (Sum.elim (Sum.elim (algebraMap X.K K' ∘ X.T) (x' ∘ .inr)) Empty.elim)
  let t : (Fin X.s ⊕ τ) ⊕ Empty → ℚ := Sum.elim (Sum.elim (X.z.val ∘ X.T) ω) Empty.elim
  have hWAux2 : ∀ i, W i ∈ z'.A ∧ z'.val (W i) = Sum.elim c t i := by
    rintro (j | ((i | s) | k))
    · exact hx' (.inl j)
    · exact hVal2 _ (X.mem.2.2 i)
    · exact hx' (.inr s)
    · exact k.elim
  have hH : ∀ j ∉ S.U, aeval (x' ∘ .inl) (S.H j) = 0 := by
    intro j hj
    have hVanish : (Sum.inl j : S.γ ⊕ τ) ∉ freeCoordinates2 X S a := by simp [freeCoordinates2, hj]
    have hna : ¬ ∃ k, a k = j := fun ⟨k, hk⟩ => hj (hk ▸ (ha k).1)
    have h := heq _ hVanish
    simp only [extensionEquations, Sum.elim_inl, dif_neg hna, if_neg hj, aeval_rename] at h
    exact h
  have hR : ∀ i ∉ S.T,
      aeval (Sum.elim (x' ∘ .inl) (Sum.elim (algebraMap X.K K' ∘ X.T) (x' ∘ .inr))) (S.R i) = 0 := by
    rintro (i | s) hi
    · exact absurd (hT i) hi
    · have hVanish : (Sum.inr s : S.γ ⊕ τ) ∉ freeCoordinates2 X S a := by simp [freeCoordinates2, hi]
      have h := heq _ hVanish
      simp only [extensionEquations, Sum.elim_inr, if_neg hi, aeval_rename]  at h
      convert h using 3
      funext l
      rcases l with l | i | s <;> rfl
  have hE : IsRegularSystemAt S.U S.H (x' ∘ .inl) :=
    etale S.γ K' ℚ S.U S.H (x' ∘ .inl) c (specialises_of_mem_and_val z' _ _ fun j => hx' (.inl j)) hH hApprox.1
  have hIndexJ : IsRegularSystemAt (combinedFreeIndices3 Empty S) (combinedEquations (fun k : Empty => k.elim) S) (Sum.elim c t) :=
    combined_system_regular (Fin X.s ⊕ τ) Empty ℚ (fun k => k.elim) S t c (fun k => k.elim) (by simp) hApprox
  have hZeroTerm : ∀ i ∉ combinedFreeIndices3 Empty S, aeval W (combinedEquations (fun k : Empty => k.elim) S i) = 0 := by
    rintro (j | i | k) hi
    · simp only [combinedEquations, Sum.elim_inl, aeval_rename]
      exact hH j fun h => hi (by simp [combinedFreeIndices3, h])
    · simp only [combinedEquations, Sum.elim_inr, Sum.elim_inl, aeval_rename]
      convert hR i (fun h => hi (by simp [combinedFreeIndices3, h])) using 3
      funext l
      rcases l with l | l <;> rfl
    · exact k.elim
  have hComponentIndep := etale _ K' ℚ (combinedFreeIndices3 Empty S) (combinedEquations (fun k : Empty => k.elim) S) W (Sum.elim c t)
    (specialises_of_mem_and_val z' W _ hWAux2) hZeroTerm hIndexJ
  have hsize : ∀ i, AlgOfSize2 (G (3 * g)) (combinedLiftedCoordinates X S x') (W i) := fun i =>
    algOfSize_reindex_equiv (Equiv.ofBijective _ (combinedFreeIndex_bijective Empty S)) (by rintro (p | p) <;> rfl)
      (hG (3 * g) _ K' (combinedFreeIndices3 Empty S) (combinedEquations (fun k : Empty => k.elim) S) W
        (by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_empty]; have := hS.1; omega)
        (fun i _ => bounded_mono126 (by omega) (combined_equation_bounded (fun k => k.elim) hS i)) hComponentIndep i)
  refine ⟨fun j => hG (3 * g) S.γ K' S.U S.H (x' ∘ .inl) (by have := hS.1; omega)
    (fun j _ => bounded_mono126 (by omega) (hS.2.1 j)) hE j, ?_⟩
  rintro (j | s)
  · exact hsize (.inl j)
  · exact hsize (.inr (.inl (.inr s)))

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.RegularSystemPrimeLifting
