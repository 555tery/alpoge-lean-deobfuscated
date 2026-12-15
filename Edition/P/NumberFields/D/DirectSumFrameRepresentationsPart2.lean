/- Reading edition
Proves that direct sums preserve frames and combines two representations using coordinate
projections, adding their errors and a reduction compatibility allowance.
-/

import P.NumberFields.S.SlopeEstimateDependencyReductionsPart2
import P.NumberFields.V.ValueContextScaleAndParameterBoundsPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm HeightElimination
open ArithmeticCore.E (IntegerObservable IsAdapted renameFamily2)

namespace localApproxSumStatement

variable {R 𝒜 𝒜' σ σ' : Type} [CommRing R]

theorem isAdapted_self {τ : Type} (Z : τ → IntegerObservable) : IsAdapted Z Z 0 := by
  simp [IsAdapted, PrimeCoordinates.prob]

theorem blockDiag_restrict_inl [Fintype 𝒜] [Fintype 𝒜'] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) :
    IsRowFormPullback (fun v : 𝒜 ⊕ 𝒜' → ℤ => v ∘ Sum.inl) w (blockDiagWeights w w' ∘ Sum.inl) := by
  refine ⟨⟨fun _ _ => rfl, fun v => ⟨Sum.elim v 0, rfl⟩⟩, fun α v => ?_⟩
  simp [tripleForm, Fintype.sum_sum_type, blockDiagWeights]

theorem blockDiag_restrict_inr [Fintype 𝒜] [Fintype 𝒜'] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) :
    IsRowFormPullback (fun v : 𝒜 ⊕ 𝒜' → ℤ => v ∘ Sum.inr) w' (blockDiagWeights w w' ∘ Sum.inr) := by
  refine ⟨⟨fun _ _ => rfl, fun v => ⟨Sum.elim 0 v, rfl⟩⟩, fun α v => ?_⟩
  simp [tripleForm, Fintype.sum_sum_type, blockDiagWeights]

theorem isFrameReduction_blockDiag {A : LocalExpansionData} (P : A.pairConsistencyIndicator) (w : σ → 𝒜 →
    A.CoordPolynomial) (w' : σ' → 𝒜' → A.CoordPolynomial)
    (hw : IsFrameAtPrime P w) (hw' : IsFrameAtPrime P w') : IsFrameAtPrime P (blockDiagWeights w w') := by
  unfold IsFrameAtPrime IsFrame2 at *
  let f := (LinearEquiv.sumArrowLequivProdArrow 𝒜 𝒜' (PrimeCoordinates.PrimeFieldClosure (P.1 : ℕ))
    (PrimeCoordinates.PrimeFieldClosure (P.1 : ℕ))).symm.toLinearMap
  have key := (linearIndependent_inl_union_inr' hw hw').map' f (LinearEquiv.ker _)
  convert key using 1
  funext α l
  rcases α with α | α <;> rcases l with l | l <;> simp [f, blockDiagWeights]

end localApproxSumStatement

theorem local_approx_sum_holds : DirectSumRepresentationReduction := by
  intro ringType fieldType A n S P 𝒜 σ 𝒜' σ' _ _ _ _ _ _ _ _ Z Z' w w' a a' y y' e e' p t hP hFibreInterp hZ' h
    h' ht
  have hF := localApproxSumStatement.isFrameReduction_blockDiag P w w' h.1 h'.1
  have hOneApply : ∀ {τ : Type} [Fintype τ] (X : τ → IntegerObservable), renameFamily2 1 X = X :=
    fun X => funext fun _ => PrimeCoordinates.RenamingInvariance.rename_one _
  have hl : S.IsFrameApproximationAtPrime P (Sum.elim Z Z') (blockDiagWeights w w' ∘ Sum.inl) a y e p := by
    have := (fieldType S P Z w a y e p hP h).carry (Sum.elim Z Z') (fun v => v ∘ Sum.inl) _ 1 0 hFibreInterp
      (by rw [hOneApply]; exact localApproxSumStatement.isAdapted_self Z) (localApproxSumStatement.blockDiag_restrict_inl w w')
    simpa only [one_smul, sub_zero] using this
  have hr : S.IsFrameApproximationAtPrime P (Sum.elim Z Z') (blockDiagWeights w w' ∘ Sum.inr) a' y' e' p := by
    have := (fieldType S P Z' w' a' y' e' p hP h').carry (Sum.elim Z Z') (fun v => v ∘ Sum.inr) _ 1 0
      hZ' (by rw [hOneApply]; exact localApproxSumStatement.isAdapted_self Z') (localApproxSumStatement.blockDiag_restrict_inr w w')
    simpa only [one_smul, sub_zero] using this
  have hL : S.IsFrameApproximationAtPrime P (Sum.elim Z Z') (blockDiagWeights w w') (sumWeightVector a (0 : σ' × Fin n → ℝ≥0)) y e
      p := by
    refine ⟨hF, fun E hE => ?_⟩
    rw [((ringType S P (blockDiagWeights w w') E hP hF hE.1).sub Sum.inl _ a Sum.inl_injective
      (fun _ _ => rfl) ?_).2]
    · exact hl.2 E hE
    · rintro ⟨α | α, j⟩ hx
      · exact absurd ⟨α, rfl⟩ hx
      · rfl
  have hR : S.IsFrameApproximationAtPrime P (Sum.elim Z Z') (blockDiagWeights w w') (sumWeightVector (0 : σ × Fin n → ℝ≥0) a') y'
      e' p := by
    refine ⟨hF, fun E hE => ?_⟩
    rw [((ringType S P (blockDiagWeights w w') E hP hF hE.1).sub Sum.inr _ a' Sum.inr_injective
      (fun _ _ => rfl) ?_).2]
    · exact hr.2 E hE
    · rintro ⟨α | α, j⟩ hx
      · rfl
      · exact absurd ⟨α, rfl⟩ hx
  have hsum := (fieldType S P _ _ _ y e p hP hL).box _ y' e' t hR ht
  have hw : sumWeightVector a (0 : σ' × Fin n → ℝ≥0) + sumWeightVector 0 a' = sumWeightVector a a' := by
    funext x
    rcases x with ⟨α | α, j⟩ <;> simp [sumWeightVector]
  rwa [hw] at hsum

end ArithmeticCore.NumberFields.SlopeEstimates
