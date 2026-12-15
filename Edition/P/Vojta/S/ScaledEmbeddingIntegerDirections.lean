/- Reading edition
Combines regularity and minimality data for a scaled embedding with auxiliary field
witnesses to establish the required condition on integer directions.
-/

import P.Vojta.S.ScaledTangentGeneratorsAndPlaceBounds
import P.Arithmetic.S.SpanningBySpecializedJacobianMinors

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.SpanningSpecialization
open Fintype (card)

theorem integer_directions_of_scaled_witnesses : GenericSpanningTransfer := by
  intro K γ σ _ _ _ _ _ s r 𝒮 c t ϑ ξ z ⟨hT, hMin2, hreg, _⟩ ⟨E, _, _, t₀, theta2, hRegular10, hSpanEq7⟩
  set combinedCoeffs : γ ⊕ (Fin (card σ) × γ) → ℚ := Sum.elim c fun p => (z p.1 p.2 : ℚ) with hLe
  have hMapComp : ∀ (F : Type) [Field F] [CharZero F], algebraMap ℚ F ∘ combinedCoeffs =
      Sum.elim (algebraMap ℚ F ∘ c) fun p : Fin (card σ) × γ => (z p.1 p.2 : F) := by
    intro F _ _
    rw [hLe, Sum.comp_elim]
    congr 1
    funext p
    simp
  obtain ⟨J, hIndexJ⟩ := (spanning_iff_exists_nonzero_minor 𝒮 hRegular10 _).1 hSpanEq7
  have hE : evalCoeffPoly (algebraMap ℚ E ∘ combinedCoeffs) t₀ theta2 (logDerivMinorPolynomial 𝒮 J) ≠ 0 := by
    rw [hMapComp E]
    exact (eval_minor_poly_eq_det 𝒮 _ (fun b k => (z b k : E)) t₀ theta2 J).trans_ne hIndexJ
  set W' := 𝒮.W.map (rename (Sum.map Sum.inl id : γ ⊕ Fin s → (γ ⊕ (Fin (card σ) × γ)) ⊕ Fin s)).toRingHom
  have hEvalBound4 : evalCoeffPoly (algebraMap ℚ K ∘ combinedCoeffs) t ϑ W' = 0 := by
    rw [hMapComp K, eval_coeff_poly_rename_extra_params]
    exact hreg.1
  have hMapTheta2 : Derivations2.IsMinimalForEvaluation (algebraMap ℚ K ∘ combinedCoeffs) t ϑ W' := by
    rw [hMapComp K]
    exact minimal_at_root_add_int_params z 𝒮.monic hMin2
  have hEvalZeroE : evalCoeffPoly (algebraMap ℚ E ∘ combinedCoeffs) t₀ theta2 W' = 0 := by
    rw [hMapComp E, eval_coeff_poly_rename_extra_params]
    exact hRegular10.1
  have hK := generic_ne_zero_of_specialized_ne_zero combinedCoeffs (logDerivMinorPolynomial 𝒮 J) (𝒮.monic.map _) hT hEvalBound4 hMapTheta2 hEvalZeroE hE
  rw [hMapComp K] at hK
  exact (spanning_iff_exists_nonzero_minor 𝒮 hreg _).2 ⟨J, (eval_minor_poly_eq_det 𝒮 _ (fun b k => (z b k : K)) t ϑ J).symm.trans_ne hK⟩

end ArithmeticCore.V.AtlasAssembly
