/- Reading edition
Combines monic relation vanishing transfer with a bound at the third growth iterate to
obtain a regular embedding estimate at the fourth iterate.
-/

import P.Arithmetic.S.SpanningSpecializationAlternative
import P.Arithmetic.S.SpanningBySpecializedJacobianMinors

noncomputable section
namespace ArithmeticCore.ExtendedVars.PointBounds2.PointBoundReduction
open MvPolynomial NumberField StatementData ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.FourPointHypotheses.RationalTangentConditions
open ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.SpanningSpecialization
open Fintype (card)

theorem embedding_bound_of_third_iterate : SpanningAlternativeOfSpecialization := by
  intro hGen a G hG hnorm F γ σ _ _ _ _ _ s r g 𝒮 ρ c t ϑ H K _ _ T Θ hcard hsize hH hc hreg hT hAux hThetaSpec E _ _ z
    t₀ hRatePos h hz hRegular10 hSpanEq7
  set d : Fin (card σ) × γ → F := fun p => z p.1 p.2
  set cF : γ ⊕ (Fin (card σ) × γ) → F := Sum.elim c d with hcF
  have hAlgMapComp : ∀ (S : Type) [CommRing S] [Algebra F S], algebraMap F S ∘ cF =
      Sum.elim (algebraMap F S ∘ c) fun p : Fin (card σ) × γ => algebraMap F S (z p.1 p.2) := by
    intro S _ _
    rw [hcF, Sum.comp_elim]
    rfl
  obtain ⟨J, hJSpec⟩ := (spanning_iff_exists_nonzero_minor 𝒮 hRegular10 _).1 hSpanEq7
  have hE : evalCoeffPoly (algebraMap F E ∘ cF) t₀ hRatePos (logDerivMinorPolynomial 𝒮 J) ≠ 0 := by
    rw [hAlgMapComp E]
    exact (eval_minor_poly_eq_det 𝒮 _ (fun b k => algebraMap F E (z b k)) t₀ hRatePos J).trans_ne hJSpec
  set W' := 𝒮.W.map (rename (Sum.map Sum.inl id : γ ⊕ Fin s → (γ ⊕ (Fin (card σ) × γ)) ⊕ Fin s)).toRingHom
  have hEvalK : evalCoeffPoly (algebraMap F K ∘ cF) T Θ W' = 0 := by
    rw [hAlgMapComp K, eval_coeff_poly_rename_extra_params]
    exact hAux
  have hVanish : Derivations2.IsMinimalForEvaluation (algebraMap F K ∘ cF) T Θ W' := hThetaSpec _ d
  have hEvalE : evalCoeffPoly (algebraMap F E ∘ cF) t₀ hRatePos W' = 0 := by
    rw [hAlgMapComp E, eval_coeff_poly_rename_extra_params]
    exact hRegular10.1
  have hK : evalCoeffPoly (algebraMap F K ∘ cF) T Θ (logDerivMinorPolynomial 𝒮 J) ≠ 0 := fun h0 =>
    hE (hGen F _ (Fin s) K E cF T Θ W' (logDerivMinorPolynomial 𝒮 J) hT (𝒮.monic.map _) hVanish hEvalK h0 t₀ hRatePos hEvalE)
  have hCardBound := minor_degree_bound_le_base_growth (g := g) (show card σ ≤ a by omega)
  have hGg := hG.2 g
  have hγ := hsize.1
  have hCardLe : card (γ ⊕ (Fin (card σ) × γ)) ≤ G g := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have := Nat.mul_le_mul_left (card σ) hγ
    omega
  have hWBound2 : UnivariateCoefficientBound (G g) W' := univariate_coefficient_bound_mono (by nlinarith) (univariate_coefficient_bound_map_rename _ hsize.2.1)
  have hfb : UnivariateCoefficientBound (G g) (logDerivMinorPolynomial 𝒮 J) := univariate_coefficient_bound_mono (by omega) (univariate_bound_minor_poly 𝒮 hsize J)
  have hOneLeH : 1 ≤ H + |h| := by linarith [abs_nonneg h]
  have hc' : ∀ k, ht (cF k) ≤ H + |h| := by
    rintro (k | p)
    · exact (hc k).trans (by linarith [abs_nonneg h])
    · exact (hz p.1 p.2).trans (by linarith [le_abs_self h])
  have hEvalZero : evalCoeffPoly cF t ϑ W' = 0 := by
    rw [hcF, eval_coeff_poly_rename_extra_params]
    exact hreg.1
  rcases hnorm F _ s (G g) W' (logDerivMinorPolynomial 𝒮 J) cF (H + |h|) K T Θ t ϑ hCardLe (𝒮.monic.map _) hWBound2 hfb hOneLeH hc' hT hEvalK
    hVanish hK hEvalZero with hrel | hNonzero
  · left
    rwa [← Function.iterate_succ_apply G 3 g] at hrel
  · right
    exact (spanning_iff_exists_nonzero_minor 𝒮 hreg _).2 ⟨J, (eval_minor_poly_eq_det 𝒮 c z t ϑ J).symm.trans_ne hNonzero⟩

end ArithmeticCore.ExtendedVars.PointBounds2.PointBoundReduction
