/- Reading edition
Applies monic relation vanishing transfer to scaled embedding data under algebraic
independence, minimality and regularity assumptions.
-/

import P.Arithmetic.G.GenericPointStandardness
import P.Vojta.G.GenericRootSpecialization

noncomputable section
namespace ArithmeticCore.ExtendedVars.PointBounds2.PointBoundReduction
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.FourPointHypotheses.GenericSpecialization

theorem regular_specialization_of_transfer (hg : MonicRelationVanishingTransfer) : StandardOfGenericPoint := by
  intro F γ σ K _ _ _ _ s r _ _ 𝒮 ρ c e x' hXSpec hT hSAux hSigmaAux hB hA hρ S' _ _ t ϑ hreg
  obtain ⟨hW, -, hRegB⟩ := hreg
  have hBs : ∀ l : σ ⊕ Fin r, evalCoeffPoly (algebraMap F S' ∘ c) t ϑ 𝒮.B ≠ 0 := fun l h =>
    hRegB l (by rw [ScaledEmbedding.coord2, h, div_zero])
  have hx' : (fun l => evalCoeffPoly (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) hXSpec (𝒮.A l) /
      evalCoeffPoly (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) hXSpec 𝒮.B) = x' := by
    funext l; rw [← hA l, mul_div_cancel_left₀ _ hB]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have hgen : evalCoeffPoly (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) hXSpec (homogeneousSubstitution2 𝒮.B 𝒮.A (ρ i)) = 0 := by
      rw [eval_homogenized_comp _ _ _ _ _ _ hB, hx', hρ i, mul_zero]
    have h := hg F γ (Fin s) K S' c _ hXSpec 𝒮.W _ hT 𝒮.monic hSAux hSigmaAux hgen t ϑ hW
    rw [eval_homogenized_comp _ _ _ _ _ _ (hBs (.inr i))] at h
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (hBs (.inr i)))
  · have hgen : evalCoeffPoly (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) hXSpec
        (𝒮.A (.inl (e j)) - 𝒮.B * Polynomial.C (X (.inr j))) = 0 := by
      simp only [evalCoeffPoly, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at hA ⊢
      rw [← hA]; simp [evaluationHom2]
    have h := hg F γ (Fin s) K S' c _ hXSpec 𝒮.W _ hT 𝒮.monic hSAux hSigmaAux hgen t ϑ hW
    simp only [evalCoeffPoly, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h
    rw [ScaledEmbedding.coord2, div_eq_iff (hBs (.inl (e j))), evalCoeffPoly, evalCoeffPoly, sub_eq_zero.1 h]
    simp [evaluationHom2, mul_comm]
end ArithmeticCore.ExtendedVars.PointBounds2.PointBoundReduction
