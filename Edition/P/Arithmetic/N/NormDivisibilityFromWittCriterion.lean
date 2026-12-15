/- Reading edition
Combines the Witt determinant vanishing criterion, constant-coefficient nonvanishing and
polynomial naturality to derive the norm divisibility statement with an explicit constant.
-/

module
public import P.Arithmetic.W.WittAuxiliaryNormDivisibility

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.Constants2.AuxiliaryParameterEstimates
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module StatementData ArithmeticCore.UniformSelection.SplitGadget ArithmeticCore.V.QuotientClosure
open ArithmeticCore.V (evaluationHom2)

theorem norm_divisibility_from_witt_criterion_holds : NormDivisibilityFromWittCriterion := by
  intro hSA hSAux hSqrtBound hES d N n k a a' κ E hn
  obtain ⟨c₀, hc₀⟩ := hSA d N n k a a' κ E hn
  refine ⟨c₀, fun G => ?_⟩
  obtain ⟨k₀, hk₀⟩ := hc₀ G
  refine ⟨k₀, fun k' hk' γ α β σ μ _ _ _ _ den num e u mon τ γ' t s gammaPrime F _ _ c x p _ ϕ hHeightProd hHomogenize hMon hrange hτ hs
    hInputs2 h0 hj hMeasureZero => ?_⟩
  have hEvalEq : (fun q : (β ⊕ Bool ⊕ μ × μ) × Fin d => eval₂ ((WittVector.map C).comp (ϕ q.2))
      (fun l => wittVariables p (fun _ : AuxiliaryRelationVar α β μ × Fin d => n) (PrimeCoordinates.PrimeFieldClosure p) (l, q.2))
      (clearedSubstitution (specialize c den) (fun l => specialize c (num l)) e u a E mon q.1)) =
      fun q => eval₂ (WittVector.map C)
        (fun l => wittVariables p (fun _ : AuxiliaryRelationVar α β μ × Fin d => n) (PrimeCoordinates.PrimeFieldClosure p) (l, q.2))
        (clearedSubstitution (specialize (ϕ q.2 ∘ c) den) (fun l => specialize (ϕ q.2 ∘ c) (num l)) e u a E mon q.1) := by
    funext q
    rw [← MvPolynomial.eval₂_map, hSqrtBound.1, hSqrtBound.2, funext fun l => hSqrtBound.2 _ _ _ _ (ϕ q.2) c (num l)]
  rw [hEvalEq] at hMeasureZero
  obtain ⟨i, hi⟩ := hk₀ k' hk' p (PrimeCoordinates.PrimeFieldClosure p) α β σ μ (fun i => specialize (ϕ i ∘ c) den)
    (fun i l => specialize (ϕ i ∘ c) (num l)) e u mon τ γ' t s gammaPrime hHomogenize hMon hrange hτ hs hInputs2 h0 hj
    (fun q => ϕ q.2 (x q.1)) hMeasureZero
  by_contra hNotDvd2
  refine hSAux F d p ϕ _ hHeightProd hNotDvd2 i ?_
  rw [map_mul, map_mul, map_mul, RingHom.map_det, ← hES]
  exact hi

end ArithmeticCore.ExtendedVars.Constants2.AuxiliaryParameterEstimates
