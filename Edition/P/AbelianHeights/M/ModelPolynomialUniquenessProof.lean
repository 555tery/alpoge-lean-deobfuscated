/- Reading edition
Constructs p-derivations with prescribed values on Jacobian coordinates when the Jacobian
reduces to a unit, then combines this with the listed reductions to prove model polynomial
uniqueness.
-/

module
public import P.AbelianHeights.A.AtlasPolynomialFamilyStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.SlotRelation

open MvPolynomial

private theorem exists_p_derivation_with_values {p : ℕ} [Fact p.Prime] {B R σ : Type} [CommRing B]
    [CommRing R] [CharP R p] [Fintype σ] [DecidableEq σ] (hInput46 : JacobianDeltaCorrection) {f : σ → B} {W : B}
    (F : JacobianCoordinates ℤ f W) (π : B →+* R) {δ : B → R} (hδ : IsPDerivation p π 1 δ) (hW : IsUnit (π W))
    (t : σ → R) : ∃ δ' : B → R, IsPDerivation p π 1 δ' ∧ ∀ i, δ' (f i) = t i := by
  obtain ⟨hb, hbControl, hbf, hpf, -⟩ := hInput46 p B R σ f W F π δ hδ
  have hu := hW.pow p
  refine ⟨fun b => ↑hu.unit⁻¹ * (F.correctedDelta p π δ b + ∑ i, t i * F.partialFrobenius p π i b), ?_,
    fun j => ?_⟩
  · convert (hb.add (IsPDerivation.sum2 Finset.univ t (fun _ => 0) _ fun i _ => hbControl i)).const_mul2
      (↑hu.unit⁻¹ : R) using 1
    rw [Finset.sum_eq_zero fun i _ => mul_zero (t i), add_zero, hu.val_inv_mul]
  · simp only [hbf, hpf, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      zero_add]
    rw [mul_left_comm, hu.val_inv_mul, mul_one]

theorem model_polynomial_uniqueness_of_reductions : ModelPolynomialUniquenessReduction := by
  intro hInput46 hFE hE hCF p _ k _ _ _ 𝒮 R _ _ _ M P l f Q κ hP hW hQ
  have : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
  have : CharP M.Total p := charP_of_injective_algebraMap M.dualNumberDatum.injective p
  obtain ⟨δ₀, hDeltaPos, ϖ, hδ₀, hϖ, hPl⟩ := hP
  rw [hPl l f]
  refine hCF k R 𝒮.Coord _ _ fun t => ?_
  obtain ⟨δ, hδ, hDeltaControl⟩ := exists_p_derivation_with_values hInput46 (M.polynomialJacobianCoords f) M.dualNumberDatum.base hδ₀
    (by rwa [M.hBaseCoord]) fun i => algebraMap k R (t i)
  obtain ⟨hFELeft, hFERight⟩ := hFE p _ _ _ _ _ _ _ _ M.dualNumberDatum 1 δ hδ
  have hEstimate := hE p 𝒮.dim 𝒮.order 𝒮.depth10 𝒮.rank _ _ _ _ _ _ _ _ _ _ _ _ M.dualNumberDatum M.dualNumberDatum
    (.refl2 _) M.dualFormData M.dualFormData 1 1 _ _ (M.polynomialJacobianCoords f) δ₀ (hDeltaPos f) (ϖ f) δ hFELeft l.1 l.2
    M.dual_form_orthonormal ⟨fun _ => (one_smul _ _).symm, fun _ _ => by
      rw [DifferentialReductionData.Morphism2.push_refl, one_mul]; rfl⟩ hδ₀
    (hϖ f) (by rwa [DifferentialReductionData.Morphism2.refl2, RingHom.id_comp]) hFERight.refl2
  have hq := hQ δ hFELeft hδ hFERight
  simp only [hDeltaControl] at hq hEstimate
  simp only [DifferentialReductionData.Morphism2.refl2, one_pow, one_mul, Matrix.det_one, RingHom.id_apply,
    M.hBaseCoord] at hEstimate
  rw [hq, eval_mul, eval_C, mul_assoc, ← hEstimate]
  rfl

end ArithmeticCore.AbelianHeights2.SlotRelation
