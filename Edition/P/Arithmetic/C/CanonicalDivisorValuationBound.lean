/- Reading edition
Proves that for any valuation subring containing the coordinates of a nonempty affine
atlas chart, some tuple of chart coordinates yields valuation at least one for the
canonical divisor equation ratio times its Jacobian.
-/

module
public import P.Arithmetic.P.PairToAtlasTransferStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.AtlasInequalityTransfer
open StatementData NumberField Height Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.HeightTransfer2 ArithmeticCore.V.SchemeSetting2 Variety2

variable {k : Type} [Field k] [NumberField k] {V : Variety2 k} {q s : ℕ}

theorem exists_jacobian_valuation_ge_one (hFE : DetPairingExists) (hCastEq : KaehlerRankEqDim) (hCF : AffineCanonicalFormIntegral)
    (𝒜 : V.Atlas2 q s) (shiftDerivation : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K))
    (hDual15 : ∀ a b, shiftDerivation b (𝒜.τ a) = if a = b then 1 else 0) {K : V.Divisor2} {φ κ : V.K} {i : Fin (q + 1)}
    (hK : K.IsDivisorOf2 (φ • wedge2 𝒜.τ)) (hκ : K.IsEquationOn2 (𝒜.U i) κ) (hU : ∃ x, x ∈ (𝒜.U i).1)
    (O : ValuationSubring V.K) (hO : ContainsCoords O (𝒜.t i)) :
    ∃ I : Fin V.dim → Fin s, 1 ≤ O.valuation (κ / φ * jacobianDet4 (⇑shiftDerivation) (𝒜.t i ∘ I)) := by
  obtain ⟨x, hx⟩ := hU
  have hKappaPos : κ ≠ 0 := by
    intro h0
    exact (hκ x hx).1 (by simp [h0])
  have hPhiNonneg : φ ≠ 0 := by
    intro h0
    exact hK.1 (by simp [h0])
  obtain ⟨I, c, hCAux8, hc⟩ := hCF k V (𝒜.U i) s (𝒜.t i) K (φ • wedge2 𝒜.τ) κ O ⟨x, hx⟩
    (𝒜.embedCoordVars i) hK hκ hO
  obtain ⟨E, hE, -⟩ := hFE k V.K V.dim (hCastEq k V) shiftDerivation
  have hESpec2 : ∀ z : Fin V.dim → V.K, E (wedge2 z) = jacobianDet4 (⇑shiftDerivation) z := fun z => hE z
  have hτ : E (wedge2 𝒜.τ) = 1 := by
    rw [hESpec2]
    unfold jacobianDet4
    have : (Matrix.of fun a b => shiftDerivation b (𝒜.τ a)) = (1 : Matrix (Fin V.dim) (Fin V.dim) V.K) := by
      ext a b
      simp [hDual15, Matrix.one_apply]
    rw [this, Matrix.det_one]
  have key : κ⁻¹ * φ = c * jacobianDet4 (⇑shiftDerivation) (𝒜.t i ∘ I) := by
    have := congrArg E hc
    rw [map_smul, map_smul, map_smul, hτ, hESpec2] at this
    simpa [smul_eq_mul, mul_assoc] using this
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp [hKappaPos, hPhiNonneg] at key
  refine ⟨I, ?_⟩
  have hVal2 : κ / φ * jacobianDet4 (⇑shiftDerivation) (𝒜.t i ∘ I) = c⁻¹ := by
    have hj : jacobianDet4 (⇑shiftDerivation) (𝒜.t i ∘ I) = κ⁻¹ * φ / c := by
      rw [key]; field_simp
    rw [hj]; field_simp
  rw [hVal2]
  have hle : O.valuation c ≤ 1 := (O.valuation_le_one_iff c).2 hCAux8
  calc (1 : _) = O.valuation (c * c⁻¹) := by rw [mul_inv_cancel₀ hc0, map_one]
    _ = O.valuation c * O.valuation c⁻¹ := map_mul _ _ _
    _ ≤ O.valuation c⁻¹ := mul_le_of_le_one_left' hle

end ArithmeticCore.Complete2.AtlasInequalityTransfer
