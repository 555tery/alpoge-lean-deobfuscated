/- Reading edition
Combines primitive element data, norm polynomials, coordinate relations and auxiliary
estimates to establish the number field vanishing reduction at the imported block size.
-/

module
public import P.Arithmetic.I.IntegralGeneratorsAndWittEmbeddings
public import P.Arithmetic.W.WittSubstitutionAndScalarRestriction
public import P.Arithmetic.I.IntegralPrimitiveElementHeightInputs

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField

theorem vanishing_reduction_of_main_inputs (h1 : ExistsIntegralGenerator) (h2 : NormFormSmallCoefficients) (h3 : RestrictScalarsHeightBound) (h4 : WittEmbeddingsOfNorm) (h5 : ExistsGoodPrimeIntegerVanishing) (h6 : IntegerVanishingTransfers) :
    numberFieldVanishingReduction importedBlockSize := by
  classical
  refine ⟨sq_le_number_field_reduction_bound, ?_⟩
  intro d ι κ _ _ n s k J₀ Q hι hκ hd hkCond hn hs hC
  intro F _ _ hF J z ρ u g τ γ M hJ₀ hJBound hz hρ hu hM hGammaCond
  obtain ⟨θ, f, Δ, co, hT⟩ := h1 F d hF
  obtain ⟨Nf, hNfBound, hNfSpec, hNe⟩ := h2 F d θ f Δ co hT
  have hScalePos : (0 : ℝ) < (((Q + 1) * importedBlockSize k : ℕ) : ℝ) :=
    Nat.cast_pos.2 (Nat.mul_pos (Nat.succ_pos Q) (number_field_reduction_bound_pos k))
  obtain ⟨ρ', hRhoSpec, hRhoBound, hRhoApprox⟩ := h3 F d k θ f Δ co hT ι κ ρ (J / (((Q + 1) * importedBlockSize k : ℕ) : ℝ))
    (fun i => (hρ i).1) (fun i a => (le_div_iff₀' hScalePos).2 ((hρ i).2.1 a))
  obtain ⟨p, hp, hpLarge, hpk, hpMain⟩ := h5 F d ι κ n s k J₀ Q θ f Δ co Nf ρ' J z ρ u g τ γ M hT hι hκ hd hkCond hn hs
    hNfBound hNfSpec hNe hRhoSpec hRhoBound hRhoApprox hC hJ₀ hJBound hz hρ hu hM hGammaCond
  have hΔ : ¬ (p : ℤ) ∣ Δ := fun h => hpLarge (dvd_mul_of_dvd_right h M)
  obtain ⟨σ, hσ⟩ := h4 F d θ f Δ co hT p hΔ
  refine ⟨p, hp, σ, fun h => hpLarge (dvd_mul_of_dvd_left h Δ),
    lt_of_le_of_lt (le_trans (Nat.le_self_pow two_ne_zero k) (sq_le_number_field_reduction_bound k)) hpk, hσ, ?_⟩
  exact h6 F d ι κ n s k θ f Δ co Nf ρ' z ρ u g τ γ p σ hT hd hkCond hNe (fun i => (hρ i).1) hRhoApprox hΔ hσ hpMain

theorem vanishing_reduction_of_auxiliary_inputs (t0 : primitiveElementAssembly) (t1 : smallIntegralPrimitiveElement) (t2 : primitivePolynomialHeightBound) (hEstimate13 : boundedBezoutDenominator) (zilber_pink_of_orthogonal_to_both : powerBasisCoordinateHeightBound)
    (n1 : NormFormSmallCoefficients) (r1 : RestrictScalarsHeightBound) (e0 : HenselImpliesWittEmbeddings) (e1 : HenselWittLift) (a1 : ExistsGoodPrimeIntegerVanishing)
    (x0 : WittLemmasImplyTransfer) (x1 : SubstPreservesWeight) (scaled_C_zero_add_beta_le_C_zero_aux : EvalCompSubst) (cubic_constant_bound_le_n : SubstFrobeniusLift) (hNullMono : NullSpaceMonotone) (hWeightShift4 : WeightSpaceShift) (hRelMono : RelationSpaceMonotone)
    (hRelBound6 : RestrictedScalarsRelations) (hFinalStep7 : NormFormFactorization) : numberFieldVanishingReduction importedBlockSize :=
  vanishing_reduction_of_main_inputs (t0 t1 t2 hEstimate13 zilber_pink_of_orthogonal_to_both) n1 r1 (e0 e1) a1 (x0 x1 scaled_C_zero_add_beta_le_C_zero_aux cubic_constant_bound_le_n hNullMono hWeightShift4 hRelMono hRelBound6 hFinalStep7)

end ArithmeticCore
