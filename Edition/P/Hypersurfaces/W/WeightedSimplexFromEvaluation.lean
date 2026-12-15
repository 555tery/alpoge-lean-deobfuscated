/- Reading edition
Combines the height evaluation hypothesis with algebraicity and derivation identities to
establish the weighted simplex condition over field extensions.
-/

import P.Hypersurfaces.H.HypersurfaceReductionAssembly
import P.Hypersurfaces.A.AlternatingMapsAndLogDifferentials
set_option autoImplicit false
noncomputable section
open ArithmeticCore ArithmeticCore.V.SchemeSetting2
namespace SmoothHypersurfaces2

theorem weighted_simplex_of_evaluation : ImportedLogarithmicSpecialAck.WedgeIndependenceAndEvaluation → DerivationCriteria → weightedSimplex := by
  intro hRealization hDerivative k K _ _ _ _ p m τ f
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  refine ⟨fun hτ hf => ⟨fun h0 => ?_, τ, hτ, fun i => ?_⟩, fun O Z ρ hO hF hρ => ?_⟩
  · obtain ⟨δ, hδ⟩ := (hDerivative k K).2.1 p τ hτ
    obtain ⟨ev, he⟩ := (hRealization k K p).2 m δ
    have h1 : (Matrix.of fun a i => δ a (τ i)) = 1 := by
      ext a i
      rw [Matrix.of_apply, hδ]
      by_cases h : a = i <;> simp [Matrix.one_apply, h]
    have h2 : ev (PiTensorProduct.tprod K fun _ => wedgeD2 k p τ) = 1 :=
      (he fun _ => τ).trans (Finset.prod_eq_one fun e _ => (congrArg Matrix.det h1).trans Matrix.det_one)
    have hAtZero : ImportedLogarithmicSpecialAck.power2 k m τ (f * 1) = 0 := h0
    have h3 : ev (ImportedLogarithmicSpecialAck.power2 k m τ (f * 1)) = 0 := by rw [hAtZero, map_zero]
    rw [ImportedLogarithmicSpecialAck.power2, map_smul, h2, mul_one, smul_eq_mul, mul_one] at h3
    exact hf h3
  · show ImportedLogarithmicSpecialAck.power2 k m τ (f * τ i) = τ i • ImportedLogarithmicSpecialAck.power2 k m τ (f * 1)
    rw [ImportedLogarithmicSpecialAck.power2, ImportedLogarithmicSpecialAck.power2, smul_smul, mul_one, mul_comm]
  · obtain ⟨q, z, t, hz, hD, hWitness⟩ := hF
    let E := (Fintype.equivFin (Fin m → Fin p → Fin q)).symm
    have hu : (p.factorial : K)⁻¹ ∈ O := by simpa using hO (p.factorial : k)⁻¹
    refine ⟨_, fun a => f * ∏ e, ((Matrix.of fun a' b => t a' (E a e b)).det * (p.factorial : K)⁻¹),
      fun a e i => z (E a e i), fun a => AlternatingDifferentialExpansions.mul_prod_mem_of_valuation_le O f ρ _ _ hu hρ fun e => hWitness _, fun a e i => hz _, ?_⟩
    have h := AlternatingDifferentialExpansions.multilinear_alternating_expansion (M := KaehlerDifferential k K) (m := m) (exteriorPower.ιMulti K p) (PiTensorProduct.tprod K)
      (fun a => KaehlerDifferential.D k K (τ a)) (fun i => KaehlerDifferential.D k K (z i)) z t
      (fun a => AlternatingDifferentialExpansions.omega (τ a) z (t a) fun D => hD D a) f
    exact h.trans (Equiv.sum_comp E _).symm

end SmoothHypersurfaces2
