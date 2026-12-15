/- Reading edition
Lifts minimal polynomials of integral elements to monic polynomials over the valuation
ring and finds power bases whose discriminant is a polynomial in the generator with unit
leading coefficient.
-/

import P.Arithmetic.I.IntegralCoefficientCombinations
import P.Arithmetic.D.DiscriminantsAndResultantReduction
import P.Arithmetic.R.ResidueCountingAtZeros

noncomputable section
namespace ArithmeticCore.Pipeline
open coordinateData.V Polynomial Module IntermediateField IsLocalRing
open scoped Polynomial.Bivariate

namespace DiscriminantBasis
variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [hasGraphSizeBound K L]

theorem exists_monic_integral_lift (h : HypImportedCharts) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
    (hf : Transcendental K f) {z : L} (hz : z ∈ hScaleBound10 W.toSubring f) :
    ∃ G : W[X][Y], G.Monic ∧ G.map (valuationSubringEval W f) = (minpoly K⟮f⟯ z).map (algebraMap K⟮f⟯ L) := by
  obtain ⟨G, hm, hGinW, hMapMinpoly2⟩ := exists_monic_minpoly_lift h W hW hf hz
  obtain ⟨G₀, h1, h2⟩ := exists_monic_lift_of_coeff_mem W f hm hGinW
  exact ⟨G₀, h1, h2.trans hMapMinpoly2⟩

theorem exists_power_basis_discr_unit_constant (h : HypImportedCharts) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {g : L} {m : ℕ}
    {Q : Fin m → Place2 K L} (ν : MarkedReductionData W g Q) (hν : ν.HasSimpleMarkedFibersAndDivisor) (F : IntermediateField K L) (hF : K⟮g⟯ = F) :
    ∃ (B : PowerBasis F L) (D : K[X]), B.gen ∈ hScaleBound10 W.toSubring g ∧ W.valuation (D.coeff 0) = 1 ∧
      aeval g D = ((Algebra.discr F B.basis : F) : L) := by
  subst hF
  have := finite_dimensional_over_parameter ν.tr
  obtain ⟨z, hz, S, hS, hSU⟩ := exists_many_distinct_residues h W hW ν hν
  obtain ⟨G, hm, hMapMinpoly2⟩ := exists_monic_integral_lift h W hW ν.tr hz
  have hd : G.natDegree = (minpoly K⟮g⟯ z).natDegree := by
    rw [← hm.natDegree_map (valuationSubringEval W g), hMapMinpoly2, natDegree_map]
  have hRoot5 : (G.map (valuationSubringEval W g)).eval z = 0 := by rw [hMapMinpoly2, eval_map_algebraMap, minpoly.aeval]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : W[X] →+* ResidueField W, ρ = (residue W).comp (evalRingHom 0) := ⟨_, rfl⟩
  obtain ⟨h1, h2⟩ := natDegree_eq_card_and_discr_ne_zero (hm.map ρ) S (fun s hs => by
    obtain ⟨U, a, hU, hg, hza, rfl⟩ := hSU s hs
    exact hρ ▸ residue_eval_eq_zero W hU a hg hza hRoot5) (by rw [hm.natDegree_map, hd, hS]; exact minpoly.natDegree_le z)
  rw [hm.natDegree_map] at h1 h2
  rw [Polynomial.derivative_map, resultant_map_map] at h2
  have htop : K⟮g⟯⟮z⟯ = ⊤ := (Field.primitive_element_iff_minpoly_natDegree_eq _ z).2 (by rw [← hd, h1, hS])
  obtain ⟨B, hB⟩ : ∃ B : PowerBasis K⟮g⟯ L, B.gen = z :=
    ⟨(adjoin.powerBasis (IsIntegral.of_finite K⟮g⟯ z)).map ((equivOfEq htop).trans topEquiv), rfl⟩
  subst hB
  obtain ⟨e, he⟩ := exists_signed_resultant_eval_eq_discr W g B hm hMapMinpoly2
  refine ⟨B, _, hz, ?_, (evalIntegral_apply W g _).symm.trans he⟩
  generalize resultant G (derivative G) G.natDegree G.natDegree = r at h2
  have h3 : ρ ((-1) ^ e * r) ≠ 0 := by
    rw [map_mul, map_pow, map_neg, map_one]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) h2
  generalize (-1) ^ e * r = s at h3
  rw [hρ, RingHom.comp_apply, coe_evalRingHom, ← coeff_zero_eq_eval_zero, Ne, residue_eq_zero_iff,
    W.valuation_lt_one_iff, not_lt] at h3
  rw [coeff_map]
  exact le_antisymm (W.valuation_le_one _) h3

theorem exists_power_basis_unit_discriminant (h : HypImportedCharts) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
    (hf : Transcendental K f) {m : ℕ} {Q : Fin m → Place2 K L} (ν : MarkedReductionData W f⁻¹ Q) (hν : ν.HasSimpleMarkedFibersAndDivisor) :
    ∃ (B : PowerBasis K⟮f⟯ L) (D : K[X]), B.gen ∈ hScaleBound10 W.toSubring f ∧ (∀ n, D.coeff n ∈ W) ∧
      W.valuation D.leadingCoeff = 1 ∧ aeval f D = ((Algebra.discr K⟮f⟯ B.basis : K⟮f⟯) : L) := by
  have := finite_dimensional_over_parameter hf
  have hAtZero3 : f ≠ 0 := fun e => hf (e ▸ isAlgebraic_zero)
  have hF : K⟮f⁻¹⟯ = K⟮f⟯ := le_antisymm
    (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self K f)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self K f⁻¹)))
  obtain ⟨B', D', hz', hD', heBound2⟩ := exists_power_basis_discr_unit_constant h W hW ν hν _ hF
  obtain ⟨n, hn⟩ := exists_pow_mul_mem h W hW hf ν.tr hz'
  obtain ⟨c, hc⟩ : ∃ c : K⟮f⟯, algebraMap K⟮f⟯ L c = f ^ n := ⟨⟨_, pow_mem (mem_adjoin_simple_self K f) n⟩, rfl⟩
  have c0 : c ≠ 0 := fun e => pow_ne_zero n hAtZero3 (by rw [← hc, e, map_zero])
  obtain ⟨B, M, hB, hM⟩ := exists_scaled_power_basis_discr B' c0
  have hz : B.gen ∈ hScaleBound10 W.toSubring f := by rwa [hB, hc]
  obtain ⟨G, hm, hMapMinpoly2⟩ := exists_monic_integral_lift h W hW hf hz
  obtain ⟨e, he⟩ := exists_signed_resultant_eval_eq_discr W f B hm hMapMinpoly2
  rw [evalIntegral_apply] at he
  refine ⟨B, _, hz, fun i => by rw [coeff_map]; exact Subtype.prop _, ?_, he⟩
  rw [leading_coeff_eq_reciprocal_constant hf (D' := D') (M := n * M) (fun e => by simp [e] at hD') ?_, hD']
  rw [he, heBound2, hM, ← IntermediateField.algebraMap_apply, map_mul, map_pow, hc, pow_mul,
    IntermediateField.algebraMap_apply]

end DiscriminantBasis

theorem support_point_of_imported_charts (h : HypImportedCharts) : NormalizedDifferentialChartExistence := by
  intro K L _ _ _ _ _ _ W hW f m Q ν hν d C hd hC k η hη
  obtain ⟨ν', -, -, hν'⟩ := (h.toImportedCharts K L W hW f m Q ν hν d C hd hC).1
  obtain ⟨B, D, hz, hOpenAux2, hEst, hD⟩ := DiscriminantBasis.exists_power_basis_unit_discriminant h W hW ν.tr ν' hν'
  exact DiscriminantBasis.exists_good_combination h W hW ν hν d C hd hC k η hη B D hz hOpenAux2 hEst hD

end ArithmeticCore.Pipeline
