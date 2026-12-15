/- Reading edition
Combines coefficient expansions, monic pole properties and uniqueness of standard
filtrations to derive basis reduction under the scaled automorphism hypotheses.
-/

import P.GeometricBounds.F.FiltrationTheoremDependencies
import P.GeometricBounds.S.StandardFiltrationRing
import P.GeometricBounds.L.LaurentFiltrationBaseChangeAndDescent
import P.GeometricBounds.S.ScaledFiltrationSequence

namespace ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations

theorem basis_reduction_from_scaled_autos : BasisReductionFromScaledAutos := by
  intro hCMul R _ g C hC
  refine ⟨StandardFiltrationRing.mem_ring_iff_eq_finsum_coeff_smul hC, fun j hj => StandardFiltrationRing.is_monic_pole_f_of_two_mul_genus_le2 hC hj,
    fun C' hC' hg hr => StandardFiltrationRing.eq_of_gaps_eq_and_ring_eq hC hC' hg hr, StandardFiltrationRing.ring_eq_adjoin_initial_segment hC,
    fun μ => ?_, fun R' _ ρ => ⟨BaseChange.isStandard_map2 ρ hC, BaseChange.binaryValuesInput_map ρ C, BaseChange.matched_generated_map ρ,
      fun y hy => BaseChange.map_mem_filtration_ring ρ hy, fun C' μ Φ Φ' _ h hPhiAux hcomm => BaseChange.equivariant_basis_change_map ρ h hPhiAux hcomm⟩,
    fun R₀ _ ρ hρ hc => BaseChange.descend_standard_filtration ρ hρ hC (StandardFiltrationRing.mem_ring_iff_eq_finsum_coeff_smul hC) hc⟩
  obtain ⟨Φ, hΦ, hSelection⟩ := ((hCMul R).2 μ).1
  obtain ⟨C', h1, h2, h3, h4, h5, h6⟩ := ScaledSequence.exists_standard_scaled_filtration hC hΦ hSelection
  exact ⟨C', Φ, h1, h2, h3, hSelection, h4, h5, h6⟩

end ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations
