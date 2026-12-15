/- Reading edition
Assembles the plane curve coordinate facts from given definability hypotheses, supplying
surjectivity and degree components directly and checking the remaining coordinate
properties individually.
-/

import P.Vojta.P.PlaneCurveFunctionFieldConstruction
import P.Vojta.D.DefinablePlanePolynomialConditions
noncomputable section
namespace ArithmeticCore.Vojta
open MvPolynomial ValuedFunctionFields PlaneCurve

theorem plane_curve_facts_holds : PlaneCurveFactsStatement := by
  intro _ hL hT
  refine ⟨fun p D h => box_poly_coeff_eq_self p D h, fun D y => hDeg6 D y, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C p
    refine ⟨fun h a ha => ha p h, fun h => ?_⟩
    let I := RingHom.ker (aeval C.z : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] C.K).toRingHom
    have hI : I.IsPrime := RingHom.ker_isPrime _
    have hp : p ∈ vanishingIdeal ℂ (zeroLocus ℂ I) := by
      rw [mem_vanishingIdeal_iff]
      intro a ha
      rw [mem_zeroLocus_iff] at ha
      change eval a p = 0
      exact h a fun q hq => ha q (RingHom.mem_ker.2 hq)
    rw [vanishingIdeal_zeroLocus_eq_radical, hI.radical] at hp
    exact RingHom.mem_ker.1 hp
  · intro C G hGNonneg h0
    let I := RingHom.ker (aeval C.z : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] C.K).toRingHom
    have hI : I.IsPrime := RingHom.ker_isPrime _
    obtain ⟨f, hf, hfG⟩ := WfDvdMonoid.exists_factors G hGNonneg
    obtain ⟨u, hu⟩ := hfG.symm
    have hmem : f.prod ∈ I := by
      rw [← hu]; exact I.mul_mem_right _ (RingHom.mem_ker.2 h0)
    obtain ⟨b, hb, hB7⟩ := (hI.multiset_prod_mem_iff_exists_mem f).1 hmem
    exact ⟨b, hf b hb, (Multiset.dvd_prod hb).trans hfG.dvd, RingHom.mem_ker.1 hB7⟩
  · intro C G hG h0 a
    refine ⟨fun h => h G h0, fun h p hp => ?_⟩
    obtain ⟨r, rfl⟩ := irreducible_relation_dvd C hG h0 hp
    rw [map_mul, h, zero_mul]
  · intro G hG
    exact ⟨modelOfIrreducible G hG, aeval_plane_curve_eq_zero G hG⟩
  · intro Γ D y a hD hy ha
    exact definable_polynomial_eval hT hD hy ha
  · intro Γ D y hD hy
    exact definable_irreducible_degree_le hL hT hD hy

end ArithmeticCore.Vojta
