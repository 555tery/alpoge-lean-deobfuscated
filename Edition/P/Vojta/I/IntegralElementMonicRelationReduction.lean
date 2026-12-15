/- Reading edition
Rewrites multivariate evaluation as univariate evaluation and uses integrality over the
parameter algebra to obtain a monic relation with bounded coefficient degrees.
-/

module
public import P.Vojta.A.AlgebraicSizeEstimateAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Size2
open MvPolynomial

private lemma eval_option_equiv_left2 {κ K ι : Type} [Field κ] [Field K] [Algebra κ K] (z : ι → K) (x : K)
    (P : MvPolynomial (Option ι) κ) :
    (optionEquivLeft κ ι P).eval₂ (aeval z).toRingHom x = aeval (fun o : Option ι => o.elim x z) P := by
  have h : (Polynomial.eval₂RingHom (aeval z).toRingHom x).comp (optionEquivLeft κ ι).toRingEquiv.toRingHom =
      (aeval (fun o : Option ι => o.elim x z)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [optionEquivLeft_C]
    · intro o
      cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact DFunLike.congr_fun h P

private lemma integral_over_aeval_of_integral_adjoin {κ K ι : Type} [Field κ] [Field K] [Algebra κ K] (z : ι → K) (x : K)
    (hx : IsIntegral (Algebra.adjoin κ (Set.range z)) x) :
    (aeval (R := κ) z).toRingHom.IsIntegralElem x := by
  obtain ⟨p, hp, hpx⟩ := hx
  let S := Algebra.adjoin κ (Set.range z)
  have hmem : ∀ a : MvPolynomial ι κ, aeval z a ∈ S := by
    intro a
    rw [show S = (aeval z).range from Algebra.adjoin_range_eq_range_aeval κ z]
    exact ⟨a, rfl⟩
  let ψ : MvPolynomial ι κ →+* S := (aeval z).toRingHom.codRestrict S.toSubsemiring hmem
  have hψ : Function.Surjective ψ := by
    rintro ⟨s, hs⟩
    rw [show S = (aeval z).range from Algebra.adjoin_range_eq_range_aeval κ z] at hs
    obtain ⟨a, rfl⟩ := hs
    exact ⟨a, rfl⟩
  have hlift : p ∈ Polynomial.lifts ψ := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact hψ _
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift hp
  refine ⟨q, hqm, ?_⟩
  have hcomp : (algebraMap S K).comp ψ = (aeval z).toRingHom := by
    ext a <;> rfl
  rw [← hcomp, ← Polynomial.eval₂_map, hq]
  exact hpx

theorem exists_bounded_monic_relation : MonicRelationDegreeBound := by
  intro κ K ι _ _ _ _ z x g P hz hx hP hdeg hPx
  classical
  let A := MvPolynomial ι κ
  let _ : Algebra A K := (aeval z).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap A K) := hz
  have : Module.IsTorsionFree A K := Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  have hxA : IsIntegral A x := integral_over_aeval_of_integral_adjoin z x hx
  have hQ : Polynomial.aeval x (optionEquivLeft κ ι P) = 0 := by
    rw [Polynomial.aeval_def]
    exact (eval_option_equiv_left2 z x P).trans hPx
  obtain ⟨q, hq⟩ := minpoly.isIntegrallyClosed_dvd hxA hQ
  set m := minpoly A x
  let M := (optionEquivLeft κ ι).symm m
  have hMLe3 : optionEquivLeft κ ι M = m := AlgEquiv.apply_symm_apply _ _
  have hTwoPLe : P = M * (optionEquivLeft κ ι).symm q := by
    rw [← map_mul, ← hq, AlgEquiv.symm_apply_apply]
  have hMBound : M ≠ 0 := by
    intro h
    exact hP (by rw [hTwoPLe, h, zero_mul])
  have hqPos2 : (optionEquivLeft κ ι).symm q ≠ 0 := by
    intro h
    exact hP (by rw [hTwoPLe, h, mul_zero])
  have hTotalDeg3 : M.totalDegree ≤ g := by
    rw [hTwoPLe, totalDegree_mul_of_isDomain hMBound hqPos2] at hdeg
    omega
  refine ⟨m, minpoly.monic hxA, ?_, ?_, minpoly.aeval A x⟩
  · rw [← hMLe3, natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree M none).trans hTotalDeg3
  · intro k
    rw [← hMLe3]
    exact (totalDegree_coeff_optionEquivLeft_le (R := κ) (S₁ := ι) M k).trans hTotalDeg3

end ArithmeticCore.V.Vojta.Size2
