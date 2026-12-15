/- Reading edition
Derives a monic relation with bounded degree and coefficient degrees for an integral
element satisfying a bounded relation over algebraically independent parameters.
-/

module

public import P.Vojta.A.AlgebraicSizeEstimateAssembly

@[expose] public section

namespace ArithmeticCore.V.Vojta.Size2

open MvPolynomial

variable {κ K ι : Type} [Field κ] [Field K] [Algebra κ K]

private theorem eval2_option_equiv_left_eq_aeval (z : ι → K) (x : K) (P : MvPolynomial (Option ι) κ) :
    (optionEquivLeft κ ι P).eval₂ (aeval z).toRingHom x =
      aeval (fun o : Option ι => o.elim x z) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem exists_bounded_monic_relation : MonicRelationDegreeBound := by
  intro κ K ι _ _ _ _ z x g P hz hx hP hDegreeBound hPx
  let : Algebra (MvPolynomial ι κ) K := (aeval z).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap (MvPolynomial ι κ) K) :=
    algebraicIndependent_iff_injective_aeval.1 hz
  have hint : IsIntegral (MvPolynomial ι κ) x := by
    obtain ⟨p, hm, hp⟩ := hx
    refine ⟨p.map hz.aevalEquiv.symm.toRingHom, hm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    convert hp
    ext s
    exact congrArg Subtype.val (hz.aevalEquiv.apply_symm_apply s)
  have : Module.IsTorsionFree (MvPolynomial ι κ) K :=
    Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  obtain ⟨Q, hQ⟩ := minpoly.isIntegrallyClosed_dvd hint (p := optionEquivLeft κ ι P) <| by
    rw [Polynomial.aeval_def]
    exact (eval2_option_equiv_left_eq_aeval z x P).trans hPx
  set W := minpoly (MvPolynomial ι κ) x
  set e := optionEquivLeft κ ι
  have hPFactor : P = e.symm W * e.symm Q := by
    apply e.injective
    simp [hQ]
  have hWSymmNeZero : e.symm W ≠ 0 := fun h => hP (by rw [hPFactor, h, zero_mul])
  have hQSymmNeZero : e.symm Q ≠ 0 := fun h => hP (by rw [hPFactor, h, mul_zero])
  have hWSymmDegreeLe : (e.symm W).totalDegree ≤ g := by
    have := totalDegree_mul_of_isDomain hWSymmNeZero hQSymmNeZero
    rw [← hPFactor] at this
    omega
  refine ⟨W, minpoly.monic hint, ?_, fun k => ?_, minpoly.aeval _ x⟩
  · have := natDegree_optionEquivLeft κ (e.symm W)
    rw [AlgEquiv.apply_symm_apply] at this
    exact this ▸ (degreeOf_le_totalDegree _ _).trans hWSymmDegreeLe
  · simpa [e] using (totalDegree_coeff_optionEquivLeft_le κ ι (e.symm W) k).trans hWSymmDegreeLe

end ArithmeticCore.V.Vojta.Size2
