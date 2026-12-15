import RationalAbc.Elimination.WittOriginalRepresentation
import RationalAbc.Elimination.WittOperatorCoefficientLift

/-!
# Commutative realization of a Witt coefficient representation

Project 11, P.M44118:199–211, P.M81871:26–29,53–58,
and P.M62172:58–60,69–89. Original mathematics:
Alpöge–Anonymous–Claude.

Retain the original integral symmetry, the general representation,
and all four conclusions of the commutative realization, including
its evaluation at K-valued points.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount.Support RationalAbcReading.Auxiliary
noncomputable section
namespace RationalAbcReading.Elimination

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

-- Project 11 · P.M44118 · lines 199–211
private theorem derivative_coeff_symmetry {A : Type} [CommRing A]
    (I J : WittMultiIndex dep) (R : WittCoordinatePolynomial A dep) :
    (wittDerivative p A J R).coeff I = (wittDerivative p A I R).coeff J := by
  classical
  let Base := WittCoordinatePolynomial A dep
  let Second := WittCoordinatePolynomial Base dep
  have hw : ∀ T : Base, evalWitt A dep
      (mapFamily (C : Base →+* Second) (wittVariables p dep A)) T = C T :=
    fun T => by
      have h := map_evalWitt (IsScalarTower.toAlgHom A Base Second)
        (wittVariables p dep A) T
      rw [evalWitt_variables] at h
      exact h.symm
  have hv : evalWitt A dep (wittVariables p dep Base) = mapAlgHom (Algebra.ofId A Base) := by
    refine algHom_ext fun v => ?_
    rw [evalWitt_X, Coord.coeff_index, mapAlgHom_apply, map_X]
  rw [wittDerivative_eq_coeff J, expandAtSum, add_comm,
    evalWitt_add _ _ R (s := insert I (expandAtSum p dep A R).support)
      (Finset.subset_insert _ _), coeff_sum, coeff_sum,
    Finset.sum_eq_single_of_mem I (Finset.mem_insert_self _ _)]
  · rw [hw, mul_comm, coeff_C_mul, hv, mapAlgHom_apply, coeff_map,
      algebraMap_eq, mul_comm, coeff_C_mul, coeff_monomial]
    simp
  · intro L _ hL
    rw [hw, mul_comm, coeff_C_mul, hv, mapAlgHom_apply, coeff_map,
      algebraMap_eq, mul_comm, coeff_C_mul, coeff_monomial]
    simp [hL]

-- Project 11 · P.M81871 · lines 26–29
theorem integralWittStructureConstant_symm (I J L : WittMultiIndex dep) :
    integralWittStructureConstant p I J L = integralWittStructureConstant p J I L := by
  exact derivative_coeff_symmetry I J (monomial L (1 : ℤ))

variable {K : Type} [Field K] [Infinite K] {E : Type} [Ring E] [Algebra K E]
    {t : WittMultiIndex dep →₀ E}

-- Project 11 · P.M62172 · lines 58–60
theorem WittCoefficientRepresentation.commute (h : WittCoefficientRepresentation p K t)
    (I J : WittMultiIndex dep) : Commute (t I) (t J) := by
  rw [Commute, SemiconjBy, h.coefficient_mul I J, h.coefficient_mul J I]
  exact Finset.sum_congr rfl fun L _ => by rw [integralWittStructureConstant_symm]

-- Project 11 · P.M81871 · lines 53–58
theorem eval_monomial_mapped_family {A : Type} [CommRing A] [Algebra K A]
    (y : WittFamily p ι K) (I : WittMultiIndex dep) :
    evalWitt A dep (mapFamily (algebraMap K A) y) (monomial I 1) =
      algebraMap K A (evalWitt K dep y (monomial I 1)) := by
  simp [evalWitt, aeval_monomial, mapFamily, map_finsuppProd]

-- Project 11 · P.M62172 · lines 69–89
theorem WittCoefficientRepresentation.to_character [Fintype ι] [DecidableEq ι]
    (h : WittCoefficientRepresentation p K t) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A) (f : A →ₐ[K] E)
      (T : WittCoordinatePolynomial A dep), Function.Injective f ∧
      WittMultiplicativePolynomial p T ∧ (∀ I, f (T.coeff I) = t I) ∧
      ∀ y : WittFamily p ι K,
        f (evalWitt A dep (mapFamily (algebraMap K A) y) T) =
          wittRepresentationEval t y := by
  have hcomm : IsMulCommutative (Algebra.adjoin K (Set.range t)) := by
    refine Algebra.isMulCommutative_adjoin K ?_
    rintro _ ⟨I, rfl⟩ _ ⟨J, rfl⟩ _
    exact h.commute I J
  let A : Type := Algebra.adjoin K (Set.range t)
  let _ : CommRing A := { (inferInstance : Ring A) with mul_comm := hcomm.is_comm.comm }
  let f : A →ₐ[K] E := (Algebra.adjoin K (Set.range t)).val
  have hf : Function.Injective f := Subtype.val_injective
  obtain ⟨T, hs, hT⟩ := lift_finite_witt_coefficients t (f : A →+* E) hf
    fun I => ⟨⟨t I, Algebra.subset_adjoin ⟨I, rfl⟩⟩, rfl⟩
  replace hT : ∀ I, f (T.coeff I) = t I := hT
  refine ⟨A, inferInstance, inferInstance, f, T, hf,
    ⟨hf ?_, fun S _ _ => multiplicative_eval_of_derivative_eigen (fun J => ?_)⟩,
    hT, fun y => ?_⟩
  · rw [constantCoeff_eq, hT, h.zero, map_one]
  · refine MvPolynomial.ext _ _ fun I => hf ?_
    rw [derivative_coefficient_sum_integral I J T hs, coeff_C_mul, mul_comm,
      map_mul, hT, hT, h.coefficient_mul, map_sum]
    exact Finset.sum_congr rfl fun L _ => by rw [map_zsmul, hT]
  · rw [evalWitt_sum_coefficients _ T hs, map_sum, wittRepresentationEval, Finsupp.sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [eval_monomial_mapped_family, mul_comm, map_mul, hT,
      AlgHom.commutes, Algebra.smul_def]

end RationalAbcReading.Elimination
