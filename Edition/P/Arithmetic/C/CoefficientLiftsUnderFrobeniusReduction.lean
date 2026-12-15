/- Reading edition
Shows elements with nonzero reduction are units and that lifted bivariate polynomials have
coefficients reducing compatibly and evaluate consistently under the reduction structure.
-/

module
public import P.Arithmetic.L.LiftingSeparatingPlaneCharts

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open coordinateData.V FunctionFields Polynomial
open scoped Polynomial.Bivariate

namespace FrobeniusPointReduction

variable {k L residueField6 boundedField : Type} [Field k] [Field L] [Algebra k L] [Field residueField6] [Field boundedField] [Algebra residueField6 boundedField]
  {R : FrobeniusPointReduction k L residueField6 boundedField}

theorem isUnit_of_reduction_ne_zero {a : R.baseValuationSubring} (ha : R.baseMap9 a ≠ 0) : IsUnit a := by
  have hle : R.valuation4 (algebraMap k L a) ≤ 1 := mem_iff_valuation_le_one.1 a.2
  have hlt : ¬ R.valuation4 (algebraMap k L a) < 1 := by
    rw [← reduceBase_eq_zero_iff a.2, reduceBase_coe]
    exact ha
  have h1 : R.valuation4 (algebraMap k L a) = 1 := le_antisymm hle (not_lt.1 hlt)
  have ha0 : (a : k) ≠ 0 := fun h => by
    rw [h, map_zero, map_zero] at h1
    exact zero_ne_one h1
  have hinv : (a : k)⁻¹ ∈ R.baseValuationSubring := by
    rw [ValuationSubring.mem_comap, mem_iff_valuation_le_one, map_inv₀, map_inv₀, h1, inv_one]
  exact IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ ha0))

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]

theorem exists_bivariate_lift_of_coeff_mem2 {P : F[X][Y]} (hP : ∀ j i, algebraMap F L ((P.coeff j).coeff i) ∈ R.W) :
    ∃ P' : R.baseValuationSubring[X][Y], P'.map (mapRingHom (algebraMap R.baseValuationSubring k)) = P.map (mapRingHom (algebraMap F k)) := by
  refine exists_bivariate_over_base_valuation fun j i => ?_
  rw [coeff_map, coe_mapRingHom, coeff_map, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
  exact hP j i

omit [Algebra F L] [IsScalarTower F k L] in
theorem lift_coeff_reduction_eq {P : F[X][Y]} {P' : R.baseValuationSubring[X][Y]}
    (h : P'.map (mapRingHom (algebraMap R.baseValuationSubring k)) = P.map (mapRingHom (algebraMap F k))) (j i : ℕ) :
    ((P'.map (mapRingHom R.baseMap9)).coeff j).coeff i = R.reduceBase (algebraMap F k ((P.coeff j).coeff i)) := by
  have e := congrArg (fun Q : k[X][Y] => (Q.coeff j).coeff i) h
  simp only [coeff_map, coe_mapRingHom] at e
  rw [coeff_map, coe_mapRingHom, coeff_map, ← e]
  exact (reduceBase_coe _).symm

theorem algebraMap_aevalAeval_lift {P : F[X][Y]} {P' : R.baseValuationSubring[X][Y]}
    (h : P'.map (mapRingHom (algebraMap R.baseValuationSubring k)) = P.map (mapRingHom (algebraMap F k))) (x y : K) :
    algebraMap K L (aevalAeval x y P) = aevalAeval (algebraMap K L x) (algebraMap K L y) P' := by
  rw [algebra_map_aeval_aeval, ← aeval_aeval_map_algebra_map (B := k), ← h, aeval_aeval_map_algebra_map]

end FrobeniusPointReduction

end ArithmeticCore.FrobeniusProjectiveFiltration
