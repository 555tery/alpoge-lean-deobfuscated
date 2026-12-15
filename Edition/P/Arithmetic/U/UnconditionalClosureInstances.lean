/- Reading edition
Instantiates the polynomial, relation and function definability closures from signed
polynomial correctness, and derives the effective height bound given an Ackermann type
pair bound plus derivation and model inputs.
-/

import P.Arithmetic.S.SingleCoordinateHeightBound
import P.Arithmetic.P.PolynomialSystemIdealConstruction
import P.Arithmetic.C.ComputablePolyFamilyClosure
import P.Arithmetic.G.GenericSpecializationIdealEquality
import P.Arithmetic.D.DefinableRelationClosure
import P.Arithmetic.D.DerivationBasisFromTranscendence
import P.Arithmetic.U.UnsatisfiabilityRecursiveEnumerability
import P.Arithmetic.R.RecursivelyEnumerablePredicateClosure
import P.Arithmetic.G.GeneralCaseTransferAcrossEquivalences
import P.Arithmetic.M.MultivariatePowerSeriesHenselLift
import P.Arithmetic.F.FiniteEnumerationClosure
import P.Arithmetic.D.DeterminantFormModelReduction
import P.Arithmetic.U.UnimodularSectorAssembly
import P.Arithmetic.C.ConeVarietyHyperbolicGeneralCase
import P.Arithmetic.S.StagedSearchBoundAssembly
import P.Arithmetic.B.BoundedPolyWitnessAssembly
import P.Arithmetic.B.BiDefinableClosureAndPackage
import P.Arithmetic.B.BiDefinableCertificatePredicates
import P.Arithmetic.C.CertificateExistenceAssembly
import P.Arithmetic.C.CertificateHeightBoundAssembly
import P.Vojta.S.SignedPolynomialEncodingCorrectness
import P.Vojta.B.BoundedIntegerPolynomialClosure

namespace ArithmeticCore.SearchHeights2

open V.SchemeSetting2 V.Vojta

theorem polyFamilyClosure_holds : PolyFamilyClosure := computable_mvpoly_family_closure signed_polynomial_correctness rePred_closure

theorem diophantineRelationClosure_holds : DiophantineRelationClosure := definable_relation_closure_package signed_polynomial_correctness polyFamilyClosure_holds

theorem definableFunctionClosure_holds : DefinableFunctionClosure := definable_function_closure_package signed_polynomial_correctness polyFamilyClosure_holds diophantineRelationClosure_holds

theorem PairHeightBound.mono {G G' : ℕ → ℕ} (h : PairHeightBound G) (le : ∀ g, G g ≤ G' g) : PairHeightBound G' :=
  fun g P T m f a b c d e i j k l F _ _ y s => (h g P T m f a b c d e i j k l F y s).imp
    (Exists.imp fun H p => ⟨p.1, (polynomial_bound_properties2 _ Unit _ _ H H).1 (le g) p.2.1, p.2.2⟩) fun p =>
      p.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le _))
        (add_nonneg zero_le_one ((Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm)))

theorem height_bound_of_ackermann_pair_bound {k : ℕ} (bound : PairHeightBound fun g => ack k (g + 5)) (log : PairLogFormCriterion)
    (basis : RationalDerivationBasis) (forms2 : PluriFormEvaluation) (model : ModelRegularForms) : EffectiveHeightSearch :=
  have dual := dual_derivation_basis_reduction signed_polynomial_correctness basis
  have clear := poly_system_ideal_witness_spec signed_polynomial_correctness
  search_height_bound_assembly ⟨_, computable₂_ack.comp (.const k) (Primrec.nat_add.comp .id (.const 5)).to_comp,
      fun _ _ h => ack_mono_right k (Nat.add_le_add_right h 5), bound⟩ polynomial_bound_properties2 rePred_closure
    (bounded_poly_witness_package signed_polynomial_correctness polynomial_bound_properties2 polyFamilyClosure_holds rePred_closure) single_coordinate_height_proof
    (unimodular_sector_proof signed_polynomial_correctness polynomial_bound_properties2 polyFamilyClosure_holds rePred_closure diophantineRelationClosure_holds definableFunctionClosure_holds clear
      (definable_unsat_re_package signed_polynomial_correctness polyFamilyClosure_holds rePred_closure diophantineRelationClosure_holds definableFunctionClosure_holds clear)
      (bidefinable_certificate_package polyFamilyClosure_holds diophantineRelationClosure_holds definableFunctionClosure_holds)
      (certificate_height_bound_proof signed_polynomial_correctness polynomial_bound_properties2 polyFamilyClosure_holds log dual)
      (certificate_existence_proof signed_polynomial_correctness dual (tower_reduction_proof forms2 model))
      (power_series_hensel_lift_spec signed_polynomial_correctness) (generic_specialization_locus_spec signed_polynomial_correctness))

end ArithmeticCore.SearchHeights2
