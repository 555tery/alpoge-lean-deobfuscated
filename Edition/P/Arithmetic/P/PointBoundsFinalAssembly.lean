/- Reading edition
Assembles the proved stage lemmas into the tangent minor bound and then into the explicit
tower-type height bounds for hypersurfaces, specialised polynomials and unit equations.
-/

import P.Arithmetic.P.PointBoundInputBundles
import P.Arithmetic.S.SpecialisedGeneratorAssembly
import P.Arithmetic.K.KernelGeneratorAssembly
import P.Arithmetic.A.AuxiliaryAlternativeAssembly
import P.Arithmetic.G.GenericPolynomialEliminationStep
import P.Arithmetic.Z.ZeroStageCoordinateHeightBound
import P.Arithmetic.I.InitialTangentSystemConstruction
import P.Arithmetic.S.SuccessiveProductWeightStep
import P.Arithmetic.I.IteratedDescentToExceptionalSet
import P.Arithmetic.P.ProjectiveLevelReductionByMinors
import P.Arithmetic.T.TranslatedNonvanishingSystemExtension
import P.Arithmetic.F.FrameTowerBoundAssembly
import P.Arithmetic.Q.QuotientMinorReduction
import P.Arithmetic.H.HypersurfaceGradientHeightReduction
import P.Arithmetic.H.HypersurfaceTowerBoundAssembly
import P.Arithmetic.P.PairMinorBoundForDerivations
import P.Arithmetic.S.SpecialisedPolynomialReductionProof
import P.Arithmetic.U.UnitEquationHeightBoundProof

namespace ArithmeticCore.PointBounds2

theorem explicit_tangent_and_radical_bounds : ExplicitTangentAndRadicalBounds :=
  main_theorem_of_frames
    ⟨specialised_generator_bounds_hold, kernel_alternative_holds, auxiliary_alternative_holds, elimination_step_holds,
        zero_stage_height_bound_holds, initial_system_exists, successive_product_step_holds,
      iterated_descent_exceptional, tangent_bound_from_det_bound_holds, nonvanishing_extension_holds, point_bounds_main⟩

theorem tower_bound_instances_hold : TowerBoundInstances :=
  tower_instances_of_inputs
    ⟨quotient_reduction_holds, gradient_reduction_holds, conductor_consequence_holds, pair_minor_bound_holds,
        specialised_polynomial_reduction_holds, explicit_unit_equation_statement_holds⟩
        explicit_tangent_and_radical_bounds

end ArithmeticCore.PointBounds2
