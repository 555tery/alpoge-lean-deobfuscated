/- Reading edition
Assembles imported component results into orbit lines, renaming compatibility, frame
gradings, transport and combination laws, and proves auxiliary facts on unit frames and
uniqueness of approximated limits.
-/

import P.NumberFields.O.OrbitLinesFromOrbitPointsPart3
import P.NumberFields.W.WittFrameCompletionAndFiltrationLimits
import P.NumberFields.L.LineLawMovesAndSwaps
import P.NumberFields.O.OrbitLineRenamingAssembly
import P.NumberFields.S.SwapRenamingWordCompatibility
import P.NumberFields.W.WittFrameGradingsFromOrbitLines
import P.NumberFields.R.RenamingSupportAndCancellation
import P.NumberFields.C.ColumnTorusCompatibilityUnderRenaming
import P.NumberFields.T.TaggedWittRowsAndDigitShears
import P.NumberFields.W.WittFrameIntegerMatrixPullback
import P.NumberFields.T.TaggedGradingsAndCommonColumnActions
import P.NumberFields.T.TorusApproximationForTaggedColumns
import P.NumberFields.W.WittFrameTransportAndLabelSymmetry
import P.NumberFields.F.FrameTransportAndCombinationAssembly
import P.NumberFields.W.WittFrameLawsFromTransport
import P.NumberFields.F.FiltrationNormalizationReduction
import P.NumberFields.W.WittShearsUnitsAndFrameContinuity
import P.NumberFields.W.WittDiagonalScalingDistanceBound
import P.NumberFields.A.AuxiliaryWittRowDistanceEstimate
import P.NumberFields.S.SingleLevelWittFrameBlockCombinations
import P.NumberFields.W.WittRowContinuityFromAuxiliaryBounds
import P.NumberFields.W.WittFrameAuxiliaryEstimateAssembly

namespace ArithmeticCore.NumberFields
open AuxiliaryEstimates AuxiliaryEstimates.ProjectiveLineIndex

theorem orbit_lines_of_orbit_points : OrbitLinesOfOrbitPoints :=
  orbitLines_of_orbitPoints exists_teichmuller_expansion_mod_pow zero_distance_eq shift_cancellation
      over_closed_under_limits teichmuller_words_of_digits orbitPoint_eq_of_compatible orbit_line_base_case
      line_law_generator_move
      line_law_torus_move
    swap_fixes_line_zeta swap_commutes_of_fixes swap_fixes_torus_limit primitive_mem_of_closure_props

end ArithmeticCore.NumberFields

namespace ArithmeticCore.NumberFields
open AuxiliaryEstimates AuxiliaryEstimates.ProjectiveLineIndex

theorem orbit_line_renaming_compat : OrbitLineRenamingCompatibility :=
  orbitLineRenaming_of_inputs swapped_line_law swap_generator_exists liftedGeneratorAction_properties
      exists_fixed_fresh_coordinate basis_lines_supported renaming_line_compatibility
      (supported_teichmuller_words_exist exists_teichmuller_expansion_mod_pow)
    swap_renaming_word_compat renaming_orbit_point_compat coordinate_filtration_renaming supported_step_cancellation
        renaming_preserves_steps shifted_line_cancellation

end ArithmeticCore.NumberFields

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open ArithmeticCore.NumberFields

theorem frame_gradings_of_orbit_lines : FrameGradingsOfOrbitLines :=
  frame_gradings_of_orbit_line_laws realization_of_orbit_lines rename_tagged_basis_coord realized_line_renaming_of_compat
      orbit_frame_base_of_renaming frame_combination_congrMod frame_combination_rename tagged_basis_transport
      frame_combination_matrix_pullback tagged_grading_cancels_combination
    tagged_column_torus_approximation common_extension_column_gradings digit_shear_compatibility
        weighted_basis_line_grading coordinate_filtration_renaming column_torus_compatibility_rename

end ArithmeticCore.NumberFields.AuxiliaryEstimates

end

namespace ArithmeticCore.NumberFields

theorem transport_frames_hold : FrameTransportOfGenerationAndCompletion :=
  AuxiliaryEstimates.Frames2.frame_transport_of_symmetry_inputs AuxiliaryEstimates.Frames2.label_symmetry_monoid_laws AuxiliaryEstimates.Frames2.label_symmetry_congruence
    AuxiliaryEstimates.Frames2.integral_transvection_symmetry AuxiliaryEstimates.Frames2.teichmuller_column_label_symmetry
        AuxiliaryEstimates.Frames2.transport_of_det_one_label_symmetry

end ArithmeticCore.NumberFields

namespace ArithmeticCore.NumberFields
open AuxiliaryEstimates.Frames2

theorem combination_laws_of_transport : FrameCombinationLawsOfTransport :=
  combination_laws_of_transport_inputs frame_weight_laws_of_transport frame_gram_of_transport row_restriction_of_transport
      gaussian_limits_of_frame_transport left_invariance_of_transport teichmuller_diagonal_of_transport
      teichmuller_shear_invariance
      principal_unit_diagonal_of_estimates diagonal_unit_invariance
    shear_base_of_unit_invariance admissible_row_addition_invariance

end ArithmeticCore.NumberFields

namespace ArithmeticCore.NumberFields
open AuxiliaryEstimates AuxiliaryEstimates.Frames2

theorem frame_continuity_of_combination : FrameContinuityOfCombinationLaws :=
  frame_continuity_of_row_estimates exists_teichmuller_expansion_mod_pow expanded_frame_averaging
      auxiliary_witt_row_distance_bound single_row_bound_of_averaging frame_distance_of_single_row

end ArithmeticCore.NumberFields

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel
    WeightedSupportSystem Core)

namespace ComponentAssembly
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {n : ℕ}

theorem nondegenerate_integer_combination {A : Type} [Fintype A] [DecidableEq A] {Z : A → SampleDomain → ZMod (p ^ n)}
    (hDataZ : Uniform2 fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : L a = 1) :
    Uniform2 fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * Z β ω := by
  let f : (A → ZMod (p ^ n)) →+ (Unit → ZMod (p ^ n)) :=
    { toFun := fun z _ => ∑ β, (L β : ZMod (p ^ n)) * z β
      map_zero' := by funext; simp
      map_add' := fun x y => by funext; simp [mul_add, Finset.sum_add_distrib] }
  have hf : Function.Surjective f := fun y => ⟨Pi.single a (y ()), by
    funext u
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
    simp [ha]⟩
  exact hDataZ.comp (PrimeCoordinates.uniform_fibers_surjective_add_hom f hf)

theorem isFrame_one : IsFrame2 (1 : Matrix Unit Unit (ResidueClosureWittVectors p)) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h ()
  simp at this

section Rule
variable [NeZero p] {ζ : PrimePowerCombination W n} {ξ : WittFrameCombination W n} {κ : ℝ}

theorem combination_law_unit_row (F : WittFrameCombinationLaws ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A]
    {Z : A → SampleDomain → ZMod (p ^ n)}
    (hDataZ : Uniform2 fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : L a = 1) (d : Unit × Fin n → ℝ≥0) :
    ξ Z (Matrix.of fun _ β => (L β : ResidueClosureWittVectors p)) d =
        ζ (fun _ : Unit => fun ω => ∑ β, (L β : ZMod (p ^ n)) * Z β ω) d := by
  have h := F.pull Z (Matrix.of fun _ β => L β) 1 d hDataZ (nondegenerate_integer_combination hDataZ L ha) isFrame_one
  simp only [Matrix.of_apply, Matrix.one_mul] at h
  rw [F.base _ d (nondegenerate_integer_combination hDataZ L ha)] at h
  rw [h]
  rfl

end Rule

theorem limit_eq_of_controlled_approx (lim : FiltrationApproximationLaws) {M : FiniteRankModel.{0}
    (PrimeFieldClosure p)} {x x' : ℕ → M.F} {y y' : M.F}
    (hx : HasGeometricApproximation p x y) (hx' : HasGeometricApproximation p x' y')
    (controlled_approx_of_same_point : ∃ C : ℝ, ∀ᶠ D in atTop, ControlledApprox (x D) (x' D) (C / (p : ℝ) ^ D)) : y = y' := by
  obtain ⟨C, hC⟩ := controlled_approx_of_same_point
  obtain ⟨c', hc'⟩ := hx'
  have hy' : HasGeometricApproximation p x y' := ⟨C + c', (hC.and hc').mono fun D h => by
    rw [add_div]
    exact h.1.trans h.2⟩
  exact (lim p M x).2.1 y y' hx hy'

end ComponentAssembly

end ArithmeticCore.NumberFields

end

end
