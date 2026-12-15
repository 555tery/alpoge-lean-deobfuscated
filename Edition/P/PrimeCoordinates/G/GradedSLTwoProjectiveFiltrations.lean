/- Reading edition
Constructs projective filtrations from graded special linear group representations, proves
distinct points give opposite filtrations, and obtains bounded gradings by quotienting out
both tails.
-/

module

public import P.PrimeCoordinates.S.SL2ActionOnGradedFiltrations
public import P.Auxiliary.S.SubquotientMapsAndFiltrationLimits
import P.PrimeCoordinates.G.GradedSpecialLinearGroupAction
import P.PrimeCoordinates.C.CoordinateTailDimensionBounds
import P.PrimeCoordinates.Q.QuotientsOfIntegerGradedActions
import P.PrimeCoordinates.P.ProjectiveRepresentativesAndUnitActions

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace LocalModels Matrix
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K}

omit [Infinite K] in
theorem GradedSL2Data.exists_sl_two_representation (S : GradedSL2Data M) : ∃ S' : SL2GradedModel M, S'.toGradedSL2Data = S := by
  obtain ⟨ρ, hu, hWitness, ht⟩ := S.exists_measurable_rep
  exact ⟨⟨S, ρ, fun α => congrArg _ (hu α), fun β => congrArg _ (hWitness β), fun t => congrArg _ (ht t)⟩, rfl⟩
theorem GradedSL2Data.exists_small_invariant_covering_tails (S : GradedSL2Data M) {ε : ℝ} (hε : 0 < ε) : ∃ (O :
    M.Sub Unit) (n : ℕ), S.BoundedTensorSublattice O ∧
    FiniteRankModel.size2 O ≤ ε ∧ S.toIntegerGrading.upperTail n ≤ O ∧ S.toIntegerGrading.lowerTail (-n) ≤ O := by
  obtain ⟨N, hN⟩ := S.exists_coordinateTail_dim_le hε
  exact ⟨S.aggregate N, N, S.coordinateTail_invariant N, hN, S.upperTail_le_coordinateTail N, S.lowerTail_le_coordinateTail N⟩
namespace SL2GradedModel
variable (S : SL2GradedModel M)
omit [Infinite K]
theorem stab_of_invariant {T : M.Sub Unit} (h : S.BoundedTensorSublattice T) (g : SpecialLinearGroup (Fin 2) K) : Stab (S.ρ g).1 T := by
  have hg : g ∈ Subgroup.closure (Set.range (lowerUnipotent (A := K)) ∪ Set.range upperUnipotent) :=
    closure_unipotents_eq_top (A := K) ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with ⟨α, rfl⟩ | ⟨β, rfl⟩
    · exact S.rho_lower_unipotent α ▸ h.stab_lower_unipotent α
    · exact S.rho_upper_unipotent β ▸ h.stab_upper_unipotent β
  | one => simpa using Stab.one2 T
  | mul g g' _ _ hg hg' => simpa using hg.mul hg'
  | inv g _ hg => simpa only [map_inv] using hg.inv2
theorem projective_filtration_zero : S.pointFiltration (0 : K) = S.toIntegerGrading.filtration :=
  unitAction_eq_of_stab fun _ => ((S.rho_lower_unipotent 0).trans S.upper_signed_family.eval_zero_eq_one).symm ▸ Stab.one2 _
theorem projective_filtration_infty : S.pointFiltration OnePoint.infty = S.toIntegerGrading.w' := by
  have hu : ∀ α, S.ρ (lowerUnipotent α) = S.upperUnit α := fun α => Units.ext (S.rho_lower_unipotent α)
  have hWitness : ∀ β, S.ρ (upperUnipotent β) = S.lowerUnit β := fun β => Units.ext (S.rho_upper_unipotent β)
  have e : S.ρ (weylOrUnipotent OnePoint.infty) = weylElement S.upperUnit S.lowerUnit 1 := by simp only
      [projective_rep_infty_eq_product, weylElement, map_mul, hu, hWitness]
  refine Filtration2.ext (funext fun a => ?_)
  rw [pointFiltration, unitAction_step, e]
  exact congrFun (S.weyl_smul_upper_flag one_ne_zero) _
theorem projective_filtration_one_step (a : ℝ) : (S.pointFiltration (1 : K)).step a =
    (S.toIntegerGrading.upperTail ⌈a - 1 / 2⌉).mapEnd (S.u 1) := by
  rw [pointFiltration, unitAction_step, ← S.rho_lower_unipotent]
  rfl
theorem unit_action_eq_projective_filtration (g : SpecialLinearGroup (Fin 2) K) :
    unitAction (S.ρ g) S.toIntegerGrading.filtration = S.pointFiltration (ratio_const_of_sq_eq (g 0 0) (g 1 0)) := by
  obtain ⟨t, β, e⟩ := factor_of_lower_left_eq_zero _ (inv_projective_rep_mul_entry_eq_zero g)
  have fix : unitAction (S.ρ (diagonalTorus t * upperUnipotent β)) S.toIntegerGrading.filtration =
      S.toIntegerGrading.filtration := unitAction_eq_of_stab fun a => by
    rw [map_mul, Units.val_mul, S.rho_diagonal_torus, S.rho_upper_unipotent]
    exact (S.toIntegerGrading.diagonal_stab_graded_span _ _).mul ((S.lower_unit_is_unitriangular β).diagonal_equalizer_stable _)
  rw [pointFiltration, ← congrArg (unitAction (S.ρ (weylOrUnipotent _))) fix, ← unitAction_mul, ← map_mul, ← e, mul_inv_cancel_left]
private theorem exists_sl_map_pair_of_ne {s s' : OnePoint K} (h : s ≠ s') : ∃ g : SpecialLinearGroup (Fin 2) K,
    S.pointFiltration s = unitAction (S.ρ g) S.toIntegerGrading.filtration ∧ S.pointFiltration s' =
        unitAction (S.ρ g) S.toIntegerGrading.w' := by
  obtain ⟨g, rfl, rfl⟩ := exists_sl2_of_distinct_column_ratios h
  refine ⟨g, (S.unit_action_eq_projective_filtration g).symm, ?_⟩
  have e := S.unit_action_eq_projective_filtration (g * weylOrUnipotent OnePoint.infty)
  rw [map_mul, unitAction_mul, ← pointFiltration, S.projective_filtration_infty] at e
  simpa [projective_rep_infty_val, Matrix.mul_apply, Fin.sum_univ_two] using e.symm
theorem opposite_of_distinct_points {s s' : OnePoint K} (h : s ≠ s') : Filtration2.IsOpposite (S.pointFiltration s)
    (S.pointFiltration s') := by
  obtain ⟨g, e, e'⟩ := S.exists_sl_map_pair_of_ne h
  rw [e, e']
  exact is_opposite_unit_action _ S.toIntegerGrading.isOpposite_filtrations
theorem cell_split_of_invariant {T : M.Sub Unit} (hT : S.BoundedTensorSublattice T) {s s' : OnePoint K} (h : s ≠ s') :
    Filtration2.IsCellSplit (S.pointFiltration s) (S.pointFiltration s') T := by
  obtain ⟨g, e, e'⟩ := S.exists_sl_map_pair_of_ne h
  rw [e, e']
  exact is_cell_split_unit_action_of_stab (S.stab_of_invariant hT g) ((S.toIntegerGrading.isCellSplit_iff T).2 hT.1)
theorem exists_bounded_quotient_grading {O : M.Sub Unit} (hO : S.BoundedTensorSublattice O) {n : ℕ} (h₁ :
    S.toIntegerGrading.upperTail n ≤ O) (h₂ : S.toIntegerGrading.lowerTail (-n) ≤ O) :
    ∃ S' : SL2GradedModel (exists_lattice_matrix_factorization ⊤ O le_top), S'.toIntegerGrading.boundedStepSet n ∧
        (∀ s, S'.pointFiltration s = subquotientFiltration ⊤ O le_top (S.pointFiltration s)) ∧
      ∀ T, S.BoundedTensorSublattice T → S'.BoundedTensorSublattice (upper_companion ⊤ O le_top Unit T) :=
  ⟨S.differenceQuotient hO (S.stab_of_invariant hO), S.toIntegerGrading.quotient_bounded_of_tails_le hO.1 h₁ h₂,
      S.quotient_projective_filtration hO _, fun _ => hO.differenceQuotient⟩
end SL2GradedModel
end AuxiliaryTheory.PrimeCoordinates
