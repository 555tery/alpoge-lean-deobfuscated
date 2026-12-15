/- Reading edition
Defines the sector packing hypotheses and combines sparsity, polynomial sections,
quadratic normal forms and lattice counts to deduce degree two and rational slope.
-/

module
public import P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.sourceSectorPacking
open MvPolynomial ArithmeticCore.Deduction2.BinaryValues2
open scoped Polynomial

def sourceSectorPacking : Prop := ∀ (α : ℝ) (f : MvPolynomial (Fin 2) ℝ), 0 < α →
  Set.BijOn (fun z : ℕ × ℕ => eval ![(z.1 : ℝ), (z.2 : ℝ)] f) {z | (z.2 : ℝ) ≤ α * z.1} (Set.range (Nat.cast : ℕ → ℝ)) →
    f.totalDegree = 2 ∧ ¬ Irrational α

def slopeSector (α : ℝ) : Set (ℚ × ℚ) := {z | 0 ≤ z.2 ∧ (z.2 : ℝ) ≤ α * z.1}

def PacksSlopeSector (f : BinaryPolynomial2) (α : ℝ) : Prop :=
  0 < α ∧ Set.BijOn (val f) {z | ((z.1 : ℚ), (z.2 : ℚ)) ∈ slopeSector α} (Set.range (Nat.cast : ℕ → ℚ))

def RationalSectorDichotomy : Prop := ∀ (f : BinaryPolynomial2) (q : ℚ), 0 < q → 3 ≤ f.totalDegree → HasPowerSavingCount f (slopeSector q) ∨ SectorExceptionalCase f (slopeSector q)

def RationalSectorDichotomyReduction : Prop := CoordinateChangeTransport → Quantitative2 → RationalSectorDichotomy

def NonrootDirectionSparsity : Prop := ∀ (f : BinaryPolynomial2) (a : ℝ), 3 ≤ f.totalDegree → 0 < a → edgeRootMultiplicity f 1 f.totalDegree a = 0 →
  HoldsForPositiveParameters (curveNeighborhood 1 a) (HasPowerSavingCount f)

def NonrootSparsityFromEdgeEstimate : Prop := WeightedLeadingApprox → NonrootDirectionSparsity

def IrrationalSlopeDichotomy : Prop := ∀ (f : BinaryPolynomial2) (a : ℝ), 3 ≤ f.totalDegree → 0 < a → Irrational a → HoldsForPositiveParameters (curveNeighborhood 1 a) (HasPowerSavingCount f) ∨ IsCompositeOrQuadraticNorm f

def IrrationalDirectionReduction : Prop := NonrootDirectionSparsity → ExceptionalRootCases → SmallEdgeMultiplicityPowerSaving → OddMultiplicityLineCase → EvenCaseReduction → QuadraticIrrationalEvenCase → IrrationalSlopeDichotomy

def HighDegreePackingSparsity : Prop := ∀ (f : BinaryPolynomial2) (α : ℝ), PacksSlopeSector f α → 3 ≤ f.totalDegree → HasPowerSavingCount f (slopeSector α)

def PackingSparsityReduction : Prop := PowerSavingClosure → RationalSectorDichotomy → IrrationalSlopeDichotomy → LineFamilyNotInjective → DegenerateFormsSparse → SparseMissesNatural → HighDegreePackingSparsity

def EventualSectorSections : Prop := ∀ (f : BinaryPolynomial2) (α : ℝ), PacksSlopeSector f α → HasPowerSavingCount f (slopeSector α) → ∃ (L : Finset (ℚ[X] × ℚ[X])) (n₀ : ℕ),
  ∀ n : ℕ, n₀ ≤ n → ∃ l ∈ L, ∃ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ slopeSector α ∧ val f z = n ∧
    (l.1.eval (n : ℚ), l.2.eval (n : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ))

def SectorSectionsFromCurveBound : Prop := CurveValueSqrtCount → EventualSectorSections

def PackingDegreeAtMostTwo : Prop := ∀ (f : BinaryPolynomial2) (α : ℝ), PacksSlopeSector f α → f.totalDegree ≤ 2

def PackingDegreeUpperReduction : Prop := FiniteCurvesMissPoint → HighDegreePackingSparsity → EventualSectorSections → PackingDegreeAtMostTwo

def QuadraticPackingNormalForm : Prop := ∀ (f : BinaryPolynomial2) (α : ℝ), PacksSlopeSector f α → f.totalDegree ≤ 2 → ∃ c p q d e g : ℚ,
  f = C c * (C p * X 0 + C q * X 1) ^ 2 + C d * X 0 + C e * X 1 + C g

def SectorTriangleLatticeEstimate : Prop := ∀ α p q : ℝ, 0 < α → 0 < p → 0 < p + q * α → ∃ K : ℝ, ∀ R : ℝ, 1 ≤ R →
  {z : ℤ × ℤ | 0 ≤ z.2 ∧ (z.2 : ℝ) ≤ α * z.1 ∧ p * z.1 + q * z.2 ≤ R}.Finite ∧
    |({z : ℤ × ℤ | 0 ≤ z.2 ∧ (z.2 : ℝ) ≤ α * z.1 ∧ p * z.1 + q * z.2 ≤ R}.ncard : ℝ) -
      α * R ^ 2 / (2 * p * (p + q * α))| ≤ K * R

def LowDegreePackingClassification : Prop := ∀ (f : BinaryPolynomial2) (α : ℝ), PacksSlopeSector f α → f.totalDegree ≤ 2 → f.totalDegree = 2 ∧ ¬ Irrational α

def LowDegreeClassificationReduction : Prop := LineFamilyNotInjective → QuadraticPackingNormalForm → SectorTriangleLatticeEstimate → LowDegreePackingClassification

def RealSectorPackingReduction : Prop := PackingDegreeAtMostTwo → LowDegreePackingClassification → sourceSectorPacking

structure PackingReductionLemmas : Prop where
  rational_sector_dichotomy_of_shear : RationalSectorDichotomyReduction
  nonroot_sparsity_from_edge_estimate : NonrootSparsityFromEdgeEstimate
  irrational_direction_dichotomy : IrrationalDirectionReduction
  high_degree_packing_sparsity : PackingSparsityReduction
  sector_sections_from_curve_bound : SectorSectionsFromCurveBound
  packing_degree_le_two_of_sections : PackingDegreeUpperReduction
  conjugate : QuadraticPackingNormalForm
  sector_triangle_lattice_estimate : SectorTriangleLatticeEstimate
  low_degree_packing_classification : LowDegreeClassificationReduction
  real_sector_packing_of_rat_results : RealSectorPackingReduction

theorem PackingReductionLemmas.top (n : PackingReductionLemmas) (h : BinaryValues2.PackingReductionLemmas) (J : BinaryJacobianDeterminantBound) (K : IntegralPointBoundOffPolynomialCurves) : sourceSectorPacking := by
  have c := h.jacobian_implies_deriv_bounds J
  have d := h.root_deriv_lower_bound h.uniform_weighted_edge_approx
  have a := h.away_root_bound_of_edge_approx h.uniform_weighted_edge_approx
  have g := h.assemble_power_region_count c h.power_saving_of_dyadic_bounds h.poly_deriv_lower_count d
  have outSlot := h.assemble_irrational_line_count c h.power_saving_of_dyadic_bounds d h.algebraic_slope_strip_count
  have isFormula_set_eq := h.assemble_scaled_affine_line_estimate c h.power_saving_of_dyadic_bounds h.algebraic_slope_strip_count (h.derive_affine_offset_estimates c) h.horizontal_gap_of_partial_bounds
  have t := h.assemble_edge_root_alternatives h.powerSaving_closure h.transport h.swap_preserves_edge_multiplicity h.swap_power_region_containment h.weighted_root_multiplicity_cases g
    (h.edge_count_of_three_point_exclusion c h.power_saving_of_dyadic_bounds h.poly_deriv_lower_count d h.second_partial_of_two_thirds_double_root h.three_point_cusp_value_bound) outSlot h.quadratic_edge_root_dichotomy isFormula_set_eq h.trailing_zero_quadratic_form
  have s := h.assemble_edge_root_induction h.powerSaving_closure h.transport (h.even_edge_mult_of_edge_approx h.uniform_weighted_edge_approx) t
    (h.power_region_reduction h.powerSaving_closure h.transport h.exists_shear_with_trailing_degree) h.swap_preserves_edge_multiplicity h.swap_power_region_containment h.reciprocal_edge_multiplicity_bound
  have m := h.assemble_first_quadrant_alternative h.powerSaving_closure a h.weighted_lattice_count h.transport s
    (h.all_sectors_conclusion h.powerSaving_closure (h.domination_of_away_root_bound a) h.weighted_lattice_count h.quadratic_case_trichotomy s)
  have o := (h.assemble_lattice_obstructions h.transport).1
  exact n.real_sector_packing_of_rat_results (n.packing_degree_le_two_of_sections h.exists_nat_pair_avoiding_curves (n.high_degree_packing_sparsity h.powerSaving_closure (n.rational_sector_dichotomy_of_shear h.transport m)
    (n.irrational_direction_dichotomy (n.nonroot_sparsity_from_edge_estimate h.uniform_weighted_edge_approx) h.weighted_root_multiplicity_cases g outSlot h.quadratic_edge_root_dichotomy isFormula_set_eq) o
    (h.few_values_of_special_form h.poly_deriv_lower_count h.quadratic_norm_character_exists (h.count_bound_from_prime_power_sieve h.admissible_reciprocal_sum_bound)) h.exists_missing_nat_of_landau_bound)
    (n.sector_sections_from_curve_bound (h.curve_value_sqrt_count K h.poly_deriv_lower_count h.parameter h.curve_height_bound)))
    (n.low_degree_packing_classification o n.conjugate n.sector_triangle_lattice_estimate)

end ArithmeticCore.Deduction2.sourceSectorPacking
