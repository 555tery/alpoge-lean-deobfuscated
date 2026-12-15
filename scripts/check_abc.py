"""Build and audit rational abc, optionally comparing the original project 11 statements."""
import argparse
import csv
from functools import cache
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]

# Audit the conditional reductions and their independent inputs, including
# the separate family in the second projection of P.M29792.
AUDIT = """
open RationalAbcReading

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``abc_and_logGap_of_prime_selection, ``factorization_data, ``intermediateScaleBound,
      ``WeightedCount.weighted_dimension_bound, ``WeightedCount.certificate_scale_balance,
      ``WeightedCount.polynomial_with_support, ``Auxiliary.auxiliary_polynomial,
      ``Elimination.divisor_preserves_support, ``Elimination.polynomial_dependence,
      ``Elimination.reduce_subspace_preserving_image, ``Elimination.unique_box_remainder,
      ``Elimination.weighted_remainder_bound,
      ``Elimination.filtration_mono, ``Elimination.filtration_mul,
      ``Elimination.generators_le_filtration, ``Elimination.map_mem_filtration,
      ``Elimination.monic_relation_of_filtration,
      ``Elimination.eliminate_variable_from_pair, ``Elimination.reduce_ideal_powers,
      ``Elimination.leading_coefficient_reduction,
      ``Elimination.localize_selected_variable,
      ``Elimination.localize_injective,
      ``Elimination.localize_complement_isUnit,
      ``Elimination.localizedShift_commutes,
      ``Elimination.descend_monic_relation,
      ``Elimination.construct_leading_coefficient_relation,
      ``Elimination.leading_coefficient_relation,
      ``Elimination.determinant_ideal_power_bound,
      ``Elimination.determinant_weight_bound,
      ``Elimination.descend_from_ideal_power,
      ``Elimination.ideal_power_descent,
      ``Elimination.derivative_preserves_closed_support,
      ``Elimination.translation_on_complement,
      ``Elimination.weighted_simplex_lower_bound,
      ``Elimination.weighted_simplex_upper_bound,
      ``Elimination.power_bound_for_closed_support,
      ``Elimination.closed_support_power_bound,
      ``Elimination.extract_irreducible_factor, ``Elimination.remove_higher_coordinate,
      ``Elimination.remove_higher_coordinate_from_remaining, ``Elimination.remove_higher_coordinate_of_level_zero_derivative,
      ``Elimination.reduce_to_level_zero, ``Elimination.reduce_to_level_zero_of_derivative,
      ``Elimination.homogeneous_lift_from_level_zero,
      ``Elimination.eliminate_over_algebraic_closure, ``Elimination.descend_elimination_to_base_field,
      ``Elimination.elimination_of_level_zero_reduction, ``Elimination.elimination_of_nonzero_level_zero_derivative,
      ``Elimination.product_weight_extremes, ``Elimination.ideal_power_derivative_bound,
      ``LocalEstimate.explicit_height_bounds, ``LocalEstimate.scale_inequalities,
      ``LocalEstimate.choose_local_parameters,
      ``Certificates.certificate_from_balance, ``Certificates.certificates_of_elimination,
      ``abc_and_logGap_of_elimination, ``WeightedPoint.polynomial_bounds,
      ``WeightedPoint.point_and_weights, ``WeightedPoint.prime_avoiding_bc,
      ``WeightedPoint.radical_bound, ``abc_and_logGap_of_second_stage,
      ``UniformTransfer.extended_size_bounds, ``UniformTransfer.uniform_transfer,
      ``UniformTransfer.uniform_prime_selection,
      ``Membership.factors, ``Membership.first_stage, ``Membership.second_stage,
      ``Membership.radical_bound_from_certificate, ``abc_and_logGap_of_elimination_and_selection,
      ``abc_and_logGap_of_first_stage] do
    let axioms ← Lean.collectAxioms decl
    let unexpected := axioms.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError "{decl} depends on unexpected axioms {unexpected}"
    Lean.logInfo m!"{decl} uses {axioms}"
"""

COMPARE_WEIGHTS = """
open w439130.w286904

example : w930770 := WeightedCount.mean_lower_bound
example : w888298 := WeightedCount.tail_bound
example : w305050 := WeightedCount.excess_of_tail
example : w251090 := WeightedCount.dimension_of_mean_and_excess
example : w430389 := WeightedCount.weighted_dimension_bound
example : w576128 := WeightedCount.certificate_scale_balance
example : w387725 := WeightedCount.Support.polynomial_of_dimension
example : w380513 := WeightedCount.Support.frame_weights
example : w362693 := WeightedCount.Support.substitution_support
example : w811957 := WeightedCount.polynomial_with_support
example : w441839 := Auxiliary.support_to_divisibility
example : w397761 := Auxiliary.derivative_divisibility
example : w260038 := Auxiliary.support_to_vanishing
example : w506519 := Auxiliary.auxiliary_polynomial
example : w917105 := Certificates.family_from_elimination
example : w439130.w564828.w265599 := Certificates.certificate_of_elimination
example : w439130.w846084.w711835 → w439130.w564828.w834351 := Certificates.certificate_from_balance
example : w439130.w846084.w711835 → w439130.w616844 4 w671148 w995894 :=
  Certificates.certificates_of_elimination

example : w439130.w564828.w475321 := factorization_data
example : w439130.w564828.w881079 := WeightedPoint.polynomial_bounds
example : w439130.w564828.w232470 := WeightedPoint.point_and_weights_of_factorization
example : w439130.w564828.w177155 := WeightedPoint.point_and_weights
-- Compare the recursive definitions before evaluating either recursion.
set_option smartUnfolding false in
example : @w439130.null = @WeightedPoint.nullFiltration := rfl
set_option smartUnfolding false in
example : @w439130.v285448 = @PrimeSelection WeightedPoint.terminalVanishing := rfl
example : w439130.w564828.w001040 := WeightedPoint.radical_bound_of_membership
example : w439130.w564828.w747859 → w439130.w564828.w466079 := WeightedPoint.radical_bound

example : w439130.w564828.w898583 := Membership.factors
example : w439130.w564828.w996287 := Membership.first_stage
example : w439130.w564828.w747859 := Membership.second_stage
example : w439130.w564828.w466079 := Membership.radical_bound_from_certificate
-- Compare each membership predicate and reduction with the original directly.
example : @w439130.w564828.w392405 = @Membership.embedTwoVariables := rfl
example : w439130.w564828.w909268 = Membership.WeightTransferSpec := rfl
example : w439130.w564828.w596553 = Membership.FactorSubstitution := rfl
example : w439130.w564828.w141026 = Membership.SubstitutionWeightBounds := rfl
example : w439130.w564828.w898583 = Membership.FactorMembership := rfl
example : w439130.w564828.w996287 = Membership.FirstStageMembership := rfl
example : w439130.w564828.w650546 = Membership.FactorMembershipReduction := rfl
example : w439130.w564828.w167634 = Membership.FirstStageImplication := rfl
example : w439130.w564828.w257367 = Membership.SecondStageReduction := rfl
example : w439130.w564828.w909268 := Membership.weight_transfer
example : w439130.w564828.w596553 := Membership.coordinate_substitution
example : w439130.w564828.w141026 := Membership.substitution_weights
example : w439130.w564828.w650546 := Membership.factor_membership
example : w439130.w564828.w167634 := Membership.first_stage_membership
example : w439130.w564828.w257367 := Membership.second_stage_membership
"""

COMPARE_ABC = """
set_option smartUnfolding false in
example : AbcInequalityRationals.AbcStatement.naturalRadical = naturalRadical ∧
    AbcInequalityRationals.AbcStatement.NaturalInequalityAt = NaturalInequalityAt ∧
    AbcInequalityRationals.AbcStatement.tower = tower ∧
    AbcInequalityRationals.AbcStatement.AbcInequality = AbcInequality ∧
    AbcInequalityRationals.Statement = AbcInequality :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

example (V : PrimeVanishing) {cert : Certificate}
    (build : CertificateFromBalance cert)
    (deduce : LogBoundFromCertificate cert (PrimeSelection V))
    (uniform : UniformFiniteBound (PrimeSelection V) (heightEnvelope explicitGrowth)) :
    AbcInequalityRationals.Statement ∧ LogGap 12 78 :=
  abc_and_logGap_of_prime_selection V build deduce uniform

example (V : PrimeVanishing) (eliminate : w439130.w846084.w711835)
    (deduce : LogBoundFromCertificate w439130.w564828.w838412 (PrimeSelection V))
    (uniform : UniformFiniteBound (PrimeSelection V) (heightEnvelope explicitGrowth)) :
    AbcInequalityRationals.Statement ∧ LogGap 12 78 :=
  abc_and_logGap_of_elimination V eliminate deduce uniform

set_option smartUnfolding false in
example (eliminate : w439130.w846084.w711835) (member : w439130.w564828.w747859)
    (uniform : UniformFiniteBound w439130.v285448 (heightEnvelope explicitGrowth)) :
    AbcInequalityRationals.Statement ∧ LogGap 12 78 :=
  abc_and_logGap_of_second_stage eliminate member uniform

set_option smartUnfolding false in
example (eliminate : w439130.w846084.w711835)
    (uniform : UniformFiniteBound w439130.v285448 (heightEnvelope explicitGrowth)) :
    AbcInequalityRationals.Statement ∧ LogGap 12 78 :=
  abc_and_logGap_of_elimination_and_selection eliminate uniform

set_option smartUnfolding false in
example (eliminate : w439130.w846084.w711835) (first : w439130.w564828.w996287)
    (uniform : UniformFiniteBound w439130.v285448 (heightEnvelope explicitGrowth)) :
    AbcInequalityRationals.Statement ∧ LogGap 12 78 :=
  abc_and_logGap_of_first_stage eliminate first uniform
"""


@cache
def read_source(directory, module):
    """Read a digest-checked module once, even when comparing many declarations."""
    return subprocess.check_output(
        [sys.executable, ROOT / "scripts/inventory.py", "--read", directory, "project-11", module],
        encoding="utf-8",
    )


def original(directory, module, *ranges):
    """Select inclusive source lines. Keep the original line numbers for the map."""
    source = read_source(directory, module)
    if not ranges:
        return source
    lines = source.splitlines(keepends=True)
    return "".join("".join(lines[start - 1:end]) for start, end in ranges)


def coordinate_definitions(directory):
    """Shared definitions of the variables, derivatives and three test points."""
    return "\n".join([
        original(directory, "P.M36453", (7, 41), (43, 43), (45, 45), (47, 47),
                 (55, 78), (88, 89), (93, 95), (106, 106)),
        original(directory, "P.M41727", (11, 11), (106, 106), (172, 172)),
        original(directory, "P.M57832", (12, 12), (20, 21), (138, 138)),
        original(directory, "P.M01690", (8, 31), (277, 277)),
    ])


def certificate_definitions(directory):
    """Original derivative ideal, lift, degree bound, elimination and family predicates."""
    return "\n".join([
        original(directory, "P.M28689", (8, 14), (66, 66)),
        original(directory, "P.M58801", (9, 12), (17, 18), (162, 162)),
        original(directory, "P.M18430", (3, 5), (13, 18), (34, 39), (47, 47)),
        original(directory, "P.M95527", (10, 10)),
        "open w357961.w560388.w846893 MvPolynomial",
        original(directory, "P.M95527", (57, 60), (106, 106)),
        original(directory, "P.M98778", (6, 7), (14, 14), (24, 24)),
    ])


def abc_certificate(directory):
    """Original certificate, prime selection and arithmetic implication for rational abc."""
    return "\n".join([
        original(directory, "P.M13756", (16, 16), (18, 20), (334, 334)),
        original(directory, "P.M71087", (5, 5), (9, 9), (38, 38)),
        original(directory, "P.M56484", (9, 10), (13, 13), (78, 101), (121, 121)),
        original(directory, "P.M41697", (8, 117)),
    ])


def elimination_comparisons(directory):
    """Compare individual inputs to elimination, without assuming elimination itself."""
    return "\n".join([
        original(directory, "P.M90124", (3, 5), (7, 87), (89, 100), (102, 102)),
        original(directory, "P.M00775", (6, 68), (83, 89), (93, 94), (108, 108)),
        original(directory, "P.M72643").removeprefix("import Mathlib\n"),
        """
section
open w439130.w846084 RationalAbcReading.Elimination

example : @w048531 = @WeightedFiltration := rfl
example : @w781955 = @filtration_mono := rfl
example : @w475428 = @filtration_mul := rfl
example : @w938092 = @generators_le_filtration := rfl
example : @w418502 = @map_mem_filtration := rfl
example : @w063794 = @monic_relation_of_filtration := rfl

example : @v834387 = @DependenceBound := rfl
example : w898168 = PolynomialDependence := rfl
example : w068381 = SubspaceReduction := rfl
example : @w755146 = @BoxGenerators := rfl
example : w784897 = UniqueBoxRemainder := rfl
example : @w635421 = @NestedWeightBound := rfl
example : w708594 = WeightedRemainderBound := rfl
example : w212733 = DivisorPreservesSupport := rfl
example : w864461 = EliminateVariableFromPair := rfl
example : @w379328 = @DerivativesInIdeal := rfl
example : w247159 = IdealPowerDerivativeBound := rfl
example : w144530 = ProductWeightExtremes := rfl

example : w898168 := polynomial_dependence
example : w068381 := reduce_subspace_preserving_image
example : w784897 := unique_box_remainder
example : w708594 := weighted_remainder_bound
example : w212733 := divisor_preserves_support
example : w864461 := eliminate_variable_from_pair
example : w247159 := ideal_power_derivative_bound
example : w144530 := product_weight_extremes
example : @w548576 = @WeightAtMost := rfl
example : @w356441 = @liftShiftPolynomial := rfl

private theorem leading_relation_hypotheses_iff {σ φ K : Type} [Field K]
    (w : σ → ℕ) (f : φ ↪ σ)
    (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K))
    (U : Submodule K (MvPolynomial σ K)) (a : φ → ℕ) (γ g : ℕ) :
    w444436 w f τ U a γ g ↔ RelationHypotheses w f τ U a γ g := by
  constructor
  · intro h
    exact ⟨⟨h.shift.base, h.shift.lead, h.shift.total⟩, h.fg, h.w384247,
      h.lt, h.box, h.w537560⟩
  · intro h
    exact ⟨⟨h.shift.base, h.shift.lead, h.shift.total⟩, h.fg, h.weightBound,
      h.lt, h.box, h.complementWitness⟩

private theorem leading_relation_type_eq : w223609 = LeadingCoefficientRelation := by
  apply propext
  constructor
  · intro h σ φ K _ _ _ _ w f τ U a γ g hF
    exact h σ φ K w f τ U a γ g ((leading_relation_hypotheses_iff w f τ U a γ g).mpr hF)
  · intro h σ φ K _ _ _ _ w f τ U a γ g hF
    exact h σ φ K w f τ U a γ g ((leading_relation_hypotheses_iff w f τ U a γ g).mp hF)

private theorem determinant_weight_type_eq : v253241 = DeterminantWeightBound := by
  apply propext
  constructor
  · intro h σ φ K _ _ _ _ w f τ U a γ g δ J hF hδ hLow
    exact h σ φ K w f τ U a γ g δ J ((leading_relation_hypotheses_iff w f τ U a γ g).mpr hF) hδ hLow
  · intro h σ φ K _ _ _ _ w f τ U a γ g δ J hF hδ hLow
    exact h σ φ K w f τ U a γ g δ J ((leading_relation_hypotheses_iff w f τ U a γ g).mp hF) hδ hLow

example : w222860 = DeterminantIdealPowerBound := by
  unfold w222860 DeterminantIdealPowerBound
  rw [leading_relation_type_eq, determinant_weight_type_eq] <;> rfl

example : w222860 := by
  unfold w222860
  rw [leading_relation_type_eq, determinant_weight_type_eq]
  exact determinant_ideal_power_bound

example : v760493 = IdealPowerGeneratorBound := rfl
example : w708268 = IdealPowerReduction := rfl
example : w805746 = IdealPowerDescent := rfl
example : w917975 = IdealPowerDescentFromReduction := rfl
example : w708268 := reduce_ideal_powers
example : w917975 := descend_from_ideal_power
example : w805746 := ideal_power_descent

example : v253241 := by
  rw [determinant_weight_type_eq]
  exact determinant_weight_bound

example : @v696127 = @ClosedCoordinateSupport := rfl
example : @w472901 = @HasSupportedWitness := rfl
example : w794885 = DerivativePreservesClosedSupport := rfl
example : w342158 = PowerBoundForClosedSupport := rfl
example : w794885 := derivative_preserves_closed_support
example : w479054 := by
  intro p _ K _ r n S hS
  obtain ⟨τ, hτ, hc⟩ := translation_on_complement p K r n S hS
  exact ⟨τ, ⟨hτ.base, hτ.lead, hτ.total⟩, hc⟩

example : w049882 := by
  intro hdet hshift
  apply power_bound_for_closed_support
  · intro σ φ K _ _ _ _ w f τ U a γ g δ J hh hlt hc
    exact hdet σ φ K w f τ U a γ g δ J
      ⟨⟨hh.shift.base, hh.shift.lead, hh.shift.total⟩,
        hh.fg, hh.weightBound, hh.lt, hh.box, hh.complementWitness⟩ hlt hc
  · intro p _ K _ r n S hS
    obtain ⟨τ, hτ, hc⟩ := hshift p K r n S hS
    exact ⟨τ, ⟨hτ.base, hτ.lead, hτ.total⟩, hc⟩

example : w342158 := closed_support_power_bound

example : w457580 = IrreducibleFactorCriterion := rfl
example : w451583 = IrreducibleFactorFromExtremes := rfl
example : w451583 := extract_irreducible_factor
example : w263877 = NonzeroLevelZeroDerivative := rfl
example : w491570 = RemoveHigherCoordinate := rfl
example : w196897 = RemoveHigherCoordinateFromInputs := rfl
example : w196897 := remove_higher_coordinate
example : w470843 = ReduceToLevelZero := rfl
example : w138035 = ReduceToLevelZeroFromInputs := rfl
example : w138035 := reduce_to_level_zero
example : w263877 → w491570 := remove_higher_coordinate_of_level_zero_derivative
example : w263877 → w470843 := reduce_to_level_zero_of_derivative
example : w560482 = HomogeneousLiftFromLevelZero := rfl
example : w560482 := homogeneous_lift_from_level_zero
example : w561481 = EliminationOverAlgebraicClosure := rfl
example : w906296 = EliminationOverClosureFromInputs := rfl
example : w906296 := eliminate_over_algebraic_closure
example : w815987 = EliminationFromAlgebraicClosure := rfl
example : w815987 := descend_elimination_to_base_field
example : w470843 → w711835 := elimination_of_level_zero_reduction
example : w263877 → w711835 := elimination_of_nonzero_level_zero_derivative


example : w181083 = LeadingCoefficientRelationFromReduction := by
  unfold w181083 LeadingCoefficientRelationFromReduction
  rw [leading_relation_type_eq] <;> rfl

example : w181083 := by
  unfold w181083
  rw [leading_relation_type_eq]
  exact construct_leading_coefficient_relation

example : w223609 := by
  rw [leading_relation_type_eq]
  exact leading_coefficient_relation

end
""",
    ])


def uniform_comparisons(directory):
    """Run after abc_certificate, reusing the integer height and Witt definitions."""
    # Turn the original pointwise theorem header into a proposition. Preserve
    # every binder, including the preliminary estimate at two arbitrary thresholds.
    header = original(directory, "P.M00169", (23, 27)).strip()
    if not header.startswith("theorem w126023 ") or not header.endswith(" := by") or header.count(") :\n") != 1:
        raise ValueError("Expected the project 11 pointwise transfer header")
    pointwise = header.removeprefix("theorem w126023 ").removesuffix(" := by").replace(") :\n", "),\n")
    return "\n".join([
        "section",
        original(directory, "P.M35199", (5, 6), (15, 16), (26, 31), (46, 46)),
        original(directory, "P.M44363", (10, 10)),
        "open MvPolynomial",
        original(directory, "P.M44363", (22, 36), (38, 38)),
        original(directory, "P.M09223", (18, 19), (21, 22), (32, 32), (35, 43), (60, 60)),
        original(directory, "P.M44798", (5, 5), (8, 10), (24, 24)),
        "open w439130 w439130.E",
        "def originalPointwiseTransfer : Prop := ∀ " + pointwise,
        "section",
        original(directory, "P.M14996", (85, 92)).replace("theorem w900454", "example", 1),
        "  exact RationalAbcReading.UniformTransfer.extended_size_bounds hι hκ hφ hn hnk hs",
        "end",
        original(directory, "P.M44798", (89, 89)),
        """
open RationalAbcReading RationalAbcReading.UniformTransfer
open w403962.w089526
set_option smartUnfolding false

example : @w439130.E.w093809 = @CompatibleRepresentative := rfl
example : @w439130.E.w157367 = @PreliminarySelection := rfl
example : w443265 = ExtendedVariables := rfl
example : w866719 = ExtendedRelations := rfl
example : w871630 = extendedSize := rfl
example : w439130.w564828.w935577 = squareEnvelope := rfl
example : w439130.w564828.w877623 = UniformFiniteBound := rfl
example : originalPointwiseTransfer = PointwiseTransfer := rfl
example (h : originalPointwiseTransfer) : w439130.w564828.w192611 := uniform_transfer h

end
""",
    ])


def integration_proof(bridge):
    """Replay a bridge after supplying its original dependencies in the current environment."""
    text = (ROOT / f"Integration/{bridge}.lean").read_text(encoding="utf-8")
    return re.sub(r"^import [\w.]+\n", "", text, flags=re.M)


def local_estimate_comparisons(directory):
    """Keep both original records distinct and test the conversion at the assembly inputs."""
    # The four inequalities on s precede the prime-dependent conclusion.
    # Stop at this conjunction, keeping the order of the original quantifiers.
    prefix = original(directory, "P.M67108", (54, 56)).strip()
    if not prefix.startswith("def w779380 ") or not prefix.endswith("* s.N ∧"):
        raise ValueError("Expected the project 11 local parameter conditions")
    parameter_bounds = prefix.replace("def w779380 ", "def originalParameterBounds ", 1).removesuffix(" ∧")
    return "\n".join([
        original(directory, "P.M41727", (11, 11), (147, 156), (170, 172)),
        original(directory, "P.M31764", (11, 11), (25, 32), (167, 167)),
        original(directory, "P.M67108", (5, 8), (14, 14)),
        original(directory, "P.M31216", (13, 13)),
        "open w357961.w560388.w779380 (w478944)",
        "open w357961.w560388.w846893 (v973332)",
        original(directory, "P.M31216", (125, 136), (154, 154)),
        original(directory, "P.M57609", (6, 6)),
        "open w357961.w560388.w779380 (w478944)",
        "open w357961.w560388.w846893 (v973332)",
        original(directory, "P.M57609", (39, 41), (98, 101), (130, 130)),
        integration_proof("LocalParameters"),
        """
section
open w439130.w873140 RationalAbcReading RationalAbcReading.LocalEstimate
open w357961.w560388 (w816080)
""",
        parameter_bounds,
        """
example : originalParameterBounds w885786 := by
  intro ι _ _ dep n c E hι hd hc hE
  obtain ⟨s, hA, hε, hN, hF, _⟩ := choose_local_parameters dep n c E hι hd hc hE
  exact ⟨⟨s.A, s.ε, s.A_pos, s.ε_pos⟩, hA, hε, hN, hF⟩

example : w879222 = logRadius := rfl
example : w885786 = auxiliaryHeight := rfl
example : @w132213 = @massLowerBound := rfl
example : w147890 = ExplicitHeightBounds := rfl
example : w147890 := Original.explicitHeightBounds
example : w344962 := Original.scaleInequalities
end
""",
    ])


def comparisons(directory):
    # Recreate just the original definitions in their own namespaces. Omit the
    # imports and unused sections, leaving the mathematical statements unchanged.
    frame = original(directory, "Q.M32042", (7, 9), (32, 33), (48, 56), (83, 83), (114, 114))
    support = original(directory, "P.M53904", (8, 63), (72, 72))
    # This unused namespace opening would require importing number field theory.
    target = original(directory, "Statements.AbcInequalityRationals").removeprefix("import Mathlib\n").replace(
        "open NumberField Height IsDedekindDomain Real Module\n", "", 1
    )
    return "\n".join([original(directory, "P.M82031").removeprefix("import Mathlib\n"),
                      coordinate_definitions(directory), frame, certificate_definitions(directory), support,
                      abc_certificate(directory), COMPARE_WEIGHTS, target, COMPARE_ABC,
                      elimination_comparisons(directory), uniform_comparisons(directory),
                      local_estimate_comparisons(directory)])


# The imports and module headers are replaced by the reading edition's
# standalone imports. These modules are in dependency order.
WEIGHT_MODULES = (
    "P.M14500", "P.M82031", "P.M60500", "P.M96790", "P.M70114", "P.M76242", "P.M74503", "P.M35664",
    "P.M53904", "Q.M49862", "Q.M31110", "Q.M54411", "P.M09440", "P.M48633", "P.M03202", "P.M66244",
    "P.M26744", "P.M84377", "P.M68349", "P.M42692", "P.M21827", "P.M29515",
    "P.M55483", "P.M29792", "P.M58921",
    "P.M63695", "P.M94397", "P.M53227", "P.M03901",
    "P.M50915", "P.M84465",
    "P.M42316", "P.M65465", "P.M41035", "P.M77618", "P.M12917", "P.M10113", "P.M34862",
)

# Resolve private declarations in both versions. Compare all types with
# matching universe parameters. For definitions, also compare the terms.
CHECK_PAIRS = """
open Lean Meta in
set_option maxHeartbeats 8000000 in
run_meta do
  let env ← getEnv
  let priv := env.constants.fold (init := ({} : NameMap Name)) (fun r n _ =>
    if let some n' := privateToUserName? n then r.insert n' n else r)
  let names : Array (Name × Name) := #[PAIRS]
  let mut definitions : Nat := 0
  for (a, b) in names do
    let a := (priv.find? a).getD a
    let b := (priv.find? b).getD b
    let source ← getConstInfo a
    let reading ← getConstInfo b
    let params := source.levelParams.map Level.param
    let ty := reading.type.instantiateLevelParams reading.levelParams params
    unless ← isDefEq source.type ty do
      throwError "Different types for {a} and {b}"
    if source.isDefinition then
      definitions := definitions + 1
      unless ← isDefEq (mkConst a params) (mkConst b params) do
        throwError "Different values for {a} and {b}"
  logInfo m!"Matched {names.size} declaration types and {definitions} definitions and abbreviations"
"""


DECLARATION = re.compile(r"^(?:private )?(?:noncomputable )?(theorem|lemma|def|abbrev) ([\w.']+)")
SCOPE = re.compile(r"(?:(?:noncomputable|@\[expose\] public) )?(namespace|section|end)(?: ([\w.']+))?")


def declarations(file, text):
    """Index the line-oriented declarations and scopes used by the weighted-count files."""
    # These files have single-line comments and non-nested module doc comments.
    text = re.sub(r"--[^\n]*|/-.*?-/", lambda m: "\n" * m[0].count("\n"), text, flags=re.S)
    scopes, result = [], {}
    for number, line in enumerate(text.splitlines(), 1):
        line = line.strip()
        if scope := SCOPE.fullmatch(line):
            command, label = scope.groups()
            if command == "namespace" and not label:
                raise SystemExit(f"{file}:{number}: missing namespace name")
            if command == "end":
                if not scopes or (label and label != scopes[-1][1]):
                    raise SystemExit(f"{file}:{number}: unmatched {line}")
                scopes.pop()
            else:
                # Sections must be popped at 'end' but do not qualify names.
                scopes.append((command, label))
        elif head := DECLARATION.match(line):
            prefix = [name for command, name in scopes if command == "namespace"]
            result[str(number)] = (head[1], ".".join([*prefix, head[2]]))
    return result


def check_reference(index, file, line, kind, name):
    if not line or not re.fullmatch(r"[1-9][0-9]*", line):
        raise SystemExit(f"{file}: expected a positive declaration line for {name}, got {line!r}")
    actual = index.get(line)
    if actual is None:
        raise SystemExit(f"{file}:{line}: no declaration for {name}")
    if actual != (kind, name):
        raise SystemExit(f"{file}:{line}: expected {kind} {name}, found {actual[0]} {actual[1]}")


def declaration_pairs(source):
    """Check the file and line references before looking up fully qualified Lean names."""
    sources = {module: declarations(module, source(module)) for module in WEIGHT_MODULES}
    drafts = {}
    pairs = []
    seen, readings = set(), set()
    with (ROOT / "data/weighted-count.tsv").open(encoding="utf-8") as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            module, line = row["source_module"], row["source_line"]
            if row["project"] != "project-11" or module not in sources:
                raise SystemExit(f"Unknown source in weighted-count index: {module}")
            a, b = row["source_name"], row["reading_name"]
            check_reference(sources[module], module, line, row["kind"], a)
            file = row["reading_file"]
            if file not in drafts:
                path = (ROOT / file).resolve()
                if path.suffix != ".lean" or not path.is_relative_to(ROOT):
                    raise SystemExit(f"Expected a project Lean file for {b}, got {file}")
                drafts[file] = declarations(file, path.read_text(encoding="utf-8"))
            check_reference(drafts[file], file, row["reading_line"], row["kind"], b)
            if b in readings:
                raise SystemExit(f"Repeated reading declaration in weighted-count index: {b}")
            readings.add(b)
            seen.add((module, line))
            pairs.append(f"(`{a}, `{b})")
    expected = {(mod, i) for mod, index in sources.items() for i in index}
    if seen != expected or len(pairs) != len(expected):
        raise SystemExit("Missing, extra or duplicate source rows in data/weighted-count.tsv")
    return pairs


def all_weights(directory):
    """Replay the archived modules with just the supporting definitions and lemmas they use."""
    def excerpt(module, *ranges):
        return original(directory, module, *ranges)

    # A second structure declaration would create a distinct Lean type. Share
    # the translated one only after checking that its text differs by a rename.
    structure = excerpt("Q.M32042", (17, 20)).replace("w560912", "Filtration")
    if structure not in (ROOT / "RationalAbc/Weights/Filtration.lean").read_text(encoding="utf-8"):
        raise SystemExit("The filtration structure differs from Q.M32042")
    parts = [
        "import RationalAbc\nimport Lean\nnoncomputable section",
        coordinate_definitions(directory),
        local_estimate_comparisons(directory),
        excerpt("P.M01690", (8, 9), (13, 13), (33, 50), (277, 277)),
        excerpt("P.M28137", (8, 26), (34, 47), (51, 72), (88, 88),
                (90, 90), (92, 92), (94, 104), (117, 120), (436, 436)),
        excerpt("P.M90144", (8, 8), (76, 76), (113, 113)),
        excerpt("Q.M32042", (7, 9)),
        "abbrev w560912 (S : Type*) [CommRing S] := RationalAbcReading.WeightedCount.Support.Filtration S",
        excerpt("Q.M32042", (32, 39), (48, 56), (83, 83), (114, 114)),
        excerpt("Q.M18194", (7, 34), (230, 260), (275, 323), (325, 325)),
        excerpt("Q.M15210", (7, 11), (23, 28), (36, 54), (67, 75), (81, 86), (109, 121), (247, 247)),
    ]
    for module in WEIGHT_MODULES:
        parts.append(re.sub(r"^(?:module|(?:public )?import [\w.]+|@\[expose\] public section)\n",
                            "", original(directory, module), flags=re.M))
        if module == "P.M82031":
            parts.append(certificate_definitions(directory))
        if module == "P.M53904":
            parts.append(abc_certificate(directory))
        if module == "P.M26744":
            # Additional lemmas used in the passage from support to vanishing.
            parts.extend([
                excerpt("Q.M43683", (7, 27), (38, 38), (184, 184)),
                excerpt("Q.M97701", (7, 12), (24, 34), (38, 46), (61, 67)),
                excerpt("P.M44118", (8, 35), (41, 53), (75, 76), (78, 84), (91, 106), (108, 166),
                        (171, 197), (213, 226), (358, 358)),
                excerpt("P.M28137", (8, 11), (87, 88), (122, 125), (143, 159), (181, 188),
                        (244, 265), (274, 294), (329, 352), (436, 436)),
                excerpt("P.M01690", (8, 9), (13, 13), (33, 33), (94, 105), (277, 277)),
                excerpt("P.M81211", (7, 63), (90, 94), (99, 108), (118, 126), (137, 161), (174, 174)),
                excerpt("P.M04901", (6, 34), (87, 87), (188, 188)),
                excerpt("P.M67784", (6, 14), (22, 23), (42, 44), (133, 133)),
                excerpt("P.M34780", (8, 37), (106, 111), (126, 126)),
            ])
        if module == "P.M29515":
            parts.extend([
                excerpt("P.M08473", (8, 11), (34, 45), (69, 72), (132, 132)),
                excerpt("P.M58801", (9, 12), (34, 38), (56, 61), (156, 162)),
                # P.M41697 is present in full, so use the original export list.
                excerpt("P.M46214", (3, 9)),
            ])
    # These bridges need only the original declarations already replayed.
    # Run them at the original types without importing the full integration.
    for bridge in ("AuxiliaryPolynomial", "Construction", "PolynomialBounds", "PointWeights", "Contradiction",
                   "WeightTransfer", "SubstitutionWeights", "CoordinateSubstitution", "FactorMembership",
                   "FirstStage", "SecondStage"):
        parts.append(integration_proof(bridge))
    # Check the original order of the six arguments in P.M51623, line 29.
    parts.append("""
open RationalAbcReading.Original in
example : w439130.w564828.w747859 :=
  second_stage_membership weight_transfer
    (first_stage_membership weight_transfer (factor_membership coordinate_substitution substitution_weights))
""")
    pairs = declaration_pairs(lambda module: original(directory, module))
    parts.append(CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)))
    return "\n".join(parts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", nargs="?", type=Path,
                        help="directory containing Arithmetic parts 10 and 11")
    parser.add_argument("--all-weights", action="store_true",
                        help="also replay the indexed project 11 modules "
                             "and check the declaration map")
    args = parser.parse_args()
    if args.all_weights and not args.directory:
        parser.error("--all-weights requires the directory containing parts 10 and 11")
    code = "import RationalAbc\nimport Lean.Util.CollectAxioms\n" + AUDIT
    if args.directory:
        code += comparisons(args.directory)
    subprocess.run(["lake", "build", "RationalAbc"], cwd=ROOT, check=True)
    subprocess.run(["lake", "env", "lean", "--stdin"], input=code, encoding="utf-8",
                   cwd=ROOT, check=True)
    if args.all_weights:
        subprocess.run(["lake", "env", "lean", "--stdin"], input=all_weights(args.directory),
                       encoding="utf-8", cwd=ROOT, check=True)
    if args.directory:
        print("Matched project 11 weighted counts, polynomial support, auxiliary polynomial, "
              "local scale and height, elimination inputs, certificates, weighted point, "
              "both membership stages, radical bound and public abc conclusion.")
    else:
        print("Source comparisons skipped. Pass the directory containing archives 10 and 11.")


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as error:
        sys.exit(error.returncode)
