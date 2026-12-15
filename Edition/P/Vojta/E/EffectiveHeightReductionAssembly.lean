/- Reading edition
Combines growth amplification, arithmetic comparisons and geometric reductions to obtain
computable height bounds, the scheme height inequality and a nondensity conclusion for
model forms.
-/

module
public import P.Vojta.E.EffectiveSchemeHeightStatements
public import P.Vojta.E.EffectiveModelBombieriLangStatements
public import P.Vojta.T.TopLevelAssemblyOfImportedInputs
public import P.Vojta.E.ExplicitAckermannArithmeticBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.SchemeSetting2
open ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 SmoothProjModel

theorem lift_jump_of_growth {G : ℕ → ℕ} (hG : Good G) : Lift G (jump2 G) :=
  ⟨hG, fun b => by simpa using hG.iterate_le_of_le_ninety_nine (i := 1) (by norm_num) b⟩

theorem generator_and_comparison_bounds_jump (generator : IntegralGeneratorBoundsReduction)
    (comparison : PairComparisonReduction) {G : ℕ → ℕ} (hG : Good G) :
    IntegralGeneratorBounds (jump2 G) ∧ PairHeightCountComparison (jump2 G) := by
  have gb := hG.holds_above_succ_of_lift 0 fun _ h => generator _ _ h
  have netParams := hG.holds_above_succ_of_lift 1 fun _ h => comparison _ _ h (gb.at hG 1)
  have top : ∀ b, (jump2 G)^[99 ^ 0] b ≤ jump2 G b := fun b => by
    rw [pow_zero, Function.iterate_one]
  exact ⟨(gb.next hG) _ top, (netParams.next hG) _ top⟩

theorem computable_scheme_height_bounds (generator : IntegralGeneratorBoundsReduction) (comparison : PairComparisonReduction)
    (hInitialCondition3 : GaussianRankReduction) (bound : SchemeHeightBoundReduction) (toChartAtlas : PairChartLocalRings)
    (wedge : WedgeSumCollapse) (forms2 : DetPairingExists) (points : SpecializationHomExists)
    (value : NonvanishingFormAtPoint) (computable_amplify_growth : GrowthAmplificationComputable) (intermediate_growth_bound : WeakExplicitBoundStatement)
    (combined_computable_growth_bound : StrongExplicitBoundStatement) (weak : EffectiveHeights.ComputableHeightAndCountBounds) (sharp_inequalities_and_all_degrees : EffectiveHeights.AbcCriteria) :
    ComputableSchemeHeightBounds := by
  obtain ⟨growthWitness, -, slotDegree⟩ := intermediate_growth_bound
  obtain ⟨equalityExponent, -, htu2⟩ := combined_computable_growth_bound
  have hw := growthWitness.jump2
  have hs := equalityExponent.jump2
  obtain ⟨hLevelLower2, hLevelUpper2⟩ := generator_and_comparison_bounds_jump generator comparison growthWitness
  obtain ⟨hEqLower2, hEqUpper2⟩ := generator_and_comparison_bounds_jump generator comparison equalityExponent
  have lw : Size2.BoxEstimates EffectiveHeights.weakAckermannJump := (slotDegree _ fun b => by
    simpa [EffectiveHeights.weakAckermannJump] using growthWitness.iterate_le_of_le_ninety_nine (i := 0) (by norm_num) b).height_bounds_of_growth_lift.1
  have gateValues : Size2.BoxEstimates EffectiveHeights.sharpHeightConstant := (htu2 _ fun b => by
    simpa [EffectiveHeights.sharpHeightConstant] using equalityExponent.iterate_le_of_le_ninety_nine (i := 0) (by norm_num) b).weak.height_bounds_of_growth_lift.1
  have f := hInitialCondition3 toChartAtlas wedge
  exact ⟨⟨computable_amplify_growth _ sharp_inequalities_and_all_degrees.1,
      (bound forms2 points value f _ _ (lift_jump_of_growth hs) gateValues hEqLower2 hEqUpper2).1 sharp_inequalities_and_all_degrees.2.1⟩,
    computable_amplify_growth _ weak.1,
    (bound forms2 points value f _ _ (lift_jump_of_growth hw) lw hLevelLower2 hLevelUpper2).2 weak.2.1⟩

theorem computable_model_form_bounds (model : ModelBombieriLangReduction)
    (trdeg : TrdegOverRational) (bridge : RationalDerivationBasis)
    (evaluation : PluriFormEvaluation) (logDerivPairing : PairLogFormCriterion) (computable_amplify_growth : GrowthAmplificationComputable)
    (intermediate_growth_bound : WeakExplicitBoundStatement) (weak : EffectiveHeights.ComputableHeightAndCountBounds) : EffectiveModelBombieriLang := by
  obtain ⟨growthWitness, -, slotDegree⟩ := intermediate_growth_bound
  have hw := growthWitness.jump2
  have height_bounds_of_growth_lift := (slotDegree _ fun b => by simpa using growthWitness.iterate_le_of_le_ninety_nine (i := 0) (by norm_num) b).height_bounds_of_growth_lift
  exact ⟨computable_amplify_growth _ weak.1, model trdeg bridge evaluation logDerivPairing _ _ (lift_jump_of_growth hw)
    height_bounds_of_growth_lift.1 height_bounds_of_growth_lift.2.2.2.2.2.2.2.1 height_bounds_of_growth_lift.2.2.1 weak.2.2.2.1⟩

theorem scheme_height_of_computable_bounds (sized : BoundedSchemeDataReduction) (input_bound_double_exp : ArithmeticDataExists)
    (rank : DifferentialRankEqDim) (spread2 : AffineChartLocalRings) (dense : ClosedPointSpecialization)
    (parameters : RegularParamsSpanDifferentials) (auxInput12 : SchemeHeightSpecialization)
    (h : ComputableSchemeHeightBounds) : SchemeTopFormHeightBound :=
  auxInput12 (sized input_bound_double_exp rank spread2 dense parameters) _ h.1.2

theorem model_forms_not_dense_of_bounds (auxInput12 : ConsequenceOfModelBombieriLang)
    (h : EffectiveModelBombieriLang) : ModelFormsNotDense :=
  auxInput12 _ h.2

end ArithmeticCore.V.SchemeSetting2
