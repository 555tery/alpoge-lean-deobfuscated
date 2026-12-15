/- Reading edition
Defines the base growth function (b+2)^(b+2), proves it computable and growth-like,
compares iterated jump operators with Ackermann iterates, and assembles all quantitative
inputs into a single statement.
-/

module
public import P.Arithmetic.E.EffectivePolynomialAlgebraFramework
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

namespace ArithmeticCore.Specialization12
open ArithmeticCore.V.Vojta

def baseGrowth2 : ℕ → ℕ := fun b => (b + 2) ^ (b + 2)

theorem baseGrowth_isGrowthFunction : Good baseGrowth2 :=
  ⟨fun a b h => (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)),
    fun _ => le_rfl⟩

theorem computable_baseGrowth : Computable baseGrowth2 := by
  have hPowBound8 : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hAdd2 : Primrec fun b : ℕ => b + 2 := Primrec.nat_add.comp Primrec.id (Primrec.const 2)
  exact (hPowBound8.comp hAdd2 hAdd2).to_comp

theorem computable_sixfoldJumpGrowth (h : GrowthAmplificationComputable) : Computable sixfoldJumpGrowth := by
  have hi : ∀ i, Computable (jump2^[i] baseGrowth2) := fun i => by
    induction i with
    | zero => exact computable_baseGrowth
    | succ i ih => rw [Function.iterate_succ_apply']; exact h _ ih
  exact hi 6

theorem sixfoldJumpGrowth_unfold : sixfoldJumpGrowth = jump2 (jump2 (jump2^[4] baseGrowth2)) := by
  change jump2^[4 + 1 + 1] baseGrowth2 = _
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply']

theorem iterate_ack_le_ack_succ (m n b : ℕ) : (ack m)^[n] b ≤ ack (m + 1) (n + b) := by
  induction n with
  | zero => simpa using (lt_ack_right _ _).le
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.add_right_comm, ack_succ_succ]
    exact ack_mono_right m ih

theorem eight_mul_two_pow_le_ack_add_three {m : ℕ} (hm : 3 ≤ m) (x : ℕ) : 8 * 2 ^ x ≤ ack m x + 3 := by
  have h := ack_mono_left x hm
  have h₀ : 0 < 2 ^ x := Nat.two_pow_pos x
  simp only [ack_three, pow_add] at h
  omega

theorem amplify_growth_le_ack_succ_iterate {G : ℕ → ℕ} {m : ℕ} (hm : 4 ≤ m) (hG : ∀ b, G b ≤ (ack m)^[5] b) (b : ℕ) :
    jump2 G b ≤ (ack (m + 1))^[5] b := by
  have iter : ∀ n, G^[n] b ≤ ack (m + 1) (5 * n + b) := fun n => by
    refine le_trans (((ack_mono_right m).iterate 5).le_iterate_of_le hG n b) ?_
    rw [← Function.iterate_mul]
    exact iterate_ack_le_ack_succ m _ b
  have mono := ack_mono_right (m + 1)
  have h₁ : b + 6 ≤ ack (m + 1) b := by have := add_add_one_le_ack (m + 1) b; omega
  have h₂ : 5 * 99 + b ≤ ack (m + 1) (ack (m + 1) b) := by
    have h₃ := eight_mul_two_pow_le_ack_add_three (m := m + 1) (by omega) (b + 6)
    have h₄ : b < 2 ^ b := Nat.lt_two_pow_self
    have h₅ := mono h₁
    rw [pow_add] at h₃
    omega
  have h₆ := (iter 99).trans (mono h₂)
  have h₇ : b ≤ ack (m + 1) (ack (m + 1) (ack (m + 1) b)) :=
    le_trans (by omega) (lt_ack_right (m + 1) (ack (m + 1) (ack (m + 1) b))).le
  refine (iter _).trans (mono ?_)
  change _ ≤ ack (m + 1) (ack (m + 1) (ack (m + 1) (ack (m + 1) b)))
  generalize ack (m + 1) (ack (m + 1) (ack (m + 1) b)) = M at h₆ h₇ ⊢
  have h₈ := eight_mul_two_pow_le_ack_add_three (m := m + 1) (by omega) M
  have h₉ : M < 2 ^ M := Nat.lt_two_pow_self
  omega

theorem iterate_amplify_le_ack_iterate {G : ℕ → ℕ} (hG : ∀ b, G b ≤ (ack 4)^[5] b) (i b : ℕ) : jump2^[i] G b ≤ (ack (4 + i))^[5] b := by
  induction i generalizing b with
  | zero => exact hG b
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact amplify_growth_le_ack_succ_iterate (by omega) ih b

theorem ack_three_add_three (n : ℕ) : ack 3 n + 3 = 2 ^ (n + 3) := by
  have h : 2 ^ 3 ≤ 2 ^ (n + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [ack_three]
  norm_num at h
  omega

theorem baseGrowth_le_ack_four_iterate (b : ℕ) : baseGrowth2 b ≤ (ack 4)^[5] b := by
  have hx : b + 2 < 2 ^ (b + 2) := Nat.lt_two_pow_self
  have h₁ : baseGrowth2 b ≤ 2 ^ 2 ^ (2 * b + 4) :=
    calc (b + 2) ^ (b + 2) ≤ (2 ^ (b + 2)) ^ (b + 2) := Nat.pow_le_pow_left hx.le _
      _ = 2 ^ ((b + 2) * (b + 2)) := by rw [← pow_mul]
      _ ≤ 2 ^ 2 ^ (2 * b + 4) := Nat.pow_le_pow_right (by norm_num) <|
        calc (b + 2) * (b + 2) ≤ 2 ^ (b + 2) * 2 ^ (b + 2) := Nat.mul_le_mul hx.le hx.le
          _ = 2 ^ (2 * b + 4) := by rw [← pow_add]; ring_nf
  have h₂ : 2 ^ 2 ^ (2 * b + 4) = ack 3 (ack 3 (2 * b + 1)) + 3 := by
    rw [ack_three_add_three, ack_three_add_three]
  have h₃ : ack 3 (ack 3 (2 * b + 1)) ≤ ack 4 (2 * b + 3) := by
    have h := iterate_ack_le_ack_succ 3 2 (2 * b + 1)
    rw [show 2 + (2 * b + 1) = 2 * b + 3 by ring] at h
    exact h
  have h₄ : ack 4 (2 * b + 3) + 3 ≤ ack 4 (2 * b + 4) := by
    have h : ack 4 (2 * b + 4) = ack 3 (ack 4 (2 * b + 3)) := ack_succ_succ 3 (2 * b + 3)
    have h' := add_add_one_le_ack 3 (ack 4 (2 * b + 3))
    omega
  have h₅ : 2 * b + 4 ≤ ack 4 b := by
    have h := ack_three_add_three b
    have h' : ack 3 b ≤ ack 4 b := ack_mono_left b (by norm_num)
    have hb : b < 2 ^ b := Nat.lt_two_pow_self
    have e : 2 ^ (b + 3) = 2 ^ b * 8 := by rw [pow_add]; norm_num
    omega
  have h₆ : ack 4 (ack 4 b) ≤ (ack 4)^[5] b :=
    calc ack 4 (ack 4 b) = (ack 4)^[2] b := rfl
      _ ≤ (ack 4)^[2] ((ack 4)^[3] b) :=
        (ack_mono_right 4).iterate 2 (Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 4 x).le) 3 b)
      _ = (ack 4)^[5] b := by rw [← Function.iterate_add_apply]
  have h₇ := ack_mono_right 4 h₅
  omega

theorem sixfoldJumpGrowth_le_ack_eleven (g : ℕ) : sixfoldJumpGrowth g ≤ ack 11 (g + 5) := by
  rw [Nat.add_comm]
  exact (iterate_amplify_le_ack_iterate baseGrowth_le_ack_four_iterate 6 g).trans (iterate_ack_le_ack_succ 10 5 g)

theorem quantitative_inputs_of_bounds (degree_preserving_coordinate_change : DegreePreservingCoordinateChange) (bounded_division_first_variable : BoundedFirstVariableDivision) (exists_diagonalizing_multiplier : DiagonalReductionStatement)
    (syzygy_step_of_division : SyzygyStepAssembly) (syzygy_bound_of_step_all_fields : SyzygyAllDimsFromStep) (degree_bound_of_growth : LiftDominatesImportedBound)
    (field_kernel_bound_of_lift : FieldSyzygyFromImportedBound) (integral_solution_bound_of_lift : TorsionFromFieldSyzygy) (universal_of_field_and_torsion : UniversalFromFieldAndTorsion)
    (rational_solution_of_syzygy : RationalSolutionFromSyzygy) (effective_nullstellensatz_of_lift : NullstellensatzFromSolution) (saturation_membership_of_recursive_bound : SaturationMembershipOfRecursiveBound) (augmented_bound_of_lift : IdealSyzygyFromUniversal)
    (regularity_of_lift : RegularityOfLift) (colon_ideal_bound_of_lift : NonzerodivisorFromSyzygy) (imported_charts_of_lift : ImportedChartsOfLift)
    (imported_model_of_size_estimates : ImportedModelOfSizeEstimates) (bounded_relations_of_model : BoundedRelationsOfModel) (relation_matrix_of_size_estimates : RelationMatrixOfSizeEstimates)
    (bounded_representation_of_relations : EquivariantFiltrationOfMatrixBounds) (flatness_by_descent_holds : LocalizedRelationsOfMatrixBounds) (smoothness_of_bounded_relations : SmoothnessOfBoundedRelations)
    (irreducibility_transfer_of_lift : IrreducibilityTransferOfLift) (prime_fiber_transfer_of_model : PrimeFiberTransferOfModel) (trace_pderiv_criterion_holds : RadicalTraceCriterion)
    (radical_multiplier_enlargement : RadicalMultiplierEnlargement) (bounded_module_chain_stabilizes : BoundedModuleChainStabilization) (multiplier_bounds_of_trace_criterion : MultiplierBoundsOfTraceCriterion)
    (integral_closure_of_multiplier_bounds : IntegralClosureOfMultiplierBounds) (relative_normalization_of_size_estimates : RelativeNormalizationOfSizeEstimates) (primitive_element_of_size_estimates : PrimitiveElementOfSizeEstimates)
    (polynomial_bound_of_lift2 : PolynomialBoundOfLift) (size : ∀ G G', IteratedLift 3 G G' → Size2.BoxEstimates G')
    (effective_noether_normalization : Size2.NormalizationOfRelativeRelation) (growth_amplification_computable : GrowthAmplificationComputable) : QuantitativeInputs := by
  have hBaseCase4 : SyzygyBoundAllDims := syzygy_bound_of_step_all_fields (syzygy_step_of_division degree_preserving_coordinate_change bounded_division_first_variable exists_diagonalizing_multiplier)
  have h₀ : Good baseGrowth2 := baseGrowth_isGrowthFunction
  have key : ∀ S, Good S → HoldsAbove S TranscendenceBasisAlgSize → HoldsAbove S RecursiveDegreeBound → HoldsAbove S BoundedRelativeNormalization →
      HoldsAbove (jump2 (jump2 S)) fun G => TranscendenceBasisAlgSize G ∧ PolynomialBoundProperties2 G ∧ GeometricBoundProperties G := by
    intro S hS sizes degrees hJumpBounds
    have step : ∀ {Q : (ℕ → ℕ) → Prop} (i : ℕ), (∀ G', Lift (S^[99 ^ i]) G' → Q G') →
        HoldsAbove (S^[99 ^ (i + 1)]) Q := fun i h G' hG' => h G' (hS.lift_of_iterate_bound i hG')
    have mkLabeled : ∀ {A : (ℕ → ℕ) → Prop} {j : ℕ} (i : ℕ), HoldsAbove (S^[99 ^ j]) A → j ≤ i → A (S^[99 ^ i]) :=
      fun i h hji => h _ fun b => hS.projective_bound_le_discr_factor hji b
    have up : ∀ {A : (ℕ → ℕ) → Prop} {j : ℕ} (i : ℕ), HoldsAbove (S^[99 ^ j]) A → j ≤ i → HoldsAbove (S^[99 ^ i]) A :=
      fun i h hji G hG => h G fun b => (hS.projective_bound_le_discr_factor hji b).trans (hG b)
    have hSizes : HoldsAbove (S^[99 ^ 0]) TranscendenceBasisAlgSize := fun G hG => sizes G fun b => by simpa using hG b
    have hDegrees : HoldsAbove (S^[99 ^ 0]) RecursiveDegreeBound := fun G hG => degrees G fun b => by simpa using hG b
    have hInitialBounds : HoldsAbove (S^[99 ^ 0]) BoundedRelativeNormalization := fun G hG =>
      hJumpBounds G fun b => by simpa using hG b
    have hFields : HoldsAbove (S^[99 ^ 1]) fun G => IntegralSyzygyStatement G fun Λ _ => IsField Λ :=
      step 0 fun G' h => field_kernel_bound_of_lift hBaseCase4 _ G' h (mkLabeled 0 hDegrees le_rfl)
    have solve : HoldsAbove (S^[99 ^ 1]) RationalToIntegralSolution :=
      step 0 fun G' h => rational_solution_of_syzygy hBaseCase4 _ G' h (mkLabeled 0 hDegrees le_rfl)
    have saturation : HoldsAbove (S^[99 ^ 1]) BoundedSaturationMembership :=
      step 0 fun G' h => saturation_membership_of_recursive_bound hBaseCase4 _ G' h (mkLabeled 0 hDegrees le_rfl)
    have hDegreeStep : HoldsAbove (S^[99 ^ 1]) BoundedNonzerodivisorCombination :=
      step 0 fun G' h => colon_ideal_bound_of_lift hBaseCase4 _ G' h (mkLabeled 0 hDegrees le_rfl)
    have hFirstBounds : HoldsAbove (S^[99 ^ 1]) BoundedPrimitiveElement3 := step 0 fun G' h =>
      primitive_element_of_size_estimates _ G' h (mkLabeled 0 hSizes le_rfl).1.2.1 (mkLabeled 0 hSizes le_rfl).1.2.2.2.1
    have hFirstStep5 : HoldsAbove (S^[99 ^ 1]) PolynomialBoundOfEvaluationSize := step 0 fun G' h => polynomial_bound_of_lift2 _ G' h
    have conclusion_of_existence_witness : HoldsAbove (S^[99 ^ 2]) BoundedImportedModel := step 1 fun G' h =>
      imported_model_of_size_estimates _ G' h (mkLabeled 1 hSizes (by norm_num)) (mkLabeled 1 hInitialBounds (by norm_num))
        (mkLabeled 1 hFirstBounds le_rfl) (mkLabeled 1 hFirstStep5 le_rfl)
    have includePointVariables : HoldsAbove (S^[99 ^ 1]) BoundedRelationMatrix :=
      step 0 fun G' h => relation_matrix_of_size_estimates _ G' h (mkLabeled 0 hSizes le_rfl)
    have isTorsionFree_closure : HoldsAbove (S^[99 ^ 2]) TorsionClearingStatement :=
      step 1 fun G' h => integral_solution_bound_of_lift _ G' h (mkLabeled 1 hFields le_rfl)
    have hSolutions : HoldsAbove (S^[99 ^ 2]) FactorialIdealMembership := step 1 fun G' h => effective_nullstellensatz_of_lift _ G' h (mkLabeled 1 solve le_rfl)
    have syzygies : HoldsAbove (S^[99 ^ 3]) UniversalSyzygyStatement :=
      step 2 fun G' h => universal_of_field_and_torsion _ G' h (mkLabeled 2 hFields (by norm_num)) (mkLabeled 2 isTorsionFree_closure le_rfl)
    have hSolutionStep : HoldsAbove (S^[99 ^ 3]) IrreducibilityUnderSpecialization :=
      step 2 fun G' h => irreducibility_transfer_of_lift _ G' h (mkLabeled 2 hSolutions le_rfl)
    have hSyzygyStep : HoldsAbove (S^[99 ^ 4]) SyzygyModuloIdealStatement :=
      step 3 fun G' h => augmented_bound_of_lift _ G' h (mkLabeled 3 syzygies le_rfl)
    have regular : HoldsAbove (S^[99 ^ 5]) Regular2 :=
      step 4 fun G' h => regularity_of_lift _ G' h (mkLabeled 4 hSyzygyStep le_rfl) (mkLabeled 4 solve (by norm_num))
    have toImportedCharts : HoldsAbove (S^[99 ^ 5]) importedCharts := step 4 fun G' h => imported_charts_of_lift _ G' h (mkLabeled 4 hSyzygyStep le_rfl)
    have linear : HoldsAbove (S^[99 ^ 5]) PolynomialBoundProperties2 := fun G hG =>
      ⟨up 5 syzygies (by norm_num) G hG, up 5 isTorsionFree_closure (by norm_num) G hG, up 5 solve (by norm_num) G hG,
        up 5 hSolutions (by norm_num) G hG, up 5 saturation (by norm_num) G hG, up 5 hSyzygyStep (by norm_num) G hG,
        regular G hG, up 5 hDegreeStep (by norm_num) G hG, toImportedCharts G hG⟩
    have relations : HoldsAbove (S^[99 ^ 6]) BoundedDifferenceChartEquations :=
      step 5 fun G' h => bounded_relations_of_model _ G' h (mkLabeled 5 linear le_rfl) (mkLabeled 5 conclusion_of_existence_witness (by norm_num))
    have final_consequence : HoldsAbove (S^[99 ^ 7]) EquivariantFiltrationPair := step 6 fun G' h =>
      bounded_representation_of_relations _ G' h (mkLabeled 6 linear (by norm_num)) (mkLabeled 6 relations le_rfl) (mkLabeled 6 includePointVariables (by norm_num))
    have kernel : HoldsAbove (S^[99 ^ 7]) BoundedLocalizedRelationGenerators := step 6 fun G' h =>
      flatness_by_descent_holds _ G' h (mkLabeled 6 linear (by norm_num)) (mkLabeled 6 relations le_rfl) (mkLabeled 6 includePointVariables (by norm_num))
    have hSeventhStep : HoldsAbove (S^[99 ^ 7]) SmoothnessAfterInverting := step 6 fun G' h =>
      smoothness_of_bounded_relations _ G' h (mkLabeled 6 linear (by norm_num)) (mkLabeled 6 relations le_rfl)
    have hFinalBounds : HoldsAbove (S^[99 ^ 8]) PrimeFiberAndRegularityTransfer := step 7 fun G' h =>
      prime_fiber_transfer_of_model _ G' h (mkLabeled 7 hSizes (by norm_num)) (mkLabeled 7 linear (by norm_num))
        (mkLabeled 7 conclusion_of_existence_witness (by norm_num)) (mkLabeled 7 relations (by norm_num)) (mkLabeled 7 final_consequence le_rfl)
        (mkLabeled 7 hSolutionStep (by norm_num))
    have hFinalStep3 : HoldsAbove (S^[99 ^ 8]) BoundedRadicalMultiplierGenerators := step 7 fun G' h =>
      multiplier_bounds_of_trace_criterion trace_pderiv_criterion_holds _ G' h (mkLabeled 7 hSizes (by norm_num)) (mkLabeled 7 kernel le_rfl)
    have below : ∀ {A : (ℕ → ℕ) → Prop} {j : ℕ}, HoldsAbove (S^[99 ^ j]) A → j ≤ 99 → A (jump2 S) :=
      fun h hj => h _ fun b => hS.iterate_le_of_le_ninety_nine hj b
    have closure : HoldsAbove (jump2 (jump2 S)) BoundedIntegralClosureGenerators := fun G hG =>
      integral_closure_of_multiplier_bounds radical_multiplier_enlargement bounded_module_chain_stabilizes (jump2 S) G ⟨hS.jump2, hG⟩ (below hSizes (by norm_num))
        (below conclusion_of_existence_witness (by norm_num)) (below hFinalStep3 (by norm_num))
    have top : ∀ {A : (ℕ → ℕ) → Prop} {j : ℕ}, HoldsAbove (S^[99 ^ j]) A → j ≤ 99 → HoldsAbove (jump2 (jump2 S)) A :=
      fun h hj G hG => h G fun b => ((hS.iterate_le_of_le_ninety_nine hj b).trans (hS.jump2.le_jump b)).trans (hG b)
    exact fun G hG => ⟨top hSizes (by norm_num) G hG, top linear (by norm_num) G hG,
      ⟨top relations (by norm_num) G hG, top final_consequence (by norm_num) G hG, top kernel (by norm_num) G hG,
        top hSeventhStep (by norm_num) G hG, top hFinalBounds (by norm_num) G hG, closure G hG⟩⟩
  have hJumpSize := size baseGrowth2 (jump2^[3] baseGrowth2) ⟨h₀, fun _ => le_rfl⟩
  have sizes : HoldsAbove (jump2^[4] baseGrowth2) TranscendenceBasisAlgSize := fun G hG => by
    refine ⟨size baseGrowth2 G ⟨h₀, fun b => (h₀.jump_iterate_mono 3 1 b).trans (hG b)⟩,
      effective_noether_normalization (jump2^[3] baseGrowth2) G ⟨h₀.jump_iterate_step_bounded 3, fun b => ?_⟩ hJumpSize.1 hJumpSize.2.2.2.1⟩
    rw [Function.iterate_one, ← Function.iterate_succ_apply' jump2 3 baseGrowth2]
    exact hG b
  have degrees : HoldsAbove (jump2^[4] baseGrowth2) RecursiveDegreeBound := fun G hG =>
    degree_bound_of_growth (jump2^[3] baseGrowth2) G ⟨h₀.jump_iterate_step_bounded 3, fun b => by
      rw [Function.iterate_one, ← Function.iterate_succ_apply' jump2 3 baseGrowth2]
      exact hG b⟩
  have hJumpBounds : HoldsAbove (jump2^[4] baseGrowth2) BoundedRelativeNormalization := fun G hG =>
    relative_normalization_of_size_estimates (jump2^[3] baseGrowth2) G ⟨h₀.jump_iterate_step_bounded 3, fun b => by
      rw [Function.iterate_one, ← Function.iterate_succ_apply' jump2 3 baseGrowth2]
      exact hG b⟩ hJumpSize.1 hJumpSize.2.2.2.1
  refine ⟨hBaseCase4, ?_, computable_sixfoldJumpGrowth growth_amplification_computable, sixfoldJumpGrowth_le_ack_eleven, ?_⟩ <;> rw [sixfoldJumpGrowth_unfold]
  · exact (h₀.jump_iterate_step_bounded 4).jump2.jump2
  · exact key _ (h₀.jump_iterate_step_bounded 4) sizes degrees hJumpBounds

end ArithmeticCore.Specialization12
