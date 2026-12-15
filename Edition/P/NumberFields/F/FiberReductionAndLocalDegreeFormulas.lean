/- Reading edition
Bounds fiber reduction errors by section dimension differences, constructs coprime
evaluation basis changes, and expresses local filtration values as sums of adjusted
degrees.
-/

import P.NumberFields.J.JetExtensionArithmeticFramework
import P.NumberFields.A.ArithmeticSupportEstimateAssemblyPart3
import P.Auxiliary.S.SymmetricPowersAndProjectiveCharts
import P.Auxiliary.S.SymmetricPowerPolynomialAction
import P.Auxiliary.C.CoprimeShiftMatrixLeftInverse

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates AuxiliaryTheory.LocalModels
  ArithmeticCore.NumberFields.BoxEstimates

namespace FiberReductionEstimates
variable {A : LocalExpansionData}

private theorem rel_eval_row_le_dim_sub_dim {k : ℕ} (E : A.B.IntegralSupportData k) {π : A.pairConsistencyIndicator} {E' : LocalModels.Data2 (A.upper_companion π).M k}
    (h : E.IsReduction π E')
    (s q : A.CoordPolynomial) (e : ℕ) :
    ValuedLattice.rel ((E'.product_le_sections e).map (evalRow (π.upper_companion s, π.upper_companion q) e) : (A.upper_companion π).M.Sub Unit)
      (A.reduce2 π ((E.product_le_sections e).map (evalRow ((s : A.F), (q : A.F)) e))) ≤
          FiniteRankModel.size2 (E'.product_le_sections e) - FiniteRankModel.size2 (E.product_le_sections e) := by
  have low := A.B.red_sub2 π (evalRow (s, q) e) (E.product_le_sections e)
  rw [LocalModels.map_evalRow, toFieldMatrix, LocalModels.map_evalRow] at low
  refine (ValuedLattice.rel_anti_right _ low).trans ?_
  rw [← FiniteRankModel.rel_toReal, ← A.B.dim_red π (E.product_le_sections e),
    ← FiniteRankModel.rel_toReal_eq_dim_sub (GenericFiberDegreeEstimates.GenericFiberReductionDistanceBound.red_sections_le E h e)]
  exact ENNReal.toReal_mono (FiniteRankModel.rel_ne_top _ _) (MeasuredSystem.rel_map_le _ _ _ _)

private theorem adapted_of_reduction_adapted {k : ℕ} (E : A.B.IntegralSupportData k) {π : A.pairConsistencyIndicator} {E' : LocalModels.Data2 (A.upper_companion π).M k}
    (h : E.IsReduction π E')
    {s q : A.CoordPolynomial} (hs : E'.IsAdapted (π.upper_companion s, π.upper_companion q)) : E.IsAdapted ((s : A.F), (q : A.F)) := by
  refine ⟨fun h₀ => hs.1 ?_, fun v h₀ => hs.2 v ?_⟩
  · have h₁ : s = 0 := RingOfIntegers.coe_injective (by simpa using congrArg Prod.fst h₀)
    have h₂ : q = 0 := RingOfIntegers.coe_injective (by simpa using congrArg Prod.snd h₀)
    simp [h₁, h₂]
  have int : (E.mappedLift v 0 0 : A.CoordPolynomial) * s + (E.mappedLift v 0 1 : A.CoordPolynomial) * q = 0 := by
    apply RingOfIntegers.coe_injective
    simpa [LocalModels.Data2.ratio_scalar_descends, E.cast v, intMatrixCast] using h₀
  simpa [LocalModels.Data2.ratio_scalar_descends, h.1 v, intMatrixCast] using congrArg π.upper_companion int

private theorem dist_reduce_generic_fiber_sq_le {k : ℕ} (E : A.B.IntegralSupportData k) (π : A.pairConsistencyIndicator) (E' : LocalModels.Data2 (A.upper_companion π).M k)
    (s q : A.CoordPolynomial)
    (h : E.IsReduction π E') (hs' : E'.IsAdapted (π.upper_companion s, π.upper_companion q)) :
    dist (A.restrictValue π (E.eval2 ((s : A.F), (q : A.F)))) (E'.eval2 (π.upper_companion s, π.upper_companion q)) ^ 2 ≤
      4 * E.degree2 * ∑ j ∈ Finset.range (2 * E.degree2),
          (FiniteRankModel.size2 (E'.product_le_sections (j + 1)) - FiniteRankModel.size2 (E.product_le_sections (j + 1))) := by
  have hp := adapted_of_reduction_adapted E h hs'
  have hTotalRadiusEq : E'.degree2 = E.degree2 := by rw [LocalModels.Data2.degree2, h.2.2, LocalModels.Data2.degree2]
  have hx : GridBounded (E'.eval2 (π.upper_companion s, π.upper_companion q)) 1 E.degree2 :=
    grid_bounded_one_iff_integer_step.2 (hTotalRadiusEq ▸ E'.supportFiltration_eval_of_adapted hs' ▸ E'.supportFiltration_eval_boundedBy hs'.1)
  have hy : GridBounded (A.restrictValue π (E.eval2 ((s : A.F), (q : A.F)))) 1 E.degree2 :=
    grid_bounded_one_iff_integer_step.2 (LocalExpansionData.bounded_by_reduce π (E.supportFiltration_eval_of_adapted hp ▸ E.supportFiltration_eval_boundedBy hp.1))
  have mean : (E'.eval2 (π.upper_companion s, π.upper_companion q)).mean2 =
      (A.restrictValue π (E.eval2 ((s : A.F), (q : A.F)))).mean2 := by
    rw [LocalExpansionData.degree_reduce, ← E.supportFiltration_eval_of_adapted hp, ← E'.supportFiltration_eval_of_adapted hs', E.supportFiltration_degree_eq_sum hp.1, E'.supportFiltration_degree_eq_sum hs'.1]
    exact Finset.sum_congr rfl fun v _ => by rw [h.2.1 v]; exact LocalExpansionData.degree_reduce π (E.z v)
  have l1 : ∫ a, ValuedLattice.rel ((E'.eval2 (π.upper_companion s, π.upper_companion q)).step a)
      ((A.restrictValue π (E.eval2 ((s : A.F), (q : A.F)))).step a) ≤
      ∑ j ∈ Finset.range (2 * E.degree2), (FiniteRankModel.size2 (E'.product_le_sections (j + 1)) - FiniteRankModel.size2 (E.product_le_sections (j + 1))) := by
    rw [integral_eq_sum_ceil_grid one_pos (r := E.degree2) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => ValuedLattice.rel_eq_zero_of_le (by rw [hy.bounded2.low a (mul_one (E.degree2 : ℝ) ▸ ha)]; exact
                                                          le_top))
      (fun a ha => ValuedLattice.rel_eq_zero_of_le (by rw [hx.2.2 a (mul_one (E.degree2 : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [SupportReduction.sum_Ioc_eq_sum_fin _ fun a => ValuedLattice.rel ((E'.eval2 (π.upper_companion s, π.upper_companion q)).step a)
      ((A.restrictValue π (E.eval2 ((s : A.F), (q : A.F)))).step a)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [LocalExpansionData.step_reduce, SupportReduction.eval_step_eq_map_evalRow E.toData2 hp, ← hTotalRadiusEq,
        SupportReduction.eval_step_eq_map_evalRow E' hs']
    exact rel_eval_row_le_dim_sub_dim E h s q _
  have law := (Filtration2.dist_sq_and_norm_sq_sub_le hx.bounded2 hy.bounded2).1
  rw [Filtration2.integral_abs_sub_of_degree_eq mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.degree2.cast_nonneg (α := ℝ))]

private theorem adapted_smul_and_generic_fiber_eq {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {k : ℕ}
    (D : LocalModels.Data2 M k) (p : K × K) {c : K}
    (hc : c ≠ 0) (hp : D.IsAdapted p) : D.IsAdapted (c • p) ∧ D.eval2 (c • p) = D.eval2 p := by
  have off : D.IsAdapted (c • p) := by
    refine ⟨smul_ne_zero hc hp.1, fun v h' => hp.2 v ?_⟩
    simp only [LocalModels.Data2.ratio_scalar_descends, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h' ⊢
    have : c * (D.g v 0 0 * p.1 + D.g v 0 1 * p.2) = 0 := by rw [← h']; ring
    exact (mul_eq_zero.1 this).resolve_left hc
  refine ⟨off, ?_⟩
  rw [← D.supportFiltration_eval_of_adapted off, ← D.supportFiltration_eval_of_adapted hp]
  exact Filtration2.ext (funext fun a => (D.generatedFamily (D.stepIndex a)).adapted_smul_and_generic_fiber_eq p hc)

end FiberReductionEstimates
open FiberReductionEstimates

theorem fiber_reduction_estimates : FiberReductionEstimates := by
  intro A k R H N z C
  have rr : (C.E.degree2 : ℝ) = k * R := by exact_mod_cast TowerExcessBound.total_radius_eq_mul C
  refine ⟨TowerExcessBound.symmetricTowerExcess C.E, TowerExcessBound.torsionSum C.E,
    ⟨TowerExcessBound.symmetricTowerExcess_nonneg GenericFiberDegreeEstimates.section_dimension_defect_bound C.E,
        TowerExcessBound.sum_tower_excess_le_dim_mul GenericFiberDegreeEstimates.section_dimension_defect_bound C.E⟩,
    ⟨TowerExcessBound.residue_series_nonneg C.E, fun t => ?_⟩, fun P s Q σ hP hQ hσ unit => ?_⟩
  · refine (TowerExcessBound.weighted_residue_sum_le GenericFiberDegreeEstimates.section_degree_with_defects_bound C.E t).trans ?_
    have hz : ∀ v, C.E.z v = z v := C.component2
    simp only [hz, C.H_eq_map_weight, rr, boxErrorTerm]
    have tensor2 : (0 : ℝ) ≤ k * R := by positivity
    have L : 0 ≤ Real.log (2 * H * (k * R)) := by
      exact_mod_cast Real.log_natCast_nonneg (2 * H * (k * R))
    have : 90 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) ≤
        2000 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) L
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * (k * R))
    nlinarith
  obtain ⟨hex, inj⟩ := GenericFiberDegreeEstimates.reduction_exists_and_cast_injective A C P hP
  have hE := hex.choose_spec
  have hUpperQ : P.upper_companion (Q : A.CoordPolynomial) = (Q : algClosureZMod P.1) := by simp [Pair.upper_companion]
  have hc : (Q : algClosureZMod P.1) ≠ 0 := by
    have := (hQ.map (WittVector.constantCoeff (p := P.1))).ne_zero
    simpa using this
  have hUpperS : P.upper_companion s = (Q : algClosureZMod P.1) * σ.coeff 0 := by
    show WittVector.constantCoeff (P.2 s) = _
    rw [← hσ, map_mul, map_natCast]
    rfl
  have hQPowMul : (Q : algClosureZMod P.1) ^ ((P.1 : ℕ) - 2) * (Q : algClosureZMod P.1) = 1 := by
    have := Fact.mk P.1.2
    have hz : (Q : ZMod P.1) ≠ 0 := by
      intro h
      apply hc
      rw [← map_natCast (algebraMap (ZMod P.1) (algClosureZMod P.1)), h, map_zero]
    have two := P.1.2.two_le
    rw [← pow_succ, show (P.1 : ℕ) - 2 + 1 = (P.1 : ℕ) - 1 by omega,
      ← map_natCast (algebraMap (ZMod P.1) (algClosureZMod P.1)), ← map_pow, ZMod.pow_card_sub_one_eq_one hz,
          map_one]
  set s' : A.CoordPolynomial := ((Q ^ ((P.1 : ℕ) - 2) : ℕ) : A.CoordPolynomial) * s with hSEq2
  have hUpperSPrime : P.upper_companion s' = σ.coeff 0 := by
    rw [hSEq2, map_mul, map_natCast, hUpperS, Nat.cast_pow, ← mul_assoc, hQPowMul, one_mul]
  have hPairValid : hex.choose.IsAdapted (P.upper_companion s', 1) := by
    refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
    have hu := ((unit v).map (WittVector.constantCoeff (p := P.1))).ne_zero
    rw [map_sub, map_intCast] at hu
    change σ.coeff 0 - _ ≠ 0 at hu
    simpa [LocalModels.Data2.ratio_scalar_descends, hE.1 v, C.mappedLift v, ClassWordReduction.branchSpace, hUpperSPrime, sub_eq_add_neg] using hu
  have hPairSmul : (P.upper_companion s, P.upper_companion (Q : A.CoordPolynomial)) = (Q : algClosureZMod P.1) • (P.upper_companion s', (1 : algClosureZMod P.1)) := by
    rw [hUpperSPrime, hUpperS, hUpperQ]
    simp [Prod.smul_mk]
  obtain ⟨hEvalFst, hEvalSnd⟩ := adapted_smul_and_generic_fiber_eq hex.choose (P.upper_companion s', 1) hc hPairValid
  rw [← hPairSmul] at hEvalFst hEvalSnd
  have d := dist_reduce_generic_fiber_sq_le C.E P hex.choose s (Q : A.CoordPolynomial) hE hEvalFst
  have hres : wittResiduePoint σ = wittResiduePoint (P.2 s') := by
    simp only [wittResiduePoint]
    rw [← hUpperSPrime]
    rfl
  have hPairEval := GenericFiberDegreeEstimates.perfect_filtration_eq_reduced_fiber A C P hex.choose s' hE inj hPairValid
  rw [hres, hPairEval, ← hEvalSnd, TowerExcessBound.tower_excess_eq_sum C.E hex, ← rr]
  simpa [vectorJet] using d

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination

namespace AdaptedFiberIdentities
variable {A : LocalExpansionData} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F}

theorem linear_form_apply_pair (C : A.SaturatedFiltration k R H N z) (v : Fin k) (a b : A.F) : C.E.ratio_scalar_descends v (a, b) =
    a - (N v : A.F) * b := by
  simp [LocalModels.Data2.ratio_scalar_descends, C.E.cast v, C.mappedLift v, intMatrixCast, ClassWordReduction.branchSpace]
  ring

theorem agreeOff (C : A.SaturatedFiltration k R H N z) {s : A.CoordPolynomial} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q) :
    C.E.IsAdapted ((s : A.F), (Q : A.F)) := by
  refine ⟨fun h => (Nat.cast_ne_zero.2 hQ.ne') (congrArg Prod.snd h), fun v => ?_⟩
  rw [linear_form_apply_pair, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))

theorem adapted_neg_pair (C : A.SaturatedFiltration k R H N z) {a b : A.F} (hp : C.E.IsAdapted (a, b)) : C.E.IsAdapted (-a, -b) := by
  refine ⟨fun h => hp.1 ?_, fun v h => hp.2 v ?_⟩
  · simpa [Prod.ext_iff] using h
  · rw [linear_form_apply_pair] at h ⊢
    linear_combination -h

theorem total_radius_eq_mul2 (C : A.SaturatedFiltration k R H N z) : C.E.degree2 = k * R := by simp [LocalModels.Data2.degree2, C.range]

theorem cast_eval_row (s : A.CoordPolynomial) (Q e : ℕ) :
    toFieldMatrix (LocalModels.evalRow (s, (Q : A.CoordPolynomial)) e) = LocalModels.evalRow ((s : A.F), (Q : A.F)) e := by
  rw [toFieldMatrix, LocalModels.map_evalRow]
  simp

theorem cast_shift_matrix (s : A.CoordPolynomial) (Q e : ℕ) :
    toFieldMatrix (LocalModels.shiftMatrix (Q : A.CoordPolynomial) (-s) e) = LocalModels.shiftMatrix (Q : A.F) (-(s : A.F)) e := by
  rw [toFieldMatrix, LocalModels.map_shiftMatrix]
  simp

theorem fin (C : A.SaturatedFiltration k R H N z) {p : A.F × A.F} (hp : C.E.IsAdapted p) : A.isFiniteBasic (C.E.eval2 p) := by
  rw [← C.E.supportFiltration_eval_of_adapted hp]
  refine ⟨(C.E.generated_steps_finite_range.image (·.eval2 p)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩),
      fun a => ?_⟩
  rw [LocalModels.Data2.supportFiltration_eval_step, C.E.eval_generatedFamily_eq_diagonal _ hp.1]
  exact SubmoduleModel.Generated.map _ (C.E.word_saturatedFamily_and_sections (fun v => (C.E.fin v).2) _ _).1

theorem isIntegerStep_even_smul (C : A.SaturatedFiltration k R H N z) {p : A.F × A.F} (hp : C.E.IsAdapted p) :
    LocalModels.IsIntegerStep (C.E.eval2 p) (k * R) := by
  rw [← C.E.supportFiltration_eval_of_adapted hp, ← total_radius_eq_mul2 C]
  exact C.E.supportFiltration_eval_boundedBy hp.1

theorem mean2 (C : A.SaturatedFiltration k R H N z) {p : A.F × A.F} (hp : C.E.IsAdapted p) : (C.E.eval2 p).mean2 = ∑ v,
    (z v).mean2 := by
  rw [← C.E.supportFiltration_eval_of_adapted hp, C.E.supportFiltration_degree_eq_sum hp.1]
  simp [C.component2]

theorem int_kernel_eq_inf_ker_of_smul (C : A.SaturatedFiltration k R H N z) {s : A.CoordPolynomial} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q)
    (j : ℕ) :
    C.E.product_le_sections (j + 1) ⊓ SubmoduleModel.Sub.comap2 (toFieldMatrix (LocalModels.evalRow (s, (Q : A.CoordPolynomial)) (j + 1))) (⊥ : A.M.Sub Unit) =
      (C.E.product_le_sections j).map (toFieldMatrix (LocalModels.shiftMatrix (Q : A.CoordPolynomial) (-s) j)) := by
  have hp := agreeOff C hs hQ
  rw [cast_eval_row, cast_shift_matrix, LocalModels.comap_evalRow_bot_eq_map_shiftMatrix hp.1, ← C.E.sections_comap_linear (adapted_neg_pair C hp) j,
      SubmoduleModel.Sub.map_comap_eq2,
    inf_comm]

theorem int_image_eq_map_of_smul (C : A.SaturatedFiltration k R H N z) {s : A.CoordPolynomial} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q)
    (j : ℕ) :
    (C.E.product_le_sections (j + 1)).map (toFieldMatrix (LocalModels.evalRow (s, (Q : A.CoordPolynomial)) (j + 1))) =
      (vectorJet C s Q).step ((k * R : ℕ) - (j : ℝ)) := by
  have hp := agreeOff C hs hQ
  have idx : C.E.stepIndex ((k * R : ℕ) - (j : ℝ)) = j + 1 := by
    rw [LocalModels.Data2.stepIndex, total_radius_eq_mul2, show ((k * R : ℕ) - j : ℝ) = ((k * R - j : ℤ) : ℝ) by push_cast; ring,
      Int.ceil_intCast]
    omega
  rw [vectorJet, C.E.eval_step_eq_map hp, cast_eval_row]
  exact congrArg (fun e => (C.E.product_le_sections e).map (LocalModels.evalRow ((s : A.F), (Q : A.F)) e)) idx.symm

private theorem sum_range_sum_range_eq_weighted_sum (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n + 1 - 1 - n : ℝ) = 0 by ring, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem sum_dim_sub_weighted_dim_eq_norm_sq_sub (C : A.SaturatedFiltration k R H N z) {p : A.F × A.F} (hp : C.E.IsAdapted p) :
    ∑ j ∈ Finset.range (2 * (k * R)), (FiniteRankModel.size2 (C.E.product_le_sections j) - j * FiniteRankModel.size2
        ((C.E.eval2 p).step ((k * R : ℕ) - (j : ℝ)))) =
      norm2 (C.E.eval2 p) ^ 2 - (k * R : ℝ) ^ 2 := by
  simp only [C.E.dim_product_eq_sum_steps hp.1, C.E.supportFiltration_eval_of_adapted hp, total_radius_eq_mul2 C]
  rw [(isIntegerStep_even_smul C hp).norm_sq_eq_weighted_step_sum, A.mass2, mul_one, Finset.sum_sub_distrib, sum_range_sum_range_eq_weighted_sum,
      ← Finset.sum_sub_distrib]
  push_cast
  rw [add_sub_cancel_left]
  exact Finset.sum_congr rfl fun i _ => by ring

end AdaptedFiberIdentities

theorem adapted_fiber_identities : AdaptedFiberIdentities := fun _ _ _ _ _ _ C _ _ hs hQ =>
  have hp := AdaptedFiberIdentities.agreeOff C hs hQ
  ⟨AdaptedFiberIdentities.fin C hp, AdaptedFiberIdentities.isIntegerStep_even_smul C hp, AdaptedFiberIdentities.mean2 C hp,
    fun j => ⟨AdaptedFiberIdentities.int_kernel_eq_inf_ker_of_smul C hs hQ j, AdaptedFiberIdentities.int_image_eq_map_of_smul C hs hQ j⟩, AdaptedFiberIdentities.sum_dim_sub_weighted_dim_eq_norm_sq_sub C hp⟩

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

section

open Polynomial Matrix

namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

open AuxiliaryTheory.LocalModels

private theorem sym_pow_mul_shift_matrix {R : Type} [CommRing R] (g : Matrix (Fin 2) (Fin 2) R)
    (α β : R) (e : ℕ) :
    symPowMatrix g (e + 1) * shiftMatrix α β e =
      shiftMatrix (α * g 0 0 + β * g 1 0) (α * g 0 1 + β * g 1 1) e * symPowMatrix g e := by
  have hl : C (α * g 0 0 + β * g 1 0) * X + C (α * g 0 1 + β * g 1 1) =
      C α * linearForm g 0 + C β * linearForm g 1 := by
    simp only [linearForm, map_add, map_mul]
    ring
  ext i j
  have hc : (multMatrix (C α * linearForm g 0 + C β * linearForm g 1) e (e + 1) * symPowMatrix g e) i j =
      (multMatrix (C α * linearForm g 0 + C β * linearForm g 1) e (e + 1) *ᵥ
        PolynomialAction2.conjugationEndomorphism e (linearForm g 0 ^ (j : ℕ) * linearForm g 1 ^ (e - 1 - j))) i := rfl
  have h₁ : e + 1 - 1 - (j + 1) = e - 1 - j := by omega
  have h₂ : e + 1 - 1 - j = e - 1 - j + 1 := by omega
  rw [shiftMatrix_eq_multMatrix (α * g 0 0 + β * g 1 0), hl, hc,
    PolynomialAction2.multMatrix_mulVec_coeffVector _ (PolynomialAction2.degree_linearForm_pow_mul_pow_lt g j), mul_shiftMatrix_apply]
  simp only [symPowMatrix, PolynomialAction2.conjugationEndomorphism, Fin.val_succ, Fin.val_castSucc, h₁, h₂,
      ← coeff_mul_C, ← coeff_add]
  exact congrArg (coeff · i) (by ring)

theorem exists_coprime_eval_basis_change : EvalShiftChangeOfBasis := by
  intro R _ s Q hExists
  obtain ⟨u, v, huv⟩ := hExists
  refine ⟨fun e => symPowMatrix !![v, s; -u, Q] e, fun e => symPowMatrix !![Q, -s; u, v] e, fun e =>
      ⟨?_, ?_, ?_⟩⟩
  · have hg : !![v, s; -u, Q] * !![Q, -s; u, v] = (1 : Matrix (Fin 2) (Fin 2) R) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> first | ring1 | linear_combination huv
    rw [← symPowMatrix_mul, hg, symPowMatrix_one]
  · rw [evalRow_mul_symPowMatrix]
    simp
  · rw [sym_pow_mul_shift_matrix]
    have h₀ : Q * !![v, s; -u, Q] 0 0 + -s * !![v, s; -u, Q] 1 0 = 1 := by
      simp
      linear_combination huv
    have h₁ : Q * !![v, s; -u, Q] 0 1 + -s * !![v, s; -u, Q] 1 1 = 0 := by
      simp
      ring
    rw [h₀, h₁]

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory MetricCone ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace LocalValueDegreeSum

theorem localHeight_bot (A : LocalExpansionData) (q : Nat.Primes) (n : A.X q) : A.B.localHeight q (⊥ : A.M.Sub Unit) n = 0 := by
  rw [ArithmeticModel2.localHeight, A.B.embeddingEq, (A.bracket2 q).lift_bot, Closed2.heightAt_bot n.pt.2]

theorem localHeight_top_of_volume_zero (A : LocalExpansionData) (q : Nat.Primes) {n : A.X q} (hn : (A.bracket2 q).volume3 n = 0) :
    A.B.localHeight q (⊤ : A.M.Sub Unit) n = 0 := by
  have top := Closed2.heightAt_origin_pow (ι := Unit) n.pt.2
  rw [Closed2.pow_unit] at top
  rw [ArithmeticModel2.localHeight, A.B.embeddingEq, (A.bracket2 q).lift_top2, top]
  exact mul_eq_zero_of_right _ hn

theorem adjusted_degree_bot (A : LocalExpansionData) (q : Nat.Primes) (n : A.X q) :
    degreeWithLocalHeight A q n (⊥ : A.M.Sub Unit) = 0 := by
  rw [degreeWithLocalHeight, localHeight_bot A q n, mul_zero, add_zero]
  exact A.deg_bot

theorem adjusted_degree_top_of_volume_zero (A : LocalExpansionData) (q : Nat.Primes) {n : A.X q} (hn : (A.bracket2 q).volume3 n = 0) :
    degreeWithLocalHeight A q n (⊤ : A.M.Sub Unit) = 0 := by
  rw [degreeWithLocalHeight, localHeight_top_of_volume_zero A q hn, mul_zero, add_zero]
  exact A.deg_top

theorem local_value_eq_neg_integral_degree (A : LocalExpansionData) (q : Nat.Primes) {n : A.X q} {y : A.M.F}
    (hn : (A.bracket2 q).volume3 n = 0)
    (hy : A.isFiniteBasic y) : A.localFiltrationValue q n y = -∫ a, degreeWithLocalHeight A q n (y.step a) := by
  have hb : Integrable fun a => Real.log q * A.B.localHeight q (y.step a) n :=
    (Filtration2.integrable_step_of_finite_range hy.1 (fun S => A.B.localHeight q S n) (localHeight_bot A q n)
        (localHeight_top_of_volume_zero A q hn)).const_mul _
  have hBEqIntegral : (A.bracket2 q).b y n = ∫ a, A.B.localHeight q (y.step a) n := by
    simp only [(A.bracket2 q).busemann_eq_integral y hy.1 n hn, ArithmeticModel2.localHeight, A.B.embeddingEq]
  have hd : Integrable fun a => A.dg.deg (y.step a) := A.integrable_deg_step hy
  simp only [LocalExpansionData.localFiltrationValue, LocalExpansionData.D, degreeWithLocalHeight, hBEqIntegral]
  rw [integral_add hd hb, integral_const_mul]
  simp only [LocalExpansionData.indexWeight]
  ring

theorem sum_Ioc_eq_sum_range_reverse (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f ((R : ℝ) - j) := by
  refine Finset.sum_nbij' (fun i => ((R : ℤ) - i).toNat) (fun j => (R : ℤ) - j) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Ioc, Finset.mem_range] at *
    omega
  · intro j hj
    simp only [Finset.mem_Ioc, Finset.mem_range] at *
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    omega
  · intro j _
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    have h : (((R : ℤ) - i).toNat : ℝ) = (R : ℝ) - i := by
      have e : ((((R : ℤ) - i).toNat : ℤ) : ℝ) = (((R : ℤ) - i : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg (by omega)]
      push_cast at e
      exact e
    rw [h, sub_sub_cancel]

end LocalValueDegreeSum

open LocalValueDegreeSum in
theorem local_value_eq_neg_sum_degree : LocalValueDegreeSum := by
  intro A q n y R hn hy hR
  rw [local_value_eq_neg_integral_degree A q hn hy,
    hR.integral_eq_sum (degreeWithLocalHeight A q n) (adjusted_degree_bot A q n) (adjusted_degree_top_of_volume_zero A q hn),
    sum_Ioc_eq_sum_range_reverse R fun a => degreeWithLocalHeight A q n (y.step a)]

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end
