/- Reading edition
Computes the degree of the jet filtration submodule, assembles a generic fiber bound, and
compares reduced fibers with perfect field filtrations at suitable residue points.
-/

import P.NumberFields.A.ArithmeticSectionDegreeStatements
import P.NumberFields.S.SupportReductionComparisonStatements
import P.PrimeCoordinates.S.SupportFiberLimitProperties
import P.Auxiliary.S.SupportFiltrationScores

section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates
open AuxiliaryTheory NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates AuxiliaryTheory.LocalModels SubmoduleModel.Sub

namespace LamDegreeFormula
variable (A : LocalExpansionData) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem deg_eq_of_mem_reindex (e : ι ≃ κ) {S : A.M.Sub ι} (hS : A.B.toEquivariantModel.Generated S) {T : A.M.Sub κ}
    (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) : A.dg.deg T = A.dg.deg S := by
  rw [← A.dg.reindex e S hS]
  have act : ∀ x : ι → A.M.W, act2 A.M.W (equivMatrix A.F e) x = fun k => x (e.symm k) :=
    arithmeticAction_of_selection_entries e.symm _ (fun k => by simp [equivMatrix]) fun k i hi => by
      simp only [equivMatrix, ite_eq_right_iff, one_ne_zero, imp_false]
      exact fun he => hi (by rw [← he, Equiv.symm_apply_apply])
  refine congrArg _ (ext2 fun x => (h x).trans ?_)
  constructor
  · exact fun hx => ⟨_, hx, by simp [act]⟩
  · rintro ⟨y, hy, rfl⟩
    simpa [act] using hy

theorem deg_eq_zero_of_isEmpty [IsEmpty ι] (S : A.M.Sub ι) : A.dg.deg S = 0 := by
  have eq : ∀ S' : A.M.Sub ι, S' = ⊥ := fun S' => ext2 fun x => by
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ => (⊥ : A.M.Sub ι).1.zero_mem, fun _ => S'.1.zero_mem⟩
  have hS : A.B.toEquivariantModel.Generated S := eq S ▸ SubmoduleModel.Generated.bot ι
  have h := A.dg.reindex (Equiv.equivOfIsEmpty (ι ⊕ ι) ι) _ (SubmoduleModel.Generated.blockSum hS hS)
  rw [eq (SubmoduleModel.Sub.map _ _), ← eq S, A.dg.blockSum S S hS hS] at h
  linarith

theorem deg_stack (J : Type) [Fintype J] : ∀ S : J → A.M.Sub ι, (∀ j, A.B.toEquivariantModel.Generated (S j)) →
    A.dg.deg (SubmoduleModel.Sub.stack S : A.M.Sub (ι × J)) = ∑ j, A.dg.deg (S j) := by
  refine Fintype.induction_empty_option (P := fun J _ => ∀ S : J → A.M.Sub ι,
    (∀ j, A.B.toEquivariantModel.Generated (S j)) → A.dg.deg (SubmoduleModel.Sub.stack S : A.M.Sub (ι × J)) = ∑ j,
        A.dg.deg (S j))
    ?_ ?_ ?_ J
  · intro J J' _ e ih S hS
    let := Fintype.ofEquiv J' e.symm
    rw [← e.sum_comp, ← ih _ fun j => hS (e j)]
    refine deg_eq_of_mem_reindex A ((Equiv.refl ι).prodCongr e) (SubmoduleModel.Generated.stack fun j => hS (e j)) fun x => ?_
    rw [mem_pi2, mem_pi2]
    exact (e.forall_congr_right (q := fun j => (fun i => x (i, j)) ∈ (S j).1)).symm
  · exact fun S _ => (deg_eq_zero_of_isEmpty A _).trans Finset.sum_empty.symm
  · intro J _ ih S hS
    have hS' : ∀ j, A.B.toEquivariantModel.Generated (S (some j)) := fun j => hS _
    rw [Fintype.sum_option, ← ih _ hS', ← A.dg.blockSum _ _ (hS none) (SubmoduleModel.Generated.stack hS')]
    let e : ι ⊕ ι × J ≃ ι × Option J :=
      { toFun := Sum.elim (fun i => (i, none)) fun p => (p.1, some p.2)
        invFun := fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j)
        left_inv := by rintro (i | p) <;> rfl
        right_inv := by rintro ⟨i, _ | j⟩ <;> rfl }
    refine deg_eq_of_mem_reindex A e (SubmoduleModel.Generated.blockSum (hS none) (SubmoduleModel.Generated.stack hS')) fun x => ?_
    rw [mem_pi2, mem_prod2, mem_pi2, Option.forall]
    rfl

theorem deg_sigmaTensor {U : ι → A.M.Sub Unit} (h : ∀ j, A.B.toEquivariantModel.Generated (U j)) :
    A.dg.deg (LocalModels.productSub U) = ∑ j, A.dg.deg (U j) := by
  rw [← deg_stack A ι U h]
  refine deg_eq_of_mem_reindex A (Equiv.uniqueProd ι Unit) (SubmoduleModel.Generated.stack h) fun x => ?_
  rw [mem_pi2, LocalModels.mem_sigmaTensor_iff]
  rfl

theorem D_eq_neg_sum_indexWeight_of_integerStep (y : A.M.F) {R : ℕ} (hy : IsIntegerStep y R) :
    A.D y = -∑ j ∈ Finset.range (2 * R), A.indexWeight (y.step ((R : ℝ) - j)) := by
  rw [LocalExpansionData.D, hy.integral_eq_sum A.indexWeight A.deg_bot A.deg_top,
    SupportReduction.sum_Ioc_eq_sum_fin R fun a => A.indexWeight (y.step a)]

end LamDegreeFormula

open LamDegreeFormula in
theorem deg_lam_eq_sum_neg_degree : LamDegreeFormula := by
  intro A k E
  rw [SupportReduction.lam, deg_sigmaTensor A (U :=
      fun i : SupportReduction.JetIndex E.R => (E.z i.1).step ((E.R i.1 : ℝ) - (i.2 : ℕ)))
    fun i => (E.fin i.1).2 _, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [D_eq_neg_sum_indexWeight_of_integerStep A (E.z v) (E.int v), neg_neg, Finset.sum_range]
  rfl

end ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates AuxiliaryTheory.LocalModels

namespace HeightSumEstimate

theorem one_le_matrix_height_of_det_one {t : Matrix (Fin 2) (Fin 2) ℤ} (h : t.det = 1) : 1 ≤ matrixHeight t := by
  by_contra hlt
  have h0 : ∀ i j, t i j = 0 := fun i j => by
    have hle := Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (t p.1 p.2).natAbs)
        (Finset.mem_univ (i, j))
    unfold matrixHeight at hlt
    exact Int.natAbs_eq_zero.1 (by simp only at hle; omega)
  rw [Matrix.det_fin_two, h0 0 0, h0 0 1] at h
  simp at h

theorem agreeOff {A : LocalExpansionData} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.SaturatedFiltration k R H N z)
    {s : A.CoordPolynomial}
    (hs : ∀ v, s ≠ N v) : C.E.IsAdapted ((s : A.F), 1) := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
  have e : C.E.ratio_scalar_descends v ((s : A.F), 1) = (s : A.F) - (N v : A.F) := by
    simp [LocalModels.Data2.ratio_scalar_descends, C.E.cast v, C.mappedLift v, intMatrixCast, ClassWordReduction.branchSpace, sub_eq_add_neg]
  rw [e, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))

theorem neg_sum_index_weight_le_deg (step : GenericFiberDegreeEstimates.TranslatedEvaluationDegreeBound) (zero : GenericFiberDegreeEstimates.EmptyCoordinateDegreeZero) {A : LocalExpansionData} {k : ℕ}
    (E : A.B.IntegralSupportData k)
    (s : A.CoordPolynomial) (hp : E.IsAdapted ((s : A.F), 1)) (n : ℕ) :
    -∑ j ∈ Finset.range n, A.indexWeight ((E.product_le_sections (j + 1)).map (evalRow ((s : A.F), 1) (j + 1))) ≤
      -A.dg.deg (GenericFiberDegreeEstimates.shearedSections E s n) + (n : ℝ) ^ 2 * Real.log 2 := by
  induction n with
  | zero => simp [zero A]
  | succ n ih =>
    have h := step A E s hp n
    have hl : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith

theorem log_one_add_two_mul_le {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + 2 * x) ≤ 2 * x := by
  have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + 2 * x)
  linarith

end HeightSumEstimate

open HeightSumEstimate in
theorem box_estimates_of_component_bounds : GenericFiberDegreeEstimates.GenericFiberFiniteIntegerStep → GenericFiberDegreeEstimates.GenericFiberDegreeSum → GenericFiberDegreeEstimates.EmptyCoordinateDegreeZero →
    GenericFiberDegreeEstimates.TranslatedEvaluationDegreeBound →
    GenericFiberDegreeEstimates.SymPowTranslationDegreeBound → GenericFiberDegreeEstimates.SectionDegreeWithDefectsLowerBound → HeightSumEstimate := by
  intro fiber sum zero step taylor hAuxEstimate A k R H N z C s hs
  obtain ⟨hf, hl⟩ := fiber A C s hs
  refine ⟨hf, hl, ?_⟩
  have hp := agreeOff C hs
  have hR : C.E.degree2 = k * R := by simp [LocalModels.Data2.degree2, C.range]
  have hx : (C.E.degree2 : ℝ) = k * R := by exact_mod_cast hR
  rw [LocalExpansionData.SaturatedFiltration.eval2, sum A C.E _ hp]
  have hD : 0 ≤ ∑ v, A.D (z v) :=
    Finset.sum_nonneg fun v _ => A.D_nonneg (C.component2 v ▸ C.E.fin v)
  rcases Nat.eq_zero_or_pos C.E.degree2 with h0 | h1
  · have hk : (k : ℝ) * R = 0 := by rw [← hx, h0]; simp
    simp only [h0, mul_zero, Finset.range_zero, Finset.sum_empty, neg_zero, boxErrorTerm, hk]
    simpa using hD
  · have hStepEstimate := neg_sum_index_weight_le_deg step zero C.E s hp (2 * C.E.degree2)
    have hw : A.B.toEquivariantModel.Generated (C.E.product_le_sections (2 * C.E.degree2)) :=
      (C.E.word_saturatedFamily_and_sections (fun v => (C.E.fin v).2) (2 * C.E.degree2) (2 * C.E.degree2)).2
    have hTaylorEstimate := taylor A s (2 * C.E.degree2) (C.E.product_le_sections (2 * C.E.degree2)) hw
    have hEmptySetEstimate := hAuxEstimate A C.E (2 * C.E.degree2) ∅ h1 (by omega)
    simp only [C.component2, C.H_eq_map_weight, Finset.sum_empty, add_zero, Finset.sum_neg_distrib] at hEmptySetEstimate
    unfold GenericFiberDegreeEstimates.shearedSections at hStepEstimate
    push_cast at hStepEstimate hTaylorEstimate hEmptySetEstimate
    rw [hx] at hStepEstimate hTaylorEstimate hEmptySetEstimate
    obtain ⟨v⟩ : Nonempty (Fin k) := by
      by_contra hNonzero
      rw [not_nonempty_iff] at hNonzero
      simp [LocalModels.Data2.degree2] at h1
    have hH : (1 : ℝ) ≤ H := by
      have := (one_le_matrix_height_of_det_one (C.E.one v)).trans (C.H_eq_map_weight ▸ C.E.bound v)
      exact_mod_cast this
    have hx1 : (1 : ℝ) ≤ k * R := by rw [← hx]; exact_mod_cast h1
    have hL2 : Real.log 2 ≤ Real.log (2 * H * (k * R)) :=
      Real.log_le_log two_pos (by nlinarith)
    have hLogTwoLower := Real.log_two_gt_d9
    have hKRBound := log_one_add_two_mul_le (by linarith : (0 : ℝ) ≤ k * R)
    set x : ℝ := k * R
    set L := Real.log (2 * H * x)
    have h2 : x ^ 2 * Real.log 2 ≤ x ^ 2 * L := by gcongr
    have h3 : x * Real.log (1 + 2 * x) ≤ x * (2 * x) := by gcongr
    have h4 : x ^ 2 ≤ x ^ 2 * (3 / 2 * L) := by
      have : (1 : ℝ) ≤ 3 / 2 * L := by linarith
      nlinarith
    unfold boxErrorTerm
    nlinarith

end ArithmeticCore.NumberFields.BoxEstimates

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace LargePrimeReductionAndInjectivity

theorem not_dvd_sub_of_abs_le {P H : ℕ} {a b : ℤ} (hab : a ≠ b) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (hP : 2 * H < P) :
    ¬ (P : ℤ) ∣ a - b := by
  intro h
  have hpos : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hab)
  have hle : (P : ℤ) ≤ |a - b| := Int.le_of_dvd hpos ((dvd_abs _ _).2 h)
  have hPz : 2 * (H : ℤ) < P := by exact_mod_cast hP
  linarith [abs_sub a b]

theorem injective_zmod_cast_of_two_mul_lt {P H k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective N) (hle : ∀ v, |N v| ≤ H)
    (hP : 2 * H < P) : Function.Injective (fun v => (N v : ZMod P)) := by
  intro v w h
  by_contra hvw
  refine not_dvd_sub_of_abs_le (fun e => hvw (hN e)) (hle v) (hle w) hP ?_
  rw [← CharP.intCast_eq_zero_iff (ZMod P) P]
  push_cast
  exact sub_eq_zero.2 h

end LargePrimeReductionAndInjectivity

open LargePrimeReductionAndInjectivity in
theorem reduction_exists_and_cast_injective : LargePrimeReductionAndInjectivity := by
  intro A k R H N z C π hP
  have hNonzero : Pairwise fun v w => ¬ ((π.1 : ℕ) : ℤ) ∣ N v - N w := fun v w hvw =>
    not_dvd_sub_of_abs_le (fun e => hvw (C.inj e)) (C.le v) (C.le w) hP
  refine ⟨⟨⟨fun v => intMatrixCast _ (C.E.mappedLift v), fun v => ?_, fun v w hvw e => hNonzero hvw ?_,
    fun v => A.restrictValue π (C.E.z v), C.E.R, fun v => A.bounded_by_reduce π (C.E.int v)⟩, fun _ => rfl,
        fun _ => rfl, rfl⟩,
    injective_zmod_cast_of_two_mul_lt C.inj C.le hP⟩
  · rw [← Int.cast_det, C.E.one, Int.cast_one]
    exact one_ne_zero
  · rw [← CharP.intCast_eq_zero_iff (algClosureZMod π.1) (π.1 : ℕ)]
    simp only [intMatrixCast, Matrix.map_apply, C.mappedLift, ClassWordReduction.branchSpace] at e
    simp at e
    push_cast
    exact sub_eq_zero.2 e.symm

end ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates

end

end

section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates AuxiliaryTheory.LocalModels

namespace GenericFiberReductionDistanceBound
variable {A : LocalExpansionData}

theorem red_inf_comap_le (π : A.pairConsistencyIndicator) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.CoordPolynomial)
    (S : A.M.Sub κ) :
    A.B.red π (S.comap2 (toFieldMatrix t)) ≤ (A.B.red π S).comap2 (t.map π.upper_companion) := by
  rw [← SubmoduleModel.Sub.map_le_iff_le_comap3]
  exact (A.B.red_sub2 π t _).trans ((A.B.red π).monotone (SubmoduleModel.Sub.map_comap_le2 _ _))

theorem red_lam_le (π : A.pairConsistencyIndicator) {k : ℕ} (z : Fin k → A.M.F) (R : Fin k → ℕ) :
    A.B.red π (SupportReduction.lam z R) ≤ SupportReduction.lam (fun v => A.restrictValue π (z v)) R := by
  refine le_iInf fun j => ((A.B.red π).monotone (iInf_le _ j)).trans ?_
  have h := red_inf_comap_le π (fun (_ : Unit) i => if i = j then (1 : A.CoordPolynomial) else 0)
      ((z j.1).step (R j.1 - j.2))
  have e₁ : toFieldMatrix (fun (_ : Unit) i => if i = j then (1 : A.CoordPolynomial) else 0) = fun _ i => if i =
      j then 1 else 0 := by
    ext _ i
    by_cases hi : i = j <;> simp [toFieldMatrix, Matrix.map, hi]
  have e₂ : Matrix.map (fun (_ : Unit) i => if i = j then (1 : A.CoordPolynomial) else 0) π.upper_companion =
      fun _ i => if i = j then 1 else 0 := by
    ext _ i
    by_cases hi : i = j <;> simp [Matrix.map, hi]
  rw [e₁, e₂] at h
  convert h using 2 <;> congr 1 <;> funext _ i <;> congr

theorem red_sections_le {k : ℕ} (E : A.B.IntegralSupportData k) {π : A.pairConsistencyIndicator} {E' : LocalModels.Data2 (A.upper_companion π).M k}
    (h : E.IsReduction π E') (e : ℕ) :
    A.B.red π (E.product_le_sections e) ≤ E'.product_le_sections e := by
  rw [SupportReduction.sections_eq_iInf_branchSpace E.toData2 E.cast E.one, SupportReduction.sections_eq_iInf_branchSpace E' h.1 E.one, h.2.2,
      funext h.2.1]
  have h₁ := red_inf_comap_le π (intMatrixCast A.CoordPolynomial (SupportReduction.co E.mappedLift E.R e)) (SupportReduction.lam E.z E.R)
  have e₁ : toFieldMatrix (intMatrixCast A.CoordPolynomial (SupportReduction.co E.mappedLift E.R e)) =
      intMatrixCast A.F (SupportReduction.co E.mappedLift E.R e) := by
    ext i j
    simp [toFieldMatrix, intMatrixCast]
  have e₂ : (intMatrixCast A.CoordPolynomial (SupportReduction.co E.mappedLift E.R e)).map π.upper_companion =
      intMatrixCast _ (SupportReduction.co E.mappedLift E.R e) := by
    ext i j
    simp [intMatrixCast]
  rw [e₁, e₂] at h₁
  exact h₁.trans (SubmoduleModel.Sub.comap_mono2 _ (red_lam_le π E.z E.R))

theorem eval_rel_le_sectionMassDefect {k : ℕ} (E : A.B.IntegralSupportData k) {π : A.pairConsistencyIndicator} {E' : LocalModels.Data2 (A.upper_companion π).M k}
    (h : E.IsReduction π E') (s : A.CoordPolynomial)
    (e : ℕ) :
    ValuedLattice.rel ((E'.product_le_sections e).map (evalRow (π.upper_companion s, 1) e) : (A.upper_companion π).M.Sub Unit)
      (A.reduce2 π ((E.product_le_sections e).map (evalRow ((s : A.F), 1) e))) ≤
          FiniteRankModel.size2 (E'.product_le_sections e) - FiniteRankModel.size2 (E.product_le_sections e) := by
  have low := A.B.red_sub2 π (evalRow (s, 1) e) (E.product_le_sections e)
  rw [LocalModels.map_evalRow, toFieldMatrix, LocalModels.map_evalRow, map_one, map_one] at low
  refine (ValuedLattice.rel_anti_right _ low).trans ?_
  rw [← FiniteRankModel.rel_toReal, ← A.B.dim_red π (E.product_le_sections e), ← FiniteRankModel.rel_toReal_eq_dim_sub (red_sections_le E h e)]
  exact ENNReal.toReal_mono (FiniteRankModel.rel_ne_top _ _) (MeasuredSystem.rel_map_le _ _ _ _)

theorem agreeOff {k : ℕ} (E : A.B.IntegralSupportData k) {π : A.pairConsistencyIndicator} {E' : LocalModels.Data2 (A.upper_companion π).M k} (h : E.IsReduction π E')
    {s : A.CoordPolynomial}
    (hs : E'.IsAdapted (π.upper_companion s, 1)) : E.IsAdapted ((s : A.F), 1) := by
  refine ⟨fun h₀ => one_ne_zero (congrArg Prod.snd h₀), fun v h₀ => hs.2 v ?_⟩
  have int : (E.mappedLift v 0 0 : A.CoordPolynomial) * s + (E.mappedLift v 0 1 : A.CoordPolynomial) = 0 := by
    apply RingOfIntegers.coe_injective
    simpa [LocalModels.Data2.ratio_scalar_descends, E.cast v, intMatrixCast] using h₀
  simpa [LocalModels.Data2.ratio_scalar_descends, h.1 v, intMatrixCast] using congrArg π.upper_companion int

end GenericFiberReductionDistanceBound

open GenericFiberReductionDistanceBound in
theorem generic_fiber_reduction_dist_sq_bound : GenericFiberReductionDistanceBound := by
  intro A k E π E' s h hs'
  have hp := agreeOff E h hs'
  have hTotalRadiusEq : E'.degree2 = E.degree2 := by rw [LocalModels.Data2.degree2, h.2.2, LocalModels.Data2.degree2]
  have hx : GridBounded (E'.eval2 (π.upper_companion s, 1)) 1 E.degree2 :=
    grid_bounded_one_iff_integer_step.2 (hTotalRadiusEq ▸ E'.supportFiltration_eval_of_adapted hs' ▸ E'.supportFiltration_eval_boundedBy hs'.1)
  have hy : GridBounded (A.restrictValue π (E.eval2 ((s : A.F), 1))) 1 E.degree2 :=
    grid_bounded_one_iff_integer_step.2 (LocalExpansionData.bounded_by_reduce π (E.supportFiltration_eval_of_adapted hp ▸ E.supportFiltration_eval_boundedBy hp.1))
  have mean : (E'.eval2 (π.upper_companion s, 1)).mean2 = (A.restrictValue π (E.eval2 ((s : A.F), 1))).mean2 := by
    rw [LocalExpansionData.degree_reduce, ← E.supportFiltration_eval_of_adapted hp, ← E'.supportFiltration_eval_of_adapted hs', E.supportFiltration_degree_eq_sum hp.1, E'.supportFiltration_degree_eq_sum hs'.1]
    exact Finset.sum_congr rfl fun v _ => by rw [h.2.1 v]; exact LocalExpansionData.degree_reduce π (E.z v)
  have l1 : ∫ a, ValuedLattice.rel ((E'.eval2 (π.upper_companion s, 1)).step a)
      ((A.restrictValue π (E.eval2 ((s : A.F), 1))).step a) ≤
      ∑ j ∈ Finset.range (2 * E.degree2), (FiniteRankModel.size2 (E'.product_le_sections (j + 1)) - FiniteRankModel.size2 (E.product_le_sections (j + 1))) := by
    rw [integral_eq_sum_ceil_grid one_pos (r := E.degree2) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => ValuedLattice.rel_eq_zero_of_le (by rw [hy.bounded2.low a (mul_one (E.degree2 : ℝ) ▸ ha)]; exact
                                                          le_top))
      (fun a ha => ValuedLattice.rel_eq_zero_of_le (by rw [hx.2.2 a (mul_one (E.degree2 : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [SupportReduction.sum_Ioc_eq_sum_fin _
      fun a => ValuedLattice.rel ((E'.eval2 (π.upper_companion s, 1)).step a) ((A.restrictValue π (E.eval2 ((s : A.F), 1))).step a)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [LocalExpansionData.step_reduce, SupportReduction.eval_step_eq_map_evalRow E.toData2 hp, ← hTotalRadiusEq,
        SupportReduction.eval_step_eq_map_evalRow E' hs']
    exact eval_rel_le_sectionMassDefect E h s _
  have law := (Filtration2.dist_sq_and_norm_sq_sub_le hx.bounded2 hy.bounded2).1
  rw [Filtration2.integral_abs_sub_of_degree_eq mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.degree2.cast_nonneg (α := ℝ))]

end ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates AuxiliaryTheory.LocalModels

namespace PerfectFiltrationReducedFiberIdentity

theorem point_to_model_witt_residue {A : LocalExpansionData} (π : A.pairConsistencyIndicator) (s : A.CoordPolynomial) : point2 (wittResiduePoint (π.2 s)) =
    (Pair.upper_companion π s, 1) := by
  simp [wittResiduePoint, point2, Pair.upper_companion, WittVector.constantCoeff_apply]

end PerfectFiltrationReducedFiberIdentity

open PerfectFiltrationReducedFiberIdentity in
theorem perfect_filtration_eq_reduced_fiber : PerfectFiltrationReducedFiberIdentity := by
  intro A k R H N z C π E' s hSize hinj hoff
  have inj : Function.Injective (fun v => residueProjectivePoint (N v : ZMod π.1)) :=
    EffectiveMixedShimuraModelForm.ClassWordReduction.residue_point_injective.comp hinj
  unfold perfectFieldFiltration
  rw [PrimeCoordinates.supportFiberLimit_eq_filtration π.1 _ _ _ E' (fun v => residueProjectivePoint (N v : ZMod π.1)) (fun v => by simp)
      (fun v => ?_)
    (fun v => ?_), point_to_model_witt_residue, E'.supportFiltration_eval_of_adapted hoff]
  · simp [LocalModels.Data2.ratio_scalar_descends, hSize.1 v, C.mappedLift v, intMatrixCast, residueProjectivePoint, point2]
  · rw [inj.extend_apply, hSize.2.1 v, C.component2 v]

end ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates

end

end
