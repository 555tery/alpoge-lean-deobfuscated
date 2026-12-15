/- Reading edition
Defines evaluation defect sums, proves degreewise and total bounds at zero from auxiliary
estimates, and formulates local pairing and shifted fiber comparisons.
-/

import P.NumberFields.R.RelativeHeightAndFiberEstimateStatements
import P.Auxiliary.E.EventuallyValuationPairingLowerBound

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.TowerAuxiliary
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

def totalZeroEvalDefect (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k) (ℓ : Nat.Primes) : ℝ :=
  ∑ e ∈ Finset.range (2 * E.degree2), (A.B.localMapDefect ℓ (EvaluationDefects.ev 0 (e + 1)) (E.product_le_sections (e + 1))).toReal

end ArithmeticCore.NumberFields.BoxEstimates.TowerAuxiliary

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.TowerAuxiliary
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

def DegreeIndexWeightSum : Prop :=
  ∀ (A : LocalExpansionData) (y : A.M.F) (R : ℕ), A.isFiniteBasic y → LocalModels.IsIntegerStep y R →
    A.D y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.indexWeight (y.step i)

def SectionDegreeLowerBound : Prop :=
  ∀ (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k) (e : ℕ), e ≤ 2 * E.degree2 + 1 → 1 ≤ E.degree2 →
    ∑ v, -A.D (E.z v) - 300 * (E.degree2 : ℝ) ^ 2 * Real.log (2 * E.H * E.degree2) ≤ A.dg.deg (E.product_le_sections e)

def ZeroEvalDegreeInequality : Prop :=
  ∀ (A : LocalExpansionData) {e : ℕ} (S : A.M.Sub (Fin e)), A.B.toEquivariantModel.Generated S →
    A.dg.deg S + A.B.tau2 (EvaluationDefects.ev 0 e) S ≤
      A.dg.deg (S ⊓ (⊥ : A.M.Sub Unit).comap2 (intMatrixCast A.F (EvaluationDefects.ev 0 e))) +
        A.dg.deg (S.map (intMatrixCast A.F (EvaluationDefects.ev 0 e))) + 2 * sizeLogCost (e + 1)

def ZeroShiftDegreeUpperBound : Prop :=
  ∀ (A : LocalExpansionData) {e : ℕ} (S : A.M.Sub (Fin e)), A.B.toEquivariantModel.Generated S →
    A.dg.deg (S.map (intMatrixCast A.F (EvaluationDefects.zeroShift e))) ≤ A.dg.deg S + 2 * sizeLogCost (2 * e + 1)

def ZeroEvalStepDefectBound : Prop :=
  ∀ (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k), E.IsAdapted (0, 1) → ∀ (s : Finset Nat.Primes) (e : ℕ),
    ∑ ℓ ∈ s, (A.B.localMapDefect ℓ (EvaluationDefects.ev 0 (e + 1)) (E.product_le_sections (e + 1))).toReal * Real.log ℓ ≤
      A.dg.deg (E.product_le_sections e) - A.dg.deg (E.product_le_sections (e + 1)) + A.indexWeight ((E.eval2 (0, 1)).step ((E.degree2 : ℝ) - e)) +
        4 * sizeLogCost (2 * e + 2)

def TotalZeroEvalDefectBound : Prop :=
  ∀ (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k), E.IsAdapted (0, 1) → ∀ s : Finset Nat.Primes,
    ∑ ℓ ∈ s, totalZeroEvalDefect A E ℓ * Real.log ℓ ≤
      ∑ v, A.D (E.z v) - A.D (E.eval2 (0, 1)) + 400 * (E.degree2 : ℝ) ^ 2 * Real.log (2 * E.H * E.degree2)

end ArithmeticCore.NumberFields.BoxEstimates.TowerAuxiliary

end

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.TowerAuxiliary
open AuxiliaryTheory ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace ZeroShiftDegreeUpperBound
universe u

def finOneSumEquivSucc (e : ℕ) : Fin 1 ⊕ Fin e ≃ Fin (e + 1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (.inl 0) .inr
  left_inv x := by
    rcases x with i | i
    · simp [Fin.fin_one_eq_zero i]
    · simp
  right_inv k := by
    refine Fin.cases ?_ (fun i => ?_) k <;> simp

theorem equiv_mul_inclRight_eq_zeroShift (F : Type) [Field F] (e : ℕ) :
    equivMatrix F (finOneSumEquivSucc e) * intMatrixCast F (inclRight (Fin 1) (Fin e)) = intMatrixCast F (EvaluationDefects.zeroShift e) := by
  ext k j
  simp [Matrix.mul_apply, equivMatrix, inclRight, LocalModels.shiftMatrix, finOneSumEquivSucc]
  split_ifs <;> simp_all [Fin.ext_iff, eq_comm]

theorem transpose_inclRight_mul_eq_one (F : Type) [Field F] (e : ℕ) :
    (intMatrixCast F (inclRight (Fin 1) (Fin e))).transpose * intMatrixCast F (inclRight (Fin 1) (Fin e)) = 1 := by
  ext i j
  simp [Matrix.mul_apply, inclRight, Matrix.one_apply, eq_comm]

theorem comap_map_of_left_inverse {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι κ : Type} [Fintype ι]
    [Fintype κ]
    [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) (A : M.Sub ι) :
        (A.map t).comap2 t = A := by
  rw [SubmoduleModel.Sub.comap_map_eq2]
  refine sup_eq_left.2 (le_trans ?_ bot_le)
  calc (⊥ : M.Sub κ).comap2 t = (((⊥ : M.Sub κ).comap2 t).map t).map s := by
        rw [SubmoduleModel.Sub.map_map2, h, SubmoduleModel.Sub.map_one2]
    _ ≤ (⊥ : M.Sub κ).map s := SubmoduleModel.Sub.map_mono2 s ((SubmoduleModel.Sub.gc_map_comap2 t).l_u_le ⊥)
    _ = ⊥ := SubmoduleModel.Sub.map_bot2 s

theorem card_sum_log_two_le_size_cost (e : ℕ) : (Fintype.card (Fin 1 ⊕ Fin e) : ℝ) * Real.log 2 ≤
    2 * sizeLogCost (2 * e + 1) := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, sizeLogCost]
  push_cast
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have two : Real.log 2 ≤ Real.log (2 * (2 * e + 1)) := Real.log_le_log two_pos (by linarith)
  have pos : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  nlinarith

end ZeroShiftDegreeUpperBound

open ZeroShiftDegreeUpperBound in
theorem zero_shift_degree_upper_bound : ZeroShiftDegreeUpperBound := by
  intro A e S hS
  have hY : A.B.toEquivariantModel.Generated (S.map (intMatrixCast A.F (inclRight (Fin 1) (Fin e)))) := SubmoduleModel.Generated.map _ hS
  have hX : S.map (intMatrixCast A.F (EvaluationDefects.zeroShift e)) =
      (S.map (intMatrixCast A.F (inclRight (Fin 1) (Fin e)))).map (equivMatrix A.F (finOneSumEquivSucc e)) := by
    rw [SubmoduleModel.Sub.map_map2, equiv_mul_inclRight_eq_zeroShift]
  have cut := A.dg.cut _ hY
  rw [comap_map_of_left_inverse (transpose_inclRight_mul_eq_one A.F e)] at cut
  have left := A.dg.nonpos _ (SubmoduleModel.Generated.map (intMatrixCast A.F (projLeft (Fin 1) (Fin e))) hY)
  have tau : 0 ≤ A.B.tau2 (projLeft (Fin 1) (Fin e)) (S.map (intMatrixCast A.F (inclRight (Fin 1) (Fin e)))) :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
        ENNReal.toReal_nonneg
  have card := card_sum_log_two_le_size_cost e
  rw [hX, A.dg.reindex _ _ hY]
  linarith

end ArithmeticCore.NumberFields.BoxEstimates.TowerAuxiliary

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.TowerAuxiliary
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates AuxiliaryTheory.LocalModels

namespace ZeroEvalStepDefectBound

theorem tower_section_generated (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k) (e : ℕ) : A.B.toEquivariantModel.Generated (E.product_le_sections e) :=
  (E.word_saturatedFamily_and_sections (fun v => (E.fin v).2) e e).2

theorem cast_ev_zero_eq_evalRow (F : Type) [Field F] (e : ℕ) : intMatrixCast F (EvaluationDefects.ev 0 e) =
    evalRow ((0 : F), 1) e := by
  ext k i
  simp [evalRow]

theorem cast_zero_shift (F : Type) [Field F] (e : ℕ) : intMatrixCast F (EvaluationDefects.zeroShift e) = shiftMatrix (1 : F) 0 e := by
  ext i j
  simp [shiftMatrix]

theorem sections_inf_eval_zero_ker_eq_shift (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k) (h₀ : E.IsAdapted (0, 1)) (e : ℕ) :
    E.product_le_sections (e + 1) ⊓ (⊥ : A.M.Sub Unit).comap2 (intMatrixCast A.F (EvaluationDefects.ev 0 (e + 1))) =
      (E.product_le_sections e).map (intMatrixCast A.F (EvaluationDefects.zeroShift e)) := by
  have off : E.IsAdapted (0, -1) := ⟨by simp, fun v => by simpa [Data2.ratio_scalar_descends] using h₀.2 v⟩
  rw [cast_ev_zero_eq_evalRow, cast_zero_shift, comap_evalRow_bot_eq_map_shiftMatrix (by simp), neg_zero, ← E.sections_comap_linear off e,
      SubmoduleModel.Sub.map_comap_eq2,
    inf_comm]

theorem map_eval_zero_eq_fiber_step (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k) (h₀ : E.IsAdapted (0, 1)) (e : ℕ) :
    (E.product_le_sections (e + 1)).map (intMatrixCast A.F (EvaluationDefects.ev 0 (e + 1))) =
        (E.eval2 (0, 1)).step ((E.degree2 : ℝ) - e) := by
  have hidx : E.stepIndex ((E.degree2 : ℝ) - e) = e + 1 := by
    show ((E.degree2 : ℤ) - ⌈(E.degree2 : ℝ) - e⌉ + 1).toNat = e + 1
    have : ⌈(E.degree2 : ℝ) - e⌉ = (E.degree2 : ℤ) - e := by
      rw [show (E.degree2 : ℝ) - e = (((E.degree2 : ℤ) - e : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.eval_step_eq_map h₀, hidx, cast_ev_zero_eq_evalRow]

end ZeroEvalStepDefectBound

open ZeroEvalStepDefectBound in
theorem step_defect_of_eval_and_shift : ∀ (_ : ZeroEvalDegreeInequality) (_ : ZeroShiftDegreeUpperBound), ZeroEvalStepDefectBound := by
  intro hAdd hMul A k E h₀ s e
  have part : ∑ ℓ ∈ s, (A.B.localMapDefect ℓ (EvaluationDefects.ev 0 (e + 1)) (E.product_le_sections (e + 1))).toReal * Real.log ℓ ≤
      A.B.tau2 (EvaluationDefects.ev 0 (e + 1)) (E.product_le_sections (e + 1)) := by
    have sum := ENNReal.summable_toReal (A.dg.summable (EvaluationDefects.ev 0 (e + 1)) _
        (tower_section_generated A E (e + 1)))
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] at sum
    simp only [mul_comm _ (Real.log _)]
    exact sum.sum_le_tsum s fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have h₁ := hAdd A _ (tower_section_generated A E (e + 1))
  have h₂ := hMul A _ (tower_section_generated A E e)
  rw [sections_inf_eval_zero_ker_eq_shift A E h₀, map_eval_zero_eq_fiber_step A E h₀] at h₁
  have h₄ : sizeLogCost (e + 1 + 1) ≤ sizeLogCost (2 * e + 2) := sizeLogCost_mono (by omega)
  have h₅ : sizeLogCost (2 * e + 1) ≤ sizeLogCost (2 * e + 2) := sizeLogCost_mono (by omega)
  unfold LocalExpansionData.indexWeight
  linarith

end ArithmeticCore.NumberFields.BoxEstimates.TowerAuxiliary

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.TowerAuxiliary
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace TotalZeroEvalDefectBound
variable {A : LocalExpansionData} {k : ℕ} (E : A.B.IntegralSupportData k)

theorem tower_section_generated (e : ℕ) : A.B.Generated (E.product_le_sections e) :=
  (E.word_saturatedFamily_and_sections (fun v => (E.fin v).2) e e).2

theorem finite_basic_data_fiber (h₀ : E.IsAdapted (0, 1)) : A.isFiniteBasic (E.eval2 (0, 1)) := by
  rw [← E.supportFiltration_eval_of_adapted h₀]
  refine ⟨(E.generated_steps_finite_range.image (·.eval2 (0, 1))).subset
      (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [LocalModels.Data2.supportFiltration_eval_step, E.eval_generatedFamily_eq_diagonal _ h₀.1]
  exact SubmoduleModel.Generated.map _ (E.word_saturatedFamily_and_sections (fun v => (E.fin v).2) _ _).1

theorem supportFiltration_eval_boundedBy (h₀ : E.IsAdapted (0, 1)) : LocalModels.IsIntegerStep (E.eval2 (0, 1)) E.degree2 :=
  E.supportFiltration_eval_of_adapted h₀ ▸ E.supportFiltration_eval_boundedBy h₀.1

theorem one_le_height_of_totalRadius_pos (hR : 1 ≤ E.degree2) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  by_contra h
  have zero : E.mappedLift v = 0 := by
    ext i j
    have : (E.mappedLift v i j).natAbs ≤ matrixHeight (E.mappedLift v) :=
      Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.mappedLift v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
    have := E.bound v
    exact Int.natAbs_eq_zero.1 (by omega)
  simpa [zero] using E.one v

theorem tower_error_le {R H : ℕ} (hR : 1 ≤ R) (hH : 1 ≤ H) :
    2 * R * (4 * sizeLogCost (4 * R)) ≤ 96 * R ^ 2 * Real.log (2 * H * R) := by
  have hR' : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR
  have hOneLeH : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have h₁ : (R : ℝ) ≤ H * R := le_mul_of_one_le_left (by linarith) hOneLeH
  have h₂ : (H * R : ℝ) ≤ (H * R) ^ 3 := le_self_pow₀ (hR'.trans h₁) three_ne_zero
  have log : Real.log (2 * (4 * R : ℕ)) ≤ 3 * Real.log (2 * H * R) := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    rw [mul_assoc 2 (H : ℝ), mul_pow]
    push_cast
    linarith
  have := mul_le_mul_of_nonneg_left log (by positivity : (0 : ℝ) ≤ 32 * R ^ 2)
  rw [sizeLogCost]
  push_cast at this ⊢
  linarith

theorem sum_range_step_eq_sum_Ioc (y : A.M.F) (R : ℕ) :
    ∑ e ∈ Finset.range (2 * R), A.indexWeight (y.step ((R : ℝ) - e)) =
      ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.indexWeight (y.step i) := by
  refine Finset.sum_nbij' (fun e => (R : ℤ) - e) (fun i => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_range] at he
    simp only [Finset.mem_Ioc]
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    simp only [Finset.mem_range]
    omega
  · intro e _
    show ((R : ℤ) - ((R : ℤ) - e)).toNat = e
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    show (R : ℤ) - ((((R : ℤ) - i).toNat : ℕ) : ℤ) = i
    omega
  · intro e _
    push_cast
    rfl

end TotalZeroEvalDefectBound

open TotalZeroEvalDefectBound in
theorem torsionSum (hEnergy : ZeroEvalStepDefectBound) (hSections : SectionDegreeLowerBound) (hSumAux : DegreeIndexWeightSum) :
    TotalZeroEvalDefectBound := by
  intro A k E h₀ s
  have hD := hSumAux A _ E.degree2 (finite_basic_data_fiber E h₀) (supportFiltration_eval_boundedBy E h₀)
  have lhs : ∑ ℓ ∈ s, totalZeroEvalDefect A E ℓ * Real.log ℓ = ∑ e ∈ Finset.range (2 * E.degree2),
      ∑ ℓ ∈ s, (A.B.localMapDefect ℓ (EvaluationDefects.ev 0 (e + 1)) (E.product_le_sections (e + 1))).toReal * Real.log ℓ := by
    simp only [totalZeroEvalDefect, Finset.sum_mul]
    exact Finset.sum_comm
  have hz : 0 ≤ ∑ v, A.D (E.z v) := Finset.sum_nonneg fun v _ => A.D_nonneg (E.fin v)
  rw [lhs]
  rcases Nat.eq_zero_or_pos E.degree2 with hR | hR
  · have hDAtZeroOne : A.D (E.eval2 (0, 1)) = 0 := by
      rw [hD, hR]
      simp
    rw [hDAtZeroOne, hR]
    simp only [mul_zero, Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    nlinarith
  · have one : ∀ e ∈ Finset.range (2 * E.degree2),
        ∑ ℓ ∈ s, (A.B.localMapDefect ℓ (EvaluationDefects.ev 0 (e + 1)) (E.product_le_sections (e + 1))).toReal * Real.log ℓ ≤
          (A.dg.deg (E.product_le_sections e) - A.dg.deg (E.product_le_sections (e + 1))) + A.indexWeight
              ((E.eval2 (0, 1)).step ((E.degree2 : ℝ) - e)) +
            4 * sizeLogCost (4 * E.degree2) := fun e he => by
      have step := hEnergy A E h₀ s e
      have exponent_le_vanishing_bound : sizeLogCost (2 * e + 2) ≤ sizeLogCost (4 * E.degree2) :=
          sizeLogCost_mono (by have := Finset.mem_range.1 he; omega)
      linarith
    have hDegreeSumTelescopes : ∑ e ∈ Finset.range (2 * E.degree2), (A.dg.deg (E.product_le_sections e) - A.dg.deg (E.product_le_sections (e + 1))) =
        A.dg.deg (E.product_le_sections 0) - A.dg.deg (E.product_le_sections (2 * E.degree2)) := Finset.sum_range_sub' _ _
    have steps : ∑ e ∈ Finset.range (2 * E.degree2), A.indexWeight ((E.eval2 (0, 1)).step ((E.degree2 : ℝ) - e)) =
        -A.D (E.eval2 (0, 1)) := by
      rw [sum_range_step_eq_sum_Ioc, hD, neg_neg]
    have sum := Finset.sum_le_sum one
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hDegreeSumTelescopes, steps, Finset.sum_const,
        Finset.card_range,
      nsmul_eq_mul] at sum
    push_cast at sum
    have hDegreeSumBound := hSections A E (2 * E.degree2) (by omega) hR
    rw [Finset.sum_neg_distrib] at hDegreeSumBound
    have top := A.dg.nonpos _ (tower_section_generated E 0)
    have hH := one_le_height_of_totalRadius_pos E hR
    have exponent_le_vanishing_bound := tower_error_le hR hH
    have hLogRadiusNonneg : 0 ≤ Real.log (2 * E.H * E.degree2) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ E.H := Nat.one_le_cast.2 hH
      have : (1 : ℝ) ≤ E.degree2 := Nat.one_le_cast.2 hR
      nlinarith)
    have hsq : 0 ≤ (E.degree2 : ℝ) ^ 2 * Real.log (2 * E.H * E.degree2) := mul_nonneg (by positivity) hLogRadiusNonneg
    nlinarith

end ArithmeticCore.NumberFields.BoxEstimates.TowerAuxiliary

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.TowerAuxiliary
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

def SectionEvalLocalHeightLowerBound : Prop :=
  ∀ (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ},
      E.IsAdapted (0, 1) → u ≠ 0 →
    E.IsAdapted ((u : A.F), 1) → A.isFiniteBasic z → LocalModels.IsIntegerStep z R → ∀ e : ℕ,
    padicValInt ℓ u * ((E.generatedFamily e).truncatedLocalPairing 1 z R - z.mean2 * E.rho2 e) -
        2 * R * (A.B.localMapDefect ℓ (EvaluationDefects.ev 0 e) (E.product_le_sections e)).toReal ≤
      A.B.localHeight ℓ ((E.product_le_sections e).map (intMatrixCast A.F (EvaluationDefects.ev u e)))
          ((A.bracket2 ℓ).nu2 ((padicValInt ℓ u : ℝ≥0) • z))

def FiberLocalPairingLowerBound : Prop :=
  ∀ (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ},
      E.IsAdapted (0, 1) → u ≠ 0 →
    E.IsAdapted ((u : A.F), 1) → A.isFiniteBasic z → LocalModels.IsIntegerStep z R →
    padicValInt ℓ u * ((E.h A.mass2).truncatedLocalPairing 1 z R - z.mean2 * ∑ v, (E.z v).mean2) - 2 * R *
        totalZeroEvalDefect A E ℓ ≤
      (A.bracket2 ℓ).b (E.eval2 ((u : A.F), 1)) ((A.bracket2 ℓ).nu2 ((padicValInt ℓ u : ℝ≥0) • z))

end ArithmeticCore.NumberFields.BoxEstimates.TowerAuxiliary

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.TowerAuxiliary
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

def SectionsLeShearedFiberSteps : Prop :=
  ∀ (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k) (s : A.F) (j : ℕ), 2 ≤ k → E.IsAdapted (s, 1) →
    E.product_le_sections (j + 1) ≤ (LocalModels.productSub fun i : Fin (j + 1) =>
      (E.eval2 (s, 1)).step ((E.degree2 : ℝ) - j - (i : ℕ) * k)).map (LocalModels.symPowMatrix !![1, -s; 0, 1] (j + 1))

def ShiftedFiberRelDefectBound : Prop :=
  ∀ (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k) (ℓ : Nat.Primes) (s u : A.CoordPolynomial) (j G : ℕ), 2 ≤ k →
      s ≠ 0 → u ∣ s →
    E.IsAdapted (0, 1) → E.IsAdapted ((s : A.F), 1) →
    (A.bracket2 ℓ).T.rel (A.B.placeImage ℓ ((E.eval2 (0, 1)).step ((E.degree2 : ℝ) - j)))
      (A.B.placeImage ℓ ((E.eval2 ((s : A.F), 1)).step ((E.degree2 : ℝ) - j - G * k)) ⊔
        A.B.op ℓ (Matrix.of fun _ _ : Unit => u ^ G) (A.bracket2 ℓ).T.o) ≤
      A.B.localMapDefect ℓ (EvaluationDefects.ev 0 (j + 1)) (E.product_le_sections (j + 1))

end ArithmeticCore.NumberFields.BoxEstimates.TowerAuxiliary

end

end
