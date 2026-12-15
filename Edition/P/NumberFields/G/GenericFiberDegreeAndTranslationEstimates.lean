/- Reading edition
Constructs saturated filtrations from bounded integer matrices and develops generic fiber
degree formulas and estimates using evaluation rows, shifts, and symmetric powers of
translations.
-/

import P.NumberFields.R.RelativeHeightAndFiberEstimateStatements
import P.NumberFields.G.GenericFiberFinitenessAndDegreeStatements
import P.NumberFields.A.ArithmeticSectionDegreeStatements
import P.Auxiliary.S.SymmetricPowersAndProjectiveCharts
import P.Auxiliary.S.SymmetricPowerJetAndSectionSpaces

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination
    ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace IntegralSupportDataExist

theorem branch_matrix_det_one (N : ℤ) : (ClassWordReduction.branchSpace N).det = 1 := by
  simp [ClassWordReduction.branchSpace, Matrix.det_fin_two_of]

theorem branch_matrix_height_le {N : ℤ} {H : ℕ} (hN : |N| ≤ H) (hH : 1 ≤ H) :
    matrixHeight (ClassWordReduction.branchSpace N) ≤ H := by
  unfold matrixHeight
  refine Finset.sup_le fun p _ => ?_
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [ClassWordReduction.branchSpace]
  all_goals first | exact hH | (rw [Int.abs_eq_natAbs] at hN; exact_mod_cast hN)

theorem branch_first_rows_pairwise_independent {F : Type} [Field F] [CharZero F] {k : ℕ} {N : Fin k → ℤ}
    (hN : Function.Injective N) :
    Pairwise fun v w => intMatrixCast F (ClassWordReduction.branchSpace (N v)) 0 0 * intMatrixCast F
        (ClassWordReduction.branchSpace (N w)) 0 1 ≠
      intMatrixCast F (ClassWordReduction.branchSpace (N v)) 0 1 * intMatrixCast F (ClassWordReduction.branchSpace (N w)) 0 0 := by
  intro v w hvw h
  simp [ClassWordReduction.branchSpace, intMatrixCast] at h
  exact hvw (hN h).symm

end IntegralSupportDataExist

open IntegralSupportDataExist in
theorem exists_integral_support_data : IntegralSupportDataExist := by
  intro A k R H N z hN hle hH hz
  exact ⟨{ E := { g := fun v => intMatrixCast A.F (ClassWordReduction.branchSpace (N v))
                  det := fun v => by rw [← Int.cast_det, branch_matrix_det_one, Int.cast_one]; exact one_ne_zero
                  pairwise_first_rows_independent := branch_first_rows_pairwise_independent hN
                  z := z
                  R := fun _ => R
                  int := fun v => (hz v).2
                  mappedLift := fun v => ClassWordReduction.branchSpace (N v)
                  cast := fun _ => rfl
                  one := fun v => branch_matrix_det_one (N v)
                  fin := fun v => (hz v).1
                  H := H
                  bound := fun v => branch_matrix_height_le (hle v) hH }
           mappedLift := fun _ => rfl
           component2 := fun _ => rfl
           range := fun _ => rfl
           H_eq_map_weight := rfl
           inj := hN
           le := hle }⟩

end ArithmeticCore.NumberFields.BoxEstimates

end

end

section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination
    ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates AuxiliaryTheory.LocalModels

namespace GenericFiberDegreeSum

theorem mem_unit_interval_iff_ceil_eq {R j : ℕ} {a : ℝ} : a ∈ Set.Ioc ((R : ℝ) - j - 1) (R - j) ↔ ⌈a⌉ =
    (R : ℤ) - j := by
  rw [Int.ceil_eq_iff, Set.mem_Ioc]
  push_cast
  rfl

theorem generic_fiber_index_eq_indicator_sum (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k)
    {p : A.F × A.F} (hp : E.IsAdapted p) (a : ℝ) :
    A.indexWeight ((E.eval2 p).step a) = ∑ j ∈ Finset.range (2 * E.degree2),
      (Set.Ioc ((E.degree2 : ℝ) - j - 1) (E.degree2 - j)).indicator
        (fun _ => A.indexWeight ((E.product_le_sections (j + 1)).map (evalRow p (j + 1)))) a := by
  rw [E.eval_step_eq_map hp]
  simp only [Set.indicator_apply, mem_unit_interval_iff_ceil_eq]
  have hidx : E.stepIndex a = ((E.degree2 : ℤ) - ⌈a⌉ + 1).toNat := rfl
  generalize E.stepIndex a = e at hidx ⊢
  by_cases h1 : (E.degree2 : ℤ) < ⌈a⌉
  · obtain rfl : e = 0 := by omega
    rw [Finset.sum_eq_zero fun j _ => ite_eq_right (by omega), SubmoduleModel.Sub.eq_of_isEmpty (E.product_le_sections 0) ⊥,
        SubmoduleModel.Sub.map_bot2,
      A.deg_bot]
  by_cases h2 : ⌈a⌉ ≤ -(E.degree2 : ℤ)
  · rw [Finset.sum_eq_zero fun j hj => ite_eq_right (by simp at hj; omega),
        E.eval_sections_eq_top hp (by omega), A.deg_top]
  · obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
    rw [Finset.sum_eq_single_of_mem j (by simp; omega) fun i _ hi => ite_eq_right (by omega),
        ite_eq_left (by omega)]

end GenericFiberDegreeSum

open GenericFiberDegreeSum in
theorem generic_fiber_degree_sum : GenericFiberDegreeSum := by
  intro A k E p hp
  rw [LocalExpansionData.D, funext (generic_fiber_index_eq_indicator_sum A E hp), integral_finsetSum _ fun j _ =>
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const measure_Ioc_lt_top.ne)]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ => ?_)
  rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc, smul_eq_mul]
  norm_num

end ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates

end

end

noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates
open AuxiliaryTheory ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

theorem degree_fin_zero_eq_zero : EmptyCoordinateDegreeZero := by
  intro A S
  rw [SubmoduleModel.Sub.eq_of_isEmpty S ⊥]
  have hsum : A.dg.deg (⊥ : A.M.Sub (Unit ⊕ Fin 0)) =
      A.dg.deg (⊥ : A.M.Sub Unit) + A.dg.deg (⊥ : A.M.Sub (Fin 0)) := by
    rw [← A.dg.blockSum ⊥ ⊥ (SubmoduleModel.Generated.bot _) (SubmoduleModel.Generated.bot _), SubmoduleModel.Sub.prod_bot_bot]
  have hBotDegreeEq : A.dg.deg (⊥ : A.M.Sub (Unit ⊕ Fin 0)) = A.dg.deg (⊥ : A.M.Sub Unit) := by
    rw [← A.dg.reindex (Equiv.sumEmpty Unit (Fin 0)).symm ⊥ (SubmoduleModel.Generated.bot _), SubmoduleModel.Sub.map_bot2]
  linarith

end ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates
open AuxiliaryTheory NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates
    AuxiliaryTheory.LocalModels Polynomial

namespace TranslatedEvaluationDegreeBound

variable {K : Type} [Field K]

def finSuccEquivUnitSum (e : ℕ) : Fin (e + 1) ≃ Unit ⊕ Fin e where
  toFun i := Fin.cases (Sum.inl ()) Sum.inr i
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv x := by rcases x with _ | j <;> simp

theorem split_symm_matrix_mul_split (e : ℕ) : equivMatrix K (finSuccEquivUnitSum e).symm * equivMatrix K
    (finSuccEquivUnitSum e) = 1 := by
  ext i j
  simp [Matrix.mul_apply, equivMatrix, Matrix.one_apply, eq_comm]

theorem split_matrix_mul_split_symm (e : ℕ) : equivMatrix K (finSuccEquivUnitSum e) * equivMatrix K
    (finSuccEquivUnitSum e).symm = 1 := by
  ext i j
  simp [Matrix.mul_apply, equivMatrix, Matrix.one_apply, eq_comm]

theorem proj_left_mul_split_eq_eval_row (e : ℕ) :
    intMatrixCast K (projLeft Unit (Fin e)) * equivMatrix K (finSuccEquivUnitSum e) = evalRow ((0 : K), 1) (e + 1) := by
  ext u i
  cases i using Fin.cases <;> simp [Matrix.mul_apply, projLeft, equivMatrix, finSuccEquivUnitSum, evalRow, intMatrixCast]

theorem split_symm_mul_incl_right_eq_shift (e : ℕ) :
    equivMatrix K (finSuccEquivUnitSum e).symm * intMatrixCast K (inclRight Unit (Fin e)) = shiftMatrix (1 : K) 0 e := by
  ext i j
  simp [Matrix.mul_apply, inclRight, equivMatrix, finSuccEquivUnitSum, shiftMatrix, intMatrixCast, Fin.ext_iff, eq_comm]
  split_ifs <;> simp_all

theorem sym_pow_translation_entry (a : K) (n : ℕ) (i j : Fin n) :
    symPowMatrix (shearMatrix4 a) n i j = ((X + C a) ^ (j : ℕ)).coeff i := by
  simp [symPowMatrix, linearForm, shearMatrix4]

theorem sym_pow_translation_mul_neg (a : K) (n : ℕ) :
    symPowMatrix (shearMatrix4 a) n * symPowMatrix (shearMatrix4 (-a)) n = 1 := by
  rw [← symPowMatrix_mul, ← symPowMatrix_one n]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shearMatrix4]

theorem sym_pow_neg_translation_mul_pos (a : K) (n : ℕ) :
    symPowMatrix (shearMatrix4 (-a)) n * symPowMatrix (shearMatrix4 a) n = 1 := by
  simpa using sym_pow_translation_mul_neg (-a) n

theorem symPowMatrix_mul_shiftMatrix (a : K) (e : ℕ) :
    symPowMatrix (shearMatrix4 a) (e + 1) * shiftMatrix (1 : K) 0 e = shiftMatrix 1 a e * symPowMatrix (shearMatrix4 a) e := by
  ext i j
  have hDegLt : ((X + C a) ^ (j : ℕ)).natDegree < e := by
    rw [natDegree_pow, natDegree_X_add_C]
    simp
  have lhs : (symPowMatrix (shearMatrix4 a) (e + 1) * shiftMatrix (1 : K) 0 e) i j =
      ((X + C a) ^ ((j : ℕ) + 1)).coeff i := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j.succ]
    · simp [sym_pow_translation_entry, shiftMatrix]
    · intro k _ hk
      have : (k : ℕ) ≠ j + 1 := fun h => hk (Fin.ext (by simpa using h))
      simp [shiftMatrix, this]
    · simp
  rw [lhs, pow_succ', Matrix.mul_apply]
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' ((X + C a) ^ (j : ℕ)) hDegLt, Finset.mul_sum,
                finsetSum_coeff]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sym_pow_translation_entry, shiftMatrix_eq_multMatrix, multMatrix, mul_left_comm, coeff_C_mul, mul_comm]
  simp

end TranslatedEvaluationDegreeBound

open TranslatedEvaluationDegreeBound

theorem translated_evaluation_degree_bound : TranslatedEvaluationDegreeBound := by
  intro A k E s hs e
  have hσ : ∀ n, toFieldMatrix (symPowMatrix (shearMatrix4 s) n) = symPowMatrix (shearMatrix4 (s : A.F)) n := by
    intro n
    rw [toFieldMatrix, map_symPowMatrix]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [shearMatrix4]
  have hGenerated : ∀ n, A.B.toEquivariantModel.Generated (E.product_le_sections n) :=
      fun n => (E.word_saturatedFamily_and_sections (fun v => (E.fin v).2) n n).2
  have hGenE : A.B.toEquivariantModel.Generated (shearedSections E s (e + 1)) := SubmoduleModel.Generated.map _ (hGenerated _)
  have hGenMap : A.B.toEquivariantModel.Generated ((shearedSections E s (e + 1)).map (equivMatrix A.F (finSuccEquivUnitSum e))) :=
    SubmoduleModel.Generated.map _ hGenE
  have hCut := A.dg.cut _ hGenMap
  have hTailBound := A.dg.reindex (finSuccEquivUnitSum e) _ hGenE
  have hZero12 : 0 ≤ A.B.tau2 (projLeft Unit (Fin e))
      ((shearedSections E s (e + 1)).map (equivMatrix A.F (finSuccEquivUnitSum e))) :=
    tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have hAdditionEstimate : ((shearedSections E s (e + 1)).map (equivMatrix A.F (finSuccEquivUnitSum e))).map
      (intMatrixCast A.F (projLeft Unit (Fin e))) =
      (E.product_le_sections (e + 1)).map (evalRow ((s : A.F), 1) (e + 1)) := by
    rw [shearedSections, hσ, SubmoduleModel.Sub.map_map2, SubmoduleModel.Sub.map_map2, proj_left_mul_split_eq_eval_row,
        evalRow_mul_symPowMatrix]
    simp [shearMatrix4]
  have hoff : E.IsAdapted (-(s : A.F), -1) := by
    refine ⟨fun h => by simpa using congrArg Prod.snd h, fun v => ?_⟩
    have h := hs.2 v
    simp only [LocalModels.Data2.ratio_scalar_descends] at h ⊢
    intro h'
    exact h (by linear_combination -h')
  have hFlat3 : ((shearedSections E s (e + 1)).map (equivMatrix A.F (finSuccEquivUnitSum e))).comap2
      (intMatrixCast A.F (inclRight Unit (Fin e))) =
      shearedSections E s e := by
    rw [SubmoduleModel.Sub.map_eq_comap_of_inverse (split_matrix_mul_split_symm e) (split_symm_matrix_mul_split e),
        SubmoduleModel.Sub.comap_comap2,
      split_symm_mul_incl_right_eq_shift, shearedSections, shearedSections, hσ, hσ,
      SubmoduleModel.Sub.map_eq_comap_of_inverse (sym_pow_translation_mul_neg _ _) (sym_pow_neg_translation_mul_pos _ _),
      SubmoduleModel.Sub.map_eq_comap_of_inverse (sym_pow_translation_mul_neg _ _) (sym_pow_neg_translation_mul_pos _ _),
      SubmoduleModel.Sub.comap_comap2, symPowMatrix_mul_shiftMatrix, ← SubmoduleModel.Sub.comap_comap2,
          LocalModels.Data2.sections_comap_linear _ hoff]
  have hcard : ((Fintype.card (Unit ⊕ Fin e) : ℕ) : ℝ) = e + 1 := by simp [add_comm]
  rw [hTailBound, hAdditionEstimate, hFlat3, hcard] at hCut
  unfold LocalExpansionData.indexWeight
  linarith

end ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates

end

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates
open AuxiliaryTheory NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates
    AuxiliaryTheory.LocalModels

namespace SymPowTranslationDegreeBound

variable {F : Type} [Field F] [NumberField F]

theorem translation_mul_neg_eq_one {R : Type} [CommRing R] (s : R) : shearMatrix4 s * shearMatrix4 (-s) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shearMatrix4, Matrix.mul_apply, Fin.sum_univ_two]

theorem sym_pow_translation_mul_vec_injective {R : Type} [CommRing R] (s : R) (e : ℕ) :
    Function.Injective (symPowMatrix (shearMatrix4 s) e).mulVec := by
  have h : symPowMatrix (shearMatrix4 (-s)) e * symPowMatrix (shearMatrix4 s) e = 1 := by
    rw [← symPowMatrix_mul, translation_mul_neg_eq_one, symPowMatrix_one]
  intro v w hvw
  have := congrArg (symPowMatrix (shearMatrix4 (-s)) e).mulVec hvw
  simpa only [Matrix.mulVec_mulVec, h, Matrix.one_mulVec] using this

theorem house_pow_mul_nat_mul_one_pow_le (s : 𝓞 F) (p n q : ℕ) :
    house (((s ^ p * (n : 𝓞 F) * 1 ^ q : 𝓞 F)) : F) ≤ n * house (s : F) ^ p := by
  have : ((s ^ p * (n : 𝓞 F) * 1 ^ q : 𝓞 F) : F) = (n : F) * (s : F) ^ p := by
    push_cast
    ring
  rw [this, house_nat_mul]
  gcongr
  exact (house_pow _ _).le

theorem log_house_sym_pow_translation_le (s : 𝓞 F) (e : ℕ) (k i : Fin e) :
    logHouse (symPowMatrix (shearMatrix4 s) e k i) ≤ e * (Real.log 2 + logHouse s) := by
  set m : ℝ := max 1 (house (s : F)) with hm
  have hm1 : 1 ≤ m := le_max_left _ _
  have hCoeffEq : symPowMatrix (shearMatrix4 s) e k i =
      s ^ ((i : ℕ) - k) * ((i : ℕ).choose k : 𝓞 F) * 1 ^ (e - 1 - i) :=
    FourPointHeights.symPowMatrix_triangular_apply s 1 k i
  have hch : ((i : ℕ).choose k : ℝ) ≤ 2 ^ e := by
    have h1 := Nat.choose_le_two_pow (i : ℕ) k
    have h2 : 2 ^ (i : ℕ) ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) i.2.le
    exact_mod_cast h1.trans h2
  have hHousePowLe : house (s : F) ^ ((i : ℕ) - k) ≤ m ^ e :=
    (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ hm1 (by omega))
  have hB : 1 ≤ 2 ^ e * m ^ e := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_pow₀ hm1)
  have hle : max 1 (house ((symPowMatrix (shearMatrix4 s) e k i : 𝓞 F) : F)) ≤ 2 ^ e * m ^ e := by
    refine max_le hB ?_
    rw [hCoeffEq]
    refine (house_pow_mul_nat_mul_one_pow_le s _ _ _).trans ?_
    exact mul_le_mul hch hHousePowLe (pow_nonneg (house_nonneg _) _) (by positivity)
  have hLogLe := Real.log_le_log (by positivity) hle
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hLogLe
  unfold logHouse
  rw [← hm]
  linarith

end SymPowTranslationDegreeBound

theorem sym_pow_translation_degree_bound : SymPowTranslationDegreeBound := by
  intro A s e S hS
  have h := A.dg.injectiveMulVecBound (symPowMatrix (shearMatrix4 s) e) S (e * (Real.log 2 + logHouse s)) hS
    (SymPowTranslationDegreeBound.sym_pow_translation_mul_vec_injective s e)
        (SymPowTranslationDegreeBound.log_house_sym_pow_translation_le s e)
  rwa [Fintype.card_fin] at h

end ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates

end

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates
open AuxiliaryTheory ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace EvaluationGraphDegreeBound

theorem cast_proj_left_eq_from_cols (K : Type) [Field K] (ι κ : Type) [DecidableEq ι] :
    intMatrixCast K (projLeft ι κ) = Matrix.fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K) := by
  ext i (j | j) <;> simp [projLeft, Matrix.one_apply, eq_comm]

theorem mul_log_two_le_sizeLogCost (m : ℕ) : m * Real.log 2 ≤ sizeLogCost m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [sizeLogCost]
  · refine mul_le_mul_of_nonneg_left (Real.log_le_log two_pos ?_) (Nat.cast_nonneg m)
    have : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
    linarith

end EvaluationGraphDegreeBound

open EvaluationGraphDegreeBound in
theorem evaluation_graph_degree_bound : EvaluationGraphDegreeBound := by
  intro A ι κ _ _ _ _ t Λ hΛ
  set X := SupportReduction.evalGraphClosure (intMatrixCast A.F t) Λ
  have hX : A.B.toEquivariantModel.Generated X :=
    SubmoduleModel.Generated.inf (SubmoduleModel.Generated.blockSum (SubmoduleModel.Generated.top ι) hΛ)
        (SubmoduleModel.Generated.comap _ (SubmoduleModel.Generated.bot κ))
  have cut := A.dg.cut X hX
  have hMapEq : X.map (intMatrixCast A.F (projLeft ι κ)) = Λ.comap2 (intMatrixCast A.F t) := by
    rw [cast_proj_left_eq_from_cols]; exact SupportReduction.map_fst_graph _ _
  have hbot : A.dg.deg (X.comap2 (intMatrixCast A.F (inclRight ι κ)) : A.M.Sub κ) ≤ 0 :=
    A.dg.nonpos _ (SubmoduleModel.Generated.comap _ hX)
  have hZero12 : 0 ≤ A.B.tau2 (projLeft ι κ) X :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
        ENNReal.toReal_nonneg
  have hCut2 := mul_log_two_le_sizeLogCost (Fintype.card ι + Fintype.card κ)
  rw [hMapEq, Fintype.card_sum] at cut
  push_cast at hCut2 cut
  linarith

end ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates

end

end
