/- Reading edition
Bounds entries of evaluation rows and scaled left inverse matrices, relates p-adic
valuations and log |q| to local defects, and derives degree drops for subspaces mapped by
integer matrices with coprime rows.
-/

import P.NumberFields.Z.ZeroEvaluationAndFiberBoundFramework
import P.NumberFields.G.GenericFiberFiniteIntegerStepsPart3
import P.NumberFields.A.AdaptedEvaluationBoundDefinitions
import P.NumberFields.A.ArithmeticSectionDegreeStatements
import P.NumberFields.F.FrobeniusLiftCompatibilityMirror
import P.NumberFields.V.VolumeAxiomReductionsCombined
import P.Auxiliary.C.CoprimeShiftMatrixLeftInverse
import P.Auxiliary.L.LogarithmicPrimeFactorization

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace TowerComparison
variable {A : LocalExpansionData} {k : ℕ}

theorem local_map_defect_ev_ne_top (E : A.B.IntegralSupportData k) (ℓ : Nat.Primes) (e : ℕ) :
    A.B.localMapDefect ℓ (EvaluationDefects.ev 0 e) (E.product_le_sections e) ≠ ⊤ := by
  have sum := A.dg.summable (EvaluationDefects.ev 0 e) (E.product_le_sections e) (E.word_saturatedFamily_and_sections (fun v => (E.fin v).2) e e).2
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top sum ℓ (by rw [htop, ENNReal.mul_top hℓ])

theorem sum_rel_height_le_tower_bound (rescaledSupportFiber : TowerAuxiliary.ShiftedFiberRelDefectBound) (E : A.B.IntegralSupportData k) {s u : A.CoordPolynomial} {G : ℕ}
    (hk : 2 ≤ k)
    (hs : s ≠ 0) (hu : u ∣ s) (h0 : E.IsAdapted (0, 1)) (h1 : E.IsAdapted ((s : A.F), 1)) (ℓ : Nat.Primes)
    (W : Finset ℤ) :
    ∑ a ∈ W, A.B.frobeniusRelativeValue ℓ (u ^ G) ((E.eval2 (0, 1)).step a)
        ((E.eval2 ((s : A.F), 1)).step ((a : ℝ) - G * k)) ≤
      TowerAuxiliary.totalZeroEvalDefect A E ℓ := by
  set f : ℤ → ℝ := fun a => A.B.frobeniusRelativeValue ℓ (u ^ G) ((E.eval2 (0, 1)).step a)
    ((E.eval2 ((s : A.F), 1)).step ((a : ℝ) - G * k)) with hf
  have hI0 : LocalModels.IsIntegerStep (E.eval2 (0, 1)) E.degree2 := E.supportFiltration_eval_of_adapted h0 ▸ E.supportFiltration_eval_boundedBy h0.1
  have hI1 : LocalModels.IsIntegerStep (E.eval2 ((s : A.F), 1)) E.degree2 := E.supportFiltration_eval_of_adapted h1 ▸ E.supportFiltration_eval_boundedBy h1.1
  have hGkNonneg : (0 : ℝ) ≤ G * k := by positivity
  set I : Finset ℤ := (Finset.range (2 * E.degree2)).image (fun j : ℕ => (E.degree2 : ℤ) - j) with hI
  have hout : ∀ a, a ∉ I → f a = 0 := by
    intro a ha
    rcases le_or_gt a (-(E.degree2 : ℤ)) with h | h
    · have hc : (a : ℝ) ≤ -(E.degree2 : ℝ) := by exact_mod_cast h
      have e0 : (E.eval2 (0, 1)).step (a : ℝ) = ⊤ := by
        have h' := (E.eval2 (0, 1)).anti hc
        rw [hI0.2.1] at h'
        exact top_unique h'
      have e1 : (E.eval2 ((s : A.F), 1)).step ((a : ℝ) - G * k) = ⊤ := by
        have h' := (E.eval2 ((s : A.F), 1)).anti (show (a : ℝ) - G * k ≤ -(E.degree2 : ℝ) by linarith)
        rw [hI1.2.1] at h'
        exact top_unique h'
      simp only [hf, ArithmeticModel2.frobeniusRelativeValue, e0, e1]
      rw [(A.bracket2 ℓ).T.rel_eq_zero_of_le le_sup_left, ENNReal.toReal_zero]
    · have hR : (E.degree2 : ℤ) < a := by
        by_contra h'
        rw [not_lt] at h'
        apply ha
        rw [hI, Finset.mem_image]
        exact ⟨(E.degree2 - a).toNat, Finset.mem_range.2 (by omega), by omega⟩
      have hc : (E.degree2 : ℝ) + 1 ≤ a := by exact_mod_cast hR
      have e0 : (E.eval2 (0, 1)).step (a : ℝ) = ⊥ := by
        have h' := (E.eval2 (0, 1)).anti hc
        rw [hI0.2.2] at h'
        exact le_bot_iff.1 h'
      simp only [hf, ArithmeticModel2.frobeniusRelativeValue, e0]
      rw [(A.bracket2 ℓ).T.rel_eq_zero_of_le (((A.B.placeImage ℓ).mono bot_le).trans le_sup_left), ENNReal.toReal_zero]
  have hFBound : ∀ j ∈ Finset.range (2 * E.degree2),
      f ((E.degree2 : ℤ) - j) ≤ (A.B.localMapDefect ℓ (EvaluationDefects.ev 0 (j + 1)) (E.product_le_sections (j + 1))).toReal := by
    intro j _
    have hStepBound := rescaledSupportFiber A E ℓ s u j G hk hs hu h0 h1
    simp only [hf, ArithmeticModel2.frobeniusRelativeValue]
    push_cast
    exact ENNReal.toReal_mono (local_map_defect_ev_ne_top E ℓ (j + 1)) hStepBound
  calc ∑ a ∈ W, f a = ∑ a ∈ W ∩ I, f a :=
        (Finset.sum_subset Finset.inter_subset_left fun a ha hna =>
          hout a fun hI' => hna (Finset.mem_inter.2 ⟨ha, hI'⟩)).symm
    _ ≤ ∑ a ∈ I, f a :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun a _ _ =>
            ENNReal.toReal_nonneg
    _ = ∑ j ∈ Finset.range (2 * E.degree2), f ((E.degree2 : ℤ) - j) :=
        Finset.sum_image fun x _ y _ hxy => by simpa using hxy
    _ ≤ ∑ j ∈ Finset.range (2 * E.degree2), (A.B.localMapDefect ℓ (EvaluationDefects.ev 0 (j + 1))
        (E.product_le_sections (j + 1))).toReal :=
        Finset.sum_le_sum hFBound
    _ = TowerAuxiliary.totalZeroEvalDefect A E ℓ := rfl

theorem tower_error_le (k R H : ℕ) :
    400 * ((k * R : ℕ) : ℝ) ^ 2 * Real.log (2 * (H : ℝ) * (k * R : ℕ)) ≤
        boxErrorTerm 2000 k R H := by
  have hLogNonneg : 0 ≤ Real.log (2 * (H : ℝ) * (k * R : ℕ)) := by
    have h := Real.log_natCast_nonneg (2 * H * (k * R))
    push_cast at h ⊢
    exact h
  have hsq : (0 : ℝ) ≤ ((k * R : ℕ) : ℝ) ^ 2 := by positivity
  unfold boxErrorTerm
  push_cast at hLogNonneg hsq ⊢
  nlinarith [mul_nonneg hsq hLogNonneg]

end TowerComparison

open TowerComparison in
theorem tower_comparison_holds (hSumAux : TowerAuxiliary.TotalZeroEvalDefectBound) (rescaledSupportFiber : TowerAuxiliary.ShiftedFiberRelDefectBound) : ExistsLevelRelativeHeightBound := by
  intro A k R H N z C q s u G L a₀ hk hs hu hN hsN hL
  have h0 : C.E.IsAdapted (0, 1) := by
    have h := GenericFiberDegreeEstimates.GenericFiberFiniteIntegerStep.agreeOff C (s := 0) fun v e => hN v (by exact_mod_cast e.symm)
    simpa using h
  have h1 : C.E.IsAdapted ((s : A.F), 1) := GenericFiberDegreeEstimates.GenericFiberFiniteIntegerStep.agreeOff C hsN
  have hFiberZero : C.eval2 0 = C.E.eval2 (0, 1) := by simp [LocalExpansionData.SaturatedFiltration.eval2]
  have hRadiusEq : C.E.degree2 = k * R := by simp [LocalModels.Data2.degree2, C.range]
  set heightSum : ℝ := ∑ v, A.D (z v) - A.D (C.eval2 0) + boxErrorTerm 2000 k R H with hSumBound8
  set f : ℤ → ℝ := fun a => A.B.relativeHeightAwayFrom q (u ^ G) ((C.eval2 0).step a)
      ((C.eval2 s).step ((a : ℝ) - G * k)) with hf
  have hsum : ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a ≤ heightSum := by
    classical
    set S := (EffectiveMixedShimuraModelForm.FinitePlace2.supportFunction (Algebra.norm ℤ (u ^ G)).natAbs).erase q with hS
    have hT := hSumAux A C.E h0 S
    rw [hRadiusEq, C.H_eq_map_weight] at hT
    simp only [C.component2] at hT
    calc ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a
        = ∑ ℓ ∈ S, Real.log ℓ * ∑ a ∈ Finset.Ioc a₀ (a₀ + L),
            A.B.frobeniusRelativeValue ℓ (u ^ G) ((C.E.eval2 (0, 1)).step a)
            ((C.E.eval2 ((s : A.F), 1)).step ((a : ℝ) - G * k)) := by
          simp only [hf, ArithmeticModel2.relativeHeightAwayFrom, Finset.mul_sum, LocalExpansionData.SaturatedFiltration.eval2, hS]
          exact Finset.sum_comm
      _ ≤ ∑ ℓ ∈ S, Real.log ℓ * TowerAuxiliary.totalZeroEvalDefect A C.E ℓ :=
          Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left
            (sum_rel_height_le_tower_bound rescaledSupportFiber C.E hk hs hu h0 h1 ℓ _) (Real.log_natCast_nonneg _)
      _ = ∑ ℓ ∈ S, TowerAuxiliary.totalZeroEvalDefect A C.E ℓ * Real.log ℓ :=
          Finset.sum_congr rfl fun ℓ _ => mul_comm _ _
      _ ≤ heightSum := by
          rw [hSumBound8, hFiberZero]
          linarith [tower_error_le k R H]
  have hNonzero : (Finset.Ioc a₀ (a₀ + L)).Nonempty := ⟨a₀ + 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩⟩
  obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le hNonzero (f := fun a => (L : ℝ) * f a)
    (g := fun _ => heightSum) (by
      rw [← Finset.mul_sum, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
      have hc : ((a₀ + L - a₀).toNat : ℝ) = L := by simp
      rw [hc]
      exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
  rw [Finset.mem_Ioc] at ha
  exact ⟨a, ha.1, ha.2, hle⟩

end ArithmeticCore.NumberFields.BoxEstimates

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.TowerAuxiliary
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

end ArithmeticCore.NumberFields.BoxEstimates.TowerAuxiliary

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.TowerAuxiliary
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace EvalDegree

theorem ev_zero_entry_natAbs_le_one (e : ℕ) (k : Unit) (i : Fin e) : (EvaluationDefects.ev 0 e k i).natAbs ≤ 1 := by
  rw [EvaluationDefects.ev_apply]
  rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
  · simp [h]
  · simp [zero_pow h.ne']

end EvalDegree

theorem eval_degree_bound_holds : ∀ (_ : ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates.MatrixMapDegreeBound), ZeroEvalDegreeInequality := by
  intro hEnergyAux A e S hS
  have h := hEnergyAux A (EvaluationDefects.ev 0 e) S 1 hS one_ne_zero (EvalDegree.ev_zero_entry_natAbs_le_one e)
  simp only [Nat.cast_one, Real.log_one, mul_zero, zero_add, Fintype.card_unit,
      Fintype.card_fin] at h
  linarith

end ArithmeticCore.NumberFields.BoxEstimates.TowerAuxiliary

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.TowerAuxiliary
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates AuxiliaryTheory.LocalModels

namespace FiberStep

theorem tower_section_generated (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k) (e : ℕ) : A.B.toEquivariantModel.Generated (E.product_le_sections e) :=
  (E.word_saturatedFamily_and_sections (fun v => (E.fin v).2) e e).2

theorem one_le_max_abs_of_coprime {p : ℤ × ℤ} (h : IsCoprime p.1 p.2) : 1 ≤ max p.1.natAbs p.2.natAbs := by
  by_contra hlt
  have h₁ : p.1 = 0 := by omega
  have h₂ : p.2 = 0 := by omega
  rw [h₁, h₂] at h
  exact not_isCoprime_zero_zero h

theorem eval_row_natAbs_le_pow (p : ℤ × ℤ) (j : ℕ) (u : Unit) (i : Fin (j + 1)) :
    (evalRow p (j + 1) u i).natAbs ≤ max p.1.natAbs p.2.natAbs ^ j := by
  have hi : (i : ℕ) ≤ j := Nat.lt_succ_iff.1 i.2
  have split : j = i + (j + 1 - 1 - i) := by omega
  conv_rhs => rw [split, pow_add]
  simp only [evalRow, Int.natAbs_mul, Int.natAbs_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ _) _)
      (Nat.pow_le_pow_left (le_max_right _ _) _)

theorem map_eval_row_eq_fiber_step (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k) {p : ℤ × ℤ}
    (hp : E.IsAdapted ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) : (E.product_le_sections (j + 1)).map (intMatrixCast A.F (evalRow p (j + 1))) =
      (E.eval2 ((p.1 : A.F), (p.2 : A.F))).step ((E.degree2 : ℝ) - j) := by
  have hidx : E.stepIndex ((E.degree2 : ℝ) - j) = j + 1 := by
    show ((E.degree2 : ℤ) - ⌈(E.degree2 : ℝ) - j⌉ + 1).toNat = j + 1
    have : ⌈(E.degree2 : ℝ) - j⌉ = (E.degree2 : ℤ) - j := by
      rw [show (E.degree2 : ℝ) - j = (((E.degree2 : ℤ) - j : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.eval_step_eq_map hp, hidx]
  exact congrArg (fun t => (E.product_le_sections (j + 1)).map t) (map_evalRow (Int.castRingHom A.F) p (j + 1))

end FiberStep

open FiberStep in
theorem fiber_step_degree_bound_holds : ∀ (_ : ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates.MatrixMapDegreeBound), EvalVolumeUpperBound := by
  intro hEnergyAux A k E p j hcop hp hj
  have pos := one_le_max_abs_of_coprime hcop
  have K := hEnergyAux A (evalRow p (j + 1)) (E.product_le_sections (j + 1)) (max p.1.natAbs p.2.natAbs ^ j)
    (tower_section_generated A E (j + 1)) (pow_ne_zero j (by omega)) (eval_row_natAbs_le_pow p j)
  rw [map_eval_row_eq_fiber_step A E hp j, Fintype.card_fin, Fintype.card_unit, Nat.cast_pow, Real.log_pow] at K
  have hm : sizeLogCost (j + 1 + 1) ≤ sizeLogCost (4 * E.degree2 + 1) := sizeLogCost_mono (by omega)
  have h₀ := sizeLogCost_nonneg (4 * E.degree2 + 1)
  have hK : mapDegreeDefect3 A (E.product_le_sections (j + 1)) (evalRow p (j + 1)) ≤
      FiniteRankModel.size2 ((E.eval2 ((p.1 : A.F), (p.2 : A.F))).step ((E.degree2 : ℝ) - j)) * (j * ht p) + 2 * sizeLogCost
          (j + 1 + 1) := by
    unfold mapDegreeDefect3
    rw [ht, map_eval_row_eq_fiber_step A E hp j]
    exact K
  linarith

end ArithmeticCore.NumberFields.BoxEstimates.TowerAuxiliary

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.TowerAuxiliary
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace CoprimeRow
open ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates.VolumeAxioms

theorem natAbs_mul_le_pow {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (a b : ℕ) :
    ((-β) ^ a * α ^ b).natAbs ≤ M ^ (a + b) := by
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_neg, pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hβ a) (Nat.pow_le_pow_left hα b)

theorem alpha_left_inverse_natAbs_le {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (e : ℕ)
    (j : Fin e)
    (m : Fin (e + 1)) : (LocalModels.alphaScaledLeftInverse α β e j m).natAbs ≤ M ^ (e - 1) := by
  unfold LocalModels.alphaScaledLeftInverse
  split_ifs with h
  · have hm := m.2
    have hj := j.2
    calc _ ≤ M ^ ((m - j - 1 : ℕ) + (e - (m - j) : ℕ)) := natAbs_mul_le_pow hα hβ _ _
      _ = M ^ (e - 1) := by congr 1; omega
  · simp

theorem beta_left_inverse_natAbs_le {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (e : ℕ)
    (j : Fin e)
    (m : Fin (e + 1)) : (LocalModels.betaScaledLeftInverse α β e j m).natAbs ≤ M ^ (e - 1) := by
  unfold LocalModels.betaScaledLeftInverse
  split_ifs with h
  · have hj := j.2
    calc _ ≤ M ^ ((j - m : ℕ) + (e - 1 - (j - m) : ℕ)) := natAbs_mul_le_pow hβ hα _ _
      _ = M ^ (e - 1) := by congr 1; omega
  · simp

variable (A : LocalExpansionData) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem castMatrix_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : intMatrixCast A.F (s * t) =
    intMatrixCast A.F s * intMatrixCast A.F t :=
  Matrix.map_mul (f := Int.castRingHom A.F)

omit [Fintype ι] [Fintype κ] in
theorem int_matrix_cast_smul_one [DecidableEq ι] (q : ℤ) : intMatrixCast A.F (q • (1 : Matrix ι ι ℤ)) =
    (q : A.F) • 1 := by
  ext i j
  simp only [intMatrixCast, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem map_map_scaled_left_inverse [DecidableEq ι] {l : Matrix κ ι ℤ} {t : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1) (S : A.M.Sub ι) : (S.map (intMatrixCast A.F l)).map (intMatrixCast A.F t) = S := by
  rw [SubmoduleModel.Sub.map_map2, ← castMatrix_mul, h, int_matrix_cast_smul_one,
    SubmoduleModel.Sub.map_smul_of_isUnit (Int.cast_ne_zero.2 hq).isUnit, SubmoduleModel.Sub.map_one2]

theorem inf_endo_ker_eq_bot_of_injective [DecidableEq ι] {l : Matrix κ ι ℤ} {t : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1) (S : A.M.Sub ι) :
    S.map (intMatrixCast A.F l) ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast A.F t) (⊥ : A.M.Sub ι) = ⊥ := by
  rw [← SubmoduleModel.Sub.map_inf_comap, SubmoduleModel.Sub.comap_comap2, ← castMatrix_mul, h, int_matrix_cast_smul_one,
    SubmoduleModel.Sub.comap_smul_of_isUnit (Int.cast_ne_zero.2 hq).isUnit, SubmoduleModel.Sub.comap_one, inf_bot_eq,
        SubmoduleModel.Sub.map_bot2]

theorem map_le_comap_ker_diff [DecidableEq ι] {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ}
    (h : t * l = q • 1) (hs : s * l = 1) (S : A.M.Sub ι) :
    S.map (intMatrixCast A.F l) ≤ SubmoduleModel.Sub.comap2 (intMatrixCast A.F t - intMatrixCast A.F (q • s)) (⊥ : A.M.Sub ι) := by
  rw [SubmoduleModel.Sub.map_le_iff_le_comap3, SubmoduleModel.Sub.comap_comap2, ← LocalDefectCongr.intMatrixCast_sub2, ← castMatrix_mul,
      Matrix.sub_mul, h,
    Matrix.smul_mul, hs, sub_self, show intMatrixCast A.F (0 : Matrix ι ι ℤ) =
        0 from Matrix.map_zero _ Int.cast_zero,
    SubmoduleModel.Sub.comap_zero2]
  exact le_top

theorem padicVal_mul_dim_le_defect [DecidableEq ι] (ℓ : Nat.Primes) {l : Matrix κ ι ℤ}
    {t s : Matrix ι κ ℤ} {q : ℤ}
    (hq : q ≠ 0) (h : t * l = q • 1) (hs : s * l = 1) {S : A.M.Sub ι}
    (hX : A.B.toEquivariantModel.Generated (S.map (intMatrixCast A.F l))) :
    padicValInt ℓ q * FiniteRankModel.size2 S ≤ (A.B.localMapDefect ℓ t (S.map (intMatrixCast A.F l))).toReal := by
  have hNonzero : A.B.localMapDefect ℓ t (S.map (intMatrixCast A.F l)) ≠ ∞ := by
    have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
    intro htop
    exact ENNReal.ne_top_of_tsum_ne_top (A.dg.summable t _ hX) ℓ (by
      rw [htop, ENNReal.mul_top hℓ])
  have hMapMapEq : (S.map (intMatrixCast A.F l)).map (intMatrixCast A.F s) = S := by
    simpa using map_map_scaled_left_inverse A one_ne_zero (by rw [hs, one_smul]) S
  have e := local_defect_congr_of_lift frobeniusLift_compat A ℓ t (q • s) (S.map (intMatrixCast A.F l)) (map_le_comap_ker_diff A h hs S)
  rw [e, local_defect_smul_of_lift frobeniusLift_compat A ℓ q s _ hq, hMapMapEq] at hNonzero ⊢
  rw [ENNReal.toReal_add (fun h' => hNonzero (by rw [h', top_add])) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (FiniteRankModel.dim_nonneg _))]
  exact le_add_of_nonneg_left ENNReal.toReal_nonneg

theorem dim_mul_log_le_torsion [DecidableEq ι] {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1)
    (hs : s * l = 1) {S : A.M.Sub ι} (hX : A.B.toEquivariantModel.Generated (S.map (intMatrixCast A.F l))) :
    FiniteRankModel.size2 S * Real.log |(q : ℝ)| ≤ A.B.tau2 t (S.map (intMatrixCast A.F l)) := by
  have hsum : Summable fun ℓ : Nat.Primes =>
      Real.log ℓ * (A.B.localMapDefect ℓ t (S.map (intMatrixCast A.F l))).toReal := by
    refine (ENNReal.summable_toReal (A.dg.summable t _ hX)).congr fun ℓ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]
  refine hasSum_le (fun ℓ => ?_) ((hasSum_log_mul_padicValInt q).mul_left (FiniteRankModel.size2 S)) hsum.hasSum
  have := mul_le_mul_of_nonneg_left (padicVal_mul_dim_le_defect A ℓ hq h hs hX) (Real.log_natCast_nonneg ℓ)
  linarith

theorem mul_le_mul_sub_pred_mul (e : ℕ) {L m : ℝ} (hL : e = 0 → L = 0) :
    L * m ≤ L * (e * m) - L * (((e - 1 : ℕ) : ℝ) * m) := by
  rcases e with _ | e
  · simp [hL rfl]
  · rw [Nat.add_sub_cancel]
    push_cast
    linarith

theorem deg_map_le_of_scaled_inverse (hEnergyAux : ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates.MatrixMapDegreeBound) {e : ℕ}
    {l : Matrix (Fin (e + 1)) (Fin e) ℤ}
    {s t : Matrix (Fin e) (Fin (e + 1)) ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * l = 1)
    (h : t * l = c ^ e • 1)
    (hb : ∀ k i, (t k i).natAbs ≤ c.natAbs ^ (e - 1)) {S : A.M.Sub (Fin e)}
    (hS : A.B.toEquivariantModel.Generated S) :
    A.dg.deg (S.map (intMatrixCast A.F l)) ≤ A.dg.deg S - FiniteRankModel.size2 S * Real.log (c.natAbs : ℝ) + 2 * sizeLogCost
        (2 * e + 1) := by
  have hX : A.B.toEquivariantModel.Generated (S.map (intMatrixCast A.F l)) := SubmoduleModel.Generated.map _ hS
  have hq : c ^ e ≠ 0 := pow_ne_zero e hc
  have K := hEnergyAux A t (S.map (intMatrixCast A.F l)) (c.natAbs ^ (e - 1)) hX
      (pow_ne_zero _ (Int.natAbs_ne_zero.2 hc)) hb
  rw [inf_endo_ker_eq_bot_of_injective A hq h, map_map_scaled_left_inverse A hq h, (deg_bot_top_zero A).1, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_pow, Real.log_pow] at K
  have T := dim_mul_log_le_torsion A hq h hs hX
  rw [Int.cast_pow, abs_pow, Real.log_pow, ← Int.cast_abs, ← Int.natCast_natAbs,
      Int.cast_natCast] at T
  have hm := mul_le_mul_sub_pred_mul e (L := FiniteRankModel.size2 S) (m := Real.log (c.natAbs : ℝ)) fun he => by
    subst he
    rw [SubmoduleModel.Sub.eq_of_isEmpty S ⊥, FiniteRankModel.dim_bot]
  have card : e + 1 + e = 2 * e + 1 := by omega
  rw [card] at K
  nlinarith

end CoprimeRow

open CoprimeRow in
theorem coprime_eval_degree_bound_holds : ∀ (_ : ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates.MatrixMapDegreeBound), ShiftDegreeUpperBound := by
  intro hEnergyAux A p e S hcop hS
  obtain ⟨s, hs⟩ := LocalModels.exists_leftInverse_shiftMatrix hcop.symm.neg_right e
  rcases le_total p.1.natAbs p.2.natAbs with h | h
  · have hc : p.2 ≠ 0 := fun h₀ => by
      have : p.1 = 0 := by rw [h₀] at h; omega
      rw [this, h₀] at hcop
      exact not_isCoprime_zero_zero hcop
    have K := deg_map_le_of_scaled_inverse A hEnergyAux hc hs (LocalModels.alphaScaledLeftInverse_mul_shiftMatrix _ _ e)
      (alpha_left_inverse_natAbs_le le_rfl (by rw [Int.natAbs_neg]; exact h) e) hS
    rw [ht, max_eq_right h]
    exact K
  · have hc : -p.1 ≠ 0 := fun h₀ => by
      have h₁ : p.1 = 0 := neg_eq_zero.1 h₀
      have : p.2 = 0 := by rw [h₁] at h; omega
      rw [h₁, this] at hcop
      exact not_isCoprime_zero_zero hcop
    have K := deg_map_le_of_scaled_inverse A hEnergyAux hc hs (LocalModels.betaScaledLeftInverse_mul_shiftMatrix _ _ e)
      (beta_left_inverse_natAbs_le (M := (-p.1).natAbs) (by rw [Int.natAbs_neg]; exact h) le_rfl e) hS
    rw [ht, max_eq_left h]
    rwa [Int.natAbs_neg] at K

end ArithmeticCore.NumberFields.BoxEstimates.TowerAuxiliary

end

end
