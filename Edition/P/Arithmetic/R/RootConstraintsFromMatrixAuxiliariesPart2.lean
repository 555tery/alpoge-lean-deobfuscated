/- Reading edition
Combines a moving derivative exponent bound with the index weight conversion to turn
matrix auxiliary polynomials into nonzero polynomials satisfying root constraints.
-/

module
public import P.Arithmetic.M.MovingCoordinateReductionStatementsPart2
import P.CoordinateModels.S.SectorMatrixVanishingOrder

@[expose] public section

noncomputable section
namespace ArithmeticCore.Gadget.LocalCertificateExistence
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem matrix_to_root_auxiliary_existence (hL : MovingDerivativeExponentBound) (hD : IndexWeightSlotWeightFormula) : MatrixToRootAuxiliaryExistence := by
  intro q c m l hc p _ K _ _ _ θ r T hr hT
  obtain ⟨P, hP⟩ := hc p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K (fun v => parameterMatrix (θ v))
  obtain ⟨Q, rfl⟩ := SectorVanishing.exists_rename_eq_of_supported hP.supp
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hTPowNonneg : (0 : ℝ) ≤ T * (p : ℝ) ^ m := by positivity
  refine ⟨Q, fun h => hP.ne (by rw [h, map_zero]), ?_⟩
  simp only [rootConstraintSpace, Submodule.mem_inf, Submodule.mem_iInf]
  refine ⟨mem_weightAtMost_iff.2 fun a ha => ?_, fun v e he hEval => ?_⟩
  · have hinj : Function.Injective fun v : CoordIndex (constantDepth 2 (m + 1)) => v.1 := Subtype.val_injective
    have h := hP.deg _ (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha)
    rw [hD, div_le_iff₀ hq]
    refine (Nat.cast_le.2 h).trans ?_
    push_cast
    nlinarith
  · simp only [movingDerivativeSupportSpace, Submodule.mem_iInf, Submodule.mem_comap]
    intro I
    refine (mem_restrictSupport_iff K).2 fun a ha => ?_
    have h := hL p K m q θ _ _ _ Q hP v e (Nat.not_dvd_of_pos_of_lt he (hEval.trans_lt hr)) I a ha
    rw [tsub_le_iff_right, tsub_le_iff_right] at h
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    have hce : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg hTPowNonneg (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    change _ ≤ _
    rw [SectorVanishing.indexWeight_constantDepth, le_div_iff₀ hq, sub_mul, mul_assoc _ (_ / _), div_mul_cancel₀ _ hq.ne']
    push_cast
    nlinarith

end ArithmeticCore.Gadget.LocalCertificateExistence
