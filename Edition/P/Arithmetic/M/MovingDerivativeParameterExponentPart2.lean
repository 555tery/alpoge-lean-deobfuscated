/- Reading edition
Verifies an explicit inverse for the parameter matrix and uses the moving coordinate
action formula to bound parameter exponents in evaluated derivative supports.
-/

module
public import P.Arithmetic.M.MovingCoordinateReductionStatementsPart2
public import P.CoordinateModels.S.SectorMatrixVanishingOrder

@[expose] public section

noncomputable section
namespace ArithmeticCore.Gadget.LocalCertificateExistence
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace MovingDerivativeExponentBound

theorem parameter_matrix_mul_inverse {A : Type} [CommRing A] (θ : A) : parameterMatrix θ * !![-θ, 1; 1, 0] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [parameterMatrix]

end MovingDerivativeExponentBound

theorem exponent_bound_of_action_formula (hF : MovingCoordinatesActionFormula) : MovingDerivativeExponentBound := by
  intro p _ K _ _ _ m q θ μ₁ μ₂ T Q hP v e he I a ha
  have : Infinite (SectorVanishing.Orthogonal2 K m) :=
    Infinite.of_injective _ (algebraMap K (SectorVanishing.Orthogonal2 K m)).injective
  refine SectorVanishing.le_exponent_of_X_pow_dvd_frac ?_ ha
  have hNe : ∀ l : Fin 3, l ≠ 1 → (⟨(l, 0), Nat.succ_pos m⟩ : CoordIndex (constantDepth 3 (m + 1))) ≠ parameterCoord m :=
    fun l hl h => hl (congrArg (fun w : CoordIndex (constantDepth 3 (m + 1)) => w.1.1) h)
  rw [ev_map_eq, hF p K m _ (SectorVanishing.parameterSplitFrac K m) (θ v) e]
  refine SectorVanishing.X_pow_dvd_ev_deriv hP v (MovingDerivativeExponentBound.parameter_matrix_mul_inverse (θ v)) he ?_ ?_ ?_ I
  · rw [SectorVanishing.wittVariables_coeff_zero_map]; exact SectorVanishing.parameterSplitFrac_X
  · rw [SectorVanishing.wittVariables_coeff_zero_map]; exact SectorVanishing.parameterSplitFrac_eval_zero_ne (hNe 2 (by decide))
  · rw [SectorVanishing.wittVariables_coeff_zero_map]; exact SectorVanishing.parameterSplitFrac_eval_zero_ne (hNe 0 (by decide))

end ArithmeticCore.Gadget.LocalCertificateExistence
