/- Reading edition
Applies moving derivative divisibility to every Taylor term of weight below one to obtain
divisibility of their sum by a lifted variable power.
-/

import P.NumberFields.L.LocalWittApproximationConditions

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.NumberFields
open ArithmeticCore.Gadget (movingDerivativeSupportSpace)
open ArithmeticCore.Gadget.MonicPolynomialData (lowWeightTaylorSum frobeniusRootMatrix frobeniusWeight2)

theorem low_weight_taylor_divisibility (hF : MovingDerivativeDivisibility) : LowWeightTaylorDivisibility := by
  intro p _ K _ r m θ e g P y L U E' N hP hN hLU
  have key : ∀ I ∈ (wittAdditionPullback p (constantDepth 2 (m + 1)) K P).support.filter (fun I => indexWeight p 1 I < 1),
      ∃ R : CoordPolynomial K (auxVarDepth r m), ev K (constantDepth 2 (m + 1))
        ![L, WittVector.map C θ * L + wittVariables p (auxVarDepth r m) K y ^ e * U] (D p K I P) = liftedVariable p K r m y ^ N * R := by
    intro I hI
    have hlt := (Finset.mem_filter.1 hI).2
    have h0 : 0 ≤ indexWeight p 1 I := indexWeight_nonneg (p := p) (fun _ => zero_le_one) I
    refine hF p K r m θ e g P I y L U N hP ?_ hLU
    have : ((e : ℝ) + m + 1) * indexWeight p 1 I ≤ (e + m + 1) := by
      have : (0 : ℝ) ≤ e + m + 1 := by positivity
      nlinarith
    linarith
  choose R hR using key
  classical
  refine ⟨∑ I ∈ (wittAdditionPullback p (constantDepth 2 (m + 1)) K P).support.filter (fun I => indexWeight p 1 I < 1),
    (if hI : I ∈ (wittAdditionPullback p (constantDepth 2 (m + 1)) K P).support.filter (fun I => indexWeight p 1 I < 1) then R I hI else 0) *
      ev K (constantDepth 2 (m + 1)) E' (monomial I 1), ?_⟩
  rw [lowWeightTaylorSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  simp only [hI, ↓reduceDIte]
  rw [hR I hI, mul_assoc]

end ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
