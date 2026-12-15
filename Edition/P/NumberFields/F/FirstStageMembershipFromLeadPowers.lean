/- Reading edition
Combines the lead power decomposition with the explicit initial stage weight formula and
auxiliary membership hypotheses to establish first stage membership.
-/

import P.NumberFields.F.FirstStageAndNumeratorConditions
import P.Arithmetic.F.FirstStageWittNullMembership

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.CoordDual
open ArithmeticCore.Gadget (rootAuxiliaryProductSpace initialNumeratorDegree betaWeightDiscount auxiliaryDegreeAllowance initialVanishingOrder numeratorPower annihilatingPolynomialDegreeBound stageThreshold)
open ArithmeticCore.Gadget.MonicPolynomialData (stageDegreeBound)
open ArithmeticCore.Gadget.MonicPolynomialData.AnnihilationReduction (mem_weight_at_most_of_le21 mem_submodule_mul_of_le5 weight_at_most_mono20 frobenius_lift_X_mem_weight_at_most_one5 mem_null_succ3 instance_size_lower_bounds)

private theorem stage_weight_zero_eq_discounted (q r s l m κ : ℕ) (τ : Constraint r → ℝ) :
    stageThreshold 1 q r s l m κ (τ ∘ embedSquarefreeConstraint r) 0 =
      (initialNumeratorDegree q s l m + auxiliaryDegreeAllowance s l m) * binaryWeightBound q r τ - betaWeightDiscount r s l m * τ Constraint.beta := by
  simp only [stageThreshold, ArithmeticCore.Gadget.binaryWeightBound, binaryWeightBound, Function.comp_apply, Nat.cast_one, one_mul]
  rfl

theorem first_stage_membership2 : MainMembershipStatement := by
  intro hSat hSecondInput hEvalEq hThirdInput hAux q s l m κ r k hq hr hl hk p _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM h δ hh hδ hFrob τ hτ
  obtain ⟨-, hS2, -⟩ := instance_size_lower_bounds (d := 1) (s := s) (l := l) (m := m) (κ := κ) le_rfl hq hr
  obtain ⟨n, hn2, A, h1, h2⟩ := hAux hSat hSecondInput hEvalEq hThirdInput q s l m κ r k hq hr hl hk p (PrimeCoordinates.PrimeFieldClosure p) g₀ θ s₀ n₀ M
    hg₀ hθ hs₀ hn₀ hM h δ hh hδ hFrob
  have hc : 16 * stageDegreeBound q r s l m κ ≤ annihilatingPolynomialDegreeBound 1 q r s l m κ := by unfold stageDegreeBound; omega
  have hFourLeK : (4 * stageDegreeBound q r s l m κ : ℝ) ≤ k := by exact_mod_cast (show 4 * stageDegreeBound q r s l m κ ≤ k by omega)
  have hN : (2 * stageDegreeBound q r s l m κ : ℝ) + betaWeightDiscount r s l m + κ ≤ ((annihilatingPolynomialDegreeBound 1 q r s l m κ / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * stageDegreeBound q r s l m κ + betaWeightDiscount r s l m + κ ≤ annihilatingPolynomialDegreeBound 1 q r s l m κ / 2 by omega)
  have hMemSet : ∀ j, hn2 j ∈ stageSubmodule3 p q s l m κ r k g₀ θ s₀ n₀ M τ 1 := fun j => by
    obtain ⟨-, hd, hCoeff, hlead⟩ := h2 j
    refine mem_null_succ3 (j := 0) (γ := stageThreshold 1 q r s l m κ (τ ∘ embedSquarefreeConstraint r))
      (mem_weight_at_most_of_le21 hd (by linarith)) ?_ fun _ => mem_submodule_mul_of_le5 le_sup_left (weight_at_most_mono20 hFourLeK) hlead
    rw [stage_weight_zero_eq_discounted]
    exact hCoeff τ hτ
  have hy : wittFrobeniusSubstitution p (auxVarDepth r m) (PrimeCoordinates.PrimeFieldClosure p) (X Constraint.denominatorVar ^ initialNumeratorDegree q s l m *
        aeval ![X Constraint.denominatorVar, X Constraint.numeratorVar] h) =
      liftedVariable p (PrimeCoordinates.PrimeFieldClosure p) r m Constraint.denominatorVar ^ initialNumeratorDegree q s l m *
        wittFrobeniusSubstitution p (auxVarDepth r m) (PrimeCoordinates.PrimeFieldClosure p) (aeval ![X Constraint.denominatorVar, X Constraint.numeratorVar] h) := by
    rw [map_mul, map_pow]; rfl
  rw [hy, ← sub_add_cancel (_ * _)
    (∑ j, liftedVariable p (PrimeCoordinates.PrimeFieldClosure p) r m Constraint.beta ^ betaWeightDiscount r s l m * hn2 j * A j)]
  refine add_mem (mem_submodule_mul_of_le5 le_sup_right (weight_at_most_mono20 (by linarith)) h1) (Submodule.sum_mem _ fun j _ => ?_)
  rw [show liftedVariable p (PrimeCoordinates.PrimeFieldClosure p) r m Constraint.beta ^ betaWeightDiscount r s l m * hn2 j * A j =
    hn2 j * (liftedVariable p (PrimeCoordinates.PrimeFieldClosure p) r m Constraint.beta ^ betaWeightDiscount r s l m * A j) by ring]
  refine Submodule.mul_mem_mul (Submodule.mem_sup_left (hMemSet j))
    (mem_weight_at_most_of_le21 (mul_mem_weightAtMost (pow_mem_weight_le (frobenius_lift_X_mem_weight_at_most_one5 m Constraint.beta) _) (h2 j).1) ?_)
  simp only [mul_one]
  linarith

end ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
