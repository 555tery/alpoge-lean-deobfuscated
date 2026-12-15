/- Reading edition
Combines root existence, approximation, polynomial decompositions, membership hypotheses
and weight bounds to establish the Frobenius power condition in the Witt null space.
-/

import P.NumberFields.F.FirstStageAndNumeratorConditions
import P.Arithmetic.I.IteratedNullSubmoduleMembership

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.CoordDual
open ArithmeticCore.Gadget (initialNumeratorDegree numeratorPower annihilatingPolynomialDegreeBound stageVanishingOrder successorOrderBase depthScaledWeightBound stageThreshold)
open ArithmeticCore.Gadget.MonicPolynomialData (RootConstraintClosedUnderWeightedComponents)

theorem second_stage_membership_of_inputs (hRootComp : RootConstraintClosedUnderWeightedComponents) (hBetaApprox : DiscountedWeightBound) (hReducedProd : FirstStageMembership2) (hFrobRel : frobeniusRelationsMembership)
    (hLeadPower : SecondStageMembership2) (hFirstStage4 : MainMembershipStatement) (hBoundedMono : BoundedMonomialDecomposition) (hNumPowMem : NumeratorPowerMembership)
    (hNumWeight : NumeratorPowerWeightBounds) : FrobeniusPowerInWittNullSpace := by
  intro q s l m κ r k hC hq hr hl hk p _ hp g₀ θ s₀ n₀ M hg hθ hs hn hM τ hτ
  have hX : 0 < 100 * 1 * q * r ^ 4 :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by positivity)
  have hY : 0 < numeratorPower q m + depthScaledWeightBound s l m + initialNumeratorDegree q s l m + stageVanishingOrder 1 q s l m κ (1 + 1) := by
    unfold stageVanishingOrder successorOrderBase; positivity
  have hSB : annihilatingPolynomialDegreeBound 1 q r s l m κ =
      100 * 1 * q * r ^ 4 * (numeratorPower q m + depthScaledWeightBound s l m + initialNumeratorDegree q s l m + stageVanishingOrder 1 q s l m κ (1 + 1)) := rfl
  have hSqLtP : r ^ 2 < p := by
    have h1 : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : r ^ 4 ≤ 100 * 1 * q * r ^ 4 := Nat.le_mul_of_pos_left _ (by
      exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega))
    have h3 := Nat.le_mul_of_pos_right (100 * 1 * q * r ^ 4) hY
    omega
  have hκ : κ < p := by
    have h1 : κ ≤ stageVanishingOrder 1 q s l m κ (1 + 1) := by
      unfold stageVanishingOrder successorOrderBase
      have : 1 ≤ (8 * 1) ^ (1 + 1) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h3 := Nat.le_mul_of_pos_left (numeratorPower q m + depthScaledWeightBound s l m + initialNumeratorDegree q s l m + stageVanishingOrder 1 q s l m κ (1 + 1)) hX
    omega
  obtain ⟨h, δ, hHPoly, hhom, hδ, hmem⟩ := hC p (PrimeCoordinates.PrimeFieldClosure p) θ (r ^ 2) hθ hSqLtP hκ
  refine ⟨initialNumeratorDegree q s l m + δ, ?_⟩
  have hHalfLe : 2 * (annihilatingPolynomialDegreeBound 1 q r s l m κ / 2) ≤ k := by omega
  have h0 := hFirstStage4 hRootComp hBetaApprox hReducedProd hFrobRel hLeadPower q s l m κ r k hq hr hl hk p hp g₀ θ s₀ n₀ M hg hθ hs hn hM h δ hhom hδ
    hmem τ hτ
  have h1 := hNumPowMem hFrobRel hBoundedMono q s l m κ r k hq hr hk p hp g₀ θ s₀ n₀ M hM h δ hHPoly hhom hδ
  obtain ⟨h2, h3⟩ := hNumWeight q s l m κ r hq hr p (PrimeCoordinates.PrimeFieldClosure p) δ hδ τ hτ
  have key := ArithmeticCore.A.mem_null_of_iterated_decompositions (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (n := m + 1) (k := k) (φ := Unit)
    (rr := fun i => eval₂ (WittVector.map C) (wittVariables p (fun _ : Constraint r => m + 1) (PrimeCoordinates.PrimeFieldClosure p))
      (auxiliaryPolynomialSystem r (numeratorPower q m) (splitBinaryForm g₀ θ) s₀ n₀ M i)) (τ := τ)
    (γ := stageThreshold 1 q r s l m κ (τ ∘ embedSquarefreeConstraint r))
    (U := fun j _ => wittFrobeniusSubstitution p _ _ (X (stageVariable r j)) ^ stageOrder q s l m κ j)
    (F := fun j => if j = 0 then
      wittFrobeniusSubstitution p (auxVarDepth r m) (PrimeCoordinates.PrimeFieldClosure p) (X Constraint.denominatorVar ^ initialNumeratorDegree q s l m * aeval ![X Constraint.denominatorVar, X Constraint.numeratorVar] h)
      else wittFrobeniusSubstitution p (auxVarDepth r m) (PrimeCoordinates.PrimeFieldClosure p) (X Constraint.denominatorVar ^ (initialNumeratorDegree q s l m + δ)))
    (d := 1) le_rfl hHalfLe ?_ ?_ ?_
  · exact key
  · exact h0
  · intro j hj f
    obtain rfl : j = 0 := by omega
    exact h1
  · intro j hj1 hj2
    obtain rfl : j = 1 := by omega
    exact ⟨ArithmeticCore.A.weight_at_most_mono10 (by exact_mod_cast hk) h2, h3⟩

end ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
