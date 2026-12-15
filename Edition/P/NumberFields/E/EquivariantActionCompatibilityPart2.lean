/- Reading edition
Proves the modular action commutes with indicator filtrations and centering, and that
acting by g after g⁻¹ is identity, then uses these to establish an equivariant estimate.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart3
import P.Filtrations.U.UltralimitCenteredSubspaceIndicators
import P.PrimeCoordinates.B.BoundedDiscreteFiltrationGramExpansion

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open ArithmeticCore.E.InfiniteDepthScaling (scaledCoordWeight map_mem2)
open ArithmeticCore.E (IntegerObservable IsAdapted renameFamily2)
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone

private theorem modular_action_indicator {A : LocalExpansionData} (g : finiteRenamingGroup) (T : A.M.Sub Unit) :
    A.toEquivariantModel.modularAction g (Filtration2.indicator2 T) = Filtration2.indicator2 (A.actOnSub g T) := by
  refine Filtration2.ext (funext fun a => ?_)
  rw [A.toEquivariantModel.actOn_step]
  simp only [Filtration2.step_indicator]
  split_ifs <;> simp [LocalExpansionData.actOnSub]

private theorem modular_action_centered {A : LocalExpansionData} (g : finiteRenamingGroup) (y : A.M.F) :
    A.toEquivariantModel.modularAction g y.center2 = (A.toEquivariantModel.modularAction g y).center2 := by
  show A.toEquivariantModel.modularAction g (y.translate2 (-y.mean2)) =
    (A.toEquivariantModel.modularAction g y).translate2 (-(A.toEquivariantModel.modularAction g y).mean2)
  rw [A.toEquivariantModel.actOn_shift, A.toEquivariantModel.degree_actOn]

private theorem act_on_sub_inv_cancel {A : LocalExpansionData} (g : finiteRenamingGroup) (S : A.M.Sub Unit) : A.actOnSub g (A.actOnSub g⁻¹ S) = S := by
  simp only [LocalExpansionData.actOnSub]
  rw [← A.act2.mul g g⁻¹ Unit S, mul_inv_cancel, A.act2.one]

theorem local_liouville_inequality_holds : localLiouvilleStatement := by
  intro A C J c param eL eg q Λ p g x x' S K hSpec hS hK hp hCond hc hx' hU hL hg
  have hm : AuxiliaryTheory.mass2 (A.M.Sub Unit) = 1 := A.mass2
  have hActInvCancel : A.actOnSub g (A.actOnSub g⁻¹ S) = S := act_on_sub_inv_cancel g S
  have hSInvAct : A.Generated (A.actOnSub g⁻¹ S) := hS.act2 g⁻¹
  have hSKProp := (hSpec.pairingNonneg q p S K hS hK).2
  have hUSup := hU (S ⊔ K) (Or.inl rfl)
  have hUInf := hU (S ⊓ K) (Or.inr rfl)
  have hLK := hL K
  have hLInvActS := hL (A.actOnSub g⁻¹ S)
  have hInvP := (hSpec.inv q g p).1 _ hSInvAct
  have hInvLambda := (hSpec.inv q g Λ).1 _ hSInvAct
  rw [hActInvCancel] at hInvP hInvLambda
  have hgp : (A.bracket2 q).volume3 (g • p) = 0 := by rw [(A.height_smul_origin_fixed q g p).1]; exact hp
  have t2 := (hSpec.distBound2 q (g • p) p hgp hp).1 S
  have hLeOfAbs := (abs_le.1 t2).2
  have e1 : ∀ T : A.M.Sub Unit, pairing2 (Filtration2.indicator2 T).center2 x.center2 = pairing2 (Filtration2.indicator2 T) x - val T * x.mean2 := fun T => by
    rw [Filtration2.inner_truncation hm, Filtration2.degree_indicator]
  have hActEvalEq : pairing2 (Filtration2.indicator2 (A.actOnSub g⁻¹ S)).center2 x.center2 = pairing2 (Filtration2.indicator2 S) (g • x) - val S * x.mean2 := by
    rw [← A.toEquivariantModel.inner_actOn g, modular_action_centered, modular_action_centered, modular_action_indicator, hActInvCancel, Filtration2.inner_truncation hm, Filtration2.degree_indicator,
      A.toEquivariantModel.degree_actOn]
    rfl
  have hMonoSup := Filtration2.gram_diff_le_of_inf_step_le (le_sup_right : K ≤ S ⊔ K) hc
  have hMonoInf := Filtration2.le_gram_diff_of_le_step (inf_le_left : S ⊓ K ≤ S) hx'
  have n1 := inner_sub_le_norm_mul_dist (Filtration2.indicator2 S) x' x
  have hInfInnerDist := inner_sub_le_norm_mul_dist (Filtration2.indicator2 (S ⊓ K)) x x'
  have hActionInnerDist := inner_sub_le_norm_mul_dist (Filtration2.indicator2 S) x (g • x)
  have hIndicatorNormLeOne := AuxiliaryTheory.PrimeCoordinates.GenericFiberSampling.norm_from_zero_bool_indicator_le_one hm S
  have hInfIndicatorNormLeOne := AuxiliaryTheory.PrimeCoordinates.GenericFiberSampling.norm_from_zero_bool_indicator_le_one hm (S ⊓ K)
  have d1 : norm2 (Filtration2.indicator2 S) * dist x' x ≤ dist x x' := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg hIndicatorNormLeOne
  have d2 : norm2 (Filtration2.indicator2 (S ⊓ K)) * dist x x' ≤ dist x x' := mul_le_of_le_one_left dist_nonneg hInfIndicatorNormLeOne
  have d3 : norm2 (Filtration2.indicator2 S) * dist x (g • x) ≤ dist (g • x) x := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg hIndicatorNormLeOne
  have hValMomentSumEq : val (S ⊔ K) * x.mean2 + val (S ⊓ K) * x.mean2 = val S * x.mean2 + val K * x.mean2 := by
    rw [← add_mul, ← add_mul, ValuedLattice.val_sup_add_val_inf2]
  have hrel := ValuedLattice.rel_eq_val_sup_sub S K
  have hB : pairing2 (Filtration2.indicator2 (S ⊔ K)).center2 x.center2 + pairing2 (Filtration2.indicator2 (S ⊓ K)).center2 x.center2 - pairing2 (Filtration2.indicator2 K).center2 x.center2 -
      pairing2 (Filtration2.indicator2 (A.actOnSub g⁻¹ S)).center2 x.center2 ≤ c * ValuedLattice.rel S K + (dist (g • x) x + 2 * dist x x') := by
    rw [e1, e1, e1, hActEvalEq, hrel]
    linarith
  have hJB := mul_le_mul_of_nonneg_left hB hCond
  linarith

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
