/- Reading edition
Shows that finite renamings preserve Boolean indicator filtrations and commute with
centering, and verifies cancellation of inverse renamings on lattice elements.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.V.ValueContextPowerAndErrorArithmetic
import P.Filtrations.U.UltralimitCenteredSubspaceIndicators
import P.PrimeCoordinates.B.BoundedDiscreteFiltrationGramExpansion

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta

private theorem modularAction_indicator {A : ArithmeticModel} (g : finiteRenamingGroup) (T : A.M.Sub Unit) :
    A.toEquivariantModel.modularAction g (Filtration2.indicator2 T) = Filtration2.indicator2 (actOnSub A g T) := by
  refine Filtration2.ext (funext fun a => ?_)
  rw [A.toEquivariantModel.actOn_step]
  simp only [Filtration2.step_indicator]
  split_ifs <;> simp [actOnSub]

private theorem modularAction_centered2 {A : ArithmeticModel} (g : finiteRenamingGroup) (y : A.M.F) :
    A.toEquivariantModel.modularAction g y.center2 = (A.toEquivariantModel.modularAction g y).center2 := by
  show A.toEquivariantModel.modularAction g (y.translate2 (-y.mean2)) =
    (A.toEquivariantModel.modularAction g y).translate2 (-(A.toEquivariantModel.modularAction g y).mean2)
  rw [A.toEquivariantModel.actOn_shift, A.toEquivariantModel.degree_actOn]

private theorem transfer_inv_cancel {A : ArithmeticModel} (g : finiteRenamingGroup) (S : A.M.Sub Unit) : actOnSub A g (actOnSub A g⁻¹ S) = S := by
  simp only [actOnSub]
  rw [← A.act.mul g g⁻¹ Unit S, mul_inv_cancel, A.act.one]

theorem projectionBound_holds : ProjectionBoundReduction := by
  intro hScaling A d J c hCPos eL eg q Λ p g x x' S K hS hK hp hpSpec hc hx' hU hL hg
  have hm : AuxiliaryTheory.mass2 (A.M.Sub Unit) = 1 := A.mass
  have hTransferInv : actOnSub A g (actOnSub A g⁻¹ S) = S := transfer_inv_cancel g S
  have hAdmissible : A.Generated (actOnSub A g⁻¹ S) := hS.act2 g⁻¹
  have zilber_pink_of_orthogonal_to_both := (hScaling.exact.zilber_pink_of_orthogonal_to_both A d q p S K hS hK).2
  have hUSup := hU (S ⊔ K) (Or.inl rfl)
  have hUInf := hU (S ⊓ K) (Or.inr rfl)
  have hLK := hL K
  have hLS := hL (actOnSub A g⁻¹ S)
  have hExactP := (hScaling.exact.t1 A d q g p).2.1 _ hAdmissible
  have hExactL := (hScaling.exact.t1 A d q g Λ).2.1 _ hAdmissible
  rw [hTransferInv] at hExactP hExactL
  have hgp : (A.pl q).volume3 (g • p) = 0 := by rw [(A.height_smul_origin_fixed q g p).1]; exact hp
  have t2 := (hScaling.exact.t2 A d q (g • p) p hgp hp).1 S
  have hLeOfAbs := (abs_le.1 t2).2
  have e1 : ∀ T : A.M.Sub Unit, pairing2 (Filtration2.indicator2 T).center2 x.center2 = pairing2 (Filtration2.indicator2 T) x - val T * x.mean2 := fun T => by
    rw [Filtration2.inner_truncation hm, Filtration2.degree_indicator]
  have hGramEq : pairing2 (Filtration2.indicator2 (actOnSub A g⁻¹ S)).center2 x.center2 = pairing2 (Filtration2.indicator2 S) (g • x) - val S * x.mean2 := by
    rw [← A.toEquivariantModel.inner_actOn g, modularAction_centered2, modularAction_centered2, modularAction_indicator, hTransferInv, Filtration2.inner_truncation hm, Filtration2.degree_indicator,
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
      pairing2 (Filtration2.indicator2 (actOnSub A g⁻¹ S)).center2 x.center2 ≤ c * ValuedLattice.rel S K + (dist (g • x) x + 2 * dist x x') := by
    rw [e1, e1, e1, hGramEq, hrel]
    linarith
  have hJB := mul_le_mul_of_nonneg_left hB hpSpec
  linarith

end ArithmeticCore.E.InfiniteDepthScaling
