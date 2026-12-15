/- Reading edition
Shows that centering commutes with filtration addition and derives a quadratic inequality
used to bound a multiple of the constrained value.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart3
import P.Auxiliary.C.ConeGenerationAndReduction
import P.Auxiliary.C.CoordinateFiltrationsAndSupportBounds
import P.Auxiliary.B.BoxSumAdditivityOfStepFiltrations
import P.Auxiliary.F.FiltrationTruncationGeometry
import P.Auxiliary.F.FiltrationDiscretizationAndMetricBounds
import P.Auxiliary.B.BoundedStepFiltrationsIntegrals
import P.Auxiliary.F.FiltrationRelativeIntegralBounds
import P.Auxiliary.F.FiltrationBoxSumAndComposition
import P.Auxiliary.L.LatticeFiltrationOperations
import P.Auxiliary.M.MetricConeInnerProductsAndAddition

open scoped NNReal
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open ArithmeticCore.E.InfiniteDepthScaling (scaledCoordWeight map_mem2)
open ArithmeticCore.E (IntegerObservable IsAdapted renameFamily2)
open AuxiliaryTheory MetricCone

private theorem centered_sum_eq_sum_centered {L : Type*} [CompleteValuedLattice L] (u v : Filtration2 L) : u.center2 ⊞₂ v.center2 = (u ⊞₂ v).center2 := by
  rw [Filtration2.center2, Filtration2.center2, Filtration2.center2, Filtration2.box_translate_left, MetricCone.box_comm, Filtration2.box_translate_left, MetricCone.box_comm,
    Filtration2.translate_translate, Filtration2.degree_box, neg_add_rev]

private theorem quadratic_cross_term_bound {a v e s k δ : ℝ} (a0 : 0 ≤ a) (v0 : 0 ≤ v) (e0 : 0 ≤ e) (e1 : e ≤ 1) (hK6 : 0 ≤ k)
    (δ0 : 0 ≤ δ) (hNormSq13 : v ^ 2 = a ^ 2 + k ^ 2 * e ^ 2 + 2 * (k * s)) (hcs : s ≤ e * a) :
    -a ^ 2 + δ * a + v * a + δ * v ≤ k * s + k ^ 2 / 2 + δ * (2 * a + k) := by
  have hMulSLe : k * s ≤ k * (e * a) := mul_le_mul_of_nonneg_left hcs hK6
  have h1 : v ^ 2 ≤ (a + k * e) ^ 2 := by nlinarith
  have hAddMulNonneg : 0 ≤ a + k * e := add_nonneg a0 (mul_nonneg hK6 e0)
  have h2 : v ≤ a + k * e := by nlinarith
  have hKELeK : k * e ≤ k := mul_le_of_le_one_right hK6 e1
  have hKSqESqLeKSq : k ^ 2 * e ^ 2 ≤ k ^ 2 := mul_le_of_le_one_right (sq_nonneg k) (pow_le_one₀ e0 e1)
  have hDeltaVLe : δ * v ≤ δ * (a + k) := mul_le_mul_of_nonneg_left (by linarith) δ0
  nlinarith [sq_nonneg (v - a)]

theorem upper_length_reduction : upperLengthBoundStatement := by
  intro A C J δ X Y q Λ p x T R k hB hR hk hx hxR hT hΛ hp hPointSpec hδ hdist hb hX hY
  show (k : ℝ) * A.constrainedValue q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * pairing2 (Filtration2.indicator2 T).center2 x.center2 + (k : ℝ) ^ 2 / 2 + δ * (2 * norm2 x.center2 + k))
  have hX' : -A.localFiltrationValue q Λ (x ⊞₂ (k : ℝ≥0) • Filtration2.indicator2 T) ≤ X := hX
  have hY' : A.localFiltrationValue q Λ x ≤ Y := hY
  have hLogMulDistLe : Real.log q * dist p Λ ≤ J * (norm2 x.center2 + δ) := hdist
  have hb' : Real.log q * (A.bracket2 q).b x Λ + J * norm2 x.center2 ^ 2 - δ * J * norm2 x.center2 ≤ Real.log q * (A.bracket2 q).b x p := by
    rw [← inner_self]; exact hb
  have hI : A.isFiniteBasic ((k : ℝ≥0) • Filtration2.indicator2 T) := (LocalExpansionData.isFiniteBasic.indicator2 hT).smul _
  have hIR : LocalModels.IsIntegerStep ((k : ℝ≥0) • Filtration2.indicator2 T) R :=
    ((EffectiveMixedShimuraModelForm.BoxAdditivity.isIntegerStep_indicator T).smul k).mono (by simpa using hk)
  have hind : A.localFiltrationValue q p ((k : ℝ≥0) • Filtration2.indicator2 T) = -((k : ℝ) * A.constrainedValue q p T) := by
    rw [hB.ind q p T (k : ℝ≥0) hp, NNReal.coe_natCast]
  have hShiftedValueLe : A.localFiltrationValue q p (x ⊞₂ (k : ℝ≥0) • Filtration2.indicator2 T) ≤
      A.localFiltrationValue q p x + A.localFiltrationValue q p ((k : ℝ≥0) • Filtration2.indicator2 T) + C * R * Real.log (2 * R) :=
    hB.box q p x ((k : ℝ≥0) • Filtration2.indicator2 T) R hp hR hx hI hxR hIR
  have hlip : |A.localFiltrationValue q p (x ⊞₂ (k : ℝ≥0) • Filtration2.indicator2 T) - A.localFiltrationValue q Λ (x ⊞₂ (k : ℝ≥0) • Filtration2.indicator2 T)| ≤
      Real.log q * (norm2 (x ⊞₂ (k : ℝ≥0) • Filtration2.indicator2 T).center2 * dist p Λ) :=
    (hB.distBound2 q p Λ hp hΛ).2.1 _
  have hLipLower := (abs_le.1 hlip).1
  have hxp : A.localFiltrationValue q p x = A.localFiltrationValue q Λ x + Real.log q * ((A.bracket2 q).b x Λ - (A.bracket2 q).b x p) := by
    unfold LocalExpansionData.localFiltrationValue; ring
  have e1 : norm2 (Filtration2.indicator2 T).center2 ≤ 1 := by
    have hm : AuxiliaryTheory.mass2 (A.M.Sub Unit) = 1 := A.mass2
    have bounded2 := (EffectiveMixedShimuraModelForm.BoxAdditivity.isIntegerStep_indicator (M := A.M) T).bounded2.norm_le_of_boundedBy (Nat.cast_nonneg _) hm.le
    exact (Filtration2.norm_truncation_le hm _).trans (by simpa using bounded2)
  have hV : (x ⊞₂ (k : ℝ≥0) • Filtration2.indicator2 T).center2 = x.center2 ⊞₂ (k : ℝ≥0) • (Filtration2.indicator2 T).center2 := by
    rw [← centered_sum_eq_sum_centered, Filtration2.truncation_smul]
  have hNormSq13 : norm2 (x ⊞₂ (k : ℝ≥0) • Filtration2.indicator2 T).center2 ^ 2 =
      norm2 x.center2 ^ 2 + (k : ℝ) ^ 2 * norm2 (Filtration2.indicator2 T).center2 ^ 2 + 2 * ((k : ℝ) * pairing2 (Filtration2.indicator2 T).center2 x.center2) := by
    rw [hV, normOf_box_sq, normOf_smul, inner_smul_right2, inner_comm x.center2, NNReal.coe_natCast, mul_pow]
  have hcs : pairing2 (Filtration2.indicator2 T).center2 x.center2 ≤ norm2 x.center2 * norm2 (Filtration2.indicator2 T).center2 :=
    (le_abs_self _).trans ((abs_inner_le_norm_mul_norm _ _).trans_eq (mul_comm _ _))
  set a := norm2 x.center2
  set v := norm2 (x ⊞₂ (k : ℝ≥0) • Filtration2.indicator2 T).center2
  set e := norm2 (Filtration2.indicator2 T).center2
  set s := pairing2 (Filtration2.indicator2 T).center2 x.center2
  have a0 : 0 ≤ a := normOf_nonneg _
  have v0 : 0 ≤ v := normOf_nonneg _
  have e0 : 0 ≤ e := normOf_nonneg _
  have hK6 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have key := quadratic_cross_term_bound a0 v0 e0 e1 hK6 hδ hNormSq13 (by rw [mul_comm]; exact hcs)
  have hScaledKey := mul_le_mul_of_nonneg_left key hPointSpec
  have hScaledDistLe := mul_le_mul_of_nonneg_left hLogMulDistLe v0
  have hValueLe : A.localFiltrationValue q p x ≤ Y - J * a ^ 2 + δ * J * a := by linarith
  have hNegShiftedValueLe : -A.localFiltrationValue q p (x ⊞₂ (k : ℝ≥0) • Filtration2.indicator2 T) ≤ X + v * (J * (a + δ)) := by linarith
  have hMulLeValueDiff : (k : ℝ) * A.constrainedValue q p T ≤
      A.localFiltrationValue q p x - A.localFiltrationValue q p (x ⊞₂ (k : ℝ≥0) • Filtration2.indicator2 T) + C * R * Real.log (2 * R) := by linarith
  linarith

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
