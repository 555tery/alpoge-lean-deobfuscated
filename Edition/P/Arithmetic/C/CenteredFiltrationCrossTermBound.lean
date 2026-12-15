/- Reading edition
Combines compatibility of centering with filtration addition and a quadratic identity to
control cross terms using a Cauchy–Schwarz type hypothesis.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.V.ValueContextPowerAndErrorArithmetic
import P.Auxiliary.C.ConeGenerationAndReduction
import P.Auxiliary.C.CoordinateFiltrationsAndSupportBounds
import P.Auxiliary.B.BoxSumAdditivityOfStepFiltrations
import P.Auxiliary.P.PrimeDivisorsAndCodimensionProfiles
import P.Auxiliary.B.BoundedStepFiltrationsIntegrals
import P.Auxiliary.F.FiltrationRelativeIntegralBounds
import P.Auxiliary.F.FiltrationBoxSumAndComposition
import P.Auxiliary.L.LatticeFiltrationOperations
import P.Auxiliary.M.MetricConeInnerProductsAndAddition

open scoped NNReal
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory MetricCone

private theorem centered_add3 {L : Type*} [CompleteValuedLattice L] (u v : Filtration2 L) : u.center2 ⊞₂ v.center2 = (u ⊞₂ v).center2 := by
  rw [Filtration2.center2, Filtration2.center2, Filtration2.center2, Filtration2.box_translate_left, MetricCone.box_comm, Filtration2.box_translate_left, MetricCone.box_comm,
    Filtration2.translate_translate, Filtration2.degree_box, neg_add_rev]

private theorem quadratic_step_ineq {a v e s k δ : ℝ} (a0 : 0 ≤ a) (v0 : 0 ≤ v) (e0 : 0 ≤ e) (e1 : e ≤ 1) (hK6 : 0 ≤ k)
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

theorem distanceReduction_holds : upperLengthReduction := by
  intro setup A d C J δ X Y q Λ p x T R k hB hR hk hx hxR hT hΛ hp hPosAux hδ hdist hb hX hY
  show (k : ℝ) * IsAdmissibleZeta.constrainedValue d q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * pairing2 (Filtration2.indicator2 T).center2 x.center2 + (k : ℝ) ^ 2 / 2 + δ * (2 * norm2 x.center2 + k))
  have hX' : -IsAdmissibleZeta.localFiltrationValue d q Λ (x ⊞₂ (k : ℝ≥0) • Filtration2.indicator2 T) ≤ X := hX
  have hY' : IsAdmissibleZeta.localFiltrationValue d q Λ x ≤ Y := hY
  have hLogMulDistLe : Real.log q * dist p Λ ≤ J * (norm2 x.center2 + δ) := hdist
  have hb' : Real.log q * (A.pl q).b x Λ + J * norm2 x.center2 ^ 2 - δ * J * norm2 x.center2 ≤ Real.log q * (A.pl q).b x p := by
    rw [← inner_self]; exact hb
  have hI : A.isFiniteBasic ((k : ℝ≥0) • Filtration2.indicator2 T) := (ArithmeticModel.isFiniteBasic.indicator2 hT).smul _
  have hIR : LocalModels.IsIntegerStep ((k : ℝ≥0) • Filtration2.indicator2 T) R :=
    ((EffectiveMixedShimuraModelForm.BoxAdditivity.isIntegerStep_indicator T).smul k).mono (by simpa using hk)
  have hEstimate13 := setup.exact.hEstimate13 A d q p hp
  have hind : IsAdmissibleZeta.localFiltrationValue d q p ((k : ℝ≥0) • Filtration2.indicator2 T) = -((k : ℝ) * IsAdmissibleZeta.constrainedValue d q p T) := by
    rw [hEstimate13.1 T (k : ℝ≥0), NNReal.coe_natCast]
  have hFiltrationLe : IsAdmissibleZeta.localFiltrationValue d q p (x ⊞₂ (k : ℝ≥0) • Filtration2.indicator2 T) ≤
      IsAdmissibleZeta.localFiltrationValue d q p x + IsAdmissibleZeta.localFiltrationValue d q p ((k : ℝ≥0) • Filtration2.indicator2 T) + C * R * Real.log (2 * R) :=
    hEstimate13.2 C x ((k : ℝ≥0) • Filtration2.indicator2 T) R hB hR hx hI hxR hIR
  have hlip : |IsAdmissibleZeta.localFiltrationValue d q p (x ⊞₂ (k : ℝ≥0) • Filtration2.indicator2 T) - IsAdmissibleZeta.localFiltrationValue d q Λ (x ⊞₂ (k : ℝ≥0) • Filtration2.indicator2 T)| ≤
      Real.log q * (norm2 (x ⊞₂ (k : ℝ≥0) • Filtration2.indicator2 T).center2 * dist p Λ) :=
    (setup.exact.t2 A d q p Λ hp hΛ).2.1 _
  have hLipLower := (abs_le.1 hlip).1
  have hxp : IsAdmissibleZeta.localFiltrationValue d q p x = IsAdmissibleZeta.localFiltrationValue d q Λ x + Real.log q * ((A.pl q).b x Λ - (A.pl q).b x p) := by
    unfold IsAdmissibleZeta.localFiltrationValue; ring
  have e1 : norm2 (Filtration2.indicator2 T).center2 ≤ 1 := by
    simpa using FourPointHeights.norm_truncation_le (EffectiveMixedShimuraModelForm.BoxAdditivity.isIntegerStep_indicator (M := A.M) T)
  have hV : (x ⊞₂ (k : ℝ≥0) • Filtration2.indicator2 T).center2 = x.center2 ⊞₂ (k : ℝ≥0) • (Filtration2.indicator2 T).center2 := by
    rw [← centered_add3, Filtration2.truncation_smul]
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
  have key := quadratic_step_ineq a0 v0 e0 e1 hK6 hδ hNormSq13 (by rw [mul_comm]; exact hcs)
  have hScaledKey := mul_le_mul_of_nonneg_left key hPosAux
  have hMulLe := mul_le_mul_of_nonneg_left hLogMulDistLe v0
  have hValueUpper : IsAdmissibleZeta.localFiltrationValue d q p x ≤ Y - J * a ^ 2 + δ * J * a := by linarith
  have hNegValueLe : -IsAdmissibleZeta.localFiltrationValue d q p (x ⊞₂ (k : ℝ≥0) • Filtration2.indicator2 T) ≤ X + v * (J * (a + δ)) := by linarith
  have hTelescope : (k : ℝ) * IsAdmissibleZeta.constrainedValue d q p T ≤
      IsAdmissibleZeta.localFiltrationValue d q p x - IsAdmissibleZeta.localFiltrationValue d q p (x ⊞₂ (k : ℝ≥0) • Filtration2.indicator2 T) + C * R * Real.log (2 * R) := by linarith
  linarith

end ArithmeticCore.E.InfiniteDepthScaling
