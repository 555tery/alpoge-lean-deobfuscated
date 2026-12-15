/- Reading edition
Uses the supplied law, numerical bounds and closure hypothesis to establish a comparison
result involving two filtrations.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies
import P.Arithmetic.B.BusemannLowerBoundForBoxSums
import P.Auxiliary.F.FiltrationTruncationGeometry
import P.Auxiliary.M.MetricConeInnerProductsAndAddition

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone CompleteCATZeroSpace

theorem local_proximity_estimate : baseInputStatement := by
  intro A q ι _ y y' h u g c m G r δ a b law hr hu hLawAux close hCloseAux
  have hm : AuxiliaryTheory.mass2 (A.M.Sub Unit) = 1 := A.mass2
  have hRNonneg : 0 ≤ r := hr ▸ normOf_nonneg _
  have smul : ∀ (t : ℝ≥0) (x : A.M.F) n, (A.bracket2 q).b (t • x) n = t * (A.bracket2 q).b x n := fun t x n => by
    rw [← (A.bracket2 q).busemann_smul_shift t 0, Filtration2.translate_zero]
  have hDistBound : ∀ (x x' : A.M.F) (e : ℝ), dist x x' ≤ e →
      |(A.bracket2 q).b x ((A.bracket2 q).nu2 ((m : ℝ≥0) • y)) - (A.bracket2 q).b x' ((A.bracket2 q).nu2 ((m :
          ℝ≥0) • y))| ≤ e * (m * r) := fun x x' e he => by
    have := ((A.bracket2 q).center_properties x x').2.2.2.2 _ ImportedChain.o ((A.bracket2 q).center_properties ((m :
        ℝ≥0) • y) x).2.1 (A.bracket2 q).height_origin
    rw [(A.bracket2 q).busemann_origin, (A.bracket2 q).busemann_origin, sub_zero, sub_zero,
        (A.bracket2 q).dist_center_origin, Filtration2.truncation_smul, normOf_smul, hr] at this
    exact this.trans (mul_le_mul_of_nonneg_right ((Filtration2.dist_truncation_le hm _ _).trans he) (by positivity))
  have label : ∀ i, c i * (m * (r ^ 2 - δ * r)) - a * (m * r) ≤ (A.bracket2 q).b (u i) ((A.bracket2 q).nu2 ((m : ℝ≥0) • y)) := fun i => by
    have norm : norm2 (g i • y).center2 = r := by
      rw [← hr, ← (A.bracket2 q).dist_center_origin, ← (A.bracket2 q).dist_center_origin,
          show (A.bracket2 q).nu2 (g i • y) = g i • (A.bracket2 q).nu2 y from
        (A.placeData_actOn q (g i) y y ImportedChain.o).1, ← _root_.dist_smul (g i) ((A.bracket2 q).nu2 y),
            (A.height_smul_origin_fixed q (g i) ImportedChain.o).2]
    have own := ((A.bracket2 q).inner_le_busemann (g i • y) ((m : ℝ≥0) • g i • y)).1
    have hAbsBounds := (abs_le.1 (E.IsAdmissibleZeta.abs_coord_sub_le_dist_mul (A.bracket2 q) (g i • y)
        ((A.bracket2 q).nu2 ((m : ℝ≥0) • y))
      ((A.bracket2 q).nu2 ((m : ℝ≥0) • g i • y)))).1
    rw [Filtration2.truncation_smul, inner_smul_right2, inner_self, norm, NNReal.coe_natCast] at own
    rw [norm] at hAbsBounds
    have low : m * (r ^ 2 - δ * r) ≤ (A.bracket2 q).b (g i • y) ((A.bracket2 q).nu2 ((m : ℝ≥0) • y)) := by
      linarith [mul_le_mul_of_nonneg_left (hLawAux i) hRNonneg]
    have := (abs_le.1 (hDistBound _ _ _ (hu i))).1
    rw [smul] at this
    linarith [mul_le_mul_of_nonneg_left low (c i).coe_nonneg]
  have hLabelSumLe := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => label i
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← NNReal.coe_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hLabelSumLe
  have fibre := (abs_le.1 (hDistBound _ _ _ close)).2
  rw [smul] at fibre
  have diff : (A.bracket2 q).b h ((A.bracket2 q).nu2 ((m : ℝ≥0) • y)) - ∑ i, (A.bracket2 q).b (u i) ((A.bracket2 q).nu2 ((m : ℝ≥0) • y)) ≤
      m * ((∑ i, c i : ℝ≥0) * (b - r ^ 2 + 2 * δ * r) + Fintype.card ι * a * r) := by
    linarith [mul_le_mul_of_nonneg_left hCloseAux (∑ i, c i).coe_nonneg]
  simp only [LocalExpansionData.localFiltrationValue, Finset.sum_sub_distrib, ← Finset.mul_sum] at law
  linarith [mul_le_mul_of_nonneg_left diff (Real.log_natCast_nonneg q)]

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
