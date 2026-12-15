/- Reading edition
Combines model bounds, global height transfer, and model point geometry to establish a
common prime transfer statement for two representations.
-/

import P.NumberFields.S.SlopeEstimateDependencyReductionsPart2
import P.NumberFields.V.ValueContextScaleAndParameterBoundsPart2
import P.Auxiliary.M.MetricConeInnerProductsAndAddition
import P.Auxiliary.F.FiltrationTruncationGeometry
import P.Auxiliary.F.FiltrationDiscretizationAndMetricBounds

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory MetricCone

theorem common_prime_transfer : CommonPrimeTransferReduction := by
  intro hLink hMetric hPAux A n S 𝒜 σ _ _ _ _ Z w a b y y' e e' p m m' hF hy hy' hR hR' hlt
  have L := hLink S
  obtain ⟨P, hP, ⟨h1, h2⟩, -, -, hd, hip⟩ :=
    L.exists_of_lt_card (L.and (L.and hR hR') (hMetric S y y' hy hy').2.2) hlt
  obtain ⟨E, hE⟩ := hF P hP
  have d1 : dist (A.restrictValue P y) (S.point2 w a P E) ≤ e := h1.2 E hE
  have d2 : dist (A.restrictValue P y') (S.point2 w b P E) ≤ e' := h2.2 E hE
  have hENonneg : 0 ≤ e' := dist_nonneg.trans d2
  have hL := hPAux S P w E hP h1.1 hE.1
  obtain ⟨hdist, hna, hma, hRadius⟩ := hL.metric a b
  obtain ⟨-, hnb, hmb, -⟩ := hL.metric b a
  have key : ∀ x z : (A.upper_companion P).M.F, |norm2 x - norm2 z| ≤ dist x z := fun x z => abs_dist_sub_le x z 0
  have hMassOne : AuxiliaryTheory.mass2 ((A.upper_companion P).M.Sub Unit) = 1 := (A.upper_companion P).mass
  have hNormSub : |norm2 y - hRelation3 S a 0| ≤ e := by
    rw [← A.norm_reduce P y, ← hna]
    exact (key _ _).trans d1
  have hIntegralZero : ∀ (x : A.M.F) (c : ℝ) (u : σ × Fin n → ℝ≥0), (S.point2 w u P E).mean2 = 0 →
      dist (A.restrictValue P x) (S.point2 w u P E) ≤ c → |x.mean2| ≤ c := fun x c u hu hx => by
    have t := Filtration2.abs_degree_sub_le_dist hMassOne (A.restrictValue P x) (S.point2 w u P E)
    rw [A.degree_reduce, hu, sub_zero] at t
    exact t.trans hx
  have hIntegralA := hIntegralZero y e a hma d1
  have hIntegralB := hIntegralZero y' e' b hmb d2
  have hReductionDistLe : dist (A.restrictValue P y) (A.restrictValue P y') ≤ dist y y' := by
    simpa using (A.lipschitz_reduce P).dist_le_mul y y'
  refine ⟨?_, ?_, ?_, hNormSub, hIntegralA⟩
  · rw [← hdist]
    have q := dist_dist_dist_le (A.restrictValue P y) (A.restrictValue P y') (S.point2 w a P E) (S.point2 w b P E)
    rw [Real.dist_eq] at q
    have q' := abs_le.1 q
    rw [abs_le]
    constructor <;> linarith [q'.1, q'.2]
  · have hReduce := A.inner_le_inner_reduce P y y'
    rw [Filtration2.inner_truncation (show AuxiliaryTheory.mass2 (A.M.Sub Unit) = 1 from A.mass2), ← hRadius]
    have hInnerYY := abs_inner_sub_le_norm_mul_dist (A.restrictValue P y) (A.restrictValue P y') (S.point2 w b P E)
    have hInnerBA := abs_inner_sub_le_norm_mul_dist (S.point2 w b P E) (A.restrictValue P y) (S.point2 w a P E)
    rw [inner_comm (S.point2 w b P E) (A.restrictValue P y), inner_comm (S.point2 w b P E) (S.point2 w a P E), hnb] at hInnerBA
    rw [A.norm_reduce] at hInnerYY
    have hg : 0 ≤ hRelation3 S b 0 := Real.sqrt_nonneg _
    have m1 : norm2 y * dist (A.restrictValue P y') (S.point2 w b P E) ≤ e' * norm2 y := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d2 (normOf_nonneg _)
    have hScaledDist : hRelation3 S b 0 * dist (A.restrictValue P y) (S.point2 w a P E) ≤ e * hRelation3 S b 0 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d1 hg
    have hMulLe : e' * norm2 y ≤ e' * (hRelation3 S a 0 + e) :=
      mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 hNormSub).2]) hENonneg
    have hFirstMomentProdLe : |y.mean2 * y'.mean2| ≤ e * e' := by
      rw [abs_mul]
      exact mul_le_mul hIntegralA hIntegralB (abs_nonneg _) ((abs_nonneg _).trans hIntegralA)
    have hFirstAbsBounds := abs_le.1 hInnerYY
    have hAbsBound := abs_le.1 hInnerBA
    have hAbsBoundY := abs_le.1 hFirstMomentProdLe
    rw [abs_le]
    constructor <;> nlinarith [hFirstAbsBounds.1, hFirstAbsBounds.2, hAbsBound.1, hAbsBound.2, hAbsBoundY.1, hAbsBoundY.2]
  · have hc : A.restrictValue P y.center2 = (A.restrictValue P y).center2 := by
      rw [show y.center2 = y.translate2 (-y.mean2) from rfl, A.reduce_translate, ← A.degree_reduce P y]
      rfl
    have hz : (S.point2 w a P E).center2 = S.point2 w a P E := by
      rw [show (S.point2 w a P E).center2 = (S.point2 w a P E).translate2 (-(S.point2 w a P E).mean2) from rfl, hma,
        neg_zero]
      simp
    rw [← A.norm_reduce P y.center2, hc, ← hna, ← hz]
    exact (key _ _).trans ((Filtration2.dist_truncation_le hMassOne _ _).trans d1)

end ArithmeticCore.NumberFields.SlopeEstimates
