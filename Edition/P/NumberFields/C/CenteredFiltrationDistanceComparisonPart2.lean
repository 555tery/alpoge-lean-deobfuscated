/- Reading edition
Shows that centering commutes with filtration addition and bounds the squared distance
between centered filtrations using their image distance and two Busemann pairing errors.
-/

import P.NumberFields.S.SlopeEstimateDependencyReductionsPart2
import P.Arithmetic.B.BusemannLowerBoundForBoxSums
import P.Auxiliary.F.FiltrationBoxSumAndComposition
import P.Auxiliary.M.MetricConeInnerProductsAndAddition
import P.Auxiliary.G.GeodesicConvexityAndRigidity

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone CompleteCATZeroSpace

namespace BusemannDistance
theorem centered_box_add {L : Type*} [CompleteValuedLattice L] (u w : Filtration2 L) : (u ⊞₂ w).center2 = u.center2 ⊞₂ w.center2 := by
  symm
  rw [Filtration2.center2, Filtration2.center2, Filtration2.center2, Filtration2.box_translate_left, MetricCone.box_comm, Filtration2.box_translate_left, MetricCone.box_comm,
    Filtration2.translate_translate, Filtration2.degree_box, neg_add_rev]

theorem sq_sub_le_of_mul_bound {s D e : ℝ} (h : s ^ 2 - e ≤ s * D) : s ^ 2 - 2 * e ≤ D ^ 2 := by nlinarith [sq_nonneg (D - s)]

variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : IndexSet 𝔏)
theorem dist_sq_le_of_busemann_bounds {x x' : Filtration2 𝔏} {c : ℝ} (h : v.b x' (v.nu2 x) - pairing2 x.center2 x'.center2 ≤ c)
    (h' : v.b x (v.nu2 x') - pairing2 x'.center2 x.center2 ≤ c) :
    dist x.center2 x'.center2 ^ 2 - 6 * c - 4 * (norm2 x.center2 * √c) ≤ dist (v.nu2 x) (v.nu2 x') ^ 2 := by
  have short : ∀ y z, dist (v.nu2 y) (v.nu2 z) ≤ dist y.center2 z.center2 := fun y z => (v.center_properties y z).1
  have two : (x ⊞₂ (2 : ℝ≥0) • x').center2 = x.center2 ⊞₂ (2 : ℝ≥0) • x'.center2 := by rw [centered_box_add, Filtration2.truncation_smul]
  have hGramIneq : pairing2 x.center2 x'.center2 + 2 * norm2 x'.center2 ^ 2 ≤ pairing2 x'.center2 (x.center2 ⊞₂ (2 : ℝ≥0) • x'.center2) := by
    have := inner_box_left_of_compatible x'.center2 x.center2 ((2 : ℝ≥0) • x'.center2)
    rwa [inner_smul_right2, inner_self, inner_comm, NNReal.coe_ofNat] at this
  have d₀₁ : dist (v.nu2 (x ⊞₂ x')) (v.nu2 x) ≤ norm2 x'.center2 := E.IsAdmissibleZeta.dist_nu_add_le_norm_centered v x x'
  have d₁₂ : dist (v.nu2 (x ⊞₂ x')) (v.nu2 (x ⊞₂ (2 : ℝ≥0) • x')) ≤ norm2 x'.center2 := by
    refine (short _ _).trans ?_
    have e : (2 : ℝ≥0) • x'.center2 = x'.center2 ⊞₂ x'.center2 := by
      simpa only [one_smul, one_add_one_eq_two] using (smul_box_smul_same 1 1 x'.center2).symm
    rw [two, centered_box_add, e]
    simpa only [dist_self, zero_add, dist_self_box] using dist_box_eq_of_compatible x.center2 x'.center2 x.center2 (x'.center2 ⊞₂ x'.center2)
  have hNormSqLower : norm2 x'.center2 ^ 2 - 2 * (c / 2) ≤ (dist (v.nu2 x) (v.nu2 (x ⊞₂ (2 : ℝ≥0) • x')) / 2) ^ 2 := by
    refine sq_sub_le_of_mul_bound ?_
    have distBound2 := (abs_le.1 (E.IsAdmissibleZeta.abs_coord_sub_le_dist_mul v x' (v.nu2 x) (v.nu2 (x ⊞₂ (2 : ℝ≥0) • x')))).1
    have low := (v.inner_le_busemann x' (x ⊞₂ (2 : ℝ≥0) • x')).1
    rw [two] at low
    linarith
  have controlled_approx_of_same_point : dist (v.nu2 (x ⊞₂ x')) (mid (v.nu2 x) (v.nu2 (x ⊞₂ (2 : ℝ≥0) • x'))) ≤ √c := by
    refine Real.le_sqrt_of_sq_le ((dist_mid_sq_le _ _ _).trans ?_)
    have h₁ := pow_le_pow_left₀ dist_nonneg d₀₁ 2
    have h₂ := pow_le_pow_left₀ dist_nonneg d₁₂ 2
    linarith
  have hNormSqLowerX : norm2 x.center2 ^ 2 - 2 * (c + norm2 x.center2 * √c) ≤
      dist (v.nu2 x') (mid (v.nu2 x) (v.nu2 (x ⊞₂ (2 : ℝ≥0) • x'))) ^ 2 := by
    refine sq_sub_le_of_mul_bound ?_
    have distBound2 := (abs_le.1 (E.IsAdmissibleZeta.abs_coord_sub_le_dist_mul v x (v.nu2 x') (v.nu2 (x ⊞₂ x')))).1
    have low := (v.inner_le_busemann x (x ⊞₂ x')).1
    have sup := inner_box_left_of_compatible x.center2 x.center2 x'.center2
    have hDistMulLe := mul_le_mul_of_nonneg_left ((dist_triangle_right (v.nu2 x') (v.nu2 (x ⊞₂ x')) _).trans
      (add_le_add le_rfl controlled_approx_of_same_point)) (normOf_nonneg x.center2)
    rw [centered_box_add] at low
    rw [inner_self] at sup
    rw [inner_comm] at h'
    linarith
  have side : dist (v.nu2 x') (v.nu2 (x ⊞₂ (2 : ℝ≥0) • x')) ^ 2 ≤ norm2 x.center2 ^ 2 + norm2 x'.center2 ^ 2 + 2 * pairing2 x.center2 x'.center2 := by
    refine (pow_le_pow_left₀ dist_nonneg (short _ _) 2).trans ?_
    rw [two, dist_sq_eq_norm_sq_sub_inner, normOf_box_sq, normOf_smul, inner_smul_right2, NNReal.coe_ofNat]
    linarith
  have cn := dist_mid_sq_le (v.nu2 x) (v.nu2 (x ⊞₂ (2 : ℝ≥0) • x')) (v.nu2 x')
  rw [dist_sq_eq_norm_sq_sub_inner, dist_comm]
  linarith
end BusemannDistance

theorem busemann_dist_estimate : CenteredDistanceComparisonReduction := by
  intro 𝔏 _ v x x' T c h h'
  have c0 : 0 ≤ c := le_trans (sub_nonneg.2 (v.inner_le_busemann x x').1) (inner_comm x.center2 x'.center2 ▸ h')
  have mean : ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x')).center2 = mid x.center2 x'.center2 := by
    rw [Filtration2.truncation_smul, BusemannDistance.centered_box_add, mid_eq_half_smul_box, one_div]
  have hHalfMem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have d₁ : dist (v.nu2 ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (v.nu2 x) ≤ 1 / 2 * dist x.center2 x'.center2 := by
    refine (v.center_properties _ _).1.trans_eq ?_
    rw [mean, dist_comm, mid, dist_left_geodesic _ _ hHalfMem]
  have d₂ : dist (v.nu2 ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (v.nu2 x') ≤ (1 - 1 / 2) * dist x.center2 x'.center2 := by
    refine (v.center_properties _ _).1.trans_eq ?_
    rw [mean, mid, dist_geodesic_right _ _ hHalfMem]
  have controlled_approx_of_same_point : dist (v.nu2 ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (mid (v.nu2 x) (v.nu2 x')) ≤ √(2 * c + norm2 x.center2 * √c) := by
    refine Real.le_sqrt_of_sq_le ((dist_mid_sq_le _ _ _).trans ?_)
    have h₁ := pow_le_pow_left₀ dist_nonneg d₁ 2
    have h₂ := pow_le_pow_left₀ dist_nonneg d₂ 2
    have h₃ := BusemannDistance.dist_sq_le_of_busemann_bounds v h h'
    linarith
  have hPairBound := v.busemann_regular T (v.nu2 x) (v.nu2 x') _ hHalfMem
  have distBound2 := (abs_le.1 (E.IsAdmissibleZeta.abs_coord_sub_le_dist_mul v T (v.nu2 ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (mid (v.nu2 x) (v.nu2 x')))).1
  have := mul_le_mul_of_nonneg_left controlled_approx_of_same_point (normOf_nonneg T.center2)
  rw [mid] at distBound2 this
  linarith

end ArithmeticCore.NumberFields.SlopeEstimates
