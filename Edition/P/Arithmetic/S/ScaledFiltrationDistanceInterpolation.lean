/- Reading edition
Bounds the distance between scaled filtration images using equal centered norms and a
pairing estimate, then combines intermediate results into a window weight estimate.
-/

import P.Arithmetic.W.WindowWeightEstimateDependencies

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.WindowWeightTheory.isWindowWeight.FiltrationInterpolation
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.WindowWeightTheory

theorem interp {L : Type} [CompleteValuedLattice L] (v : IndexSet L) (x0 x1 z : Filtration2 L) (m : ℝ≥0) (X c : ℝ)
    (hNormEq29 : norm2 x0.center2 = X) (hX1 : norm2 x1.center2 = X) (hz : dist z x0 ≤ 2)
    (hb : (m : ℝ) * (X ^ 2 - 2 * X) - c ≤ v.b x1 (v.nu2 (m • z))) :
    dist (v.nu2 (m • x0)) (v.nu2 (m • x1)) ≤ 2 * m + √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
  have hXNonneg : 0 ≤ X := hNormEq29 ▸ normOf_nonneg _
  have m0 : (0 : ℝ) ≤ m := m.2
  have hDistLe : dist (v.nu2 (m • x0)) (v.nu2 (m • z)) ≤ 2 * m := by
    refine (v.center_properties _ _).1.trans ?_
    rw [Filtration2.truncation_smul, Filtration2.truncation_smul, MetricCone.dist_smul_smul]
    have h : dist x0.center2 z.center2 ≤ 2 := (Filtration2.dist_truncation_le v.mass_eq_one x0 z).trans
        ((dist_comm x0 z).le.trans hz)
    nlinarith
  have e0 : dist (v.nu2 (m • x0)) ImportedChain.o = m * X := by
    rw [v.dist_center_origin, Filtration2.truncation_smul, MetricCone.normOf_smul, hNormEq29]
  have ho : dist (v.nu2 (m • z)) ImportedChain.o ≤ m * (X + 2) := by
    linarith [dist_triangle (v.nu2 (m • z)) (v.nu2 (m • x0)) ImportedChain.o,
        dist_comm (v.nu2 (m • z)) (v.nu2 (m • x0))]
  have hvol := (v.center_properties (m • z) (m • z)).2.1
  have hVolume := (v.inner_le_busemann (m • x1) (m • z)).2 _ hvol
  have bs : v.b (m • x1) (v.nu2 (m • z)) = m * v.b x1 (v.nu2 (m • z)) := by
    have h := v.busemann_smul_shift m 0 x1 (v.nu2 (m • z))
    rwa [Filtration2.translate_zero] at h
  rw [bs, Filtration2.truncation_smul, MetricCone.normOf_smul, hX1] at hVolume
  have d0 := dist_nonneg (x := v.nu2 (m • z)) (y := ImportedChain.o)
  have sq : dist (v.nu2 (m • z)) ImportedChain.o ^ 2 ≤ (m * (X + 2)) ^ 2 := pow_le_pow_left₀ d0 ho 2
  have key : dist (v.nu2 (m • z)) (v.nu2 (m • x1)) ≤ √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    nlinarith [mul_le_mul_of_nonneg_left hb m0]
  linarith [dist_triangle (v.nu2 (m • x0)) (v.nu2 (m • z)) (v.nu2 (m • x1))]

theorem interpolation_of_fiber_estimates (incidentLineFiber : AdaptedOfWithinBounds) (truncatedSupportFiber : LeftEstimate) (fiberBound : CenteredFiberNormInvariant) : FiltrationInterpolation := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S hy hk hN
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hWithinZeroOne : F.withinBounds (0, 1) := ⟨isCoprime_zero_left.2 isUnit_one, one_ne_zero, fun v h => by
    have := hN v; rw [mul_one] at h; omega⟩
  have hIncident := incidentLineFiber F (0, 1) hWithinZeroOne
  obtain ⟨τ₀, nonneg, sum, law⟩ := S.hA.localPairScore F.E (by simpa [intPairToRat] using hIncident)
  have hTotalRadius : F.E.degree2 = k * ρ := by simp [LocalModels.Data2.degree2, F.range]
  refine ⟨τ₀, nonneg, fun t => (sum t).trans (le_of_eq ?_), fun ℓ u hu => ?_⟩
  · have hD : ∀ v, d.D (F.E.z v) = d.D y := fun v => by rw [F.component2]; exact d.D_modularAction _ hy
    simp only [hD, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hTotalRadius, F.H_eq_map_weight,
        Datum3.UpperStack]
    push_cast
    ring
  dsimp only
  have hWithinU : F.withinBounds ((u : ℤ), 1) := ⟨isCoprime_one_right, one_ne_zero, fun v h => by
    have := hN v; rw [mul_one] at h; omega⟩
  have hIncidentU := incidentLineFiber F ((u : ℤ), 1) hWithinU
  obtain ⟨hCongruenceReps, hMemSupport, -, -⟩ := truncatedSupportFiber F S (0, 1) hy hWithinZeroOne
  obtain ⟨z, hPartition, -, hDist, hOfIntPair⟩ := FiltrationApproximation.exists_finite_approx_smul d hCongruenceReps ((k : ℝ≥0)⁻¹)
  have hGradedZ : LocalModels.IsIntegerStep z (ρ + 1) := by
    have h := hOfIntPair _ hMemSupport
    have e : ((((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * ρ : ℕ) : ℝ)) = ρ := by
      push_cast; field_simp
    rwa [e, Nat.ceil_natCast] at h
  have G := law (u : ℤ) ℓ z (ρ + 1) (by exact_mod_cast hu.ne') (by simpa [intPairToRat] using hIncidentU) hPartition hGradedZ
  have height_bound_of_offdiag := LocalModels.height_bound_of_offdiag A.mass F.E.toData2 hk 1 (by simp) (by simpa [intPairToRat] using hIncident) k (by simp)
      (by positivity) z (ρ + 1) hGradedZ
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
      neg_zero,
    NNReal.coe_natCast] at height_bound_of_offdiag
  have short := Filtration2.dist_truncation_le (A.pl ℓ).mass_eq_one z ((k : ℝ≥0)⁻¹ • F.E.eval2 (0, 1))
  rw [Filtration2.truncation_smul] at short
  have e0 : F.eval2 (0, 1) = F.E.eval2 (0, 1) := by
    simp only [Datum3.eval2, intPairToRat, Int.cast_zero, Int.cast_one]
  have e1 : F.eval2 ((u : ℤ), 1) = F.E.eval2 (((u : ℤ) : ℚ), 1) := by
    simp only [Datum3.eval2, intPairToRat, Int.cast_one]
  have hDistScaled : dist z ((k : ℝ≥0)⁻¹ • F.E.eval2 (0, 1)) ≤ 2 := by rw [← e0]; exact hDist
  have hNormFiberNonneg : 0 ≤ norm2 (F.E.eval2 (0, 1)).center2 := normOf_nonneg _
  have hQ : norm2 (F.E.eval2 (0, 1)).center2 ^ 2 / k - 2 * norm2 (F.E.eval2 (0, 1)).center2 ≤
      (F.E.h A.mass).truncatedLocalPairing 1 z (ρ + 1) - z.mean2 * ∑ v, (F.E.z v).mean2 := by
    nlinarith [height_bound_of_offdiag, mul_le_mul_of_nonneg_right (short.trans hDistScaled) hNormFiberNonneg]
  rw [Nat.cast_add, Nat.cast_one] at G
  set m : ℝ≥0 := ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ≥0) with hm
  have mm : (m : ℝ) = ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ) := by
    rw [hm, NNReal.coe_natCast]
  have hb : (m : ℝ) * ((norm2 (F.eval2 (0, 1)).center2 / k) ^ 2 - 2 * (norm2 (F.eval2 (0, 1)).center2 / k)) -
      2 * ((ρ : ℝ) + 1) * τ₀ ℓ / k ≤ (A.pl ℓ).b ((k : ℝ≥0)⁻¹ • F.eval2 ((u : ℤ), 1))
          ((A.pl ℓ).nu2 (m • z)) := by
    have h := (A.pl ℓ).busemann_smul_shift (k : ℝ≥0)⁻¹ 0 (F.eval2 ((u : ℤ), 1)) ((A.pl ℓ).nu2 (m • z))
    rw [Filtration2.translate_zero, NNReal.coe_inv, NNReal.coe_natCast] at h
    rw [h, e0, e1]
    have hm1 := mul_le_mul_of_nonneg_left hQ m.2
    rw [← mm] at G
    have hG : (m : ℝ) * (norm2 (F.E.eval2 (0, 1)).center2 ^ 2 / k - 2 * norm2 (F.E.eval2 (0, 1)).center2) - 2 *
        ((ρ : ℝ) + 1) * τ₀ ℓ ≤
        (A.pl ℓ).b (F.E.eval2 (((u : ℤ) : ℚ), 1)) ((A.pl ℓ).nu2 (m • z)) :=
      (sub_le_sub_right hm1 (2 * ((ρ : ℝ) + 1) * τ₀ ℓ)).trans G
    have := mul_le_mul_of_nonneg_left hG (inv_nonneg.2 kpos.le)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have hNormEq29 : norm2 ((k : ℝ≥0)⁻¹ • F.eval2 (0, 1)).center2 = norm2 (F.eval2 (0, 1)).center2 / k := by
    rw [Filtration2.truncation_smul, MetricCone.normOf_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  have hX1 : norm2 ((k : ℝ≥0)⁻¹ • F.eval2 ((u : ℤ), 1)).center2 = norm2 (F.eval2 (0, 1)).center2 / k := by
    rw [Filtration2.truncation_smul, MetricCone.normOf_smul, fiberBound F _ _ hWithinU hWithinZeroOne, NNReal.coe_inv, NNReal.coe_natCast,
        inv_mul_eq_div]
  refine (interp (A.pl ℓ) _ _ z m _ _ hNormEq29 hX1 hDist hb).trans (le_of_eq ?_)
  congr 2
  ring

theorem interpolation_of_laws_and_estimates : LocalDistanceOfFiberBoundsAndNorm := fun _ _ _ incidentLineFiber truncatedSupportFiber fiberBound => interpolation_of_fiber_estimates incidentLineFiber truncatedSupportFiber fiberBound

end ArithmeticCore.E.WindowWeightTheory.isWindowWeight.FiltrationInterpolation
