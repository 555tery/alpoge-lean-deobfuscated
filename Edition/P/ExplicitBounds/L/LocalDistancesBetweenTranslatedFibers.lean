/- Reading edition
Constructs nonnegative local errors with bounded logarithmic sum and uses them to bound
distances between normalized fibers at zero and positive integers for negative nodes.
-/

import P.ExplicitBounds.F.FiberInvariantsAndInterlacingMass
import P.Auxiliary.M.MeasuredSublatticeVolumeAndShifts

open scoped NNReal BigOperators

noncomputable section

namespace ArithBounds.CoordinateTranslation

open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithBounds.TowerApproximation2

def localFiberDistanceBounds : Prop :=
  ∀ {A : ArithmeticModel} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntRandomVariable} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : TranslationFamily Z α γ y ρ k N H π') {d : DegreeTheory A} {n : ℕ}
        (S : PrimeFrameData d n),
    A.isFiniteBasic y → 2 ≤ k → (∀ v, N v < 0) → ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
      (∀ t : Finset Nat.Primes, ∑ ℓ ∈ t, τ₀ ℓ * Real.log (ℓ : ℕ) ≤ F.degreeBudget3 S) ∧
      ∀ (ℓ : Nat.Primes) (u : ℕ), 0 < u →
        let m : ℝ≥0 := padicValInt ℓ u
        dist ((A.pl ℓ).nu2 (m • (k : ℝ≥0)⁻¹ • F.fiber2 (0, 1)))
            ((A.pl ℓ).nu2 (m • (k : ℝ≥0)⁻¹ • F.fiber2 ((u : ℤ), 1))) ≤
          2 * m + √(m ^ 2 * (8 * (norm2 (F.fiber2 (0, 1)).center2 / k) + 4) + 4 * m * (ρ + 1) * τ₀ ℓ / k)

private theorem place_dist_le_of_pairing_bound {L : Type} [CompleteValuedLattice L] (v : IndexSet L) (x₀ x₁ z : Filtration2 L)
    (m : ℝ≥0) (X c : ℝ) (hX6 : norm2 x₀.center2 = X) (hX₁ : norm2 x₁.center2 = X) (hz : dist z x₀ ≤ 2)
    (hb : (m : ℝ) * (X ^ 2 - 2 * X) - c ≤ v.b x₁ (v.nu2 (m • z))) :
    dist (v.nu2 (m • x₀)) (v.nu2 (m • x₁)) ≤ 2 * m + √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
  have hX : 0 ≤ X := hX6 ▸ normOf_nonneg _
  have hm : (0 : ℝ) ≤ m := m.2
  have hDistLeTwoM : dist (v.nu2 (m • x₀)) (v.nu2 (m • z)) ≤ 2 * m := by
    refine (v.center_properties _ _).1.trans ?_
    rw [Filtration2.truncation_smul, Filtration2.truncation_smul, MetricCone.dist_smul_smul]
    have h : dist x₀.center2 z.center2 ≤ 2 :=
      (Filtration2.dist_truncation_le v.mass_eq_one x₀ z).trans ((dist_comm x₀ z).le.trans hz)
    nlinarith
  have e₀ : dist (v.nu2 (m • x₀)) ImportedChain.o = m * X := by
    rw [v.dist_center_origin, Filtration2.truncation_smul, MetricCone.normOf_smul, hX6]
  have ho : dist (v.nu2 (m • z)) ImportedChain.o ≤ m * (X + 2) := by
    linarith [dist_triangle (v.nu2 (m • z)) (v.nu2 (m • x₀)) ImportedChain.o,
      dist_comm (v.nu2 (m • z)) (v.nu2 (m • x₀))]
  have hPairProp := (v.inner_le_busemann (m • x₁) (m • z)).2 _ (v.center_properties (m • z) (m • z)).2.1
  have bs : v.b (m • x₁) (v.nu2 (m • z)) = m * v.b x₁ (v.nu2 (m • z)) := by
    simpa [Filtration2.translate_zero] using v.busemann_smul_shift m 0 x₁ (v.nu2 (m • z))
  rw [bs, Filtration2.truncation_smul, MetricCone.normOf_smul, hX₁] at hPairProp
  have sq : dist (v.nu2 (m • z)) ImportedChain.o ^ 2 ≤ (m * (X + 2)) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg ho 2
  have key : dist (v.nu2 (m • z)) (v.nu2 (m • x₁)) ≤ √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    nlinarith [mul_le_mul_of_nonneg_left hb hm]
  linarith [dist_triangle (v.nu2 (m • x₀)) (v.nu2 (m • z)) (v.nu2 (m • x₁))]

theorem local_fiber_distance_bounds : localFiberDistanceBounds := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S hy hk hN
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have adm : ∀ u : ℤ, 0 ≤ u → F.IsAdmissiblePair (u, 1) := fun u hu =>
    ⟨isCoprime_one_right, one_ne_zero, fun v h => by have := hN v; rw [mul_one] at h; omega⟩
  have hDiscr2 := adapted_of_admissiblePair F (0, 1) (adm 0 le_rfl)
  obtain ⟨τ₀, nonneg, sum, law⟩ := S.hScaleBound29.localPairScore F.nodeIntegralSupportData (by simpa [intPairToRat] using hDiscr2)
  have hEqMulRho : F.nodeIntegralSupportData.degree2 = k * ρ := by simp [LocalModels.Data2.degree2, F.radius_eq]
  refine ⟨τ₀, nonneg, fun t => (sum t).trans (le_of_eq ?_), fun ℓ u hu => ?_⟩
  · have hD : ∀ v, d.D (F.nodeIntegralSupportData.z v) = d.D y := fun v => by
      rw [F.zEq]; exact d.D_modularAction _ hy
    simp only [hD, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hEqMulRho,
      F.H_eq_map_weight, TranslationFamily.degreeBudget3]
    push_cast
    ring
  dsimp only
  obtain ⟨hApprox, hBound, -, -⟩ := fiber_arithmetic_bounds F S (0, 1) hy (adm 0 le_rfl)
  obtain ⟨z, hzFin, -, hzBound, hzApprox⟩ := FiltrationApproximation.exists_finite_approx_smul d hApprox ((k : ℝ≥0)⁻¹)
  have hzRhoBound : LocalModels.IsIntegerStep z (ρ + 1) := by
    have e : ((((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * ρ : ℕ) : ℝ)) = ρ := by
      push_cast; field_simp
    have h := hzApprox _ hBound
    rwa [e, Nat.ceil_natCast] at h
  have G := law (u : ℤ) ℓ z (ρ + 1) (by exact_mod_cast hu.ne')
    (by simpa [intPairToRat] using adapted_of_admissiblePair F _ (adm u u.cast_nonneg)) hzFin hzRhoBound
  have height_bound_of_offdiag := LocalModels.height_bound_of_offdiag A.mass F.nodeIntegralSupportData.toData2 hk 1
      (by simp) (by simpa [intPairToRat] using hDiscr2) k (by simp)
    (by positivity) z (ρ + 1) hzRhoBound
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
    neg_zero, NNReal.coe_natCast] at height_bound_of_offdiag
  have short := Filtration2.dist_truncation_le (A.pl ℓ).mass_eq_one z ((k : ℝ≥0)⁻¹ • F.fiber2 (0, 1))
  rw [Filtration2.truncation_smul] at short
  have e₀ : F.fiber2 (0, 1) = F.nodeIntegralSupportData.eval2 (0, 1) := by
    simp only [TranslationFamily.fiber2, intPairToRat, Int.cast_zero, Int.cast_one]
  have e₁ : F.fiber2 ((u : ℤ), 1) = F.nodeIntegralSupportData.eval2 (((u : ℤ) : ℚ), 1) := by
    simp only [TranslationFamily.fiber2, intPairToRat, Int.cast_one]
  rw [← e₀] at height_bound_of_offdiag
  set X := norm2 (F.fiber2 (0, 1)).center2 with hX
  have hX6 : 0 ≤ X := normOf_nonneg _
  clear_value X
  have hQ : X ^ 2 / k - 2 * X ≤
      (F.nodeIntegralSupportData.h A.mass).truncatedLocalPairing 1 z (ρ + 1) - z.mean2 * ∑ v, (F.nodeIntegralSupportData.z v).mean2 := by
    nlinarith [height_bound_of_offdiag, mul_le_mul_of_nonneg_right (short.trans hzBound) hX6]
  rw [Nat.cast_add, Nat.cast_one] at G
  set m : ℝ≥0 := ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ≥0) with hm
  have mm : (m : ℝ) = ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ) := by
    rw [hm, NNReal.coe_natCast]
  have hb : (m : ℝ) * ((X / k) ^ 2 - 2 * (X / k)) - 2 * ((ρ : ℝ) + 1) * τ₀ ℓ / k ≤
      (A.pl ℓ).b ((k : ℝ≥0)⁻¹ • F.fiber2 ((u : ℤ), 1)) ((A.pl ℓ).nu2 (m • z)) := by
    have h := (A.pl ℓ).busemann_smul_shift (k : ℝ≥0)⁻¹ 0 (F.fiber2 ((u : ℤ), 1)) ((A.pl ℓ).nu2 (m • z))
    rw [Filtration2.translate_zero, NNReal.coe_inv, NNReal.coe_natCast] at h
    rw [h, e₁]
    rw [← mm] at G
    have hG := (sub_le_sub_right (mul_le_mul_of_nonneg_left hQ m.coe_nonneg)
      (2 * ((ρ : ℝ) + 1) * τ₀ ℓ)).trans G
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hG (inv_nonneg.2 kpos.le))
    field_simp
  have hNormDivK : norm2 ((k : ℝ≥0)⁻¹ • F.fiber2 (0, 1)).center2 = X / k := by
    rw [Filtration2.truncation_smul, MetricCone.normOf_smul, ← hX, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  have hX₁ : norm2 ((k : ℝ≥0)⁻¹ • F.fiber2 ((u : ℤ), 1)).center2 = X / k := by
    rw [Filtration2.truncation_smul, MetricCone.normOf_smul,
      centered_fiber_norm_invariant F _ _ (adm u u.cast_nonneg) (adm 0 le_rfl), ← hX,
      NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  refine (place_dist_le_of_pairing_bound (A.pl ℓ) _ _ z m _ _ hNormDivK hX₁ hzBound hb).trans (le_of_eq ?_)
  congr 2
  ring

end ArithBounds.CoordinateTranslation
