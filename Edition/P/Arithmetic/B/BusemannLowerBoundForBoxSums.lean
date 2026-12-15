/- Reading edition
Uses centered norm and distance estimates to bound the Busemann coordinate of a box sum
from below by a Gram correction minus a discrepancy term.
-/

import P.Arithmetic.S.SegmentBoundsAndBusemannDiscrepancy

open scoped NNReal
open Filter Topology
noncomputable section
namespace ArithmeticCore.E.IsAdmissibleZeta
open AuxiliaryTheory MetricCone CompleteCATZeroSpace

private theorem centered_box_centered2 {L : Type*} [CompleteValuedLattice L] (u w : Filtration2 L) : u.center2 ⊞₂ w.center2 = (u ⊞₂ w).center2 := by
  rw [Filtration2.center2, Filtration2.center2, Filtration2.center2, Filtration2.box_translate_left, MetricCone.box_comm, Filtration2.box_translate_left, MetricCone.box_comm,
    Filtration2.translate_translate, Filtration2.degree_box, neg_add_rev]

theorem sq_le_twice_defect_of_convex_bound {r c N a b D d : ℝ} (hr : 0 < r) (hc : 0 ≤ c) (hN : 1 ≤ N) (hcLe6 : c ≤ N * r ^ 2)
    (ha0 : 0 ≤ a) (ha : a ≤ r) (hNonneg6 : 0 ≤ b) (hb : b ≤ (N - 1) * r) (hD : N * r ^ 2 - c ≤ r * D)
    (hComparison5 : d ^ 2 ≤ (1 - 1 / N) * a ^ 2 + 1 / N * b ^ 2 - 1 / N * (1 - 1 / N) * D ^ 2) : d ^ 2 ≤ 2 * c := by
  have hNPos7 : 0 < N := by linarith
  have hInvNonneg : 0 ≤ 1 / N := by positivity
  have hInvLeOne : 1 / N ≤ 1 := by rw [div_le_one hNPos7]; exact hN
  have hs : 0 ≤ 1 - 1 / N := by linarith
  have hLeD : N * r - c / r ≤ D := by
    have h : N * r - D ≤ c / r := by
      rw [le_div_iff₀ hr]
      nlinarith
    linarith
  have hNonneg : 0 ≤ N * r - c / r := by
    rw [sub_nonneg, div_le_iff₀ hr]
    nlinarith
  have hSqLe : (N * r - c / r) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hNonneg hLeD 2
  have haSq : a ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ ha0 ha 2
  have hb2 : b ^ 2 ≤ ((N - 1) * r) ^ 2 := pow_le_pow_left₀ hNonneg6 hb 2
  have key : (1 - 1 / N) * r ^ 2 + 1 / N * ((N - 1) * r) ^ 2 - 1 / N * (1 - 1 / N) * (N * r - c / r) ^ 2 =
      (1 - 1 / N) * (2 * c - 1 / N * (c ^ 2 / r ^ 2)) := by
    field_simp
    ring
  have hq : 0 ≤ 1 / N * (c ^ 2 / r ^ 2) := by positivity
  have step : d ^ 2 ≤ (1 - 1 / N) * (2 * c - 1 / N * (c ^ 2 / r ^ 2)) := by
    rw [← key]
    have h1 := mul_le_mul_of_nonneg_left haSq hs
    have h2 := mul_le_mul_of_nonneg_left hb2 hInvNonneg
    have h3 := mul_le_mul_of_nonneg_left hSqLe (mul_nonneg hInvNonneg hs)
    linarith
  have h4 : (1 - 1 / N) * (2 * c - 1 / N * (c ^ 2 / r ^ 2)) ≤ (1 - 1 / N) * (2 * c) :=
    mul_le_mul_of_nonneg_left (by linarith) hs
  nlinarith

section IndexSet
variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : IndexSet 𝔏)

theorem abs_coord_sub_le_dist_mul (y : Filtration2 𝔏) (n n' : v.T.toMeasuredLattice.X) : |v.b y n - v.b y n'| ≤ norm2 y.center2 * dist n n' :=
  (v.center_properties y y).2.2.1.abs_rayPairing_sub_le n n'

theorem dist_nu_add_le_norm_centered (x Θ : Filtration2 𝔏) : dist (v.nu2 (x ⊞₂ Θ)) (v.nu2 x) ≤ norm2 Θ.center2 := by
  refine ((v.center_properties _ _).1).trans_eq ?_
  rw [← centered_box_centered2, dist_comm, dist_self_box]

theorem b_add_lower_bound (x Θ T : Filtration2 𝔏) :
    v.b T (v.nu2 x) + pairing2 T.center2 Θ.center2 - norm2 T.center2 * √(2 * (v.b Θ (v.nu2 x) - pairing2 x.center2 Θ.center2)) ≤
      v.b T (v.nu2 (x ⊞₂ Θ)) := by
  set r := norm2 Θ.center2 with hrDef
  set c := v.b Θ (v.nu2 x) - pairing2 x.center2 Θ.center2
  have hc : 0 ≤ c := by
    have := (v.inner_le_busemann Θ x).1
    rw [inner_comm] at this
    linarith
  have hDistNonneg : 0 ≤ norm2 T.center2 := dist_nonneg
  have hsq : 0 ≤ norm2 T.center2 * √(2 * c) := mul_nonneg hDistNonneg (Real.sqrt_nonneg _)
  have hNuEstimate := dist_nu_add_le_norm_centered v x Θ
  have hCoordDiffLeDistMul := abs_coord_sub_le_dist_mul v T (v.nu2 (x ⊞₂ Θ)) (v.nu2 x)
  have hCenteredEq := abs_inner_le_norm_mul_norm T.center2 Θ.center2
  rw [← hrDef] at hNuEstimate hCenteredEq
  rcases (show (0 : ℝ) ≤ r from dist_nonneg).eq_or_lt with hr0 | hr
  ·
    rw [← hr0] at hNuEstimate hCenteredEq
    have h0 : dist (v.nu2 (x ⊞₂ Θ)) (v.nu2 x) = 0 := le_antisymm hNuEstimate dist_nonneg
    rw [h0, mul_zero] at hCoordDiffLeDistMul
    rw [mul_zero] at hCenteredEq
    have := abs_le.1 hCoordDiffLeDistMul
    have := abs_le.1 hCenteredEq
    linarith
  set K := v.b T (v.nu2 x) - pairing2 T.center2 x.center2
  have bound : ∀ N : ℕ, 1 ≤ (N : ℝ) → c ≤ N * r ^ 2 →
      v.b T (v.nu2 x) + pairing2 T.center2 Θ.center2 - norm2 T.center2 * √(2 * c) - K / N ≤ v.b T (v.nu2 (x ⊞₂ Θ)) := by
    intro N hN hcLe6
    have hNPos7 : (0 : ℝ) < N := by linarith
    set p₀ := v.nu2 x
    set p₁ := v.nu2 (x ⊞₂ Θ)
    set shiftedPoint := v.nu2 (x ⊞₂ (N : ℝ≥0) • Θ)
    have hCenteredAdd : (x ⊞₂ (N : ℝ≥0) • Θ).center2 = x.center2 ⊞₂ (N : ℝ≥0) • Θ.center2 := by
      rw [← centered_box_centered2, Filtration2.truncation_smul]
    have ht : (1 / N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by rw [div_le_one hNPos7]; exact hN⟩
    set m := interp p₀ shiftedPoint (1 / N)
    have hDistLe : dist p₁ shiftedPoint ≤ (N - 1) * r := by
      refine ((v.center_properties _ _).1).trans ?_
      rw [hCenteredAdd, ← centered_box_centered2]
      refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
      have hDistScale : dist Θ.center2 ((N : ℝ≥0) • Θ.center2) = norm2 Θ.center2 * ((N : ℝ) - 1) := by
        have h := smul_ray_constant_speed Θ.center2 1 (N : ℝ≥0)
        simp only [one_smul, NNReal.coe_one, NNReal.coe_natCast] at h
        rw [h, abs_sub_comm, abs_of_nonneg (by linarith)]
      rw [dist_self, zero_add, hDistScale, mul_comm]
    have hGramBound : pairing2 Θ.center2 x.center2 + N * r ^ 2 ≤ v.b Θ shiftedPoint := by
      refine le_trans ?_ (v.inner_le_busemann Θ _).1
      rw [hCenteredAdd]
      refine le_trans ?_ (inner_box_left_of_compatible _ _ _)
      rw [inner_smul_right2, inner_self, NNReal.coe_natCast]
    have hLowerBound : N * r ^ 2 - c ≤ r * dist p₀ shiftedPoint := by
      have := abs_le.1 (abs_coord_sub_le_dist_mul v Θ shiftedPoint p₀)
      rw [inner_comm] at hGramBound
      rw [dist_comm]
      linarith
    have cn := dist_sq_interp_le p₀ shiftedPoint p₁ ht
    have hm : dist p₁ m ^ 2 ≤ 2 * c := by
      refine sq_le_twice_defect_of_convex_bound hr hc hN hcLe6 dist_nonneg ?_ dist_nonneg hDistLe hLowerBound cn
      exact hNuEstimate
    have hm' : dist p₁ m ≤ √(2 * c) := Real.le_sqrt_of_sq_le hm
    have hScaledBound := v.busemann_regular T p₀ shiftedPoint (1 / N) ht
    have hGramSumLe : pairing2 T.center2 x.center2 + N * pairing2 T.center2 Θ.center2 ≤ v.b T shiftedPoint := by
      refine le_trans ?_ (v.inner_le_busemann T _).1
      rw [hCenteredAdd]
      refine le_trans ?_ (inner_box_left_of_compatible _ _ _)
      rw [inner_smul_right2, NNReal.coe_natCast]
    have hlip := abs_le.1 (abs_coord_sub_le_dist_mul v T m p₁)
    have hNormDistLe : norm2 T.center2 * dist m p₁ ≤ norm2 T.center2 * √(2 * c) := by
      rw [dist_comm]; exact mul_le_mul_of_nonneg_left hm' hDistNonneg
    have hScaledLe : 1 / N * (pairing2 T.center2 x.center2 + N * pairing2 T.center2 Θ.center2) ≤ 1 / N * v.b T shiftedPoint :=
      mul_le_mul_of_nonneg_left hGramSumLe ht.1
    have e1 : 1 / N * (pairing2 T.center2 x.center2 + N * pairing2 T.center2 Θ.center2) = pairing2 T.center2 x.center2 / N + pairing2 T.center2 Θ.center2 := by
      field_simp
    have e2 : K / N = 1 / N * v.b T p₀ - pairing2 T.center2 x.center2 / N := by
      simp only [K]; ring
    rw [e1] at hScaledLe
    rw [e2]
    linarith
  have lim : Tendsto (fun N : ℕ => v.b T (v.nu2 x) + pairing2 T.center2 Θ.center2 - norm2 T.center2 * √(2 * c) - K / N) atTop
      (𝓝 (v.b T (v.nu2 x) + pairing2 T.center2 Θ.center2 - norm2 T.center2 * √(2 * c))) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat K)
  refine le_of_tendsto lim ?_
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max 1 (c / r ^ 2))
  refine eventually_atTop.2 ⟨N₀, fun N hN => bound N ?_ ?_⟩
  · have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
    linarith [le_max_left 1 (c / r ^ 2)]
  · have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
    have h := (le_max_right 1 (c / r ^ 2)).trans (hN₀.trans this)
    rwa [div_le_iff₀ (by positivity)] at h

end IndexSet

theorem prime_busemann_box_sum_lower : hOneLe11 := fun A q x Θ T => b_add_lower_bound (A.pl q) x Θ T

end ArithmeticCore.E.IsAdmissibleZeta
