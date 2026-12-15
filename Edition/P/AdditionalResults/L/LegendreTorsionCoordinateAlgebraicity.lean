/- Reading edition
Proves algebraicity of nonsingular torsion point coordinates for algebraic Legendre
parameters, using a multiplicative parametrization in the nodal cases.
-/

import Mathlib
import P.AdditionalResults.U.UniformizationLatticeCosetSums
import P.AdditionalResults.L.LegendreTorsionValuationEstimate

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod.LatticeEndomorphismDescent

open Polynomial WeierstrassCurve.Affine CyclicIsogenyBounds.PeriodMethod.U

noncomputable section

theorem torsion_x_is_algebraic_of_smooth (l : ℂ) (hl : IsAlgebraic ℚ l) (hNe19 : l ≠ 0) (hNeZero33 : l ≠ 1)
    (T : (legendreCurveAt l).toAffine.Point) (n : ℕ) (hn : 0 < n) (hT : n • T = 0) (hTNeZero5 : T ≠ 0) :
    IsAlgebraic ℚ (pointX2 T) := by
  by_contra hx
  set R : Subring ℂ := (integralClosure ℚ ℂ).toSubring with hR
  have hxR : pointX2 T ∉ R := by
    intro hm
    exact hx (isAlgebraic_iff_isIntegral.mpr hm)
  obtain ⟨V, hRV, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hxR
  have hLMem : l ∈ V := hRV (show l ∈ integralClosure ℚ ℂ from isAlgebraic_iff_isIntegral.mp hl)
  have hnR : ((n : ℂ)) ∈ V := hRV (show (n : ℂ) ∈ integralClosure ℚ ℂ from
    (integralClosure ℚ ℂ).natCast_mem n)
  have hNNe : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hInvMem : ((n : ℂ))⁻¹ ∈ V := hRV (show ((n : ℂ))⁻¹ ∈ integralClosure ℚ ℂ by
    have : ((n : ℂ))⁻¹ = algebraMap ℚ ℂ ((n : ℚ)⁻¹) := by simp
    rw [this]; exact (integralClosure ℚ ℂ).algebraMap_mem _)
  let u : Vˣ := ⟨⟨n, hnR⟩, ⟨_, hInvMem⟩, by ext; simp [hNNe], by ext; simp [hNNe]⟩
  have hValN : V.valuation (n : ℂ) = 1 := V.valuation_unit u
  have hValLe : V.valuation l ≤ 1 := (V.valuation_le_one_iff l).mpr hLMem
  have h := CyclicIsogenyBounds.C.torsion_x_valuation_bound ℂ V.ValueGroup V.valuation l hNe19 hNeZero33 T n hn hT hTNeZero5
  rw [hValN, one_pow, mul_one, max_eq_left hValLe] at h
  exact hxV ((V.valuation_le_one_iff _).mp h)

section DoubleRootCase

variable (l r s m : ℂ)

theorem prod_line_sub_eq_cube (x1 scaled_C_zero_add_beta_le_C_zero_aux cubic_constant_bound_le_n ε L c : ℂ)
    (hQ : ∀ t, (L * t + c) ^ 2 - (t - r) ^ 2 * (t - s) = -((t - x1) * (t - scaled_C_zero_add_beta_le_C_zero_aux) * (t - cubic_constant_bound_le_n)))
    (hm : m ^ 2 = r - s) (hε : ε ^ 2 = m ^ 2) :
    (L * x1 + c - ε * (x1 - r)) * (L * scaled_C_zero_add_beta_le_C_zero_aux + c - ε * (scaled_C_zero_add_beta_le_C_zero_aux - r)) * (L * cubic_constant_bound_le_n + c - ε * (cubic_constant_bound_le_n - r)) =
      (L * r + c) ^ 3 := by
  by_cases hα : L - ε = 0
  · have hL : L = ε := by linear_combination hα
    rw [hL]; ring
  · obtain ⟨α, hα'⟩ : ∃ α, α = L - ε := ⟨_, rfl⟩
    have hα0 : α ≠ 0 := by rw [hα']; exact hα
    obtain ⟨t0, hT0Def⟩ : ∃ t0, t0 = -(c + ε * r) / α := ⟨_, rfl⟩
    have hc : c = -α * t0 - ε * r := by rw [hT0Def]; field_simp; ring
    have hL : L = α + ε := by rw [hα']; ring
    subst hc hL
    have h0 := hQ t0
    have key : (t0 - x1) * (t0 - scaled_C_zero_add_beta_le_C_zero_aux) * (t0 - cubic_constant_bound_le_n) = (t0 - r) ^ 3 := by
      linear_combination h0 - (t0 - r) ^ 2 * hε - (t0 - r) ^ 2 * hm
    linear_combination (-α ^ 3) * key

variable (hFactor33 : ∀ x : ℂ, x ^ 3 + legendreA2Coeff l * x ^ 2 + l * x = (x - r) ^ 2 * (x - s))
  (hd : 3 * r ^ 2 + 2 * legendreA2Coeff l * r + l = 0) (hm : m ^ 2 = r - s)

include hFactor33 in
theorem equation_nodal_form {x y : ℂ} (h : (legendreCurveAt l).toAffine.Equation x y) : y ^ 2 = (x - r) ^ 2 * (x - s) := by
  rw [equation_iff] at h
  simp only [legendreCurveAt] at h
  rw [← hFactor33]; linear_combination h

include hFactor33 hd hm in
theorem nodal_linear_factor_ne_zero {x y : ℂ} (h : (legendreCurveAt l).toAffine.Nonsingular x y) (ε : ℂ) (hε : ε ^ 2 = m ^ 2) :
    y + ε * (x - r) ≠ 0 := by
  intro h0
  have he := equation_nodal_form l r s hFactor33 h.1
  have hy : y = -ε * (x - r) := by linear_combination h0
  rw [hy] at he
  have hx3 : (x - r) ^ 3 = 0 := by linear_combination (-1 : ℂ) * he + (x - r) ^ 2 * hε + (x - r) ^ 2 * hm
  have hx : x = r := by have := pow_eq_zero_iff (n := 3) (by norm_num) |>.mp hx3; linear_combination this
  rw [hx, sub_self, mul_zero] at hy
  rw [hx, hy] at h
  have := (simple_root_of_nonsingular_zero_y l r h).2
  apply this
  simp only [legendreA2Coeff] at hd
  linear_combination hd

def nodalParameter : (legendreCurveAt l).toAffine.Point → ℂ
  | .zero => 1
  | .some x y _ => (y - m * (x - r)) / (y + m * (x - r))

include hFactor33 hd hm in
theorem nodalParameter_add (P Q : (legendreCurveAt l).toAffine.Point) :
    nodalParameter l r m (P + Q) = nodalParameter l r m P * nodalParameter l r m Q := by
  have hm' : (-m) ^ 2 = m ^ 2 := by ring
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · show nodalParameter l r m (0 + Q) = nodalParameter l r m 0 * nodalParameter l r m Q
    rw [zero_add]; show _ = 1 * _; rw [one_mul]
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · show nodalParameter l r m (_ + 0) = _ * nodalParameter l r m 0
    rw [add_zero]; show _ = _ * 1; rw [mul_one]
  have d1 := nodal_linear_factor_ne_zero l r s m hFactor33 hd hm h₁ m rfl
  have n1 := nodal_linear_factor_ne_zero l r s m hFactor33 hd hm h₁ (-m) hm'
  have d2 := nodal_linear_factor_ne_zero l r s m hFactor33 hd hm h₂ m rfl
  have hNodalNe3 := nodal_linear_factor_ne_zero l r s m hFactor33 hd hm h₂ (-m) hm'
  by_cases hxy : x₁ = x₂ ∧ y₁ = (legendreCurveAt l).toAffine.negY x₂ y₂
  · rw [Point.add_of_Y_eq hxy.1 hxy.2]
    obtain ⟨rfl, hy⟩ := hxy
    simp only [negY, legendreCurveAt, zero_mul, sub_zero] at hy
    subst hy
    simp only [nodalParameter]
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero d1 d2)]
    ring
  · rw [Point.add_some hxy]
    have h3 := nonsingular_add h₁ h₂ hxy
    have d3 := nodal_linear_factor_ne_zero l r s m hFactor33 hd hm h3 m rfl
    have hNodalNe := nodal_linear_factor_ne_zero l r s m hFactor33 hd hm h3 (-m) hm'
    have hQ := fun t => congrArg (Polynomial.eval t) (addPolynomial_slope h₁.1 h₂.1 hxy)
    have hy2 : y₂ = (legendreCurveAt l).toAffine.slope x₁ x₂ y₁ y₂ * (x₂ - x₁) + y₁ := by
      by_cases hx : x₁ = x₂
      · have hy : y₁ ≠ (legendreCurveAt l).toAffine.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
        have := Y_eq_of_Y_ne h₁.1 h₂.1 hx hy
        rw [← hx, ← this]; ring
      · rw [slope_of_X_ne hx]
        have : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
        field_simp; ring
    simp only [nodalParameter]
    generalize (legendreCurveAt l).toAffine.slope x₁ x₂ y₁ y₂ = L at d3 hNodalNe hQ hy2 ⊢
    have hAddYEq : (legendreCurveAt l).toAffine.addY x₁ x₂ y₁ L =
        -(L * ((legendreCurveAt l).toAffine.addX x₁ x₂ L - x₁) + y₁) := by
      simp only [addY, negY, negAddY]
      simp only [legendreCurveAt]; ring
    rw [hAddYEq] at d3 hNodalNe ⊢
    generalize (legendreCurveAt l).toAffine.addX x₁ x₂ L = x₃ at d3 hNodalNe hQ ⊢
    have hQ' : ∀ t, (L * t + (y₁ - L * x₁)) ^ 2 - (t - r) ^ 2 * (t - s) =
        -((t - x₁) * (t - x₂) * (t - x₃)) := by
      intro t
      have := hQ t
      simp only [addPolynomial_eq, Cubic.toPoly, legendreCurveAt, eval_neg, eval_add, eval_mul, eval_pow,
        eval_C, eval_X, eval_sub] at this
      rw [← hFactor33]
      linear_combination this
    have Pm := prod_line_sub_eq_cube r s m x₁ x₂ x₃ m L (y₁ - L * x₁) hQ' hm rfl
    have hRoots := prod_line_sub_eq_cube r s m x₁ x₂ x₃ (-m) L (y₁ - L * x₁) hQ' hm hm'
    rw [div_mul_div_comm, div_eq_div_iff d3 (mul_ne_zero d1 d2), hy2]
    linear_combination Pm - hRoots

include hFactor33 hd hm in
theorem nodal_parameter_nsmul (P : (legendreCurveAt l).toAffine.Point) (n : ℕ) :
    nodalParameter l r m (n • P) = nodalParameter l r m P ^ n := by
  induction n with
  | zero => simp [nodalParameter]
  | succ k ih => rw [succ_nsmul, nodalParameter_add l r s m hFactor33 hd hm, ih, pow_succ]

include hFactor33 hd hm in
theorem nodal_torsion_coords_algebraic (hm0 : m ≠ 0) (hLe4 : IsAlgebraic ℚ m) (hsa : IsAlgebraic ℚ s)
    (haPrimeSpec : IsAlgebraic ℚ r)
    (x y : ℂ) (h : (legendreCurveAt l).toAffine.Nonsingular x y)
    (hT : addOrderOf (Point.some x y h : (legendreCurveAt l).toAffine.Point) ≠ 0) :
    IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y := by
  set n := addOrderOf (Point.some x y h : (legendreCurveAt l).toAffine.Point)
  have hn : 0 < n := Nat.pos_of_ne_zero hT
  have hOrderNsmul := addOrderOf_nsmul_eq_zero (Point.some x y h : (legendreCurveAt l).toAffine.Point)
  have hc := nodal_parameter_nsmul l r s m hFactor33 hd hm (Point.some x y h) n
  rw [hOrderNsmul] at hc
  simp only [nodalParameter] at hc
  set u := (y - m * (x - r)) / (y + m * (x - r)) with hu
  have hNodalNe2 := nodal_linear_factor_ne_zero l r s m hFactor33 hd hm h m rfl
  have hn1 := nodal_linear_factor_ne_zero l r s m hFactor33 hd hm h (-m) (by ring)
  have hua : IsAlgebraic ℚ u := by
    refine ⟨X ^ n - C 1, X_pow_sub_C_ne_zero hn 1, ?_⟩
    simp [← hc]
  have he := equation_nodal_form l r s hFactor33 h.1
  have hX : x - r ≠ 0 := by
    intro h0
    rw [h0] at hNodalNe2 he
    have : y = 0 := by simpa using he
    apply hNodalNe2; rw [this]; ring
  set t := y / (x - r) with ht
  have hu1 : u ≠ 1 := by
    intro h1
    rw [hu, div_eq_one_iff_eq hNodalNe2] at h1
    apply hm0
    have : 2 * m * (x - r) = 0 := by linear_combination -h1
    rcases mul_eq_zero.mp this with h2 | h2
    · rcases mul_eq_zero.mp h2 with h3 | h3
      · norm_num at h3
      · exact h3
    · exact absurd h2 hX
  have htu : t = m * (1 + u) / (1 - u) := by
    generalize hD : y + m * (x - r) = D at hNodalNe2 hu
    have e1 : 1 - u = (2 * m * (x - r)) / D := by
      rw [hu, eq_div_iff hNodalNe2, sub_mul, div_mul_cancel₀ _ hNodalNe2, one_mul, ← hD]; ring
    have e2 : 1 + u = (2 * y) / D := by
      rw [hu, eq_div_iff hNodalNe2, add_mul, div_mul_cancel₀ _ hNodalNe2, one_mul, ← hD]; ring
    rw [e1, e2, ht]
    field_simp
  have hxt : x = t ^ 2 + s := by
    rw [ht, div_pow, he]
    field_simp
    ring
  have hYEq : y = t * (x - r) := by rw [ht]; field_simp
  have mem : ∀ z : ℂ, IsAlgebraic ℚ z ↔ z ∈ algebraicClosure ℚ ℂ := fun z =>
    (mem_algebraicClosure_iff).symm
  have hTMem : t ∈ algebraicClosure ℚ ℂ := by
    rw [htu]
    have hu' := (mem u).mp hua
    have hm' := (mem m).mp hLe4
    exact div_mem (mul_mem hm' (add_mem (one_mem _) hu')) (sub_mem (one_mem _) hu')
  have hxa : x ∈ algebraicClosure ℚ ℂ := by
    rw [hxt]; exact add_mem (pow_mem hTMem 2) ((mem s).mp hsa)
  have hra : r ∈ algebraicClosure ℚ ℂ := (mem r).mp haPrimeSpec
  refine ⟨(mem x).mpr hxa, (mem y).mpr ?_⟩
  rw [hYEq]; exact mul_mem hTMem (sub_mem hxa hra)

end DoubleRootCase

end

end CyclicIsogenyBounds.PeriodMethod.LatticeEndomorphismDescent

namespace CyclicIsogenyBounds.PeriodMethod

open Polynomial WeierstrassCurve.Affine CyclicIsogenyBounds.PeriodMethod.U CyclicIsogenyBounds.PeriodMethod.LatticeEndomorphismDescent

theorem legendre_torsion_coords_algebraic : CyclicIsogenyBounds.PeriodMethod.U.LegendreTorsionCoordinatesAlgebraic := by
  intro l hl x y h hT
  have mem : ∀ z : ℂ, IsAlgebraic ℚ z ↔ z ∈ algebraicClosure ℚ ℂ := fun z =>
    (mem_algebraicClosure_iff).symm
  have eisenstein_transform_identity : IsAlgebraic ℚ (1 : ℂ) := isAlgebraic_one
  have level_locus_subvariety_and_dim : IsAlgebraic ℚ (0 : ℂ) := isAlgebraic_zero
  by_cases hNe19 : l = 0
  · subst hNe19
    have hI : IsAlgebraic ℚ Complex.I :=
      ⟨X ^ 2 + C 1, X_pow_add_C_ne_zero (by norm_num) 1, by simp [Complex.I_sq]⟩
    exact nodal_torsion_coords_algebraic 0 0 1 Complex.I (fun z => by simp only [legendreA2Coeff]; ring) (by simp [legendreA2Coeff])
      (by rw [Complex.I_sq]; ring) Complex.I_ne_zero hI eisenstein_transform_identity level_locus_subvariety_and_dim x y h hT
  by_cases hNeZero33 : l = 1
  · subst hNeZero33
    exact nodal_torsion_coords_algebraic 1 1 0 1 (fun z => by simp only [legendreA2Coeff]; ring) (by simp only [legendreA2Coeff]; norm_num)
      (by norm_num) one_ne_zero eisenstein_transform_identity level_locus_subvariety_and_dim eisenstein_transform_identity x y h hT
  have hn : 0 < addOrderOf (Point.some x y h : (legendreCurveAt l).toAffine.Point) := Nat.pos_of_ne_zero hT
  have hx := torsion_x_is_algebraic_of_smooth l hl hNe19 hNeZero33 (Point.some x y h) _ hn
    (addOrderOf_nsmul_eq_zero _) (by simp)
  change IsAlgebraic ℚ x at hx
  refine ⟨hx, ?_⟩
  have he := h.1
  rw [equation_iff] at he
  simp only [legendreCurveAt] at he
  have hy2 : y ^ 2 ∈ algebraicClosure ℚ ℂ := by
    have e : y ^ 2 = x ^ 3 + legendreA2Coeff l * x ^ 2 + l * x := by linear_combination he
    have hxA := (mem x).mp hx
    have hLAlg := (mem l).mp hl
    have hAlphaMem : legendreA2Coeff l ∈ algebraicClosure ℚ ℂ := by
      simp only [legendreA2Coeff]; exact neg_mem (add_mem (one_mem _) hLAlg)
    rw [e]
    exact add_mem (add_mem (pow_mem hxA 3) (mul_mem hAlphaMem (pow_mem hxA 2))) (mul_mem hLAlg hxA)
  exact IsAlgebraic.of_pow (n := 2) (by norm_num) ((mem _).mpr hy2)

end CyclicIsogenyBounds.PeriodMethod
