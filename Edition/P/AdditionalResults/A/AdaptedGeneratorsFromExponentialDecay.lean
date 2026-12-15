/- Reading edition
Uses directional derivatives and exponential upper and lower bounds to establish adapted
generators and domination of selected coordinates when the decay rates satisfy e r < t.
-/

import P.AdditionalResults.B.BihomogeneousFourierSystem
import P.AdditionalResults.F.FourierExpansionAlgebraAndAnalyticity

namespace HeightConstants

variable {σ α β γ δ S : Type} [Fintype σ] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype S] {k m : ℕ}
  (X : BihomogeneousSystem σ α β δ S k m) {χ : γ → α} {e n : ℕ} {r t : ℝ}

private theorem fourier_monomial_ne_zero2 (d : σ →₀ ℕ) (ξ : σ → ℂ) : fourierMonomial d ξ ≠ 0 := Complex.exp_ne_zero _

private theorem differentiable_at_zero_along_line2 {H : Set (σ → ℂ)} {F : (σ → ℂ) → ℂ} (h : ∃ B, HasBoundedFourierExpansion H B F)
    (hH : IsOpen H) {ξ : σ → ℂ} (hξ : ξ ∈ H) (v : σ → ℂ) : DifferentiableAt ℂ (fun t : ℂ => F (ξ + t • v)) 0 := by
  obtain ⟨B, a, ha, -⟩ := h
  exact DifferentiableAt.comp (g := F) 0 (by simpa using (ha.analytic_on_nhd hH ξ hξ).differentiableAt) (by fun_prop)

private theorem has_deriv_at_of_mul_eq_scaled {G f : ℂ → ℂ} {c : ℂ} (hG : DifferentiableAt ℂ G 0) (hG0NeZero3 : G 0 ≠ 0)
    (hf : DifferentiableAt ℂ f 0) (h : HasDerivAt (fun t => G t * f t) (c * (G 0 * f 0)) 0) :
    HasDerivAt f ((c - deriv G 0 / G 0) * f 0) 0 := by
  have e := (hG.hasDerivAt.fun_mul hf.hasDerivAt).unique h
  convert hf.hasDerivAt using 1
  field_simp
  linear_combination -e

omit [Fintype S] in
private theorem BihomogeneousSystem.form_block_norm_lower_bound (hl : X.HasExponentialLowerBound r) : ∃ c > (0 : ℝ), ∀ s, ∀ ξ ∈ X.reduced,
    ‖fourierMonomial X.denominator ξ‖ ^ (m * e + 1) * (c * Real.exp (-(e * r * X.size ξ))) ≤
      ‖X.abelian_unit_and_product_data χ e n s ξ ∘ Prod.map .inr id‖ := by
  obtain ⟨c, hc, hLower37⟩ := hl
  refine ⟨c ^ e / 4, by positivity, fun s ξ hξ => ?_⟩
  obtain ⟨j, hj⟩ := hLower37 s ξ hξ
  obtain ⟨⟨a, ha⟩, b, hb⟩ := X.lower s ξ hξ
  refine le_trans ?_ (norm_le_pi_norm _ (j, a, b))
  simp only [Function.comp, Prod.map, id, BihomogeneousSystem.abelian_unit_and_product_data, Sum.elim_inr, norm_mul, norm_pow]
  have : c ^ e / 4 * Real.exp (-(e * r * X.size ξ)) = 1 / 2 * (1 / 2) * (c * Real.exp (-(r * X.size ξ))) ^ e := by
    rw [mul_pow, ← Real.exp_nat_mul, show (e : ℝ) * -(r * X.size ξ) = -(e * r * X.size ξ) by ring]
    ring
  rw [this]
  gcongr

omit [Fintype α] [Fintype β] [Fintype δ] [Fintype S] in
private theorem BihomogeneousSystem.selected_product_norm_upper_bound (hχ : X.HasBaseDecay χ t) (u : α × β) : ∃ D : ℝ, ∀ s, ∀ ξ ∈ X.reduced,
    ‖X.abelian_unit_and_product_data χ e n s ξ (.inl true, u)‖ ≤
      ‖fourierMonomial X.denominator ξ‖ ^ (m * e + 1) * (D * Real.exp (-(t * X.size ξ))) := by
  classical
  obtain ⟨A, hA⟩ := hχ
  obtain ⟨R, C, U, sub, -, -, hC⟩ := X.upper
  refine ⟨C * C * (A * max C 1 ^ Fintype.card γ * C ^ n * C ^ (m * e)), fun s ξ hξ => ?_⟩
  obtain ⟨c, hc⟩ := hA s ξ hξ
  obtain ⟨h1, h2, -⟩ := hC s ξ (sub hξ)
  have h3 : ‖∏ d ∈ Finset.univ.erase c, X.base s ξ (χ d)‖ ≤ max C 1 ^ Fintype.card γ := by
    rw [norm_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun d _ => (h1 (χ d)).trans (le_max_left C 1)).trans ?_
    rw [Finset.prod_const]
    exact pow_le_pow_right₀ (le_max_right _ _) (Finset.card_le_univ _)
  have h4 := h1 u.1
  have h5 := h2 u.2
  have h6 := (norm_nonneg _).trans hc
  have h7 := (norm_nonneg _).trans h4
  simp only [BihomogeneousSystem.abelian_unit_and_product_data, Sum.elim_inl, Bool.cond_true]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c)]
  simp only [norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc _ ≤ C * C * (A * Real.exp (-(t * X.size ξ)) * max C 1 ^ Fintype.card γ * C ^ n * C ^ (m * e)) := by gcongr
    _ = _ := by ring

theorem BihomogeneousSystem.form_block_is_adapted_generator (hl : X.HasExponentialLowerBound r) {B : ℕ} {Y : System σ _ S B} (hr : Y.reduced = X.reduced)
    (hWitness : Y.value = X.abelian_unit_and_product_data χ e n) : Y.IsProjectiveImmersion (Prod.map .inr id) := by
  intro s ξ hξ c v h
  rw [hr] at hξ
  rw [hWitness] at h
  obtain ⟨c₀, hc₀, hLower37⟩ := hl
  obtain ⟨j, hj⟩ := hLower37 s ξ hξ
  obtain ⟨⟨a₀, ha⟩, b₀, hb⟩ := X.lower s ξ hξ
  have mem := X.hSiegel4 hξ
  have a0 : X.base s ξ a₀ ≠ 0 := norm_pos_iff.1 (one_half_pos.trans_le ha)
  have prodB : X.fibre s ξ b₀ ≠ 0 := norm_pos_iff.1 (one_half_pos.trans_le hb)
  have hInvJNonneg : X.form s ξ j ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hj)
  have ne := fourier_monomial_ne_zero2 X.denominator
  have standardPencil : DifferentiableAt ℂ (fun t : ℂ => fourierMonomial X.denominator (ξ + t • v)) 0 := by
    unfold fourierMonomial
    fun_prop
  have dA (a) : DifferentiableAt ℂ (fun t : ℂ => X.base s (ξ + t • v) a) 0 :=
    differentiable_at_zero_along_line2 (X.leftFourier s a) X.isOpen mem v
  have hMAux (b) : DifferentiableAt ℂ (fun t : ℂ => X.fibre s (ξ + t • v) b) 0 := by
    simpa only [mul_div_cancel_left₀ _ (ne _)] using
      (differentiable_at_zero_along_line2 (X.rightFourier s b) X.isOpen mem v).fun_div standardPencil (ne _)
  have hSplitBound : DifferentiableAt ℂ (fun t : ℂ => X.form s (ξ + t • v) j) 0 := by
    simpa only [mul_div_cancel_left₀ _ (pow_ne_zero m (ne _))] using
      (differentiable_at_zero_along_line2 (X.hasBoundedFourierExpansion_frame s j) X.isOpen mem v).fun_div (standardPencil.fun_pow m) (pow_ne_zero m (ne _))
  have hApprox12 := (standardPencil.fun_pow (m * e + 1)).fun_mul (hSplitBound.fun_pow e)
  have hA (a) := has_deriv_at_of_mul_eq_scaled (c := c) (hApprox12.fun_mul (hMAux b₀)) (by simp [ne, hInvJNonneg, prodB]) (dA a) (by
    convert h (j, a, b₀) using 2 <;>
    · simp [BihomogeneousSystem.abelian_unit_and_product_data]
      ring)
  have hB (b) := has_deriv_at_of_mul_eq_scaled (c := c) (hApprox12.fun_mul (dA a₀)) (by simp [ne, hInvJNonneg, a0]) (hMAux b) (by
    convert h (j, a₀, b) using 2 <;>
    · simp [BihomogeneousSystem.abelian_unit_and_product_data]
      ring)
  simp only [zero_smul, add_zero] at hA hB
  exact X.phaseBound s ξ hξ _ _ v hA hB

theorem BihomogeneousSystem.form_block_dominates_selected_product (hχ : X.HasBaseDecay χ t) (hl : X.HasExponentialLowerBound r) (he : e * r < t) {B : ℕ}
    {Y : System σ _ S B} (hd : Y.domain = X.domain) (hr : Y.reduced = X.reduced) (hWitness : Y.value = X.abelian_unit_and_product_data χ e n)
    (u : α × β) : Y.HasCompactRatioSuperlevels (Prod.map .inr id) (.inl true, u) := by
  intro s ε hε
  obtain ⟨c, hc, low⟩ := X.form_block_norm_lower_bound (χ := χ) (e := e) (n := n) hl
  obtain ⟨D, up⟩ := X.selected_product_norm_upper_bound (e := e) (n := n) hχ u
  obtain ⟨K, hK, sub, mem⟩ := X.compact (D / (ε * c) / (t - e * r))
  have pos (ξ) : 0 < ‖fourierMonomial X.denominator ξ‖ ^ (m * e + 1) :=
    pow_pos (norm_pos_iff.2 (fourier_monomial_ne_zero2 _ _)) _
  refine ⟨K, hK, hd ▸ sub, fun ξ hξ h0 => ?_, fun ξ hξ h => ?_⟩
  · obtain ⟨s', combined, hXi, a, ha, h⟩ := Y.reduce s ξ (hd ▸ sub hξ)
    have h1 := low s' combined (hr ▸ hXi)
    have h2 : Y.value s' combined ∘ Prod.map Sum.inr id = 0 := by
      rw [h] at h0
      exact (smul_eq_zero_iff_right ha).1 h0
    rw [← hWitness, h2, norm_zero] at h1
    exact absurd h1 (not_le.2 (mul_pos (pos _) (by positivity)))
  · rw [hr] at hξ
    rw [hWitness] at h
    refine mem ξ hξ ?_
    have h0 := ((mul_le_mul_of_nonneg_left (low s ξ hξ) hε.le).trans h).trans (up s ξ hξ)
    rw [mul_left_comm] at h0
    have h1 := le_of_mul_le_mul_left h0 (pos ξ)
    have h2 : Real.exp (-(e * r * X.size ξ)) =
        Real.exp (X.size ξ * (t - e * r)) * Real.exp (-(t * X.size ξ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : ε * c * Real.exp (X.size ξ * (t - e * r)) ≤ D := by
      refine le_of_mul_le_mul_right ?_ (Real.exp_pos (-(t * X.size ξ)))
      rw [h2] at h1
      linarith
    have h4 := Real.add_one_le_exp (X.size ξ * (t - e * r))
    rw [le_div_iff₀ (sub_pos.2 he), le_div_iff₀ (mul_pos hε hc)]
    nlinarith [mul_pos hε hc]

end HeightConstants
