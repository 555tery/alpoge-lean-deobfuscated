/- Reading edition
Establishes convergence of normalized squared distance differences along constant speed
rays in CAT(0) spaces and proves Lipschitz bounds, continuity, and scaling of the limit.
-/

module

public import P.Auxiliary.G.GeodesicConvexityAndRigidity

@[expose] public section

open Filter Topology Set
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory
namespace CompleteCATZeroSpace
variable {X : Type*} [MetricSpace X] {γ γ' : ℝ≥0 → X} {c c' : ℝ}

def rayPairingApprox (γ : ℝ≥0 → X) (n : X) (t : ℝ≥0) : ℝ := (dist (γ 0) (γ t) ^ 2 - dist n (γ t) ^ 2) / (2 * t)

theorem rayPairing_eq_of_tendsto {n : X} {b : ℝ} (h : Tendsto (rayPairingApprox γ n) atTop (𝓝 b)) : busemannSlope γ n = b := h.limUnder_eq

theorem rayPairing_isometry {Y : Type*} [MetricSpace Y] {g : X → Y} (hg : Isometry g) (γ : ℝ≥0 → X) (n : X) :
    busemannSlope (fun t => g (γ t)) (g n) = busemannSlope γ n := by
  simp only [busemannSlope, hg.dist_eq]

theorem tendsto_const_div_two_mul (a : ℝ) : Tendsto (fun t : ℝ≥0 => a / (2 * (t : ℝ))) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id |>.const_mul_atTop two_pos)

theorem rayPairing_basepoint (γ : ℝ≥0 → X) : busemannSlope γ (γ 0) = 0 :=
  rayPairing_eq_of_tendsto (tendsto_const_nhds.congr fun t => by rw [rayPairingApprox, sub_self, zero_div])

theorem isRay_const (p : X) : isConstSpeedGeodesic (fun _ => p) 0 := fun _ _ => by rw [dist_self, zero_mul]

theorem rayPairing_const (p n : X) : busemannSlope (fun _ => p) n = 0 :=
  rayPairing_eq_of_tendsto ((tendsto_const_div_two_mul (-dist n p ^ 2)).congr fun t => by simp [rayPairingApprox])

theorem isConstSpeedGeodesic.dist_zero_left2 (h : isConstSpeedGeodesic γ c) (t : ℝ≥0) : dist (γ 0) (γ t) = c * t := by
  rw [h, NNReal.coe_zero, zero_sub, abs_neg, abs_of_nonneg t.coe_nonneg]

variable [CompleteCATZeroSpace X]

theorem isConstSpeedGeodesic.eq_geodesic_point_div (h : isConstSpeedGeodesic γ c) {s t : ℝ≥0} (hst : s ≤ t) (ht : 0 < t) :
    γ s = interp (γ 0) (γ t) (s / t) := by
  have ht' : (0 : ℝ) < t := ht
  have hst' : (s : ℝ) ≤ t := hst
  have cn := dist_sq_interp_le (γ 0) (γ t) (γ s) (t := s / t) ⟨by positivity, (div_le_one ht').2 hst'⟩
  rw [dist_comm (γ s) (γ 0), h.dist_zero_left2, h.dist_zero_left2, h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst')] at cn
  have zero : (1 - (s : ℝ) / t) * (c * s) ^ 2 + s / t * (c * (t - s)) ^ 2 - s / t * (1 - s / t) * (c * t) ^ 2 = 0 := by
    field_simp
    ring
  rw [zero] at cn
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm cn (sq_nonneg _)))

theorem isConstSpeedGeodesic.antitoneOn_corrected_rayPairingApprox (h : isConstSpeedGeodesic γ c) (n : X) :
    AntitoneOn (fun t : ℝ≥0 => rayPairingApprox γ n t + dist n (γ 0) ^ 2 / (2 * t)) (Ioi 0) := by
  intro s hs t ht hst
  have hs' : (0 : ℝ) < s := hs
  have ht' : (0 : ℝ) < t := ht
  have hst' : (s : ℝ) ≤ t := hst
  have cn := dist_sq_interp_le (γ 0) (γ t) n (t := s / t) ⟨by positivity, (div_le_one ht').2 hst'⟩
  rw [← h.eq_geodesic_point_div hst ht, h.dist_zero_left2] at cn
  simp only [rayPairingApprox, h.dist_zero_left2, ← add_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have key : (t : ℝ) * dist n (γ s) ^ 2 ≤
      (t - s) * dist n (γ 0) ^ 2 + s * dist n (γ t) ^ 2 - s * (t - s) * t * c ^ 2 := by
    refine (mul_le_mul_of_nonneg_left cn ht'.le).trans_eq ?_
    field_simp
  nlinarith

omit [CompleteCATZeroSpace X] in
theorem isConstSpeedGeodesic.corrected_rayPairingApprox_lower_bound (h : isConstSpeedGeodesic γ c) (n : X) {t : ℝ≥0} (ht : 0 < t) :
    -(c * dist n (γ 0)) ≤ rayPairingApprox γ n t + dist n (γ 0) ^ 2 / (2 * t) := by
  have ht' : (0 : ℝ) < t := ht
  have hDistTriangle := dist_triangle n (γ 0) (γ t)
  rw [h.dist_zero_left2] at hDistTriangle
  have sq := pow_le_pow_left₀ dist_nonneg hDistTriangle 2
  rw [rayPairingApprox, h.dist_zero_left2, ← add_div, le_div_iff₀ (by positivity)]
  nlinarith

theorem isConstSpeedGeodesic.tendsto_rayPairingApprox_and_le (h : isConstSpeedGeodesic γ c) (n : X) :
    Tendsto (rayPairingApprox γ n) atTop (𝓝 (busemannSlope γ n)) ∧
    ∀ t, 0 < t → busemannSlope γ n ≤ rayPairingApprox γ n t + dist n (γ 0) ^ 2 / (2 * t) := by
  set g := fun t : ℝ≥0 => rayPairingApprox γ n t + dist n (γ 0) ^ 2 / (2 * t) with hg
  have anti : Antitone fun t : ℝ≥0 => g (max t 1) := fun s t hst =>
    h.antitoneOn_corrected_rayPairingApprox n (lt_max_of_lt_right one_pos) (lt_max_of_lt_right one_pos) (max_le_max_right 1 hst)
  have bdd : BddBelow (range fun t : ℝ≥0 => g (max t 1)) :=
    ⟨_, by rintro _ ⟨t, rfl⟩; exact h.corrected_rayPairingApprox_lower_bound n (lt_max_of_lt_right one_pos)⟩
  have lim : Tendsto g atTop (𝓝 (⨅ t, g (max t 1))) := by
    refine (tendsto_atTop_ciInf anti bdd).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [max_eq_left ht]
  have lim' : Tendsto (rayPairingApprox γ n) atTop (𝓝 (⨅ t, g (max t 1))) := by
    have := lim.sub (tendsto_const_div_two_mul (dist n (γ 0) ^ 2))
    rw [sub_zero] at this
    exact this.congr fun t => add_sub_cancel_right _ _
  rw [rayPairing_eq_of_tendsto lim']
  refine ⟨lim', fun t ht => le_of_tendsto lim ?_⟩
  filter_upwards [eventually_ge_atTop t] with s hs
  exact h.antitoneOn_corrected_rayPairingApprox n ht (ht.trans_le hs) hs

theorem isConstSpeedGeodesic.tendsto_rayPairingApprox (h : isConstSpeedGeodesic γ c) (n : X) :
    Tendsto (rayPairingApprox γ n) atTop (𝓝 (busemannSlope γ n)) :=
  (h.tendsto_rayPairingApprox_and_le n).1

theorem isConstSpeedGeodesic.dist_sq_at_one_le (h : isConstSpeedGeodesic γ c) (n : X) :
    dist n (γ 1) ^ 2 ≤ dist n (γ 0) ^ 2 + c ^ 2 - 2 * busemannSlope γ n := by
  have := (h.tendsto_rayPairingApprox_and_le n).2 1 one_pos
  rw [rayPairingApprox, h.dist_zero_left2, NNReal.coe_one] at this
  linarith

theorem isConstSpeedGeodesic.rayPairing_sub_sub_le (h : isConstSpeedGeodesic γ c) (h' : isConstSpeedGeodesic γ' c')
    {D : ℝ} (hD : ∀ t, dist (γ t) (γ' t) ≤ D * t)
    (n n' : X) : (busemannSlope γ n - busemannSlope γ' n) - (busemannSlope γ n' - busemannSlope γ' n') ≤ D * dist n n' := by
  refine le_of_tendsto (((h.tendsto_rayPairingApprox n).sub (h'.tendsto_rayPairingApprox n)).sub
    ((h.tendsto_rayPairingApprox n').sub (h'.tendsto_rayPairingApprox n'))) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht' : (0 : ℝ) < t := ht
  have q := normalize_to_quadric n n' (γ t) (γ' t)
  have := mul_le_mul_of_nonneg_left (hD t) (dist_nonneg (x := n) (y := n'))
  simp only [rayPairingApprox, ← sub_div]
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem isConstSpeedGeodesic.abs_rayPairing_sub_sub_le (h : isConstSpeedGeodesic γ c) (h' : isConstSpeedGeodesic γ' c')
    {D : ℝ} (hD : ∀ t, dist (γ t) (γ' t) ≤ D * t)
    (n n' : X) : |(busemannSlope γ n - busemannSlope γ' n) - (busemannSlope γ n' - busemannSlope γ' n')| ≤ D * dist n n' := by
  have h₁ := h.rayPairing_sub_sub_le h' hD n n'
  have h₂ := h.rayPairing_sub_sub_le h' hD n' n
  rw [dist_comm n' n] at h₂
  exact abs_le.2 ⟨by linarith, h₁⟩

theorem isConstSpeedGeodesic.abs_rayPairing_sub_le (h : isConstSpeedGeodesic γ c) (n n' : X) : |busemannSlope γ n -
    busemannSlope γ n'| ≤ c * dist n n' := by
  simpa only [rayPairing_const, sub_zero] using h.abs_rayPairing_sub_sub_le (isRay_const (γ 0))
    (fun t => by rw [dist_comm, h.dist_zero_left2]) n n'

theorem isConstSpeedGeodesic.continuous_rayPairing (h : isConstSpeedGeodesic γ c) : Continuous (busemannSlope γ) :=
  (LipschitzWith.of_dist_le' (K := c) fun n n' => h.abs_rayPairing_sub_le n n').continuous

theorem isConstSpeedGeodesic.rayPairing_reparametrize (h : isConstSpeedGeodesic γ c) (ξ : ℝ≥0) (n : X) :
    busemannSlope (fun t => γ (t * ξ)) n = ξ * busemannSlope γ n := by
  rcases eq_zero_or_pos ξ with rfl | hξ
  · simp only [mul_zero, rayPairing_const, NNReal.coe_zero, zero_mul]
  have hXiPos : (0 : ℝ) < ξ := hξ
  have lim : Tendsto (fun t : ℝ≥0 => t * ξ) atTop atTop := by
    rw [← NNReal.tendsto_coe_atTop]
    simpa using (NNReal.tendsto_coe_atTop.2 tendsto_id).atTop_mul_const hXiPos
  refine rayPairing_eq_of_tendsto ((((h.tendsto_rayPairingApprox n).comp lim).const_mul (ξ : ℝ)).congr fun t => ?_)
  simp only [rayPairingApprox, Function.comp, zero_mul, NNReal.coe_mul]
  rcases eq_or_lt_of_le t.coe_nonneg with e | e
  · simp [← e]
  · field_simp

end CompleteCATZeroSpace
end AuxiliaryTheory
