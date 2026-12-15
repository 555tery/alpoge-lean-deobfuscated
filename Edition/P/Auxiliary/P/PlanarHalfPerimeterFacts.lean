/- Reading edition
Develops the half-perimeter of planar sets via support function integrals, proving
monotonicity, convex hull and Minkowski additivity, scaling, explicit segment, triangle
and trapezoid formulas, and perturbation estimates for point configurations.
-/

module

public import P.AdditionalResults.T.TwoModuleReexportHub
public import P.Auxiliary.P.PlanarSupportFunctionIntegrals
import P.Auxiliary.S.SupportBoundsForPlanarConfigurations

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
open Flat (halfSupportIntegral)
variable {V V' : Type} [Fintype V] [Fintype V']

theorem halfSupport_eq_halfPerimeter (y : V → EuclideanPlane) : halfSupportIntegral y = halfSupportIntegral2 (Set.range y) := by
  simp only [halfSupportIntegral, halfSupportIntegral2, PlanarSupport.range_support_eq_iSup]

theorem upper_add_lower_eq (y : V → EuclideanPlane) : upperHalfSupportIntegral y + lowerHalfSupportIntegral y =
    halfSupportIntegral y := by
  have hc := PlanarSupport.continuous_range_support y
  rw [halfSupport_eq_halfPerimeter, upperHalfSupportIntegral, lowerHalfSupportIntegral, halfSupportIntegral2, ← add_div,
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]

section sets
variable {K K' : Set EuclideanPlane}

theorem continuous_supportFun (hK : Bornology.IsBounded K) : Continuous (supportFunction K) := PlanarSupport.continuous_supportFun hK

theorem halfPerimeter_singleton (p : EuclideanPlane) : halfSupportIntegral2 {p} = 0 := by
  simp only [halfSupportIntegral2, PlanarSupport.support_singleton, PlanarSupport.integral_projection_full_period, zero_div]

private theorem halfPerimeter_empty : halfSupportIntegral2 ∅ = 0 := by simp [halfSupportIntegral2, PlanarSupport.support_empty]

private theorem halfPerimeter_mono_of_nonempty (h : K ⊆ K') (hNonzero : K.Nonempty) (hK' : Bornology.IsBounded K') :
    halfSupportIntegral2 K ≤ halfSupportIntegral2 K' := by
  simpa using PlanarSupport.half_support_le_of_projection_error (hK'.subset h) hK' 0 0 fun θ => by
    simpa [PlanarSupport.directional_projection_zero] using PlanarSupport.support_mono2 h hNonzero hK' θ

theorem halfPerimeter_nonneg (hK : Bornology.IsBounded K) : 0 ≤ halfSupportIntegral2 K := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact halfPerimeter_empty.ge
  · exact halfPerimeter_singleton p ▸ halfPerimeter_mono_of_nonempty (Set.singleton_subset_iff.2 hp) (Set.singleton_nonempty p) hK

theorem halfPerimeter_mono (h : K ⊆ K') (hK' : Bornology.IsBounded K') : halfSupportIntegral2 K ≤ halfSupportIntegral2 K' := by
  rcases K.eq_empty_or_nonempty with rfl | hNonzero
  · exact halfPerimeter_empty ▸ halfPerimeter_nonneg hK'
  · exact halfPerimeter_mono_of_nonempty h hNonzero hK'

theorem halfPerimeter_convexHull (hK : Bornology.IsBounded K) : halfSupportIntegral2 (convexHull ℝ K) = halfSupportIntegral2 K := by
  rw [halfSupportIntegral2, halfSupportIntegral2, PlanarSupport.support_convex_hull hK]

private theorem halfPerimeter_pair (p q : EuclideanPlane) : halfSupportIntegral2 (Set.range ![p, q]) = dist p q := by
  simp only [halfSupportIntegral2, PlanarSupport.support_pair, PlanarSupport.integral_max_projection_full_period]
  ring

theorem dist_le_halfPerimeter (hK : Bornology.IsBounded K) {p q : EuclideanPlane} (hp : p ∈ K) (hq : q ∈ K) :
    dist p q ≤ halfSupportIntegral2 K := by
  rw [← halfPerimeter_pair]
  refine halfPerimeter_mono ?_ hK
  rintro _ ⟨i, rfl⟩
  fin_cases i
  exacts [hp, hq]

open Pointwise in
theorem halfPerimeter_add (hK : Bornology.IsBounded K) (hK' : Bornology.IsBounded K') (h : K.Nonempty) (h' : K'.Nonempty) :
    halfSupportIntegral2 (K + K') = halfSupportIntegral2 K + halfSupportIntegral2 K' := by
  simp only [halfSupportIntegral2, PlanarSupport.support_add2 hK hK' h h']
  rw [intervalIntegral.integral_add ((continuous_supportFun hK).intervalIntegrable _ _)
    ((continuous_supportFun hK').intervalIntegrable _ _), add_div]

open Pointwise in
theorem halfPerimeter_smul (hK : Bornology.IsBounded K) {t : ℝ} (ht : 0 ≤ t) : halfSupportIntegral2 (t • K) =
    t * halfSupportIntegral2 K := by
  have _ := hK
  simp only [halfSupportIntegral2, PlanarSupport.support_nonneg_smul K ht, intervalIntegral.integral_const_mul, mul_div_assoc]

theorem halfPerimeter_le_of_near (hK' : Bornology.IsBounded K') {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ p ∈ K, ∃ q ∈ K', dist p q ≤ δ) :
    halfSupportIntegral2 K ≤ halfSupportIntegral2 K' + Real.pi * δ := by
  rcases K.eq_empty_or_nonempty with rfl | hNonzero
  · exact halfPerimeter_empty ▸ add_nonneg (halfPerimeter_nonneg hK') (mul_nonneg Real.pi_pos.le hδ)
  have hK : Bornology.IsBounded K := (hK'.cthickening (δ := δ)).subset fun p hp =>
    let ⟨q, hq, hpq⟩ := h p hp
    Metric.mem_cthickening_of_dist_le p q δ K' hq hpq
  refine PlanarSupport.half_support_le_of_projection_error hK hK' 0 δ fun θ =>
      PlanarSupport.support_le_of_projection_le hNonzero fun p hp => ?_
  obtain ⟨q, hq, hpq⟩ := h p hp
  rw [PlanarSupport.directional_projection_zero]
  linarith [PlanarSupport.projection_le_add_dist θ p q, PlanarSupport.projection_le_support hK' hq θ]

theorem exists_finite_approx2 (hK : Bornology.IsBounded K) (hNonzero : K.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset EuclideanPlane, S.Nonempty ∧ (S : Set EuclideanPlane) ⊆ K ∧ halfSupportIntegral2 K - ε ≤ halfSupportIntegral2 S := by
  have hTotallyBounded : TotallyBounded K := hK.isCompact_closure.totallyBounded.subset subset_closure
  have hδ : 0 < ε / Real.pi := div_pos hε Real.pi_pos
  obtain ⟨S, hSK, hfin, hcover⟩ := Metric.finite_approx_of_totallyBounded hTotallyBounded _ hδ
  have hNetCover : ∀ p ∈ K, ∃ q ∈ S, dist p q ≤ ε / Real.pi := fun p hp => by
    obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 (hcover hp)
    exact ⟨q, hq, (Metric.mem_ball.1 hpq).le⟩
  lift S to Finset EuclideanPlane using hfin
  obtain ⟨p, hp⟩ := hNonzero
  obtain ⟨q, hq, -⟩ := hNetCover p hp
  refine ⟨S, ⟨q, hq⟩, hSK, ?_⟩
  have h := halfPerimeter_le_of_near S.finite_toSet.isBounded hδ.le hNetCover
  rw [mul_div_cancel₀ _ Real.pi_ne_zero] at h
  linarith

end sets

theorem halfSupport_nonneg (y : V → EuclideanPlane) : 0 ≤ halfSupportIntegral y :=
    halfSupport_eq_halfPerimeter y ▸ halfPerimeter_nonneg (PlanarSupport.bounded_finite_range y)

theorem halfSupport_mono_hull (y : V → EuclideanPlane) (y' : V' → EuclideanPlane) (h : ∀ v, y v ∈ convexHull ℝ (Set.range y')) :
    halfSupportIntegral y ≤ halfSupportIntegral y' := by
  rw [halfSupport_eq_halfPerimeter, halfSupport_eq_halfPerimeter, ← halfPerimeter_convexHull (PlanarSupport.bounded_finite_range y')]
  exact halfPerimeter_mono (Set.range_subset_iff.2 h) (isBounded_convexHull.2 (PlanarSupport.bounded_finite_range y'))

theorem halfSupport_congr_range (y : V → EuclideanPlane) (y' : V' → EuclideanPlane) (h : Set.range y =
    Set.range y') : halfSupportIntegral y = halfSupportIntegral y' := by
  rw [halfSupport_eq_halfPerimeter, halfSupport_eq_halfPerimeter, h]

theorem halfSupport_smul (y : V → EuclideanPlane) {t : ℝ} (ht : 0 ≤ t) : halfSupportIntegral (fun v =>
    t • y v) = t * halfSupportIntegral y := by
  rw [halfSupport_eq_halfPerimeter, halfSupport_eq_halfPerimeter,
      ← halfPerimeter_smul (PlanarSupport.bounded_finite_range y) ht, Set.smul_set_range]

theorem halfSupport_translate (y : V → EuclideanPlane) (c : EuclideanPlane) : halfSupportIntegral (fun v =>
    y v + c) = halfSupportIntegral y := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact halfSupport_congr_range _ _ (by rw [Set.range_eq_empty, Set.range_eq_empty])
  simp only [halfSupport_eq_halfPerimeter, halfSupportIntegral2, PlanarSupport.range_support_translate]
  rw [intervalIntegral.integral_add ((PlanarSupport.continuous_range_support y).intervalIntegrable _ _)
    ((PlanarSupport.continuous_projection_angle c).intervalIntegrable _ _), PlanarSupport.integral_projection_full_period, add_zero]

theorem halfSupport_const (p : EuclideanPlane) : halfSupportIntegral (fun _ : V => p) = 0 := by
  refine le_antisymm ?_ (halfSupport_nonneg _)
  rw [halfSupport_eq_halfPerimeter, ← halfPerimeter_singleton p]
  exact halfPerimeter_mono Set.range_const_subset Bornology.isBounded_singleton

theorem halfSupport_le_of_close (y y' : V → EuclideanPlane) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ v, dist (y v) (y' v) ≤ δ) :
    halfSupportIntegral y ≤ halfSupportIntegral y' + Real.pi * δ := by
  rw [halfSupport_eq_halfPerimeter, halfSupport_eq_halfPerimeter]
  refine halfPerimeter_le_of_near (PlanarSupport.bounded_finite_range y') hδ ?_
  rintro _ ⟨v, rfl⟩
  exact ⟨y' v, ⟨v, rfl⟩, h v⟩

theorem halfSupport_pair (p q : EuclideanPlane) : halfSupportIntegral ![p, q] =
    dist p q := by rw [halfSupport_eq_halfPerimeter, halfPerimeter_pair]

theorem halfSupport_triple (p q r : EuclideanPlane) : halfSupportIntegral ![p, q, r] = (dist p q + dist q r + dist r p) / 2 := by
  have hint : ∀ d : EuclideanPlane, IntervalIntegrable (fun θ => |directionalProjection θ d|) MeasureTheory.volume 0 (0 + Real.pi) :=
    fun d => (PlanarSupport.continuous_projection_angle d).abs.intervalIntegrable _ _
  have h := PlanarSupport.twice_half_support_eq_width_integral (PlanarSupport.bounded_finite_range ![p, q, r])
  simp only [PlanarSupport.triangle_width_eq_half_edge_sum] at h
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add ((hint _).add (hint _)) (hint _),
    intervalIntegral.integral_add (hint _) (hint _), PlanarSupport.integral_abs_projection_half_period,
        PlanarSupport.integral_abs_projection_half_period,
    PlanarSupport.integral_abs_projection_half_period] at h
  rw [halfSupport_eq_halfPerimeter, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  linarith

private theorem dist_plane_eq_sqrt (a b c d : ℝ) : dist (!₂[a, b] : EuclideanPlane) !₂[c, d] = √((d - b) ^ 2 + (a - c) ^ 2) := by
  rw [dist_eq_norm, PlanarSupport.plane_norm_eq_sqrt]
  congr 1
  simp; ring

theorem halfSupport_trapezoid {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (hL : 0 ≤ L) :
    halfSupportIntegral ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] =
      ((a' - a) + (c' - c) + √(L ^ 2 + (a - c) ^ 2) + √(L ^ 2 + (a' - c') ^ 2)) / 2 := by
  have _ := hL
  have hπ := Real.pi_pos
  have h := PlanarSupport.twice_half_support_split (PlanarSupport.bounded_finite_range ![!₂[a, 0], !₂[a', 0],
      !₂[c, L], !₂[c', L]]) (-(Real.pi / 2))
  rw [PlanarSupport.interval_integral_congr_on_Icc (by linarith) fun θ hθ => PlanarSupport.support_two_levels_cos_nonneg (L := L) ha hc
      (Real.cos_nonneg_of_mem_Icc ⟨hθ.1, by linarith [hθ.2]⟩),
    PlanarSupport.interval_integral_congr_on_Icc (by linarith) fun θ hθ => PlanarSupport.support_two_levels_cos_nonpos (L := L) ha hc
      (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hθ.1]) (by linarith [hθ.2])),
    PlanarSupport.integral_max_projection_half_period, PlanarSupport.integral_max_projection_half_period,
        dist_plane_eq_sqrt, dist_plane_eq_sqrt, Real.sin_add_pi, Real.cos_add_pi] at h
  simp only [Real.sin_neg, Real.cos_neg, Real.sin_pi_div_two, Real.cos_pi_div_two, sub_zero,
    Matrix.cons_val_zero] at h
  rw [halfSupport_eq_halfPerimeter]
  linarith

theorem sqrt_sq_add_bounds {L x : ℝ} (hL : 0 < L) :
    L + x ^ 2 / (2 * L) - x ^ 4 / (8 * L ^ 3) ≤ √(L ^ 2 + x ^ 2) ∧ √(L ^ 2 + x ^ 2) ≤ L + x ^ 2 / (2 * L) := by
  obtain ⟨s, hs⟩ : ∃ s, √(L ^ 2 + x ^ 2) = L + s := ⟨√(L ^ 2 + x ^ 2) - L, by ring⟩
  have hs0 : 0 ≤ s := by
    have : L ≤ √(L ^ 2 + x ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg x])
    linarith
  have hx : x ^ 2 = 2 * L * s + s ^ 2 := by
    have := Real.sq_sqrt (by positivity : 0 ≤ L ^ 2 + x ^ 2)
    rw [hs] at this
    linarith
  have hSquareDivEq : x ^ 2 / (2 * L) = s + s ^ 2 / (2 * L) := by rw [hx]; field_simp
  have hSquareDivNonneg : 0 ≤ s ^ 2 / (2 * L) := by positivity
  have hFourthDivEq : x ^ 4 / (8 * L ^ 3) = (x ^ 2 / (2 * L)) ^ 2 / (2 * L) := by field_simp; ring
  have hsq : s ^ 2 / (2 * L) ≤ (x ^ 2 / (2 * L)) ^ 2 / (2 * L) := by
    gcongr
    linarith
  rw [hs, hFourthDivEq]
  constructor <;> linarith

theorem coord_le_upper (k : V → EuclideanPlane) (i : V) : k i 1 ≤ upperHalfSupportIntegral k := by
  have h := PlanarSupport.interval_integral_mono_of_continuous Real.pi_pos.le (PlanarSupport.continuous_projection_angle
      (k i)) (PlanarSupport.continuous_range_support k)
    fun θ _ => PlanarSupport.projection_le_range_support k i θ
  rw [PlanarSupport.integral_projection_zero_pi] at h
  unfold upperHalfSupportIntegral
  linarith

theorem neg_coord_le_lower (k : V → EuclideanPlane) (i : V) : -k i 1 ≤ lowerHalfSupportIntegral k := by
  have h := PlanarSupport.interval_integral_mono_of_continuous (a := Real.pi) (b := 2 * Real.pi) (by linarith [Real.pi_pos])
    (PlanarSupport.continuous_projection_angle (k i)) (PlanarSupport.continuous_range_support k) fun θ _ =>
        PlanarSupport.projection_le_range_support k i θ
  rw [PlanarSupport.integral_projection_pi_two_pi] at h
  unfold lowerHalfSupportIntegral
  linarith

theorem upper_translate [Nonempty V] (k : V → EuclideanPlane) (c : EuclideanPlane) : upperHalfSupportIntegral (fun v =>
    k v + c) = upperHalfSupportIntegral k + c 1 := by
  simp only [upperHalfSupportIntegral, PlanarSupport.range_support_translate]
  rw [intervalIntegral.integral_add ((PlanarSupport.continuous_range_support k).intervalIntegrable _ _)
    ((PlanarSupport.continuous_projection_angle c).intervalIntegrable _ _), PlanarSupport.integral_projection_zero_pi]
  ring

theorem halfSupport_add_base (k : V → EuclideanPlane) {a a' d : ℝ} (h : ∀ i, a ≤ k i 0 ∧ k i 0 ≤ a' ∧ -d ≤ k i 1) (ha : ∃ i, k i 0 = a)
    (ha' : ∃ i, k i 0 = a') :
    halfSupportIntegral (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = upperHalfSupportIntegral k + d + (a' - a) / 2 := by
  have hπ := Real.pi_pos
  have haLe : a ≤ a' := (h ha.choose).1.trans (h ha.choose).2.1
  have hUpperIntegralEq : upperHalfSupportIntegral (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = upperHalfSupportIntegral k := by
    rw [upperHalfSupportIntegral, upperHalfSupportIntegral, PlanarSupport.interval_integral_congr_on_Icc hπ.le fun θ hθ =>
        PlanarSupport.support_add_base_sin_nonneg k (fun i => (h i).2.2) ha ha'
      (Real.sin_nonneg_of_mem_Icc hθ)]
  have affine_height_le_projection_add_const : lowerHalfSupportIntegral (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = d + (a' - a) / 2 := by
    have hSinNonpos : ∀ θ ∈ Set.Icc Real.pi (Real.pi + Real.pi), Real.sin θ ≤ 0 := fun θ hθ => by
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := θ - Real.pi) (by linarith [hθ.1]) (by linarith [hθ.2])
      rwa [Real.sin_sub_pi, neg_nonneg] at this
    rw [lowerHalfSupportIntegral, two_mul Real.pi, PlanarSupport.interval_integral_congr_on_Icc (by linarith) fun θ hθ =>
        PlanarSupport.support_add_base_sin_nonpos k h (hSinNonpos θ hθ),
      PlanarSupport.integral_max_projection_half_period, dist_plane_eq_sqrt, sub_self, zero_pow two_ne_zero,
          zero_add, Real.sqrt_sq_eq_abs,
      abs_of_nonpos (sub_nonpos.2 haLe)]
    simp; ring
  rw [← upper_add_lower_eq, hUpperIntegralEq, affine_height_le_projection_add_const, add_assoc]

theorem halfSupport_lift_lower_bound (base : V → EuclideanPlane) (k : V' → EuclideanPlane) {ϖ Y H δ : ℝ} (hH :
    0 < H) (hϖ : 0 ≤ ϖ) (hY : 0 ≤ Y)
    (hb : ∀ v, base v 1 = 0 ∧ -ϖ ≤ base v 0 ∧ base v 0 ≤ Y) (h0 : ∃ i, k i = 0)
    (hk : ∀ i, k i 0 ≤ 0 ∧ ‖k i‖ ≤ δ) :
    halfSupportIntegral (fun o : Option V => o.elim !₂[0, H] base) + upperHalfSupportIntegral k - δ * (Y / H) ^ 2 - δ * (ϖ / H) ≤
      halfSupportIntegral (Sum.elim base fun i => !₂[0, H] + k i) := by
  have hNonzero : Nonempty V' := ⟨h0.choose⟩
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hk h0.choose).2
  have hπ := Real.pi_div_two_pos
  have hmono := PlanarSupport.support_le_translated_union_of_zero base k !₂[0, H] h0
  set A : Option V → EuclideanPlane := fun o => o.elim !₂[0, H] base with hA
  set B : V ⊕ V' → EuclideanPlane := Sum.elim base fun i => !₂[0, H] + k i with hB
  set f : ℝ → ℝ := fun θ => supportFunction (Set.range B) θ - supportFunction (Set.range A) θ - supportFunction (Set.range k) θ with hf
  have hSupportACont := PlanarSupport.continuous_range_support A
  have hSupportBCont := PlanarSupport.continuous_range_support B
  have hSupportKCont := PlanarSupport.continuous_range_support k
  have hcf : Continuous f := (hSupportBCont.fun_sub hSupportACont).fun_sub hSupportKCont
  set φ := min (Y / H) (Real.pi / 2) with hφ
  set ψ := min (ϖ / H) (Real.pi / 2) with hψ
  have hPhiNonneg : 0 ≤ φ := le_min (div_nonneg hY hH.le) hπ.le
  have hPsiNonneg : 0 ≤ ψ := le_min (div_nonneg hϖ hH.le) hπ.le
  have hφ1 : φ ≤ Y / H := min_le_left _ _
  have hPsiLeRatio : ψ ≤ ϖ / H := min_le_left _ _
  have hφ2 : φ ≤ Real.pi / 2 := min_le_right _ _
  have hPsiLeHalfPi : ψ ≤ Real.pi / 2 := min_le_right _ _
  have hNegScaled := PlanarSupport.const_mul_length_le_integral (c := -(δ * (Y / H))) hPhiNonneg hcf fun θ hθ => by
    linarith [hmono θ, PlanarSupport.range_support_le_small_angle hk hθ.1 (hθ.2.trans hφ1) (hθ.2.trans hφ2)]
  have hAngle := PlanarSupport.const_mul_length_le_integral (a := φ) (b := Real.pi - ψ) (c := 0) (by linarith) hcf fun θ hθ => by
    linarith [PlanarSupport.support_add_le_translated_union base k !₂[0, H] fun v =>
        PlanarSupport.base_projection_le_apex hH hϖ hY (hb v) hθ.1 hθ.2]
  have hNegDelta := PlanarSupport.const_mul_length_le_integral (a := Real.pi - ψ) (b := Real.pi) (c := -δ) (by linarith) hcf fun θ _ => by
    linarith [hmono θ, PlanarSupport.range_support_le_norm_bound (fun i => (hk i).2) θ]
  have hsum : ∫ θ in (0 : ℝ)..Real.pi, f θ = 2 * (upperHalfSupportIntegral B - upperHalfSupportIntegral A -
      upperHalfSupportIntegral k) := by
    rw [intervalIntegral.integral_sub ((hSupportBCont.fun_sub hSupportACont).intervalIntegrable _ _)
        (hSupportKCont.intervalIntegrable _ _),
      intervalIntegral.integral_sub (hSupportBCont.intervalIntegrable _ _) (hSupportACont.intervalIntegrable _ _),
          upperHalfSupportIntegral, upperHalfSupportIntegral, upperHalfSupportIntegral]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcf.intervalIntegrable 0 φ) (hcf.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hcf.intervalIntegrable φ (Real.pi - ψ))
      (hcf.intervalIntegrable _ _)] at hsum
  have affine_height_le_projection_add_const : lowerHalfSupportIntegral A ≤ lowerHalfSupportIntegral B :=
    div_le_div_of_nonneg_right (PlanarSupport.interval_integral_mono_of_continuous (by linarith) hSupportACont
        hSupportBCont fun θ _ => hmono θ) zero_le_two
  have e1 : φ * (δ * (Y / H)) ≤ Y / H * (δ * (Y / H)) :=
    mul_le_mul_of_nonneg_right hφ1 (mul_nonneg hδ (hPhiNonneg.trans hφ1))
  have e2 : ψ * δ ≤ ϖ / H * δ := mul_le_mul_of_nonneg_right hPsiLeRatio hδ
  have hPhiMulNonneg : 0 ≤ φ * (δ * (Y / H)) := mul_nonneg hPhiNonneg (mul_nonneg hδ (hPhiNonneg.trans hφ1))
  have hPsiMulNonneg : 0 ≤ ψ * δ := mul_nonneg hPsiNonneg hδ
  rw [← upper_add_lower_eq, ← upper_add_lower_eq]
  linarith

theorem halfSupport_option_sub (y : V → EuclideanPlane) {u v : V} {H : ℝ} (hu : y u = 0) (hWitness : y v = !₂[0, H])
    (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ H) (b : EuclideanPlane) (hb : b 0 ≤ 0 ∧ 0 ≤ b 1 ∧ b 1 ≤ H) :
    halfSupportIntegral (fun o : Option V => o.elim b y) - halfSupportIntegral y = halfSupportIntegral ![0, !₂[0, H], b] - H := by
  have hVerticalLength : halfSupportIntegral ![0, !₂[0, H]] = H := by
    rw [halfSupport_pair, dist_zero_left, PlanarSupport.plane_norm_eq_sqrt]
    simpa using Real.sqrt_sq (hb.2.1.trans hb.2.2)
  have h := PlanarSupport.support_gain_eq_triangle_gain y hu hWitness hy b hb
  conv_rhs => enter [2]; rw [← hVerticalLength]
  simp only [halfSupport_eq_halfPerimeter]
  exact le_antisymm
    (PlanarSupport.half_support_sub_le_of_support_sub_le (PlanarSupport.bounded_finite_range _)
        (PlanarSupport.bounded_finite_range _) (PlanarSupport.bounded_finite_range _)
      (PlanarSupport.bounded_finite_range _) fun θ => (h θ).le)
    (PlanarSupport.half_support_sub_le_of_support_sub_le (PlanarSupport.bounded_finite_range _)
        (PlanarSupport.bounded_finite_range _) (PlanarSupport.bounded_finite_range _)
      (PlanarSupport.bounded_finite_range _) fun θ => (h θ).ge)

theorem exists_flat_restriction (F : Flat) (h : F.PositivelyHomogeneous) : ∃ G : Flat, G.PositivelyHomogeneous ∧
    ∀ x : LabeledTensor EuclideanPlane, G.val x = F.val { x with y := fun v => !₂[x.y v 0, -x.y v 1] } := by
  let σ : EuclideanPlane → EuclideanPlane := fun p => !₂[p 0, -p 1]
  have hdist : ∀ p q, dist (σ p) (σ q) = dist p q := fun p q => by
    rw [dist_plane_eq_sqrt, dist_eq_norm, PlanarSupport.plane_norm_eq_sqrt, PiLp.sub_apply, PiLp.sub_apply]
    congr 1
    ring
  have hSigmaSmul : ∀ (t : ℝ) p, σ (t • p) = t • σ p := fun t p => by
    ext i
    fin_cases i <;> simp [σ]
  refine ⟨⟨F.toTensorValuation.comap2 σ, fun p q => by rw [TensorValuation.comap_d, F.distEq, hdist]⟩, fun x t ht => ?_, fun _ => rfl⟩
  have hx := h { x with y := fun v => σ (x.y v) } t ht
  simp only [← hSigmaSmul] at hx
  exact hx

end AuxiliaryTheory.PlanarValuation
