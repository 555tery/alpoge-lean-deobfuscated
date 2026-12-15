/- Reading edition
Approximates half the planar support integral from above by enclosing polygonal half
lengths and from below by sums of generator lengths inside the symmetrized convex hull.
-/

module

public import P.Auxiliary.H.HomogeneousEuclideanFlatFramework
import P.Auxiliary.I.IntegratedProjectionLengthBounds
import P.Auxiliary.P.PlanarSupportPointVariation

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

namespace Flat
open PlanarValuation PlanarValuation.PlanarSupport FourPointObstruction.PlanarSupportGeometry Real
variable {V : Type} [Fintype V] [Nonempty V]

omit [Nonempty V] in
private theorem half_support_integral_eq_range (y : V → EuclideanPlane) : halfSupportIntegral y = halfSupportIntegral2 (Set.range y) := by
  simp only [halfSupportIntegral, halfSupportIntegral2, range_support_eq_iSup]

private theorem support_neg_eq_shift_pi (y : V → EuclideanPlane) (θ : ℝ) :
    supportFunction (Set.range fun v => -y v) θ = supportFunction (Set.range y) (θ + π) := by
  have h : ∀ v, directionalProjection θ (-y v) = directionalProjection (θ + π) (y v) := fun v => by
    rw [directional_projection_add_pi, ← zero_sub, directional_projection_sub, directional_projection_zero, zero_sub]
  exact le_antisymm (range_support_le fun v => h v ▸ projection_le_range_support y v _)
    (range_support_le fun v => h v ▸ projection_le_range_support (fun v => -y v) v θ)

theorem half_support_integral_neg (y : V → EuclideanPlane) : halfSupportIntegral (fun v => -y v) = halfSupportIntegral y := by
  have h := twice_half_support_split (bounded_finite_range y) π
  have hc := continuous_range_support y
  rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)] at h
  rw [half_support_integral_eq_range, half_support_integral_eq_range, halfSupportIntegral2]
  simp only [support_neg_eq_shift_pi]
  rw [intervalIntegral.integral_comp_add_right (supportFunction (Set.range y)), zero_add,
    show 2 * π + π = π + π + π by ring, ← h]
  ring

private noncomputable def squareThickening (y : V → EuclideanPlane) (δ : ℝ) (q : V × Bool × Bool) : EuclideanPlane :=
  y q.1 + !₂[if q.2.1 then δ else -δ, if q.2.2 then δ else -δ]

omit [Nonempty V] in
private theorem projection_add_le_thickened_support (y : V → EuclideanPlane) {δ : ℝ} (hδ : 0 ≤ δ) (v : V) (θ : ℝ) :
    directionalProjection θ (y v) + δ ≤ supportFunction (Set.range (squareThickening y δ)) θ := by
  refine le_trans ?_ (projection_le_range_support (squareThickening y δ) (v, decide (0 ≤ cos θ), decide (0 ≤ sin θ)) θ)
  have habs : ∀ x : ℝ, (if decide (0 ≤ x) then δ else -δ) * x = δ * |x| := fun x => by
    by_cases hx : 0 ≤ x
    · simp [hx, abs_of_nonneg hx]
    · simp [hx, abs_of_neg (not_le.1 hx)]
  have hOneLeAbsCosAddAbsSin : 1 ≤ |cos θ| + |sin θ| := by
    have h1 : cos θ ^ 2 ≤ |cos θ| := by
      rw [← sq_abs, sq]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one θ)
    have h2 : sin θ ^ 2 ≤ |sin θ| := by
      rw [← sq_abs, sq]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one θ)
    linarith [cos_sq_add_sin_sq θ]
  rw [squareThickening, directional_projection_add, directional_projection_coords, habs, habs]
  linarith [mul_le_mul_of_nonneg_left hOneLeAbsCosAddAbsSin hδ]

private theorem thickened_half_integral_le (y : V → EuclideanPlane) {δ : ℝ} (hδ : 0 ≤ δ) :
    halfSupportIntegral2 (Set.range (squareThickening y δ)) ≤ halfSupportIntegral2 (Set.range y) + π * (2 * δ) := by
  have hle : ∀ (b : Bool) (x : ℝ), |x| ≤ 1 → (if b then δ else -δ) * x ≤ δ := fun b x hx => by
    have h1 := mul_le_mul_of_nonneg_left (abs_le.1 hx).1 hδ
    have h2 := mul_le_mul_of_nonneg_left (abs_le.1 hx).2 hδ
    split_ifs <;> linarith
  refine half_support_le_of_projection_error (bounded_finite_range _) (bounded_finite_range y) 0 _ fun θ => range_support_le fun q => ?_
  rw [squareThickening, directional_projection_add, directional_projection_coords, directional_projection_zero]
  linarith [projection_le_range_support y q.1 θ, hle q.2.1 _ (abs_cos_le_one θ), hle q.2.2 _ (abs_sin_le_one θ)]

theorem exists_enclosing_polygon (y : V → EuclideanPlane) {ε : ℝ} (hε : 0 < ε) : ∃ (n : ℕ) (v : ℕ → EuclideanPlane),
    Set.range y ⊆ convexHull ℝ (v '' Set.Iic n) ∧
    ∑ i ∈ range n, dist (v i) (v (i + 1)) + dist (v n) (v 0) ≤ 2 * (halfSupportIntegral y + ε) := by
  have hδ : 0 < ε / (2 * π) := div_pos hε two_pi_pos
  obtain ⟨n, p, hclosed, hSupport19, hApprox23⟩ := exists_closed_support_approximation (squareThickening y (ε / (2 * π))) hδ
  refine ⟨n, p, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    refine mem_convex_hull_of_projection_le ((Set.finite_Iic n).image p) fun θ => ?_
    obtain ⟨i, hi, h⟩ := hApprox23 θ
    exact ⟨p i, ⟨i, hi, rfl⟩, by linarith [projection_add_le_thickened_support y hδ.le v θ]⟩
  · have h1 := sum_norm_le_of_projection_bound (bounded_finite_range _) hSupport19
    have h2 := thickened_half_integral_le y hδ.le
    rw [show π * (2 * (ε / (2 * π))) = ε by field_simp] at h2
    simp only [dist_comm (p _) (p (_ + 1)), dist_eq_norm (p (_ + 1))]
    rw [hclosed, dist_self, half_support_integral_eq_range]
    linarith

private theorem exists_midpoint_realizing_width (y : V → EuclideanPlane) (θ : ℝ) : ∃ q : V × V,
    supportFunction (Set.range y) θ + supportFunction (Set.range y) (θ + π) = 2 * directionalProjection θ
        (midpoint ℝ (y q.1) (-y q.2)) := by
  obtain ⟨P, hP, -⟩ := exists_periodic_path y
  obtain ⟨u, hu⟩ := (hP θ).1
  obtain ⟨v, hVAtPiShift⟩ := (hP (θ + π)).1
  refine ⟨(u, v), ?_⟩
  rw [(hP θ).support_eq_projection, (hP (θ + π)).support_eq_projection, ← hu, ← hVAtPiShift,
      directional_projection_add_pi, midpoint_eq_smul_add, directional_projection_smul,
    ← sub_eq_add_neg (y u), directional_projection_sub, invOf_eq_inv]
  ring

omit [Fintype V] [Nonempty V] in
private theorem centered_subset_projection_le {n : ℕ} (e : Fin n → EuclideanPlane) (b : Fin n → Bool) (θ : ℝ) :
    4 * directionalProjection θ (-(∑ i, (1 / 4 : ℝ) • e i) + ∑ i, (if b i then (1 / 2 : ℝ) • e i else 0)) ≤
      ∑ i, |directionalProjection θ (e i)| := by
  have hsum : ∀ f : Fin n → EuclideanPlane, directionalProjection θ (∑ i, f i) = ∑ i, directionalProjection θ (f i) := fun f =>
    map_sum (⟨⟨directionalProjection θ, directional_projection_zero θ⟩, directional_projection_add θ⟩ : EuclideanPlane →+ ℝ) f univ
  rw [neg_add_eq_sub, directional_projection_sub, hsum, hsum, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  split_ifs
  · rw [directional_projection_smul, directional_projection_smul]
    linarith [le_abs_self (directionalProjection θ (e i))]
  · rw [directional_projection_smul, directional_projection_zero]
    linarith [neg_le_abs (directionalProjection θ (e i))]

theorem exists_inscribed_subset_sums (y : V → EuclideanPlane) {ε : ℝ} (hε : 0 < ε) : ∃ (n : ℕ) (c :
    EuclideanPlane) (s : Fin n → EuclideanPlane),
    (∀ b : Fin n → Bool, c + ∑ i, (if b i then s i else 0) ∈
      convexHull ℝ (Set.range fun p : V × V => midpoint ℝ (y p.1) (-y p.2))) ∧ halfSupportIntegral y - ε ≤ ∑ i, ‖s i‖ := by
  obtain ⟨n, p, hclosed, hSupport19, hApprox23⟩ := exists_closed_support_approximation y (div_pos hε pi_pos)
  let e : ℕ → EuclideanPlane := fun i => p (i + 1) - p i
  refine ⟨n, -(∑ i : Fin n, (1 / 4 : ℝ) • e i), fun i => (1 / 2 : ℝ) • e i, fun b => ?_, ?_⟩
  · refine mem_convex_hull_of_projection_le (Set.finite_range _) fun θ => ?_
    obtain ⟨q, hq⟩ := exists_midpoint_realizing_width y θ
    have h1 := centered_subset_projection_le (fun i : Fin n => e i) b θ
    rw [Fin.sum_univ_eq_sum_range (fun i => |directionalProjection θ (e i)|)] at h1
    exact ⟨_, ⟨q, rfl⟩, by linarith [hSupport19 θ]⟩
  · have hlen := support_integral_le_of_width_bound (bounded_finite_range y) (n := n) (e := e) (δ := 4 * (ε / π)) fun φ => by
      obtain ⟨i, hi, h1⟩ := hApprox23 φ
      obtain ⟨j, hj, h2⟩ := hApprox23 (φ + π)
      have h3 := two_mul_abs_sub_le_closed_variation (fun i => directionalProjection φ (p i)) (congrArg _ hclosed) hi hj
      rw [directional_projection_add_pi] at h2
      simp only [e, directional_projection_sub]
      linarith [le_abs_self (directionalProjection φ (p i) - directionalProjection φ (p j))]
    rw [show π * (4 * (ε / π)) / 2 = 2 * ε by field_simp; ring] at hlen
    simp only [norm_smul, Real.norm_eq_abs, abs_one_div, abs_two, ← mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun i => ‖e i‖), half_support_integral_eq_range]
    linarith

end Flat

end AuxiliaryTheory
