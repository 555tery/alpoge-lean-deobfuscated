/- Reading edition
Derives square side and diagonal equalities from extremal distance bounds and proves lower
bounds for distances between points on diagonals and opposite sides.
-/

module

public import P.Auxiliary.G.GeodesicValuationDistanceConvexity

@[expose] public section

open Set

namespace AuxiliaryTheory

namespace SquareGeometry
variable {P : Type}

theorem dist_sq_convex_of_dist_add (F : TensorValuation P) {x c v : P} {p q : ℝ} (h₁ : F.d x c = p) (h₂ : F.d c v =
    q) (h : F.d x v = p + q)
    (z : P) : (p + q) * F.d c z ^ 2 ≤ q * F.d x z ^ 2 + p * F.d v z ^ 2 - p * q * (p + q) := by
  have hp : 0 ≤ p := h₁ ▸ F.d_nonneg _ _
  have hq : 0 ≤ q := h₂ ▸ F.d_nonneg _ _
  rcases (add_nonneg hp hq).eq_or_lt with h0 | h0
  · obtain rfl : p = 0 := by linarith
    obtain rfl : q = 0 := by linarith
    simp
  have hr : p / (p + q) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one h0).2 (by linarith)⟩
  have key := F.dist_sq_le_of_segment (x := x) (v := v) (c := c) hr (by rw [h₁, h]; field_simp)
    (by rw [h₂, h]; field_simp; ring) z
  have := mul_le_mul_of_nonneg_left key h0.le
  refine this.trans_eq ?_
  rw [h]
  field_simp
  ring

structure IsMetricSquare (F : TensorValuation P) (L : ℝ) (A B C D : P) : Prop where
  selectedCoordinates : F.d A B = L
  hBCLe : F.d B C = L
  cd : F.d C D = L
  hDALe : F.d D A = L
  ac : F.d A C ^ 2 = 2 * L ^ 2
  rowSchedule : F.d B D ^ 2 = 2 * L ^ 2

theorem square_of_diagonal_sum_ge (F : TensorValuation P) {L : ℝ} {A B C D : P} (selectedCoordinates : F.d A B ≤ L) (hBCLe : F.d B C ≤ L)
    (cd : F.d C D ≤ L) (hDALe : F.d D A ≤ L) (h : 2 * √2 * L ≤ F.d A C + F.d B D) : IsMetricSquare F L A B C D := by
  have hL : 0 ≤ L := (F.d_nonneg _ _).trans selectedCoordinates
  have hq := F.distance_bounds A B C D
  have hs : 8 * L ^ 2 ≤ (F.d A C + F.d B D) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, show (2 : ℝ) ^ 2 * 2 = 8 by norm_num] at this
  have h1 := pow_le_pow_left₀ (F.d_nonneg _ _) selectedCoordinates 2
  have h2 := pow_le_pow_left₀ (F.d_nonneg _ _) hBCLe 2
  have h3 := pow_le_pow_left₀ (F.d_nonneg _ _) cd 2
  have h4 := pow_le_pow_left₀ (F.d_nonneg _ _) hDALe 2
  have hd : (F.d A C - F.d B D) ^ 2 ≤ 0 := by nlinarith
  have he : F.d A C = F.d B D := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hd (sq_nonneg _)))
  rw [he] at hq hs
  have side : ∀ {s : ℝ}, 0 ≤ s → s ≤ L → L ^ 2 ≤ s ^ 2 → s = L := fun h0 h1 h2 =>
    le_antisymm h1 (le_of_sq_le_sq h2 h0)
  refine ⟨side (F.d_nonneg _ _) selectedCoordinates ?_, side (F.d_nonneg _ _) hBCLe ?_, side (F.d_nonneg _ _) cd ?_,
    side (F.d_nonneg _ _) hDALe ?_, ?_, ?_⟩
  all_goals try rw [he]
  all_goals nlinarith

namespace IsMetricSquare
variable {F : TensorValuation P} {G : GeodesicValuation P} {L : ℝ} {A B C D : P}

theorem nonneg2 (h : IsMetricSquare F L A B C D) : 0 ≤ L := h.selectedCoordinates ▸ F.d_nonneg _ _

theorem rotate2 (h : IsMetricSquare F L A B C D) : IsMetricSquare F L B C D A :=
  ⟨h.hBCLe, h.cd, h.hDALe, h.selectedCoordinates, h.rowSchedule, F.d_comm A C ▸ h.ac⟩

theorem reflect3 (h : IsMetricSquare F L A B C D) : IsMetricSquare F L B A D C :=
  ⟨F.d_comm A B ▸ h.selectedCoordinates, F.d_comm D A ▸ h.hDALe, F.d_comm C D ▸ h.cd, F.d_comm B C ▸ h.hBCLe, h.rowSchedule, h.ac⟩

theorem half_side_sq_le_midpoint_dist_sq (h : IsMetricSquare G.toTensorValuation L A B C D) : L ^ 2 / 2 ≤
    G.d (G.interp A C (1 / 2)) B ^ 2 := by
  have hr : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨h₁, h₂⟩ := G.interp_distances A C _ hr
  have hD := G.dist_sq_le_of_segment hr h₁ h₂ D
  have ht := G.d_triangle B (G.interp A C (1 / 2)) D
  rw [G.d_comm A D, h.hDALe, h.cd, h.ac] at hD
  rw [G.d_comm B (G.interp A C (1 / 2))] at ht
  have := pow_le_pow_left₀ (G.d_nonneg _ _) ht 2
  rw [h.rowSchedule] at this
  nlinarith [sq_nonneg (G.d (G.interp A C (1 / 2)) B - G.d (G.interp A C (1 / 2)) D)]

theorem diagonal_dist_to_corner_lower (h : IsMetricSquare G.toTensorValuation L A B C D) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    (1 - t) * L ≤ G.d (G.interp A C t) B := by
  have hr : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨h0, by linarith⟩
  have hL := h.nonneg2
  rcases hL.eq_or_lt with rfl | hL'
  · simpa using G.d_nonneg _ _
  have he : 0 < G.d A C := by
    refine (G.d_nonneg _ _).lt_of_ne' fun h0 => ?_
    have := h.ac
    rw [h0] at this
    nlinarith
  have e₁ : G.d (G.interp A C t) (G.interp A C (1 / 2)) = (1 / 2 - t) * G.d A C := by
    rw [G.d_geodesic_geodesic A C ht hr, abs_of_nonpos (by linarith), neg_sub]
  have key := dist_sq_convex_of_dist_add G.toTensorValuation e₁ (G.interp_distances A C _ hr).2
      (by rw [(G.interp_distances A C t ht).2]; ring) B
  rw [G.d_comm C B, h.hBCLe] at key
  have hm := mul_le_mul_of_nonneg_left h.half_side_sq_le_midpoint_dist_sq (show 0 ≤ 1 - t by linarith)
  have hMidpointDistBound : (1 - t) * G.d (G.interp A C (1 / 2)) B ^ 2 ≤ G.d (G.interp A C t) B ^ 2 / 2 + (1 / 2 - t) * L ^ 2 -
      (1 / 2 - t) * (1 - t) * G.d A C ^ 2 / 2 := le_of_mul_le_mul_left (by linarith) he
  rw [h.ac] at hMidpointDistBound
  refine le_of_sq_le_sq ?_ (G.d_nonneg _ _)
  nlinarith [sq_nonneg (t * L)]

theorem side_point_dist_sq_lower (h : IsMetricSquare G.toTensorValuation L A B C D) {u : P} {r : ℝ} (hr : 0 ≤ r) (h₁ : G.d A u = r * L)
    (h₂ : G.d u B = (1 - r) * L) : L ^ 2 * ((1 - r) ^ 2 + 1) ≤ G.d u C ^ 2 := by
  have hL := h.nonneg2
  have key : ∀ t, 0 < t → t ≤ 1 / 2 → L ^ 2 * ((1 - r) ^ 2 + 1) ≤ G.d u C ^ 2 + t * (2 * L ^ 2) := fun t h0 h1 => by
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨h0.le, by linarith⟩
    have hSegmentEstimate := G.dist_sq_le_of_segment ht (G.interp_distances A C t ht).1 (G.interp_distances A C t ht).2 u
    have hTriangle := G.d_triangle (G.interp A C t) u B
    have hB := h.diagonal_dist_to_corner_lower h0.le h1
    rw [h₁, h.ac, G.d_comm C u] at hSegmentEstimate
    have hu : (r - t) * L ≤ G.d (G.interp A C t) u := by linarith
    have := mul_le_mul_of_nonneg_left hu (mul_nonneg hr hL)
    refine le_of_mul_le_mul_left ?_ h0
    nlinarith [sq_nonneg (G.d (G.interp A C t) u - r * L)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hp : 0 < 2 * L ^ 2 + 1 := by positivity
  refine (key (min (1 / 2) (ε / (2 * L ^ 2 + 1))) (by positivity) (min_le_left ..)).trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hp]
  nlinarith

theorem side_le_opposite_points_dist (h : IsMetricSquare G.toTensorValuation L A B C D) {z u : P} {r : ℝ} (hr :
    r ≤ 1) (z₁ : G.d A z = r * L)
    (z₂ : G.d z B = (1 - r) * L) (u₁ : G.d D u = r * L) (secondVolume : G.d u C = (1 - r) * L) : L ≤ G.d z u := by
  have hz := h.reflect3.side_point_dist_sq_lower (u := z) (r := 1 - r) (by linarith) (G.d_comm z B ▸ z₂)
    (by rw [G.d_comm, z₁]; ring)
  have hu := h.rotate2.rotate2.side_point_dist_sq_lower (u := u) (r := 1 - r) (by linarith) (G.d_comm u C ▸ secondVolume)
    (by rw [G.d_comm, u₁]; ring)
  have hq := G.distance_bounds A z u D
  rw [z₁, G.d_comm u D, u₁, h.hDALe, G.d_comm A u] at hq
  refine le_of_sq_le_sq ?_ (G.d_nonneg _ _)
  nlinarith

end IsMetricSquare

end SquareGeometry

end AuxiliaryTheory
