/- Reading edition
Combines corner distance bounds with a midpoint lower bound to prove that geodesic
interpolation across a square realizes scaled Euclidean distances.
-/

module

public import P.Auxiliary.M.MetricSquareRigidity

@[expose] public section

open Set

namespace AuxiliaryTheory

namespace SquareGeometry
variable {P : Type} {F : TensorValuation P} {G : GeodesicValuation P} {L : ℝ} {A B C D : P}

def squareInterp2 (G : GeodesicValuation P) (A B C D : P) (x y : ℝ) : P := G.interp (G.interp A B x) (G.interp D C x) y

theorem dist_opposite_interpolants_le (hBCLe : G.d B C ≤ L) (hDALe : G.d D A ≤ L) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    G.d (G.interp A B x) (G.interp D C x) ≤ L := by
  have h := G.d_geodesic_le_weighted_sum A B D C hx
  rw [G.d_comm A D] at h
  nlinarith [hx.1, hx.2]

theorem dist_squareInterp_le_l1 (selectedCoordinates : G.d A B ≤ L) (hBCLe : G.d B C ≤ L) (cd : G.d C D ≤ L) (hDALe : G.d D A ≤ L)
    {x y x' y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1)
    (hy' : y' ∈ Icc (0 : ℝ) 1) :
    G.d (squareInterp2 G A B C D x y) (squareInterp2 G A B C D x' y') ≤ |x - x'| * L + |y - y'| * L := by
  refine (G.d_triangle _ (squareInterp2 G A B C D x' y) _).trans (add_le_add ?_ ?_)
  · have h := G.d_geodesic_le_weighted_sum (G.interp A B x) (G.interp D C x) (G.interp A B x') (G.interp D C x') hy
    rw [G.d_geodesic_geodesic A B hx hx', G.d_geodesic_geodesic D C hx hx', G.d_comm D C] at h
    have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left selectedCoordinates (abs_nonneg (x - x'))) (sub_nonneg.2 hy.2)
    have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cd (abs_nonneg (x - x'))) hy.1
    unfold squareInterp2
    linarith
  · rw [squareInterp2, squareInterp2, G.d_geodesic_geodesic _ _ hy hy']
    exact mul_le_mul_of_nonneg_left (dist_opposite_interpolants_le hBCLe hDALe hx') (abs_nonneg _)

theorem dist_geodesic_sq_le_quadratic {u v p : P} {r s h : ℝ} (hL : 0 ≤ L) (huv : L ≤ G.d u v) (hr : r ∈ Icc (0 : ℝ) 1)
    (hu : G.d u p ^ 2 ≤ L ^ 2 * (s ^ 2 + h)) (hWitness : G.d v p ^ 2 ≤ L ^ 2 * ((1 - s) ^ 2 + h)) :
    G.d (G.interp u v r) p ^ 2 ≤ L ^ 2 * ((r - s) ^ 2 + h) := by
  have hSegmentEstimate := G.dist_sq_le_of_segment hr (G.interp_distances u v r hr).1 (G.interp_distances u v r hr).2 p
  have h₁ := mul_le_mul_of_nonneg_left hu (sub_nonneg.2 hr.2)
  have h₂ := mul_le_mul_of_nonneg_left hWitness hr.1
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL huv 2) (mul_nonneg hr.1 (sub_nonneg.2 hr.2))
  linarith

structure ControlledApprox (F : TensorValuation P) (L : ℝ) (A B C D p : P) (ξ η : ℝ) : Prop where
  a : F.d A p ^ 2 ≤ L ^ 2 * (ξ ^ 2 + η ^ 2)
  b : F.d B p ^ 2 ≤ L ^ 2 * ((1 - ξ) ^ 2 + η ^ 2)
  c : F.d C p ^ 2 ≤ L ^ 2 * ((1 - ξ) ^ 2 + (1 - η) ^ 2)
  d : F.d D p ^ 2 ≤ L ^ 2 * (ξ ^ 2 + (1 - η) ^ 2)

namespace IsMetricSquare

theorem dist_opposite_interpolants_eq (h : IsMetricSquare G.toTensorValuation L A B C D) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    G.d (G.interp A B x) (G.interp D C x) = L := by
  have hDistDCEq : G.d D C = L := G.d_comm C D ▸ h.cd
  refine le_antisymm (dist_opposite_interpolants_le h.hBCLe.le h.hDALe.le hx) (h.side_le_opposite_points_dist hx.2 ?_ ?_ ?_ ?_)
  exacts [h.selectedCoordinates ▸ (G.interp_distances A B x hx).1, h.selectedCoordinates ▸ (G.interp_distances A B x hx).2,
      hDistDCEq ▸ (G.interp_distances D C x hx).1,
    hDistDCEq ▸ (G.interp_distances D C x hx).2]

theorem dist_squareInterp_sq_le (h : IsMetricSquare G.toTensorValuation L A B C D) {p : P} {ξ η x y : ℝ} (hp :
    ControlledApprox G.toTensorValuation L A B C D p ξ η)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    G.d (squareInterp2 G A B C D x y) p ^ 2 ≤ L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) := by
  have h₁ := dist_geodesic_sq_le_quadratic h.nonneg2 h.selectedCoordinates.ge hx hp.a hp.b
  have h₂ := dist_geodesic_sq_le_quadratic h.nonneg2 (G.d_comm C D ▸ h.cd.ge) hx hp.d hp.c
  rw [add_comm] at h₁ h₂ ⊢
  exact dist_geodesic_sq_le_quadratic h.nonneg2 (h.dist_opposite_interpolants_eq hx).ge hy h₁ h₂

theorem corner_bounds_a (h : IsMetricSquare F L A B C D) : ControlledApprox F L A B C D A 0 0 :=
  ⟨by simp [F.d_self], by simp [F.d_comm B A, h.selectedCoordinates], by rw [F.d_comm, h.ac]; linarith, by simp [h.hDALe]⟩

theorem corner_bounds_b (h : IsMetricSquare F L A B C D) : ControlledApprox F L A B C D B 1 0 :=
  ⟨by simp [h.selectedCoordinates], by simp [F.d_self], by simp [F.d_comm C B, h.hBCLe], by rw [F.d_comm, h.rowSchedule]; linarith⟩

theorem corner_bounds_c (h : IsMetricSquare F L A B C D) : ControlledApprox F L A B C D C 1 1 :=
  ⟨by rw [h.ac]; linarith, by simp [h.hBCLe], by simp [F.d_self], by simp [F.d_comm D C, h.cd]⟩

theorem corner_bounds_d (h : IsMetricSquare F L A B C D) : ControlledApprox F L A B C D D 0 1 :=
  ⟨by simp [F.d_comm A D, h.hDALe], by rw [h.rowSchedule]; linarith, by simp [h.cd], by simp [F.d_self]⟩

theorem corner_bounds_squareInterp (h : IsMetricSquare G.toTensorValuation L A B C D) {x y : ℝ} (hx : x ∈ Icc (0 :
    ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    ControlledApprox G.toTensorValuation L A B C D (squareInterp2 G A B C D x y) x y := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [G.d_comm]
  · exact (h.dist_squareInterp_sq_le h.corner_bounds_a hx hy).trans_eq (by ring)
  · exact (h.dist_squareInterp_sq_le h.corner_bounds_b hx hy).trans_eq (by ring)
  · exact (h.dist_squareInterp_sq_le h.corner_bounds_c hx hy).trans_eq (by ring)
  · exact (h.dist_squareInterp_sq_le h.corner_bounds_d hx hy).trans_eq (by ring)

theorem le_dist_opposite_midpoints (h : IsMetricSquare G.toTensorValuation L A B C D) :
    L ≤ G.d (squareInterp2 G A B C D 0 (1 / 2)) (squareInterp2 G A B C D 1 (1 / 2)) := by
  have hL := h.nonneg2
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hl := h.corner_bounds_squareInterp (left_mem_Icc.2 zero_le_one) hm
  have hr := h.corner_bounds_squareInterp (right_mem_Icc.2 zero_le_one) hm
  have hMidpointCriterion : ∀ {u v m : P}, G.d u v = L → G.d u m ^ 2 ≤ (L / 2) ^ 2 → G.d v m ^ 2 ≤ (L / 2) ^ 2 →
      G.d u m = 1 / 2 * L ∧ G.d m v = (1 - 1 / 2) * L := fun {u v m} huv hu hWitness => by
    have h₁ := le_of_sq_le_sq hu (by positivity)
    have h₂ := le_of_sq_le_sq hWitness (by positivity)
    have h₃ := G.d_triangle u m v
    rw [G.d_comm v m] at h₂
    constructor <;> linarith
  obtain ⟨l₁, l₂⟩ := hMidpointCriterion h.hDALe (hl.d.trans_eq (by ring)) (hl.a.trans_eq (by ring))
  obtain ⟨r₁, r₂⟩ := hMidpointCriterion (G.d_comm B C ▸ h.hBCLe) (hr.c.trans_eq (by ring)) (hr.b.trans_eq (by ring))
  exact h.rotate2.rotate2.rotate2.side_le_opposite_points_dist (by norm_num) l₁ l₂ r₁ r₂

theorem midline_dist_sq_ge (h : IsMetricSquare G.toTensorValuation L A B C D) {x x' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (0 : ℝ) 1) :
    L ^ 2 * (x - x') ^ 2 ≤ G.d (squareInterp2 G A B C D x (1 / 2)) (squareInterp2 G A B C D x' (1 / 2)) ^ 2 := by
  wlog hle : x ≤ x' generalizing x x'
  · rw [G.d_comm, ← neg_sub, neg_sq]
    exact this hx' hx (not_le.1 hle).le
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h₀ := dist_squareInterp_le_l1 h.selectedCoordinates.le h.hBCLe.le h.cd.le h.hDALe.le (left_mem_Icc.2 zero_le_one) hm hx hm
  have h₁ := dist_squareInterp_le_l1 h.selectedCoordinates.le h.hBCLe.le h.cd.le h.hDALe.le hx' hm (right_mem_Icc.2 zero_le_one) hm
  rw [sub_self, abs_zero, abs_of_nonpos (by linarith [hx.1])] at h₀
  rw [sub_self, abs_zero, abs_of_nonpos (by linarith [hx'.2])] at h₁
  have t₁ := G.d_triangle (squareInterp2 G A B C D 0 (1 / 2)) (squareInterp2 G A B C D x (1 / 2)) (squareInterp2 G A B C D 1 (1 / 2))
  have t₂ := G.d_triangle (squareInterp2 G A B C D x (1 / 2)) (squareInterp2 G A B C D x' (1 / 2)) (squareInterp2 G A B C D 1 (1 / 2))
  have := pow_le_pow_left₀ (mul_nonneg h.nonneg2 (sub_nonneg.2 hle))
    (show L * (x' - x) ≤ G.d (squareInterp2 G A B C D x (1 / 2)) (squareInterp2 G A B C D x' (1 /
        2)) by linarith [h.le_dist_opposite_midpoints]) 2
  linarith

theorem dist_sq_ge_of_midline_bound (h : IsMetricSquare G.toTensorValuation L A B C D) {p : P} {ξ η x y :
    ℝ} (hp : ControlledApprox G.toTensorValuation L A B C D p ξ η)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hmid : L ^ 2 * ((x - ξ) ^ 2 + (1 / 2 - η) ^ 2) ≤ G.d (squareInterp2 G A B C D x (1 / 2)) p ^ 2) :
    L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) ≤ G.d (squareInterp2 G A B C D x y) p ^ 2 := by
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have col : ∀ {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      G.d (squareInterp2 G A B C D x s) (squareInterp2 G A B C D x t) = |s - t| * L := fun hs ht => by
    rw [squareInterp2, squareInterp2, G.d_geodesic_geodesic _ _ hs ht, h.dist_opposite_interpolants_eq hx]
  rcases h.nonneg2.eq_or_lt with rfl | hL
  · simpa using sq_nonneg _
  obtain ⟨e, he, s, hs, h₁, h₂, h₃, hEndpointSpec⟩ : ∃ e ∈ Icc (0 : ℝ) 1, ∃ s ≥ 0, |y - 1 / 2| = s ∧ |1 / 2 - e| = 1 / 2 ∧
      |y - e| = s + 1 / 2 ∧
      (s + 1 / 2) * (1 / 2 - η) ^ 2 = (y - η) ^ 2 / 2 + s * (e - η) ^ 2 - s * (s + 1 / 2) / 2 := by
    rcases le_total y (1 / 2) with hle | hle
    · refine ⟨1, right_mem_Icc.2 zero_le_one, 1 / 2 - y, by linarith, ?_, by norm_num, ?_, by ring⟩
      · rw [abs_of_nonpos (by linarith), neg_sub]
      · rw [abs_of_nonpos (by linarith [hy.2])]; ring
    · refine ⟨0, left_mem_Icc.2 zero_le_one, y - 1 / 2, by linarith, abs_of_nonneg (by linarith), by norm_num, ?_,
        by ring⟩
      rw [abs_of_nonneg (by linarith [hy.1])]; ring
  have key := dist_sq_convex_of_dist_add G.toTensorValuation (col hy hm) (col hm he) (by rw [col hy he, h₁, h₂, h₃]; ring) p
  rw [h₁, h₂] at key
  have hMidpointDistLe : (s + 1 / 2) * G.d (squareInterp2 G A B C D x (1 / 2)) p ^ 2 ≤ G.d (squareInterp2 G A B C D x y) p ^ 2 / 2 +
      s * G.d (squareInterp2 G A B C D x e) p ^ 2 - s * (s + 1 / 2) * L ^ 2 / 2 := le_of_mul_le_mul_left (by linarith) hL
  have h₄ := mul_le_mul_of_nonneg_left (h.dist_squareInterp_sq_le hp hx he) hs
  have h₅ := mul_le_mul_of_nonneg_left hmid (show 0 ≤ s + 1 / 2 by linarith)
  have h₆ := congrArg (L ^ 2 * ·) hEndpointSpec
  beta_reduce at h₆
  linarith

theorem dist_squareInterp_sq_ge (h : IsMetricSquare G.toTensorValuation L A B C D) {x y x' y' : ℝ} (hx :
    x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1) :
    L ^ 2 * ((x - x') ^ 2 + (y - y') ^ 2) ≤ G.d (squareInterp2 G A B C D x y) (squareInterp2 G A B C D x' y') ^ 2 := by
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine h.dist_sq_ge_of_midline_bound (h.corner_bounds_squareInterp hx' hy') hx hy ?_
  have := h.dist_sq_ge_of_midline_bound (h.corner_bounds_squareInterp hx hm) hx' hy' (by simpa using h.midline_dist_sq_ge hx' hx)
  rw [G.d_comm]
  linarith

theorem dist_squareInterp_sq_eq (h : IsMetricSquare G.toTensorValuation L A B C D) {p : P} {ξ η x y : ℝ} (hp :
    ControlledApprox G.toTensorValuation L A B C D p ξ η)
    (hξ : ξ ∈ Icc (0 : ℝ) 1) (hη : η ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    G.d (squareInterp2 G A B C D x y) p ^ 2 = L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) := by
  refine le_antisymm (h.dist_squareInterp_sq_le hp hx hy) ((h.dist_squareInterp_sq_ge hx hy hξ hη).trans
      (pow_le_pow_left₀ (G.d_nonneg _ _) ?_ 2))
  have h0 : G.d (squareInterp2 G A B C D ξ η) p = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by simpa using h.dist_squareInterp_sq_le hp hξ hη) (sq_nonneg _))
  have := G.d_triangle (squareInterp2 G A B C D x y) p (squareInterp2 G A B C D ξ η)
  rwa [G.d_comm p, h0, add_zero] at this

end IsMetricSquare

end SquareGeometry

end AuxiliaryTheory
