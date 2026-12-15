/- Reading edition
Establishes constant speed, symmetry, nested interpolation and continuity of geodesics in
complete CAT(0) spaces, together with convexity and four-point distance inequalities.
-/

module

public import P.Auxiliary.N.NonpositivelyCurvedSpaceBasics
public import P.Auxiliary.C.CATZeroGeodesicsFromMidpoints

@[expose] public section

open Filter Topology Set
namespace AuxiliaryTheory.CompleteCATZeroSpace.GeodesicGeometry
variable {X : Type*} [MetricSpace X] [CompleteCATZeroSpace X]

theorem isGeodesicPoint_interp (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : IsGeodesicPoint x y t (interp x y t) :=
    fun z => dist_sq_interp_le x y z ht

theorem half_mem_Icc : (1 / 2 : ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem dist_left_geodesic (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : dist x (interp x y t) = t * dist x y :=
  (isGeodesicPoint_interp x y ht).left ht

theorem dist_geodesic_right (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : dist (interp x y t) y = (1 - t) * dist x y :=
  (isGeodesicPoint_interp x y ht).right ht

theorem dist_interp_interp (x y : X) {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    dist (interp x y s) (interp x y t) = |s - t| * dist x y := (isGeodesicPoint_interp x y hs).dist_eq2
        (isGeodesicPoint_interp x y ht) hs ht

theorem eq_geodesic_of_dist_le {x y p : X} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (h₁ : dist x p ≤ t * dist x y)
    (h₂ : dist p y ≤ (1 - t) * dist x y) : p = interp x y t := by
  have e₁ : dist p x = t * dist x y := by linarith [dist_triangle x p y, dist_comm p x]
  have e₂ : dist p y = (1 - t) * dist x y := by linarith [dist_triangle x p y]
  have h := dist_sq_interp_le x y p ht
  rw [e₁, e₂] at h
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))

theorem interp_zero (x y : X) : interp x y 0 = x := (eq_geodesic_of_dist_le (by simp) (by simp) (by simp)).symm

theorem interp_symm (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : interp x y t = interp y x (1 - t) := by
  refine eq_geodesic_of_dist_le ⟨by linarith [ht.2], by linarith [ht.1]⟩ ?_ ?_
  · rw [dist_comm, dist_geodesic_right x y ht, dist_comm]
  · rw [dist_comm, dist_left_geodesic x y ht, dist_comm, sub_sub_cancel]

theorem mid_comm (x y : X) : mid x y = mid y x := by
  rw [mid, interp_symm x y half_mem_Icc, mid]
  norm_num

theorem dist_mid_sq_le (x y z : X) : dist z (mid x y) ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  linarith [show dist z (mid x y) ^ 2 ≤ _ from dist_sq_interp_le x y z half_mem_Icc]

theorem convex_combination_mem_Icc {r s t : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    (1 - t) * r + t * s ∈ Icc (0:ℝ) 1 :=
  convex_Icc (0:ℝ) 1 hr hs (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)

theorem interp_interp (x y : X) {r s t : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : interp (interp x y r) (interp x y s) t = interp x y ((1 - t) * r + t * s) := by
  have hu := convex_combination_mem_Icc hr hs ht
  refine (eq_geodesic_of_dist_le ht (le_of_eq ?_) (le_of_eq ?_)).symm
  · rw [dist_interp_interp x y hr hu, dist_interp_interp x y hr hs, show r - ((1 - t) * r + t * s) = t * (r - s) by ring,
      abs_mul, abs_of_nonneg ht.1, mul_assoc]
  · rw [dist_interp_interp x y hu hs, dist_interp_interp x y hr hs,
      show (1 - t) * r + t * s - s = (1 - t) * (r - s) by ring, abs_mul, abs_of_nonneg (sub_nonneg.2 ht.2),
      mul_assoc]

theorem map_geodesic_of_dist_eq {Y : Type*} [MetricSpace Y] [CompleteCATZeroSpace Y] {f : X → Y} (hf : LipschitzWith 1 f) {x y : X}
    (h : dist (f x) (f y) = dist x y) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : f (interp x y t) = interp (f x) (f y) t := by
  refine eq_geodesic_of_dist_le ht ?_ ?_
  · simpa [h, dist_left_geodesic x y ht] using hf.dist_le_mul x (interp x y t)
  · simpa [h, dist_geodesic_right x y ht] using hf.dist_le_mul (interp x y t) y

theorem dist_interp_common_left_le (x y y' : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist (interp x y t) (interp x y' t) ≤ t * dist y y' := by
  refine le_of_sq_le_sq ?_ (mul_nonneg ht.1 dist_nonneg)
  have h₁ := dist_sq_interp_le x y' (interp x y t) ht
  have h₂ := mul_le_mul_of_nonneg_left (dist_sq_interp_le x y y' ht) ht.1
  rw [dist_comm _ x, dist_left_geodesic x y ht, dist_comm _ y'] at h₁
  rw [dist_comm y' x, dist_comm y' y] at h₂
  linarith

theorem dist_geodesic_le (x y x' y' : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist (interp x y t) (interp x' y' t) ≤ (1 - t) * dist x x' + t * dist y y' := by
  have h₁ := dist_interp_common_left_le x y y' ht
  have h₂ := dist_interp_common_left_le y' x x' (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [← interp_symm x y' ht, ← interp_symm x' y' ht] at h₂
  linarith [dist_triangle (interp x y t) (interp x y' t) (interp x' y' t)]

theorem tendsto_geodesic {α : Type*} {l : Filter α} {x y : α → X} {t : α → ℝ} {a b : X} {τ : ℝ}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) (ht : Tendsto t l (𝓝 τ)) (h : ∀ i, t i ∈ Icc (0:ℝ) 1)
    (hτ : τ ∈ Icc (0:ℝ) 1) : Tendsto (fun i => interp (x i) (y i) (t i)) l (𝓝 (interp a b τ)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hx hy ⊢
  have hlim := (((ht.const_sub 1).mul hx).add (ht.mul hy)).add ((ht.sub_const τ).abs.mul_const (dist a b))
  simp only [mul_zero, sub_self, abs_zero, zero_mul, add_zero] at hlim
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hlim
  rw [← dist_interp_interp a b (h i) hτ]
  linarith [dist_geodesic_le (x i) (y i) a b (h i), dist_triangle (interp (x i) (y i) (t i)) (interp a b (t i)) (interp a b τ)]

theorem weighted_four_point_inequality (x x' y y' : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    t * (1 - t) * (dist x y' ^ 2 + dist x' y ^ 2 - dist x y ^ 2 - dist x' y' ^ 2)
      ≤ (1 - t) ^ 2 * dist x x' ^ 2 + t ^ 2 * dist y y' ^ 2 := by
  have ht' := sub_nonneg.2 ht.2
  have h₁ := mul_le_mul_of_nonneg_left (dist_sq_interp_le x' y x ht) ht'
  have h₂ := mul_le_mul_of_nonneg_left (dist_sq_interp_le x' y y' ht) ht.1
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (dist_triangle_right x y' (interp x' y t)) 2)
    (mul_nonneg ht.1 ht')
  rw [dist_comm y' x', dist_comm y' y] at h₂
  linarith [sq_nonneg ((1 - t) * dist x (interp x' y t) - t * dist y' (interp x' y t))]

theorem quadrilateral_inequality (a b c d : X) :
    dist a c ^ 2 + dist b d ^ 2 ≤ dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 := by
  have h := weighted_four_point_inequality a b d c half_mem_Icc
  rw [dist_comm a d, dist_comm d c] at h
  linarith

theorem normalize_to_quadric (x x' y y' : X) : dist x y' ^ 2 + dist x' y ^ 2 - dist x y ^ 2 - dist x' y' ^ 2
    ≤ 2 * dist x x' * dist y y' := by
  rcases eq_or_ne x x' with rfl | hx
  · simp
  rcases eq_or_ne y y' with rfl | hy
  · simp
  have ha := dist_pos.2 hx
  have hb := dist_pos.2 hy
  have hab := add_pos ha hb
  have h := weighted_four_point_inequality x x' y y' (t := dist x x' / (dist x x' + dist y y'))
    ⟨by positivity, (div_le_one hab).2 (by linarith)⟩
  rw [show 1 - dist x x' / (dist x x' + dist y y') = dist y y' / (dist x x' + dist y y') by field_simp; ring] at h
  refine le_of_mul_le_mul_left (h.trans_eq ?_) (mul_pos (div_pos ha hab) (div_pos hb hab))
  ring

end AuxiliaryTheory.CompleteCATZeroSpace.GeodesicGeometry
