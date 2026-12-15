/- Reading edition
Converts near equality in a four-point distance bound into an approximate Euclidean right
triangle and controls perturbations of weighted barycenters and squared distances.
-/

module

public import P.Auxiliary.G.GeodesicDistanceTangentBounds

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory.FourPointGeometry

private theorem both_near_sixteen_of_sum_bound {u v δ : ℝ} (hδ : 0 ≤ δ) (hq : u ^ 2 + v ^ 2 ≤ 512) (hs : 32 - δ ^ 2 / 32 ≤ u + v) :
    |u - 16| ≤ δ ∧ |v - 16| ≤ δ :=
  ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (v - 16)]) hδ,
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (u - 16)]) hδ⟩

private theorem scaled_length_near_eight {u r δ : ℝ} (hu : |u - 16| ≤ δ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hr' : |r - 1 / 2| ≤ δ / 16) :
    |r * u - 8| ≤ 2 * δ := by
  have h1 : |r * (u - 16)| ≤ δ := by
    rw [abs_mul, abs_of_pos hr.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr.2.le).trans hu
  rw [abs_le] at h1 hr' ⊢
  constructor <;> linarith [h1.1, h1.2, hr'.1, hr'.2]

private theorem cross_term_factor_le_seven_delta {l α X δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (hl : 8 - 3 * δ ≤ l) (hα : 8 - 2 * δ ≤ α)
    (h : l ^ 2 + α ^ 2 + 2 * X * α ≤ 128) : X ≤ 7 * δ := by
  have h1 : (8 - 3 * δ) ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ (by linarith) hl 2
  have h2 : (8 - 2 * δ) ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ (by linarith) hα 2
  have h3 : X * α ≤ 40 * δ := by nlinarith [sq_nonneg δ]
  refine le_of_mul_le_mul_right (a := α) (h3.trans ?_) (by linarith)
  nlinarith

theorem plane_dist_le_sum_abs_sub (x y x' y' : ℝ) : dist (!₂[x, y] : EuclideanPlane) !₂[x', y'] ≤ |x - x'| + |y - y'| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have := mul_nonneg (abs_nonneg (x - x')) (abs_nonneg (y - y'))
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq]
  linarith

private theorem polar_dist_to_apex_le {l θ δ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) (hPos19 : 0 < l) (hl : |l - 8| ≤ 3 * δ)
    (hX : |l * Real.cos θ| ≤ 7 * δ) : dist (l • !₂[Real.cos θ, Real.sin θ] : EuclideanPlane) !₂[0, 8] ≤ 17 * δ := by
  have hs := (Real.sin_pos_of_mem_Ioo hθ).le
  have h1 : 1 ≤ |Real.cos θ| + Real.sin θ := by
    have hc := abs_nonneg (Real.cos θ)
    refine (one_le_sq_iff₀ (add_nonneg hc hs)).1 ?_
    nlinarith [Real.cos_sq_add_sin_sq θ, sq_abs (Real.cos θ), mul_nonneg hc hs]
  have h2 := mul_le_mul_of_nonneg_left h1 hPos19.le
  have h3 := mul_le_mul_of_nonneg_left (Real.sin_le_one θ) hPos19.le
  have h4 : |l * Real.sin θ - 8| ≤ 10 * δ := by
    rw [abs_mul, abs_of_pos hPos19] at hX
    rw [abs_le] at hl ⊢
    constructor <;> linarith [hl.1, hl.2]
  rw [show (l • !₂[Real.cos θ, Real.sin θ] : EuclideanPlane) = !₂[l * Real.cos θ, l * Real.sin θ] by
    ext i; fin_cases i <;> simp]
  refine (plane_dist_le_sum_abs_sub ..).trans ?_
  rw [sub_zero]
  linarith

variable {P : Type} (G : GeodesicValuation P)

private theorem geodesic_dist_le_eight_add {a b q : P} {r δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (ha : G.d q a ^ 2 ≤ 128) (hb : G.d q b ^ 2 ≤ 128) (hα : 8 - 2 * δ ≤ r * G.d a b)
    (hβ : 8 - 2 * δ ≤ (1 - r) * G.d a b) : G.d q (G.interp a b r) ≤ 8 + 2 * δ := by
  have hr' := Set.Ioo_subset_Icc_self hr
  have h := G.dist_sq_le_of_segment hr' (G.interp_distances a b r hr').1 (G.interp_distances a b r hr').2 q
  rw [G.d_comm _ q, G.d_comm a q, G.d_comm b q] at h
  have h1 := mul_le_mul hα hβ (by linarith) (by linarith)
  have h2 := mul_le_mul_of_nonneg_left ha (sub_pos.2 hr.2).le
  have h3 := mul_le_mul_of_nonneg_left hb hr.1.le
  exact le_of_abs_le (abs_le_of_sq_le_sq (by nlinarith) (by linarith))

theorem exists_approx_right_triangle (a b q q' : P) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (ha : G.d q a ^ 2 ≤ 128)
    (hb : G.d q b ^ 2 ≤ 128) (ha' : G.d q' a ^ 2 ≤ 128) (hb' : G.d q' b ^ 2 ≤ 128)
    (hs : 32 - δ ^ 2 / 32 ≤ G.d a b + G.d q q') :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ θ ∈ Set.Ioo 0 Real.pi, 0 < G.d a b ∧ 0 < G.d q (G.interp a b r) ∧
      HasDerivAt (fun s => G.d q (G.interp a b s)) (-Real.cos θ * G.d a b) r ∧
      ∀ i, dist ((![!₂[-(r * G.d a b), 0], !₂[(1 - r) * G.d a b, 0],
        G.d q (G.interp a b r) • !₂[Real.cos θ, Real.sin θ]] : Fin 3 → EuclideanPlane) i)
        ((![!₂[-8, 0], !₂[8, 0], !₂[0, 8]] : Fin 3 → EuclideanPlane) i) ≤ 17 * δ := by
  have hDistEq := G.distance_bounds a q b q'
  rw [G.d_comm a q, G.d_comm b q'] at hDistEq
  obtain ⟨hu, hBoundAux⟩ := both_near_sixteen_of_sum_bound hδ.le (by linarith) hs
  have hab : 0 < G.d a b := by linarith [(abs_le.1 hu).1]
  obtain ⟨r, hr, hd⟩ := G.exists_differentiableAt_d_geodesic a b q (r₀ := 1 / 2) (r₁ := 1 / 2 + δ / 16) (by norm_num)
    (by linarith) (by linarith)
  have hrIoo : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hα := scaled_length_near_eight hu hrIoo (abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  have hβ := scaled_length_near_eight (r := 1 - r) hu ⟨by linarith [hrIoo.2], by linarith [hrIoo.1]⟩
    (abs_le.2 ⟨by linarith [hr.2], by linarith [hr.1]⟩)
  have hα' : 8 - 2 * δ ≤ r * G.d a b := by linarith [(abs_le.1 hα).1]
  have hβ' : 8 - 2 * δ ≤ (1 - r) * G.d a b := by linarith [(abs_le.1 hβ).1]
  have hGeodA := geodesic_dist_le_eight_add G hδ.le hδ1 hrIoo ha hb hα' hβ'
  have hGeodB := geodesic_dist_le_eight_add G hδ.le hδ1 hrIoo ha' hb' hα' hβ'
  have hInterpEq := G.d_triangle q (G.interp a b r) q'
  rw [G.d_comm (G.interp a b r) q'] at hInterpEq
  have hDistLower : 8 - 3 * δ ≤ G.d q (G.interp a b r) := by linarith [(abs_le.1 hBoundAux).1]
  have hPos19 : 0 < G.d q (G.interp a b r) := by linarith
  obtain ⟨k, hk⟩ := exists_has_deriv_at_neg_mul_dist G hab hd
  obtain ⟨h1, h2⟩ := geodesic_deriv_endpoint_bounds G a b q hrIoo hk
  have hX : |G.d q (G.interp a b r) * k| ≤ 7 * δ :=
    abs_le.2 ⟨neg_le.1 (cross_term_factor_le_seven_delta hδ.le hδ1 hDistLower hβ' (by linarith)),
        cross_term_factor_le_seven_delta hδ.le hδ1 hDistLower hα' (by linarith)⟩
  have hAbsKLt : |k| < 1 := by
    rw [abs_mul, abs_of_pos hPos19] at hX
    exact lt_of_mul_lt_mul_left (by linarith) hPos19.le
  obtain ⟨θ, hθ, rfl⟩ := exists_cos_eq_of_abs_lt_one hAbsKLt
  refine ⟨r, hrIoo, θ, hθ, hab, hPos19, hk, fun i => ?_⟩
  fin_cases i
  · refine (plane_dist_le_sum_abs_sub ..).trans ?_
    rw [sub_zero, abs_zero, ← abs_neg, show -(-(r * G.d a b) - -8) = r * G.d a b - 8 by ring]
    linarith
  · refine (plane_dist_le_sum_abs_sub ..).trans ?_
    rw [sub_zero, abs_zero]
    linarith
  · exact polar_dist_to_apex_le hθ hPos19 (abs_le.2 ⟨by linarith, by linarith⟩) hX

theorem dist_weighted_sums_le {ι : Type} [Fintype ι] {l : ι → ℝ} (hl : ∀ i, 0 ≤ l i) (hOneLe23 : ∑ i, l i = 1) {A B : ι → EuclideanPlane}
    {η : ℝ} (h : ∀ i, dist (A i) (B i) ≤ η) : dist (∑ i, l i • A i) (∑ i, l i • B i) ≤ η := by
  refine (dist_sum_sum_le ..).trans ?_
  calc ∑ i, dist (l i • A i) (l i • B i) ≤ ∑ i, l i * η := sum_le_sum fun i _ => by
        rw [dist_smul₀, Real.norm_of_nonneg (hl i)]
        exact mul_le_mul_of_nonneg_left (h i) (hl i)
    _ = η := by rw [← sum_mul, hOneLe23, one_mul]

theorem weighted_sq_dist_difference_le {ι : Type} [Fintype ι] {l : ι → ℝ} (hl : ∀ i, 0 ≤ l i) (hOneLe23 : ∑ i,
    l i = 1) {A B : ι → EuclideanPlane}
    {η R : ℝ} (h : ∀ i, dist (A i) (B i) ≤ η) {x : ι → ℝ} (hx0 : ∀ i, 0 ≤ x i)
    (hx : ∀ i, x i ≤ dist (∑ j, l j • B j) (B i)) (hR : ∀ i, dist (∑ j, l j • B j) (B i) ≤ R) :
    ∑ i, l i * (x i ^ 2 - dist (∑ j, l j • A j) (A i) ^ 2) ≤ 4 * R * η := by
  have key : ∀ i, x i ^ 2 - dist (∑ j, l j • A j) (A i) ^ 2 ≤ 4 * R * η := fun i => by
    have h1 := dist_triangle4 (∑ j, l j • B j) (∑ j, l j • A j) (A i) (B i)
    have h2 := dist_weighted_sums_le hl hOneLe23 h
    rw [dist_comm] at h2
    have h3 := pow_le_pow_left₀ (hx0 i) (hx i) 2
    have h4 : dist (∑ j, l j • B j) (B i) - dist (∑ j, l j • A j) (A i) ≤ 2 * η := by linarith [h i]
    have h5 := mul_le_mul_of_nonneg_left h4 (dist_nonneg (x := ∑ j, l j • B j) (y := B i))
    have hMulLe := mul_le_mul_of_nonneg_right (hR i) (dist_nonneg.trans (h i))
    nlinarith [sq_nonneg (dist (∑ j, l j • B j) (B i) - dist (∑ j, l j • A j) (A i))]
  calc _ ≤ ∑ i, l i * (4 * R * η) := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (key i) (hl i)
    _ = _ := by rw [← sum_mul, hOneLe23, one_mul]

theorem exists_triangle_weights_of_norm_le_one (p : EuclideanPlane) (hp : ‖p‖ ≤ 1) : ∃ l : Fin 3 → ℝ, (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1 ∧
    ∑ j, l j • (![!₂[-8, 0], !₂[8, 0], !₂[0, 8]] : Fin 3 → EuclideanPlane) j = p + !₂[0, 3] := by
  have h0 := abs_le.1 ((PiLp.norm_apply_le p 0).trans hp)
  have h1 := abs_le.1 ((PiLp.norm_apply_le p 1).trans hp)
  refine ⟨![(5 - p 1 - p 0) / 16, (5 - p 1 + p 0) / 16, (p 1 + 3) / 8], fun i => ?_, ?_, ?_⟩
  · fin_cases i <;> simp <;> linarith [h0.1, h0.2, h1.1, h1.2]
  · simp [Fin.sum_univ_three]; ring
  · ext i
    fin_cases i
    · simp [Fin.sum_univ_three]; ring
    · simp [Fin.sum_univ_three]

end AuxiliaryTheory.FourPointGeometry
