/- Reading edition
Compares points near a unit-speed geodesic line with points of the Euclidean plane,
proving distance identities for affine combinations and building an isometric embedding of
a half-strip via geodesic interpolation.
-/

module

public import P.Auxiliary.T.TensorValuationGeodesicEstimates

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

namespace FlatStripComparison
variable {P : Type}

theorem dist_sq_plane_coords (p q : EuclideanPlane) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

theorem dist_sq_affine_combination (p q z : EuclideanPlane) (r : ℝ) : dist ((1 - r) • p + r • q) z ^ 2 =
    (1 - r) * dist p z ^ 2 + r * dist q z ^ 2 - r * (1 - r) * dist p q ^ 2 := by
  simp only [dist_sq_plane_coords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem dist_axis_points (s t : ℝ) : dist (!₂[s, 0] : EuclideanPlane) !₂[t, 0] = |s - t| := by
  refine (pow_left_inj₀ dist_nonneg (abs_nonneg _) two_ne_zero).1 ?_
  simp [dist_sq_plane_coords]

theorem dist_left_affine_combination (p q : EuclideanPlane) {r : ℝ} (hr : 0 ≤ r) : dist p ((1 - r) • p + r • q) = r * dist p q := by
  refine (pow_left_inj₀ dist_nonneg (mul_nonneg hr dist_nonneg) two_ne_zero).1 ?_
  rw [dist_comm, dist_sq_affine_combination, dist_self, dist_comm q p]
  ring

theorem dist_affine_combination_right (p q : EuclideanPlane) {r : ℝ} (hr : r ≤ 1) : dist ((1 - r) • p + r • q) q =
    (1 - r) * dist p q := by
  refine (pow_left_inj₀ dist_nonneg (mul_nonneg (sub_nonneg.2 hr) dist_nonneg) two_ne_zero).1 ?_
  rw [dist_sq_affine_combination, dist_self]
  ring

def isComparisonPoint (F : TensorValuation P) (γ : ℝ → P) (x : P) (X : EuclideanPlane) : Prop := ∀ t, F.d x (γ t) = dist X !₂[t, 0]

theorem isComparisonPoint_of_le_of_eq (F : TensorValuation P) {γ : ℝ → P} (hγ : ∀ s t, F.d (γ s) (γ t) =
    |s - t|) {x : P} {X : EuclideanPlane}
    (hle : ∀ t, F.d x (γ t) ^ 2 ≤ dist X !₂[t, 0] ^ 2) (s : ℝ) (hs : F.d x (γ s) = dist X !₂[s, 0]) :
    isComparisonPoint F γ x X := fun t => by
  refine (pow_left_inj₀ (F.d_nonneg ..) dist_nonneg two_ne_zero).1 (le_antisymm (hle t) ?_)
  have hAbsReflect : |t - (2 * s - t)| = 2 * |t - s| := by
    rw [show t - (2 * s - t) = 2 * (t - s) by ring, abs_mul, abs_two]
  have hComparison5 := F.dist_sq_le_of_segment (x := γ t) (v := γ (2 * s - t)) (c := γ s) (r := 1 / 2) (by norm_num)
    (by rw [hγ, hγ, hAbsReflect]; ring)
    (by rw [hγ, hγ, hAbsReflect, show s - (2 * s - t) = t - s by ring]; ring) x
  have hReflectLe := hle (2 * s - t)
  rw [F.d_comm (γ s), F.d_comm (γ t), F.d_comm (γ _) x, hs, hγ, sq_abs] at hComparison5
  simp only [dist_sq_plane_coords, Matrix.cons_val_zero, Matrix.cons_val_one] at hComparison5 hReflectLe ⊢
  linarith

variable (G : GeodesicValuation P) {γ : ℝ → P}

theorem isComparisonPoint.interp (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : EuclideanPlane} (hq :
    isComparisonPoint G.toTensorValuation γ q Q) (s : ℝ)
    {l : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1) :
    isComparisonPoint G.toTensorValuation γ (G.interp (γ s) q l) ((1 - l) • !₂[s, 0] + l • Q) := by
  refine isComparisonPoint_of_le_of_eq _ hγ (fun t => ?_) s ?_
  · have := d_geodesic_sq_le G (γ s) q hl (γ t)
    rwa [hγ, hq, G.d_comm (γ s) q, hq, ← dist_axis_points, dist_comm Q !₂[s, 0], ← dist_sq_affine_combination] at this
  · rw [G.d_comm, d_left_geodesic G _ _ hl, G.d_comm, hq, dist_comm _ !₂[s, 0], dist_comm _ !₂[s, 0],
      dist_left_affine_combination _ _ hl.1]

theorem isComparisonPoint.dist_eq_of_on_axis {F : TensorValuation P} {x y : P} {X Y : EuclideanPlane} (hx :
    isComparisonPoint F γ x X) (hy : isComparisonPoint F γ y Y) (h0 : X 1 = 0) :
    F.d x y = dist X Y := by
  have hX : X = !₂[X 0, 0] := by ext i; fin_cases i <;> simp [h0]
  have hz : F.d x (γ (X 0)) = 0 := by rw [hx, ← hX, dist_self]
  rw [d_eq_of_d_eq_zero_left F hz, F.d_comm, hy, ← hX, dist_comm]

theorem isComparisonPoint.dist_le2 (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {x y : P} {X Y : EuclideanPlane} (hx :
    isComparisonPoint G.toTensorValuation γ x X)
    (hy : isComparisonPoint G.toTensorValuation γ y Y) (hX : 0 ≤ X 1) (hY : 0 ≤ Y 1) : dist X Y ≤ G.d x y := by
  rcases hX.eq_or_lt with hX | hX
  · exact (hx.dist_eq_of_on_axis hy hX.symm).ge
  rcases hY.eq_or_lt with hY | hY
  · rw [dist_comm, G.d_comm]; exact (hy.dist_eq_of_on_axis hx hY.symm).ge
  obtain ⟨σ, h0, h1, hσ⟩ : ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ (1 - σ) * X 1 = σ * Y 1 :=
    ⟨X 1 / (X 1 + Y 1), by positivity, by rw [div_lt_one (by positivity)]; linarith, by field_simp; ring⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, (1 - σ) * X 0 + σ * u = σ * Y 0 :=
    ⟨(σ * Y 0 - (1 - σ) * X 0) / σ, by field_simp; ring⟩
  have hComboEq : (1 - σ) • X + σ • !₂[u, 0] = (1 - (1 - σ)) • Y + (1 - σ) • (!₂[0, 0] : EuclideanPlane) := by
    ext i; fin_cases i <;> simp [hσ, hu]
  have hσ1 : σ ∈ Set.Icc (0 : ℝ) 1 := ⟨h0.le, h1.le⟩
  have hσ2 : 1 - σ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have c0 := d_geodesic_sq_le G x (γ u) hσ1 (G.interp y (γ 0) (1 - σ))
  have c1 := mul_le_mul_of_nonneg_left (d_geodesic_sq_le G y (γ 0) hσ2 x) hσ2.1
  have c2 := mul_le_mul_of_nonneg_left (d_geodesic_sq_le G y (γ 0) hσ2 (γ u)) h0.le
  rw [G.d_comm x (G.interp ..), G.d_comm (γ u), hx] at c0
  rw [G.d_comm (γ 0), hx, hy, G.d_comm y x] at c1
  rw [hy, hy, hγ, ← dist_axis_points] at c2
  have e0 := dist_sq_affine_combination X !₂[u, 0] ((1 - (1 - σ)) • Y + (1 - σ) • (!₂[0, 0] : EuclideanPlane)) σ
  rw [hComboEq, dist_self, dist_comm X, dist_comm !₂[u, 0], dist_sq_affine_combination, dist_sq_affine_combination,
      dist_comm Y X, dist_comm _ X] at e0
  have hDistDiffNonneg : 0 ≤ (1 - σ) * σ * (G.d x y ^ 2 - dist X Y ^ 2) := by
    have := sq_nonneg (G.d (G.interp x (γ u) σ) (G.interp y (γ 0) (1 - σ)))
    linarith
  have hsq := sub_nonneg.1 (nonneg_of_mul_nonneg_right hDistDiffNonneg (mul_pos (sub_pos.2 h1) h0))
  exact (pow_le_pow_iff_left₀ dist_nonneg (G.d_nonneg ..) two_ne_zero).1 hsq

theorem dist_interp_eq_planar (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : EuclideanPlane} (hQ : 0 ≤ Q 1)
    (hq : isComparisonPoint G.toTensorValuation γ q Q) (s t : ℝ) {l m : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1) (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.interp (γ s) q l) (G.interp (γ t) q m) =
      dist ((1 - l) • !₂[s, 0] + l • Q : EuclideanPlane) ((1 - m) • !₂[t, 0] + m • Q) := by
  have h1 := hq.interp G hγ s hl
  have h2 := hq.interp G hγ t hm
  refine le_antisymm (d_le_of_sq_le_sq _ dist_nonneg ?_)
    (h1.dist_le2 G hγ h2 (by simpa using mul_nonneg hl.1 hQ) (by simpa using mul_nonneg hm.1 hQ))
  have hComparison5 := d_geodesic_sq_le G (γ s) q hl (G.interp (γ t) q m)
  rw [G.d_comm (γ s), h2, G.d_comm q, d_geodesic_right G _ _ hm, G.d_comm (γ t), G.d_comm (γ s), hq, hq] at hComparison5
  rw [dist_sq_affine_combination, dist_comm Q, dist_affine_combination_right _ _ hm.2, dist_comm !₂[t, 0],
      dist_comm !₂[s, 0], dist_comm !₂[s, 0]]
  exact hComparison5

theorem exists_isometric_half_strip (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : EuclideanPlane} (hQ : 0 < Q 1)
    (hq : isComparisonPoint G.toTensorValuation γ q Q) : ∃ f : EuclideanPlane → P,
      (∀ p ∈ {w : EuclideanPlane | 0 ≤ w 1 ∧ w 1 < Q 1}, ∀ p' ∈ {w : EuclideanPlane | 0 ≤ w 1 ∧ w 1 < Q 1},
          G.d (f p) (f p') = dist p p') ∧
      ∀ s l, l < 1 → f ((1 - l) • !₂[s, 0] + l • Q) = G.interp (γ s) q l := by
  refine ⟨fun w => G.interp (γ ((w 0 - w 1 / Q 1 * Q 0) / (1 - w 1 / Q 1))) q (w 1 / Q 1), ?_, fun s l hl => ?_⟩
  · have key : ∀ w : EuclideanPlane, 0 ≤ w 1 ∧ w 1 < Q 1 → w 1 / Q 1 ∈ Set.Icc (0 : ℝ) 1 ∧
        (1 - w 1 / Q 1) • !₂[(w 0 - w 1 / Q 1 * Q 0) / (1 - w 1 / Q 1), 0] + (w 1 / Q 1) • Q = w := fun w hw => by
      have h1 : w 1 / Q 1 < 1 := (div_lt_one hQ).2 hw.2
      refine ⟨⟨div_nonneg hw.1 hQ.le, h1.le⟩, ?_⟩
      ext i
      fin_cases i
      · simp [mul_div_cancel₀ _ (sub_pos.2 h1).ne']
      · simp [hQ.ne']
    intro p hp p' hp'
    rw [dist_interp_eq_planar G hγ hQ.le hq _ _ (key p hp).1 (key p' hp').1, (key p hp).2, (key p' hp').2]
  · have h1 : ((1 - l) • !₂[s, 0] + l • Q : EuclideanPlane) 1 / Q 1 = l := by simp [hQ.ne']
    have h2 : ((1 - l) • !₂[s, 0] + l • Q : EuclideanPlane) 0 - l * Q 0 = (1 - l) * s := by simp
    simp only [h1, h2, mul_div_cancel_left₀ _ (sub_pos.2 hl).ne']

theorem dist_sq_barycenter_le {ι : Type} [Fintype ι] (F : TensorValuation P) (f : EuclideanPlane →
    P) (H : Set EuclideanPlane) (hH : Convex ℝ H)
    (hf : ∀ p ∈ H, ∀ q ∈ H, F.d (f p) (f q) = dist p q) (A : ι → EuclideanPlane) (hA : ∀ i, A i ∈ H) (l : ι → ℝ)
    (hl : ∀ i, 0 ≤ l i) (hOneLe23 : ∑ i, l i = 1) (p : P) :
    F.d p (f (∑ j, l j • A j)) ^ 2 ≤ ∑ i, l i * (F.d p (f (A i)) ^ 2 - dist (∑ j, l j • A j) (A i) ^ 2) := by
  set w := ∑ j, l j • A j with hw
  have hconv : ConvexOn ℝ H fun u => F.d (f u) p ^ 2 - dist u w ^ 2 := by
    refine ⟨hH, fun u hu v hV α β hα hβ hsum => ?_⟩
    have hm := hH hu hV hα hβ hsum
    obtain rfl : α = 1 - β := by linarith
    have hBetaLeOne : β ≤ 1 := by linarith
    have hComparison5 := F.dist_sq_le_of_segment (x := f u) (v := f v) (c := f ((1 - β) • u + β • v)) ⟨hβ, hBetaLeOne⟩
      (by rw [hf _ hu _ hm, hf _ hu _ hV, dist_left_affine_combination _ _ hβ])
      (by rw [hf _ hm _ hV, hf _ hu _ hV, dist_affine_combination_right _ _ hBetaLeOne]) p
    rw [hf _ hu _ hV] at hComparison5
    simp only [smul_eq_mul, dist_sq_affine_combination]
    linarith
  have hj := hconv.map_sum_le (t := univ) (fun i _ => hl i) hOneLe23 fun i _ => hA i
  simp only [← hw, dist_self, smul_eq_mul] at hj
  simpa only [F.d_comm p, dist_comm w, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] using hj

end FlatStripComparison

end AuxiliaryTheory
