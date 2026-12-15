/- Reading edition
Derives the four-point inequality from a lower bound on absolute normalized distance
derivatives and obtains flat realizability when that bound fails under asymptotic
monotonicity.
-/

module

public import P.Auxiliary.G.GeodesicDistanceTangentBounds

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory.FourPointGeometry

variable {P : Type} (G : GeodesicValuation P)

def FullGeodesicSlope : Prop :=
  ∀ (a b q : P) (r k : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 → 0 < G.d a b → 0 < G.d q (G.interp a b r) →
    HasDerivAt (fun s => G.d q (G.interp a b s)) (-k * G.d a b) r → 1 ≤ |k|

variable {G}

private theorem FullGeodesicSlope.dist_le_max_of_differentiable (h : FullGeodesicSlope G) (a b q : P) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hab : 0 < G.d a b) (hd : DifferentiableAt ℝ (fun s => G.d q (G.interp a b s)) r) :
    G.d q (G.interp a b r) ≤ max (G.d q a - r * G.d a b) (G.d q b - (1 - r) * G.d a b) := by
  rcases (G.d_nonneg q (G.interp a b r)).eq_or_lt with h0 | h0
  · have h1 := G.d_triangle a q (G.interp a b r)
    rw [(G.interp_distances a b r (Set.Ioo_subset_Icc_self hr)).1, G.d_comm a q] at h1
    exact le_max_of_le_left (by linarith)
  obtain ⟨k, hk⟩ := exists_has_deriv_at_neg_mul_dist G hab hd
  have ht := convex_tangent_le_endpoints (G.convexOn_d_geodesic a b q) hr hk
  simp only [d_geodesic_zero_left, d_geodesic_one_right] at ht
  rcases le_abs.1 (h a b q r k hr hab h0 hk) with h1 | h1
  · have := mul_le_mul_of_nonneg_left h1 (mul_pos hr.1 hab).le
    exact le_max_of_le_left (by linarith [ht.1])
  · have := mul_le_mul_of_nonneg_left h1 (mul_pos (sub_pos.2 hr.2) hab).le
    exact le_max_of_le_right (by linarith [ht.2])

theorem FullGeodesicSlope.dist_interp_le_max (h : FullGeodesicSlope G) (a b q : P) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.interp a b s) ≤ max (G.d q a - s * G.d a b) (G.d q b - (1 - s) * G.d a b) := by
  rcases (G.d_nonneg a b).eq_or_lt with hab | hab
  · have h1 := G.d_triangle q a (G.interp a b s)
    rw [(G.interp_distances a b s hs).1] at h1
    rw [← hab] at h1 ⊢
    exact le_max_of_le_left (by linarith)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨η, hη, hEtaDistEq⟩ : ∃ η > 0, 2 * (η * G.d a b) = ε := ⟨ε / (2 * G.d a b), by positivity, by field_simp⟩
  obtain ⟨r, hr, hd⟩ := G.exists_differentiableAt_d_geodesic a b q (r₀ := max 0 (s - η)) (r₁ := min 1 (s + η))
    (le_max_left ..) (by simp only [max_lt_iff, lt_min_iff]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hs.1, hs.2])
    (min_le_left ..)
  simp only [Set.mem_Ioo, max_lt_iff, lt_min_iff] at hr
  have hrMemIoo : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1.1, hr.2.1⟩
  have hrs : |r - s| ≤ η := abs_le.2 ⟨by linarith [hr.1.2], by linarith [hr.2.2]⟩
  have h1 := G.d_triangle q (G.interp a b r) (G.interp a b s)
  rw [G.d_geodesic_geodesic a b (Set.Ioo_subset_Icc_self hrMemIoo) hs] at h1
  have h2 := mul_le_mul_of_nonneg_right hrs hab.le
  have h3 := mul_le_mul_of_nonneg_right (le_abs_self (r - s)) hab.le
  have h4 := mul_le_mul_of_nonneg_right (neg_abs_le (r - s)) hab.le
  rcases le_max_iff.1 (h.dist_le_max_of_differentiable a b q hrMemIoo hab hd) with h5 | h5
  · linarith [le_max_left (G.d q a - s * G.d a b) (G.d q b - (1 - s) * G.d a b)]
  · linarith [le_max_right (G.d q a - s * G.d a b) (G.d q b - (1 - s) * G.d a b)]

theorem FullGeodesicSlope.four_point_inequality (h : FullGeodesicSlope G) (a p b q : P) :
    G.d a b + G.d p q ≤ max (G.d a p + G.d b q) (G.d a q + G.d p b) := by
  have hap := G.d_triangle p a b
  have hTriangleViaB := G.d_triangle p b a
  rw [G.d_comm b a] at hTriangleViaB
  obtain ⟨s, hs, hDistBalance⟩ : ∃ s ∈ Set.Icc (0 : ℝ) 1, G.d p a - s * G.d a b = G.d p b - (1 - s) * G.d a b := by
    rcases (G.d_nonneg a b).eq_or_lt with hab | hab
    · exact ⟨0, Set.left_mem_Icc.2 zero_le_one, by linarith⟩
    · refine ⟨(G.d a b + G.d p a - G.d p b) / 2 / G.d a b,
        ⟨div_nonneg (by linarith) hab.le, (div_le_one hab).2 (by linarith)⟩, ?_⟩
      rw [sub_mul, div_mul_cancel₀ _ hab.ne']
      ring
  have hp := h.dist_interp_le_max a b p hs
  rw [← hDistBalance, max_self] at hp
  have hpq := G.d_triangle p (G.interp a b s) q
  rw [G.d_comm (G.interp a b s) q] at hpq
  rw [G.d_comm a p, G.d_comm b q, G.d_comm a q]
  rcases le_max_iff.1 (h.dist_interp_le_max a b q hs) with hq | hq
  · exact le_max_of_le_right (by linarith)
  · exact le_max_of_le_left (by linarith)

theorem realizable_by_flat_of_not_full_slope (h : ¬FullGeodesicSlope G) {O : GrowthClass} (hG : G.AsympMonotone O) :
    RealizableByFlat O := by
  simp only [FullGeodesicSlope, not_forall, not_le] at h
  obtain ⟨a, b, q, r, k, hr, hab, hq, hd, hk⟩ := h
  obtain ⟨θ, hθ, rfl⟩ := exists_cos_eq_of_abs_lt_one hk
  obtain ⟨F, -, hF, -⟩ := G.exists_flat_of_geodesic_deriv a b q r θ hr hθ hab hq hd _ _ _ !₂[0, 1] rfl rfl rfl (by simp)
  exact ⟨F, hF O hG⟩

end AuxiliaryTheory.FourPointGeometry
