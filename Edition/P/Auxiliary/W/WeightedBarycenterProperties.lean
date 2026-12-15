/- Reading edition
Establishes that the weighted barycenter in a CAT(0) space uniquely minimizes the weighted
sum of squared distances, lies in closed convex hulls, commutes with isometries and is
distance-contracting.
-/

module

public import P.Auxiliary.C.CATZeroMetricProjectionLimits
import P.Auxiliary.C.CompleteCATZeroProductsAndRescaling

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.CompleteCATZeroSpace.MetricProjection
variable {X : Type*} [MetricSpace X] [CompleteCATZeroSpace X]

section WeightedSums
variable [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
  (h1 : ∑ i ∈ s, w i = 1)
include h0 h1

theorem barycenter_variance_le (z : X) : dist z (weightedBarycenter s w x) ^ 2 + ∑ i ∈ s,
    w i * dist (weightedBarycenter s w x) (x i) ^ 2 ≤
    ∑ i ∈ s, w i * dist z (x i) ^ 2 := (exists_weighted_barycenter s w x).choose_spec h0 h1 z

theorem barycenter_variance_le_any (z : X) : ∑ i ∈ s, w i * dist (weightedBarycenter s w x) (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist z (x i) ^ 2 :=
  le_trans (le_add_of_nonneg_left (sq_nonneg _)) (barycenter_variance_le s w x h0 h1 z)

theorem eq_barycenter_of_variance_le {b : X}
    (h : ∑ i ∈ s, w i * dist b (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist (weightedBarycenter s w x) (x i) ^ 2) : b = weightedBarycenter s w x :=
  eq_of_dist_sq_nonpos (by linarith [barycenter_variance_le s w x h0 h1 b])

theorem barycenter_mem {K : Set X} (hK : ClosedConvexSet K) (hx : ∀ i ∈ s, x i ∈ K) : weightedBarycenter s w x ∈ K := by
  have h : proj K (weightedBarycenter s w x) = weightedBarycenter s w x := by
    refine eq_barycenter_of_variance_le s w x h0 h1 (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (h0 i hi))
    exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) ((proj_mem_and_pythagorean hK (weightedBarycenter s w x)).2 _ (hx i hi))
  rw [← h]
  exact proj_mem hK _

theorem isometry_barycenter {Y : Type*} [MetricSpace Y] [CompleteCATZeroSpace Y] [Nonempty Y] {f : X → Y} (hf : Isometry f) :
    f (weightedBarycenter s w x) = weightedBarycenter s w fun i => f (x i) := by
  obtain ⟨b, hb⟩ := barycenter_mem s w (fun i => f (x i)) h0 h1 (closed_convex_nonempty_range_isometry hf) fun i _ => ⟨x i, rfl⟩
  refine eq_barycenter_of_variance_le s w (fun i => f (x i)) h0 h1 ?_
  rw [← hb]
  simp only [hf.dist_eq]
  exact barycenter_variance_le_any s w x h0 h1 b

theorem dist_barycenter_le (y : ι → X) : dist (weightedBarycenter s w x) (weightedBarycenter s w y) ≤ ∑ i ∈ s,
    w i * dist (x i) (y i) := by
  set b := weightedBarycenter s w x with hb
  set c := weightedBarycenter s w y with hc
  refine le_of_two_mul_sq_le (Finset.sum_nonneg fun i hi => mul_nonneg (h0 i hi) dist_nonneg) ?_
  have h₁ := barycenter_variance_le s w x h0 h1 c
  have h₂ := barycenter_variance_le s w y h0 h1 b
  rw [← hb, dist_comm c b] at h₁
  rw [← hc] at h₂
  have h₃ : ∑ i ∈ s, (w i * dist b (y i) ^ 2 + w i * dist c (x i) ^ 2 - w i * dist b (x i) ^ 2 -
      w i * dist c (y i) ^ 2) ≤ ∑ i ∈ s, 2 * dist b c * (w i * dist (x i) (y i)) :=
    Finset.sum_le_sum fun i hi => by linarith [mul_le_mul_of_nonneg_left (normalize_to_quadric b c (x i) (y i)) (h0 i hi)]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h₃
  linarith

theorem barycenter_reindex {κ : Type*} (t : Finset κ) (e : κ ≃ ι) (he : ∀ k, k ∈ t ↔ e k ∈ s) :
    weightedBarycenter t (fun k => w (e k)) (fun k => x (e k)) = weightedBarycenter s w x := by
  have hsum : ∀ F : ι → ℝ, ∑ k ∈ t, F (e k) = ∑ i ∈ s, F i := fun F => Finset.sum_equiv e he fun _ _ => rfl
  refine eq_barycenter_of_variance_le s w x h0 h1 ?_
  have h := barycenter_variance_le_any t (fun k => w (e k)) (fun k => x (e k)) (fun k hk => h0 _ ((he k).1 hk))
    ((hsum w).trans h1) (weightedBarycenter s w x)
  rwa [hsum fun i => w i * dist (weightedBarycenter s w x) (x i) ^ 2,
    hsum fun i => w i * dist (weightedBarycenter t (fun k => w (e k)) fun k => x (e k)) (x i) ^ 2] at h

end WeightedSums

end AuxiliaryTheory.CompleteCATZeroSpace.MetricProjection
