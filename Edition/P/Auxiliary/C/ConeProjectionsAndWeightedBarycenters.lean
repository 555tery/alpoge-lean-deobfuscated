/- Reading edition
Expands weighted squared distances, derives Gram pairing bounds for cone projections and
weighted barycenters and identifies the ray functional with the Gram pairing.
-/

module

public import P.Auxiliary.M.MetricConeBoxAddition
public import P.Auxiliary.C.CATZeroIteratedBarycenters

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.MetricCone.MetricCone2
open CompleteCATZeroSpace

variable {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X]

theorem inner_proj_cone {K : Set X} (h : ClosedConvexSet K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z : X) :
    pairing2 z (proj K z) = norm2 (proj K z) ^ 2 ∧ ∀ u ∈ K, pairing2 z u ≤ pairing2 (proj K z) u := by
  have key : ∀ u ∈ K, norm2 (proj K z) ^ 2 + pairing2 z u ≤ pairing2 z (proj K z) + pairing2 (proj K z) u := fun u hu => by
    have := (proj_mem_and_pythagorean h z).2 u hu
    simp only [dist_sq_eq_norm_sq_sub_inner] at this
    linarith
  have h₀ := key _ (hs 0 _ (proj_mem h z))
  have h₂ := key _ (hs 2 _ (proj_mem h z))
  simp only [inner_smul_right2, inner_self, NNReal.coe_zero, NNReal.coe_ofNat] at h₀ h₂
  exact ⟨by linarith, fun u hu => by linarith [key u hu]⟩

omit [CompleteCATZeroSpace X] in
theorem weighted_dist_sq_expansion {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h1 : ∑ i ∈ s, w i = 1) (u : X) :
    ∑ i ∈ s, w i * dist u (x i) ^ 2 =
      norm2 u ^ 2 + ∑ i ∈ s, w i * norm2 (x i) ^ 2 - 2 * ∑ i ∈ s, w i * pairing2 (x i) u := by
  rw [← one_mul (norm2 u ^ 2), ← h1, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [dist_sq_eq_norm_sq_sub_inner, inner_comm]; ring

theorem inner_barycenter_bounds [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) : (∀ u, ∑ i ∈ s, w i * pairing2 (x i) u ≤ pairing2 (weightedBarycenter s w x) u) ∧
      ∑ i ∈ s, w i * pairing2 (x i) (weightedBarycenter s w x) = norm2 (weightedBarycenter s w x) ^ 2 := by
  have key : ∀ u, norm2 (weightedBarycenter s w x) ^ 2 + ∑ i ∈ s, w i * pairing2 (x i) u ≤
      ∑ i ∈ s, w i * pairing2 (x i) (weightedBarycenter s w x) + pairing2 (weightedBarycenter s w x) u := fun u => by
    have := barycenter_variance_le s w x h0 h1 u
    rw [weighted_dist_sq_expansion s w x h1, weighted_dist_sq_expansion s w x h1, dist_sq_eq_norm_sq_sub_inner, inner_comm u] at this
    linarith
  have hsum : ∀ a : ℝ≥0, ∑ i ∈ s, w i * pairing2 (x i) (a • weightedBarycenter s w x) = a * ∑ i ∈ s,
      w i * pairing2 (x i) (weightedBarycenter s w x) :=
    fun a => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [inner_smul_right2]; ring
  have h₀ := key ((0 : ℝ≥0) • weightedBarycenter s w x)
  have h₂ := key ((2 : ℝ≥0) • weightedBarycenter s w x)
  rw [hsum, inner_smul_right2, inner_self] at h₀ h₂
  rw [NNReal.coe_zero] at h₀
  rw [NNReal.coe_ofNat] at h₂
  exact ⟨fun u => by linarith [key u], by linarith⟩

theorem ray_functional_eq_inner (x n : X) : busemannSlope (fun t : ℝ≥0 => t • x) n = pairing2 x n := by
  refine Tendsto.limUnder_eq ?_
  have h₁ : Tendsto (fun t : ℝ≥0 => pairing2 x n - norm2 n ^ 2 / 2 / (t : ℝ)) atTop (𝓝 (pairing2 x n - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id))
  rw [sub_zero] at h₁
  refine h₁.congr' ((eventually_gt_atTop 0).mono fun t ht => ?_)
  have ht' : (t : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 ht.ne'
  simp only [dist_sq_eq_norm_sq_sub_inner, zero_smul', normOf_zero, inner_zero_left2, inner_smul_right2, inner_comm n x]
  field_simp
  ring

end AuxiliaryTheory.MetricCone.MetricCone2
