/- Reading edition
Combines tensor power estimates and bounds for deformed convex hulls to show that a
uniform lower bound over surjective node assignments bounds the valuation infimum.
-/

module

public import P.Auxiliary.G.GradedTensorPowersAndGrowthGeometry

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.GradedTensorGrowth
variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] (F : Flat) {T : StructuralData B Z W V X} {y : V → EuclideanPlane}
  (h0 : T ≠ 0) (hy : 0 < Flat.halfSupportIntegral y) {D : PlanarGrowthData B} {ε γ₀ : ℝ} (hD : D.Good ε γ₀)
include h0 hy hD

theorem tensor_power_product_estimate (hR : ∀ b, D.nodePoints b ⊆ labelHull y) (N n : ℕ) :
    HasLabelCostBound F.toTensorValuation ((T.scale2 N).tensor2 (T.scale2 n)) y D.node D.pos
      ((N + n) * constrainedValue F T y fun b => convexHull ℝ (D.nodePoints b)) fun b => halfSupportIntegral2 (D.nodePoints b) := by
  have hP : IsConvexBodyFamily (labelHull y) fun b => convexHull ℝ (D.nodePoints b) := fun b =>
    ⟨(node_positions_nonempty hD b).convexHull, (node_positions_finite D b).isCompact_convexHull ℝ, convex_convexHull ℝ _,
      convexHull_min (hR b) (convex_convexHull ℝ _)⟩
  obtain ⟨ψ, hψ, hValEq14⟩ := exists_constrained_minimizer F h0 hy hP
  have hmem : ∀ a, D.pos a ∈ D.nodePoints (D.node a) := fun a => ⟨a, rfl, rfl⟩
  have h := hψ.evaluation_bound F hy (tensor_ne_zero (tensorPow_ne_zero h0 N) (tensorPow_ne_zero h0 n)) (labelInHull y) D.node
    (fun a => ⟨D.pos a, hR _ (hmem a)⟩) fun a => subset_convexHull ℝ _ (hmem a)
  rw [ψ.mul _ (tensorPow_ne_zero h0 N) (tensorPow_ne_zero h0 n), ψ.pow, ψ.pow, hValEq14, ← add_mul] at h
  simpa only [halfPerimeter_convexHull (node_positions_finite D _).isBounded] using! h

theorem deformed_hull_infimum_lower_bound (hγ : 0 < γ₀) {K : B → Set EuclideanPlane} (hK : IsConvexBodyFamily
    (labelHull y) K) (hSubsetK : ∀ b, D.nodePoints b ⊆ K b)
    {δ θ κ : ℝ} (hδ : 0 ≤ δ) (hκ : 0 ≤ κ) (hMassBound3 : κ * ∑ b, halfSupportIntegral2 (K b) ≤ θ)
    (hθ : ∀ K' : B → Set EuclideanPlane, IsConvexBodyFamily (labelHull y) K' → (∀ b, K' b ⊆ K b) → δ ≤ ∑ b,
        (halfSupportIntegral2 (K b) - halfSupportIntegral2 (K' b)) →
      constrainedValue F T y K + θ ≤ constrainedValue F T y K') (t : D.J → ℝ) (ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1) :
    constrainedValue F T y K - κ * δ + κ * ∑ b, (halfSupportIntegral2 (D.nodePoints b) - halfSupportIntegral2
        (D.interpolatedPoints t b)) ≤
      constrainedValue F T y fun b => convexHull ℝ (D.interpolatedPoints t b) := by
  obtain ⟨hX, hApproxBound⟩ := admissible_hulls_of_finite_subsets hK (deformed_positions_finite D t)
      (deformed_positions_nonempty hD hγ t) fun b =>
    (deformed_positions_subset_hull hD ht b).trans (convexHull_min (hSubsetK b) (hK b).2.2.1)
  have hSupportGapSumLe : ∑ b, (halfSupportIntegral2 (D.nodePoints b) - halfSupportIntegral2 (D.interpolatedPoints t b)) ≤
      ∑ b, (halfSupportIntegral2 (K b) - halfSupportIntegral2 (convexHull ℝ (D.interpolatedPoints t b))) :=
    sum_le_sum fun b _ => by
      rw [halfPerimeter_convexHull (deformed_positions_finite D t b).isBounded]
      linarith [halfPerimeter_mono (hSubsetK b) (hK b).2.1.isBounded]
  rcases le_total δ (∑ b, (halfSupportIntegral2 (K b) - halfSupportIntegral2 (convexHull ℝ (D.interpolatedPoints t b)))) with hle | hle
  · have hGapSumLeSupportSum : ∑ b, (halfSupportIntegral2 (K b) - halfSupportIntegral2 (convexHull ℝ
      (D.interpolatedPoints t b))) ≤ ∑ b, halfSupportIntegral2 (K b) :=
      sum_le_sum fun b _ => sub_le_self _ (halfPerimeter_nonneg (hX b).2.1.isBounded)
    linarith [hθ _ hX hApproxBound hle, mul_le_mul_of_nonneg_left (hSupportGapSumLe.trans hGapSumLeSupportSum) hκ, mul_nonneg hκ hδ]
  · linarith [constrained_value_antitone F h0 hy hX hK hApproxBound, mul_le_mul_of_nonneg_left (hSupportGapSumLe.trans hle) hκ]

theorem growth_infimum_comparison [Nonempty V] (hγ : 0 < γ₀) (hR : ∀ b, D.nodePoints b ⊆ labelHull y) {s κ e₀ : ℝ} {q : ℕ}
    (hq : 0 < q) (hκ : 0 ≤ κ) (hTailBound2 : Flat.halfSupportIntegral y * Real.log (Fintype.card Z) ≤ κ * q * γ₀)
    (hs : s + (∑ b, halfSupportIntegral2 (D.nodePoints b)) * Real.log (Fintype.card W) ≤
      F.val (mkLabeled (T.exposeGrades D.node) (Sum.elim y D.pos)))
    (he : ∀ t : D.J → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) →
      e₀ + κ * ∑ b, (halfSupportIntegral2 (D.nodePoints b) - halfSupportIntegral2 (D.interpolatedPoints t b)) ≤
          constrainedValue F T y fun b => convexHull ℝ (D.interpolatedPoints t b))
    {ε' : ℝ} (hε' : 0 < ε') :
    s + q * (e₀ - ε') ≤ (q + 1) * (constrainedValue F T y fun b => convexHull ℝ (D.nodePoints b)) +
      (1 + Fintype.card B) * ε * Real.log (Fintype.card Z) := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨r, hr⟩ := exists_nat_gt (max 0 (Fintype.card D.C * (Flat.halfSupportIntegral y * Real.log 2) / η))
  obtain ⟨N, hN, ⟨m, rfl⟩, t, hact, hActionBound, hValEq14⟩ := exists_tensor_power_growth_witness F h0 hy hD hγ hR hκ he hε' (q * r)
    (mul_pos hq (by exact_mod_cast (le_max_left _ _).trans_lt hr))
  obtain ⟨n, hn⟩ : ∃ n, n = r * m := ⟨_, rfl⟩
  have hCastQRM : ((q * r * m : ℕ) : ℝ) = q * n := by rw [hn, mul_assoc, Nat.cast_mul]
  have hrn : (r : ℝ) ≤ n := by exact_mod_cast hn ▸ Nat.le_mul_of_pos_right r (Nat.pos_of_mul_pos_left hN)
  have hNPos : (0 : ℝ) < n := ((le_max_left _ _).trans_lt hr).trans_le hrn
  have hLogCardFun : ∀ (L : Type) [Fintype L], Real.log (Fintype.card (Fin n → L)) = n * Real.log (Fintype.card L) :=
    fun L _ => by rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  have hBound15 := graded_action_add_val_le F hD (T.scale2 (q * r * m)) (T.scale2 n) (tensorPow_ne_zero h0 n) y
      (extended_half_support_le hD hR) t hact
    (tensor_power_product_estimate F h0 hy hD hR _ n) fun i => le_trans (by
      rw [hLogCardFun, hCastQRM]
      have h1 := mul_le_mul_of_nonneg_left hTailBound2 hNPos.le
      have h2 := mul_le_mul_of_nonneg_left (hD.hGammaLower i) (by positivity : 0 ≤ κ * (q * n))
      linarith) (hActionBound i)
  have hScaledSBound := (mul_le_mul_of_nonneg_left hs hNPos.le).trans (mul_val_le_power_node_val F T D.node n _)
  have hCardSupportLogBound : Fintype.card D.C * (Flat.halfSupportIntegral y * Real.log 2) ≤ n * η :=
    (div_le_iff₀ hη).1 (((le_max_right _ _).trans hr.le).trans hrn)
  rw [hLogCardFun, hLogCardFun, hCastQRM] at hBound15
  rw [hCastQRM] at hValEq14
  refine le_of_mul_le_mul_left ?_ hNPos
  linarith

omit hD in
theorem le_infimum_of_all_node_bounds [Nonempty V] {s : ℝ}
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (pos : A → EuclideanPlane), Function.Surjective node →
      s + (∑ b, halfSupportIntegral2 (nodePositions node pos b)) * Real.log (Fintype.card W) ≤
        F.val (mkLabeled (T.exposeGrades node) (Sum.elim y pos))) : s ≤ constrainedValue F T y fun _ => labelHull y := by
  obtain ⟨K, hK, hE, hθ⟩ := exists_optimal_family_with_gap F h0 hy
  have hLogCardZNonneg := Real.log_natCast_nonneg (Fintype.card Z)
  suffices main : ∀ ε > 0, s ≤ constrainedValue F T y K + ε * (2 + (1 + Fintype.card B) * Real.log (Fintype.card Z)) by
    refine hE ▸ le_of_forall_pos_le_add fun η hη => ?_
    have hc : 0 < 2 + (1 + Fintype.card B) * Real.log (Fintype.card Z) := by positivity
    exact div_mul_cancel₀ η hc.ne' ▸ main _ (div_pos hη hc)
  intro ε hε
  obtain ⟨γ₀, hγ, hGammaBound5⟩ := exists_uniform_growth_data K (fun b => ⟨(hK b).1, (hK b).2.1, (hK b).2.2.1⟩) hε
  obtain ⟨c, hc, hCMulGamma⟩ : ∃ c > 0, c * γ₀ = Flat.halfSupportIntegral y * (1 + Real.log (Fintype.card Z)) :=
    ⟨_, by positivity, div_mul_cancel₀ _ hγ.ne'⟩
  obtain ⟨θ, hThetaPos, hθ⟩ := hθ (ε / c) (div_pos hε hc)
  obtain ⟨q, hq⟩ := exists_nat_gt (max 0 (c * (∑ b, halfSupportIntegral2 (K b)) / θ))
  have hQPos : (0 : ℝ) < q := (le_max_left _ _).trans_lt hq
  have hMassBound3 : c / q * ∑ b, halfSupportIntegral2 (K b) ≤ θ := by
    rw [div_mul_eq_mul_div, div_le_iff₀' hQPos]
    exact (div_le_iff₀ hThetaPos).1 ((le_max_right _ _).trans hq.le)
  have hε' : 0 < ε / (2 * q + 1) := by positivity
  obtain ⟨S, hS, hSupportApprox⟩ := exists_finite_hull_approximation F h0 hy hK hε'
  obtain ⟨D, hD, hGammaEstimate⟩ := hGammaBound5 S fun b => (hS b).2
  have hΦ := (constrained_value_antitone F h0 hy
    (admissible_hulls_of_finite_subsets hK (fun b => (S b).finite_toSet) (fun b => (hS b).1) fun b => (hS b).2).1
    (admissible_hulls_of_finite_subsets hK (node_positions_finite D) (node_positions_nonempty hD) fun b => (hGammaEstimate b).2).1
    fun b => convexHull_mono (hGammaEstimate b).1).trans hSupportApprox
  have hBound15 := growth_infimum_comparison F h0 hy hD hγ (fun b => (hGammaEstimate b).2.trans (hK b).2.2.2) (Nat.cast_pos.1 hQPos)
    (div_pos hc hQPos).le (by rw [div_mul_cancel₀ c hQPos.ne', hCMulGamma]; linarith) (h D.A D.node D.pos hD.jet_block_map_eq_top)
    (deformed_hull_infimum_lower_bound F h0 hy hD hγ hK (fun b => (hGammaEstimate b).2) (div_pos hε hc).le
        (div_pos hc hQPos).le hMassBound3 hθ) hε'
  have h1 : q * (c / q * (ε / c)) = ε := by field_simp
  have h2 := mul_div_cancel₀ ε (by positivity : (2 * q + 1 : ℝ) ≠ 0)
  linarith [mul_le_mul_of_nonneg_left hΦ (by positivity : (0 : ℝ) ≤ q + 1)]

end AuxiliaryTheory.PlanarValuation.GradedTensorGrowth
