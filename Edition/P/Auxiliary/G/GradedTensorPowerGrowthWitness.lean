/- Reading edition
Uses uniform lower bounds over deformed convex hulls to construct a nonzero tensor power
specialization satisfying growth and valuation bounds at a prescribed multiple.
-/

module

public import P.Auxiliary.C.ConvexConstraintsForGradedValuations
public import P.Auxiliary.G.GradedFamilyActionValuationBound
import P.Auxiliary.P.PlanarGrowthTensorPowerConstruction

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

theorem exists_tensor_power_growth_witness (F : Flat) {T : StructuralData B Z W V X} {y : V →
    EuclideanPlane} (h0 : T ≠ 0) (hy : 0 < Flat.halfSupportIntegral y)
    {D : PlanarGrowthData B} {ε γ₀ : ℝ} (hD : D.Good ε γ₀) (hγ : 0 < γ₀) (hR : ∀ b, D.nodePoints b ⊆ labelHull y) {κ e₀ : ℝ}
    (hκ : 0 ≤ κ) (h : ∀ t : D.J → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) →
      e₀ + κ * ∑ b, (halfSupportIntegral2 (D.nodePoints b) - halfSupportIntegral2 (D.interpolatedPoints t b)) ≤
          constrainedValue F T y fun b => convexHull ℝ (D.interpolatedPoints t b))
    {ε' : ℝ} (hε' : 0 < ε') (q : ℕ) (hq : 0 < q) :
    ∃ N > 0, q ∣ N ∧ ∃ t : Decoration D (Fin N → Z) (Fin N → W), t.weightedLabelSum (T.scale2 N) ≠ 0 ∧
      (∀ i, κ * N * D.clusterWeight i ≤ t.componentEntropy i) ∧
      ∑ b, t.nodeEntropy b + N * (e₀ - ε') ≤ F.val (mkLabeled (t.weightedLabelSum (T.scale2 N)) (D.extendedPositions y)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨n, hn, t, hT, hs, hGrowthBound⟩ := PlanarGrowth.exists_tensor_pow_growth_contraction F
      (PlanarGrowth.graded_tensor_pow_ne_zero h0 q) hy hD hγ hR
    (κ := q * κ) (e₀ := q * e₀) (by positivity) (fun t ψ hψ => by
      rw [ψ.pow, mul_assoc, ← mul_add]
      exact mul_le_mul_of_nonneg_left ((h _ fun j => (t j).2).trans (constrained_value_le_val F hψ)) hq'.le) (mul_pos hq' hε')
  obtain ⟨t', h1, h2, hres⟩ := PlanarGrowth.exists_restriction_of_pullback t (S := (T.scale2 q).scale2 n) (T := T.scale2 (n * q)) _
    (fun w k => w (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
    (fun _ x k => x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) (PlanarGrowth.tensor_pow_tensor_pow_apply T n q)
  refine ⟨n * q, mul_pos hn hq, dvd_mul_left q n, t', hres.ne_zero_of_ne_zero hT, fun i => ?_, ?_⟩
  · rw [h2]
    refine le_trans (le_of_eq ?_) (hs i)
    push_cast
    ring
  · refine le_trans (le_of_eq ?_) (hGrowthBound.trans (F.toTensorValuation.upper_companion hres _))
    simp only [h1]
    push_cast
    ring

end AuxiliaryTheory.PlanarValuation
