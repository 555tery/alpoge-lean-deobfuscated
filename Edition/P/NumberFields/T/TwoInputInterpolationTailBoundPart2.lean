/- Reading edition
Shows that interpolation with only two nonzero inputs gives their box sum and bounds the
effect of remaining inputs by the sum of their norms.
-/

import P.NumberFields.T.TwoRowInterpolationBoundAssemblyPart2

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields

private theorem interp_two_cons_zero_eq_box {p : ℕ} [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p) {k : ℕ}
    {N : Fin (k + 2) → OnePoint (AlgebraicClosure (ZMod p))} (hN : Function.Injective N) (a b : W.M.F)
    (s : OnePoint (AlgebraicClosure (ZMod p))) :
    perfectFieldFiltration p N (Fin.cons a (Fin.cons b 0) : Fin (k + 2) → W.M.F) s = a ⊞₂ b := by
  classical
  have hNZeroNeOne : N 0 ≠ N 1 := hN.ne (by simp)
  unfold perfectFieldFiltration
  refine (PrimeCoordinates.supportFiberLimit_subset_zero p _ s (N := {N 0, N 1}) ?_ ?_).trans ?_
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro w hw hw'
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw'
    rw [hN.extend_apply]
    refine Fin.cases (fun h => absurd rfl h.1) (fun i h => ?_) v hw'
    exact Fin.cases (fun h' => absurd rfl h'.2) (fun j _ => rfl) i h
  · refine (PrimeCoordinates.supportFiberLimit_pair p _ s hNZeroNeOne).trans ?_
    rw [hN.extend_apply, hN.extend_apply]
    rfl

private theorem interp_dist_le_sum_dist {p : ℕ} [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p) {k : ℕ}
    {N : Fin k → OnePoint (AlgebraicClosure (ZMod p))} (hN : Function.Injective N) (z z' : Fin k → W.M.F)
    (s : OnePoint (AlgebraicClosure (ZMod p))) :
    dist (perfectFieldFiltration p N z s) (perfectFieldFiltration p N z' s) ≤ ∑ v, dist (z v) (z' v) := by
  classical
  unfold perfectFieldFiltration
  refine (PrimeCoordinates.dist_supportFiberLimit_le p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hN.injOn]
  simp only [hN.extend_apply]

theorem residue_interp_dist_box_le_tail : InterpolationDistanceToFirstPair := by
  intro p _ _ W k N u s hN
  have hK : Function.Injective (fun v => residueProjectivePoint (N v : ZMod p)) := fun v w h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  set u' : Fin (k + 2) → W.M.F := Fin.cons (u 0) (Fin.cons (u 1) 0)
  have hDist := interp_two_cons_zero_eq_box W hK (u 0) (u 1) (wittResiduePoint s)
  calc dist (perfectFieldFiltration p (fun v => residueProjectivePoint (N v : ZMod p)) u (wittResiduePoint s)) (u 0 ⊞₂ u 1)
      = dist (perfectFieldFiltration p (fun v => residueProjectivePoint (N v : ZMod p)) u (wittResiduePoint s))
          (perfectFieldFiltration p (fun v => residueProjectivePoint (N v : ZMod p)) u' (wittResiduePoint s)) := by rw [hDist]
    _ ≤ ∑ v, dist (u v) (u' v) := interp_dist_le_sum_dist W hK u u' _
    _ = ∑ v : Fin k, MetricCone.norm2 (u v.succ.succ) := by
      simp [Fin.sum_univ_succ, u', MetricCone.norm2]

end ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
