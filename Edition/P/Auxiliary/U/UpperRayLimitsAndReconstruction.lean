/- Reading edition
Constructs upper rays as closed infima of decreasing approximations, computes their growth
and shift overlap, and reconstructs the original subobject from shifted rays.
-/

module

public import P.Auxiliary.M.MeasuredRealizationOfSchemeBounds
import P.Auxiliary.G.GaussianHingeAndTailIntegrals
import P.Auxiliary.C.ClosedSystemsAndControlledLimits
import P.Auxiliary.G.GaussianHingeShiftGeometry

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {N : Type} [SizedIndex N] [DecidableEq N] {Q : PartitionPath N → Prop} {J f : Functional N} {Δ : ℕ → Functional N}

namespace Realization
variable (R : Realization Q f)
variable (hQ : ChainClosure Q) (hf : BoxEstimates Q f) (hp : SatisfiesHingeLaw Q f) {x : PartitionPath N}

include hQ in
private theorem origin_mem_cone : R.T.o ∈ R.T.C Unit := R.U_zero ▸ R.mem _ hQ.zero
include hQ in
private theorem ray_approx_mem_closed (hx : Q x) (β t : ℝ) : R.truncatedScaledSub x β t ∈ R.T.C Unit :=
  (R.T.C Unit).inf_mem (R.origin_mem_cone hQ) (R.T.tensorPow_mem _ _ (R.mem _ (hQ.scale hx (Real.exp_pos t))))

include hQ hf hp
theorem antitone_ray_approx (hx : Q x) (β : ℝ) : Antitone (R.truncatedScaledSub x β) := fun t _ h =>
  le_inf inf_le_left (R.inf_shift_scaled_le_shift_scaled hQ hf hp hx (Real.exp_pos t) (Real.exp_le_exp.2 h) β)
private theorem isClosedGLB_upper_ray (hx : Q x) (β : ℝ) : R.T.isClosedGLB (Set.range (R.truncatedScaledSub x β)) (R.upperRay x β) :=
  (Closed2.closedInf_antitone_tendsto (R.ray_approx_mem_closed hQ hx β) (R.antitone_ray_approx hQ hf hp hx β)).1
private theorem upper_ray_mem_closed (hx : Q x) (β : ℝ) : R.upperRay x β ∈ R.T.C Unit := (R.isClosedGLB_upper_ray hQ hf hp hx β).1
private theorem upper_ray_le_approx (hx : Q x) (β t : ℝ) : R.upperRay x β ≤ R.truncatedScaledSub x β t :=
    (R.isClosedGLB_upper_ray hQ hf hp hx β).2.1 _ ⟨t, rfl⟩
private theorem controlled_approx_upper_ray_join (hx : Q x) (β φ : ℝ) :
    R.T.toMeasuredSystem.ControlledApprox atTop (R.truncatedScaledSub x β) fun _ => R.T.joinShiftedUnit φ (R.upperRay x β) :=
  (Closed2.closedInf_antitone_tendsto (R.ray_approx_mem_closed hQ hx β) (R.antitone_ray_approx hQ hf hp hx β)).2 φ
private theorem shift_overlap_upper_ray (hx : Q x) (β : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.shiftOverlap (R.upperRay x β) φ = φ * scaledGaussianTail x.norm β := by
  refine tendsto_nhds_unique
    (Closed2.tendsto_shiftOverlap_of_controlled (R.upper_ray_mem_closed hQ hf hp hx β)
        (R.upper_ray_le_approx hQ hf hp hx β) (R.controlled_approx_upper_ray_join hQ hf hp hx β φ))
    (((tendsto_gaussianHinge_shift_sub x.norm β hφ).comp Real.tendsto_exp_atTop).congr fun t => ?_)
  rw [truncatedScaledSub, R.shift_overlap_inf_eq_hinge_sub hQ hf hp (hQ.scale hx (Real.exp_pos t)) _ hφ,
      (hQ.plus hx).norm_scale (Real.exp_pos t),
    Function.comp_apply]
theorem upper_ray_saturated_and_growth (hx : Q x) (β : ℝ) :
    R.T.isIntegralSaturated (R.upperRay x β) ∧ R.T.growthRate (R.upperRay x β) = scaledGaussianTail x.norm β := by
  have rk : R.T.growthRate (R.upperRay x β) = scaledGaussianTail x.norm β :=
      (R.shift_overlap_upper_ray hQ hf hp hx β zero_le_one).trans (one_mul _)
  have ho : R.upperRay x β ≤ R.T.o.pow Unit := (R.upper_ray_le_approx hQ hf hp hx β 0).trans (inf_le_left.trans
      (SubmoduleModel.Sub.pow_unit _).ge)
  exact ⟨(Closed2.saturated_iff_growth_eq_mul (R.upper_ray_mem_closed hQ hf hp hx β) ho).2 fun φ hφ =>
      rk ▸ R.shift_overlap_upper_ray hQ hf hp hx β hφ, rk⟩
theorem antitone_upper_ray (hx : Q x) : Antitone (R.upperRay x) := fun β β' h => by
  refine (R.isClosedGLB_upper_ray hQ hf hp hx β).2.2 _ (R.upper_ray_mem_closed hQ hf hp hx β') ?_
  rintro _ ⟨t, rfl⟩
  exact (R.upper_ray_le_approx hQ hf hp hx β' t).trans (inf_le_inf_left _ (Closed2.shift_antitone
    (mul_le_mul_of_nonneg_left h (Real.exp_pos t).le) (R.mem _ (hQ.scale hx (Real.exp_pos t)))))
set_option linter.unusedVariables false in
theorem upper_ray_scale (hx : Q x) {ξ : ℝ} (hξ : 0 < ξ) (β : ℝ) : R.upperRay (x.scale_transfer_props ξ) (ξ * β) = R.upperRay x β := by
  have e : R.truncatedScaledSub (x.scale_transfer_props ξ) (ξ * β) = R.truncatedScaledSub x β ∘ fun t => t + Real.log ξ := by
    funext t
    simp only [truncatedScaledSub, Function.comp_apply, Real.exp_add, Real.exp_log hξ, PartitionPath.scale_scale, mul_assoc]
  rw [upperRay, upperRay, e, (add_right_surjective _).range_comp]
theorem upper_ray_top_path (β : ℝ) : R.upperRay PartitionPath.topPath β = if β ≤ 0 then R.T.o else ⊥ := by
  obtain ⟨pure, rk⟩ := R.upper_ray_saturated_and_growth hQ hf hp hQ.zero β
  rw [(hQ.plus hQ.zero).norm_eq_zero_iff2.2 rfl, gaussianTail_zero] at rk
  split_ifs with h
  · rw [ite_eq_left h] at rk
    refine (pure.eq_of_le_of_growth_rate_ge Closed2.saturated_origin_pow_growth_rate.1 pure.2.1 ?_).trans (SubmoduleModel.Sub.pow_unit _)
    rw [Closed2.saturated_origin_pow_growth_rate.2, rk, Fintype.card_unit, Nat.cast_one]
  · rw [ite_eq_right h] at rk
    exact (Closed2.saturated_bot_growth_rate.1.eq_of_le_of_growth_rate_ge pure bot_le
        (rk.trans Closed2.saturated_bot_growth_rate.2.symm).le).symm
theorem isClosedLUB_shifted_upper_rays (hx : Q x) : R.T.isClosedLUB (Set.range fun β => R.T.scale2 (-β) (R.upperRay x β)) (R.U x) := by
  have hC := R.mem x hx
  have rk := fun β => (R.upper_ray_saturated_and_growth hQ hf hp hx β).2
  obtain ⟨n, hn, sup, hSupBound⟩ := Closed2.exists_lub_volume_eq_integral (fun β => (R.upper_ray_saturated_and_growth hQ hf hp hx β).1)
    (R.antitone_upper_ray hQ hf hp hx) (by simpa only [rk, Fintype.card_unit, Nat.cast_one] using integrable_centered_gaussianTail _)
  simp only [rk, Fintype.card_unit, Nat.cast_one, integral_centered_gaussianTail_eq_zero] at hSupBound
  obtain ⟨-, -, hResidualBound⟩ := R.exists_point_of_gaussian_bound hQ hf (fun I x x' ϑ a b c => (hp I x x' ϑ a b c).le) hx
  have le : n ≤ R.U x := sup.2.2 _ hC <| by
    rintro _ ⟨β, rfl⟩
    have h : R.upperRay x β ≤ R.T.scale2 β (R.U x) := by
      simpa only [Real.exp_zero, one_mul, PartitionPath.scale_one] using (R.upper_ray_le_approx hQ hf hp hx β 0).trans inf_le_right
    have := (Closed2.shift_le_shift_iff (-β) (R.upper_ray_mem_closed hQ hf hp hx β) (R.T.tensorPow_mem _ _ hC)).2 h
    rwa [← Closed2.shift_add5 _ _ hC, neg_add_cancel, Closed2.shift_zero hC] at this
  exact Closed2.eq_of_le_of_volume_ge hn (R.U_mem_lattice hx) le (hResidualBound.trans hSupBound.symm).le ▸ sup
theorem upper_ray_equivariant (a : R.T.GroupAction2 (finiteRenamingGroup N)) (ha : ∀ (g : finiteRenamingGroup N) x,
    Q x → a.app g (R.U x) = R.U (x.move g.1))
    (g : finiteRenamingGroup N) (hx : Q x) (β : ℝ) : a.app g (R.upperRay x β) = R.upperRay (x.move g.1) β := by
  have e : ∀ t, a.app g (R.truncatedScaledSub x β t) = R.truncatedScaledSub (x.move g.1) β t := fun t => by
    have hs := hQ.scale hx (Real.exp_pos t)
    have ho := a.o g Unit
    rw [SubmoduleModel.Sub.pow_unit] at ho
    rw [truncatedScaledSub, a.inf2 g (R.origin_mem_cone hQ) (R.T.tensorPow_mem _ _ (R.mem _ hs)), ho,
        a.scale2 g _ _ (R.mem _ hs), ha g _ hs,
      PartitionPath.move_scale, truncatedScaledSub]
  have := a.preserves_family_relation g (Set.forall_mem_range.2 (R.ray_approx_mem_closed hQ hx β)) (R.isClosedGLB_upper_ray hQ hf hp hx β)
  rw [← Set.range_comp, show a.app g ∘ R.truncatedScaledSub x β = _ from funext e] at this
  exact this.unique2 (R.isClosedGLB_upper_ray hQ hf hp (hQ.move hx g.2) β)
private theorem tendsto_ray_span_shift_overlap {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {y : κ → PartitionPath N}
    (hy : ∀ i, Q (y i)) (b : κ → ℝ) (φ : ℝ) :
    Tendsto (fun t => R.T.shiftOverlap (SubmoduleModel.Sub.span_bounded_elements_eq_top v fun i =>
        R.truncatedScaledSub (y i) (b i) t) φ) atTop
      (𝓝 (R.T.shiftOverlap (SubmoduleModel.Sub.span_bounded_elements_eq_top v fun i => R.upperRay (y i) (b i)) φ)) :=
  Closed2.tendsto_shiftOverlap_of_controlled (Closed2.matrixSpan_mem_closed v fun i => R.upper_ray_mem_closed hQ hf hp (hy i) _)
    (fun t => Finset.sup_mono_fun fun i _ => SubmoduleModel.Sub.vectorImage_mono _ (R.upper_ray_le_approx hQ hf hp (hy i) _ t))
    (Closed2.controlledApprox_matrix_span v fun i => R.controlled_approx_upper_ray_join hQ hf hp (hy i) _ φ)
set_option linter.unusedVariables false in
theorem ray_span_shift_overlap_scale {integerShift : Type} (x x' : integerShift → PartitionPath N) (hx : ∀ a,
    Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = PartitionPath.topPath ∧ x' a = PartitionPath.topPath) (c : ℝ) (hc : 0 < c)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → integerShift) (ξ β : κ → ℝ),
      (∀ i, 0 < ξ i) → HasStandardBasisColumns v → f ⟨v, fun i => (x' (a i)).scale_transfer_props (ξ i), fun i => c * β i⟩ =
        c * f ⟨v, fun i => (x (a i)).scale_transfer_props (ξ i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → integerShift) (b : κ → ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.shiftOverlap (SubmoduleModel.Sub.span_bounded_elements_eq_top v fun i => R.upperRay (x' (a i)) (c * b i)) (c * φ) =
      c * R.T.shiftOverlap (SubmoduleModel.Sub.span_bounded_elements_eq_top v fun i => R.upperRay (x (a i)) (b i)) φ := by
  obtain ⟨a₀, h₀, h₀'⟩ := z
  refine tendsto_nhds_unique (R.tendsto_ray_span_shift_overlap hQ hf hp v (fun i => hx' (a i)) _ _)
    (((R.tendsto_ray_span_shift_overlap hQ hf hp v (fun i => hx (a i)) _ _).const_mul c).congr fun t => ?_)
  let y (x : integerShift → PartitionPath N) (p : integerShift × Set.Ioi (0 : ℝ)) : PartitionPath N := (x p.1).scale_transfer_props p.2
  let U (p : (integerShift × Set.Ioi (0 : ℝ)) × ℝ) := R.T.scale2 p.2 (R.U (y x p.1))
  let U' (p : (integerShift × Set.Ioi (0 : ℝ)) × ℝ) := R.T.scale2 (c * p.2) (R.U (y x' p.1))
  have hy : ∀ p, Q (y x p) := fun p => hQ.scale (hx _) p.2.2
  have hy' : ∀ p, Q (y x' p) := fun p => hQ.scale (hx' _) p.2.2
  let p₀ : integerShift × Set.Ioi (0 : ℝ) := (a₀, ⟨1, one_pos⟩)
  have z : y x p₀ = PartitionPath.topPath ∧ y x' p₀ = PartitionPath.topPath := by simp only [y, p₀,
      PartitionPath.scale_one, h₀, h₀', and_self]
  have ho := R.origin_mem_cone hQ
  obtain ⟨B, hB⟩ := BlockExpr.exists_eval_eq_pow.{0} (R := ℤ) (p₀, φ) ρ
  obtain ⟨E, hE⟩ := BlockExpr.exists_matrix_span_sup_expression.{0} v (fun i => (BlockExpr.gen (p₀, 0)).infComap 1
    (.gen ((a i, ⟨Real.exp t, Real.exp_pos t⟩), Real.exp t * b i))) B
  have key := (BlockExpr.volume_eval_scale R.T.toMeasuredLattice R.T.toMeasuredLattice U U' (fun p =>
      Closed2.shift_mem_lattice _ (R.U_mem_lattice (hy _)))
    (fun p => Closed2.shift_mem_lattice _ (R.U_mem_lattice (hy' _))) ⟨c, hc.le⟩
    (fun v α hWitness => R.volume_span_shift_scale hQ (y x) (y x') hy hy' ⟨p₀, z⟩ c
      (fun v a β hWitness => e v (fun i => (a i).1) (fun i => (a i).2) β (fun i => (a i).2.2) hWitness) hc v hWitness
      (fun i => (α i).1) fun i => (α i).2) E B).2
  simp only [hE, hB, BlockExpr.eval, MeasuredSystem.rel_sup_left, U, U', z.1, z.2, R.U_zero, mul_zero, Closed2.shift_zero ho,
    SubmoduleModel.Sub.comap_one, ← Closed2.shift_pow _ ho, mul_left_comm c] at key
  simp only [Closed2.shiftOverlap, truncatedScaledSub]
  rw [key, ENNReal.toReal_mul]
  rfl
end Realization

end AuxiliaryTheory
