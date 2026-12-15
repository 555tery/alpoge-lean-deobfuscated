/- Reading edition
Expresses shifted relative values for comparable partition paths through Gaussian hinge
integrals and derives interpolation and order relations between positively rescaled
representatives.
-/

module

public import P.Auxiliary.M.MeasuredRealizationOfSchemeBounds
import P.Auxiliary.G.GaussianHingeAndTailIntegrals
import P.Auxiliary.C.ClosedSystemsAndControlledLimits

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open CompleteCATZeroSpace

variable {N : Type} [SizedIndex N] [DecidableEq N] {Q : PartitionPath N → Prop} {f : Functional N}

theorem Closed2.shift_overlap_eq_rel_shift (T : Closed2) (F G : T.X) (r : ℝ) :
    ImportedChain.shiftOverlap F G r = (T.rel F.pt.1 (T.scale2 (-r) G.pt.1)).toReal := by
  rw [Closed2.rel_toReal F.pt.2 (Closed2.shift_mem_lattice _ G.pt.2), ImportedChain.shiftOverlap,
      ValuedLattice.rel_eq_val_sup_sub, T.tensorPowEqShift, neg_neg]
  rfl

namespace Realization
variable (R : Realization Q f) (hQ : ChainClosure Q) (hf : BoxEstimates Q f) (hp : SatisfiesHingeLaw Q f) {x x' :
    PartitionPath N} {I : Finset N}
include hf hp

theorem rel_shift_eq_gaussian_hinge (hx : Q x) (hx' : Q x') (h : PartitionPath.Comparable3 I x x') (ϑ : ℝ) :
    (R.T.rel (R.U x) (R.T.scale2 (-ϑ) (R.U x'))).toReal = gaussianHinge (PartitionPath.quantileDist I x x') ϑ := by
  rw [R.rel_U_level hx hx' hf]
  exact sub_eq_iff_eq_add'.2 (hp I x x' ϑ hx hx' h)

private theorem dist_eq_comparable (hx : Q x) (hx' : Q x') (h : PartitionPath.Comparable3 I x x') {n n' : R.T.X} (e : n.pt.1 = R.U x)
    (e' : n'.pt.1 = R.U x') :
    dist n n' = PartitionPath.quantileDist I x x' * √(4 * ∫ r in Set.Ioi (0 : ℝ), gaussianHinge 1 r) := by
  have comm : PartitionPath.quantileDist I x' x = PartitionPath.quantileDist I x x' := by simp only
      [PartitionPath.quantileDist, sub_sq_comm]
  have hd : 0 ≤ PartitionPath.quantileDist I x x' := Real.sqrt_nonneg _
  simp only [ImportedChain.dist_eq_sqrt_shiftOverlap, Closed2.shift_overlap_eq_rel_shift, e, e',
      R.rel_shift_eq_gaussian_hinge hf hp hx hx' h, R.rel_shift_eq_gaussian_hinge hf hp hx' hx h.symm,
    comm, ← two_mul, integral_const_mul, integral_gaussianHinge_scale hd]
  rw [← Real.sqrt_sq hd, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd]
  congr 1
  ring

include hQ
theorem rel_shift_origin_eq_gaussian_hinge (hx : Q x) (c φ : ℝ) :
    (R.T.rel (R.T.scale2 c (R.U x)) (R.T.scale2 φ R.T.o)).toReal = gaussianHinge x.norm (c - φ) := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have ho := R.mem _ hQ.zero
  rw [← hI.dist_zero_eq_norm, ← R.rel_shift_eq_gaussian_hinge hf hp hx hQ.zero hI.compatible_zero2,
    ← Closed2.rel_tensor_self c (R.mem x hx) (R.T.tensorPow_mem _ _ ho), ← Closed2.shift_add5 _ _ ho, R.U_zero, neg_sub, add_sub_cancel]

private theorem scaled_point_eq_geodesic (hx : Q x) {ξ compositeMap : ℝ} (h₀ : 0 < compositeMap) (le : compositeMap ≤ ξ) {n n' : R.T.X}
    (e : n.pt.1 = R.U (x.scale_transfer_props ξ)) (e' : n'.pt.1 = R.U (x.scale_transfer_props compositeMap)) : n' =
        interp ImportedChain.o n (compositeMap / ξ) := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have hξ := h₀.trans_le le
  have hPointEqUZero : (ImportedChain.o : R.T.X).pt.1 = R.U PartitionPath.topPath := (SubmoduleModel.Sub.pow_unit _).trans R.U_zero.symm
  have base : ∀ {η : ℝ} (_ : 0 < η) {m : R.T.X} (_ : m.pt.1 = R.U (x.scale_transfer_props η)),
      dist ImportedChain.o m = η * x.norm * √(4 * ∫ r in Set.Ioi (0 : ℝ), gaussianHinge 1 r) := fun hη _ em => by
    rw [dist_comm, R.dist_eq_comparable hf hp (hQ.scale hx hη) hQ.zero (hI.scale_transfer_props hη).compatible_zero2 em hPointEqUZero,
      (hI.scale_transfer_props hη).dist_zero_eq_norm, (hQ.plus hx).norm_scale hη]
  refine eq_geodesic_of_dist_le ⟨by positivity, (div_le_one hξ).2 le⟩ (le_of_eq ?_) (le_of_eq ?_)
  · rw [base h₀ e', base hξ e]
    field_simp
  · rw [R.dist_eq_comparable hf hp (hQ.scale hx h₀) (hQ.scale hx hξ) (hI.compatible_scales h₀ hξ) e' e, hI.dist_scale_scale2 h₀ hξ,
      base hξ e, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 le)]
    field_simp

theorem inf_shift_scaled_le_shift_scaled (hx : Q x) {ξ compositeMap : ℝ} (h₀ : 0 < compositeMap) (le : compositeMap ≤ ξ) (β : ℝ) :
    R.T.o ⊓ R.T.scale2 (ξ * β) (R.U (x.scale_transfer_props ξ)) ≤ R.T.scale2 (compositeMap * β)
        (R.U (x.scale_transfer_props compositeMap)) := by
  have hξ := h₀.trans_le le
  have pt := fun {η} (hη : 0 < η) => R.exists_point_of_gaussian_bound hQ hf (fun I x x' ϑ a b c =>
      (hp I x x' ϑ a b c).le) (hQ.scale hx hη)
  obtain ⟨n, e, -⟩ := pt hξ
  obtain ⟨n', e', -⟩ := pt h₀
  have term := (ImportedChain.isLUB_geodesic_pt ImportedChain.o n (τ := compositeMap / ξ) ⟨by positivity,
      (div_le_one hξ).2 le⟩).1 ⟨ξ * β, rfl⟩
  rw [← R.scaled_point_eq_geodesic hQ hf hp hx h₀ le e e'] at term
  have hShiftMono := (ShiftValuedLattice.shift (-(compositeMap * β))).monotone term
  rw [OrderIso.map_inf, ← ShiftValuedLattice.shift_add, ← ShiftValuedLattice.shift_add,
    show -(compositeMap * β) + compositeMap / ξ * (ξ * β) = 0 by field_simp; ring,
    show -(compositeMap * β) + -(1 - compositeMap / ξ) * (ξ * β) = -(ξ * β) by field_simp; ring,
        ShiftValuedLattice.shift_zero2] at hShiftMono
  rw [← e, ← e', R.T.tensorPowEqShift, R.T.tensorPowEqShift, ← SubmoduleModel.Sub.pow_unit R.T.o]
  exact hShiftMono

theorem shift_overlap_inf_eq_hinge_sub (hx : Q x) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.shiftOverlap (R.T.o ⊓ R.T.scale2 c (R.U x)) φ = gaussianHinge x.norm (c - φ) - gaussianHinge x.norm c := by
  have e := Closed2.shiftOverlap_inf_pow_eq_rel_sub (R.T.tensorPow_mem c _ (R.mem x hx)) hφ
  have e₀ := R.rel_shift_origin_eq_gaussian_hinge hQ hf hp hx c 0
  rw [Closed2.shift_zero (R.U_zero ▸ R.mem _ hQ.zero), sub_zero] at e₀
  rwa [SubmoduleModel.Sub.pow_unit, R.rel_shift_origin_eq_gaussian_hinge hQ hf hp hx, e₀] at e
end Realization

end AuxiliaryTheory
