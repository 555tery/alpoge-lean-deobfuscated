/- Reading edition
Shows partition entropy and quantile inner products are nonnegative, an adapted path is
comparable with itself, and its image under a suitable Gaussian intersection map has zero
first moment.
-/

module

public import P.Auxiliary.G.GaussianFiltrationModelAxioms
import P.Auxiliary.F.FiltrationJointMeasureMarginals

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.FunctionalUltralimits
universe u

variable {N : Type} [SizedIndex N] [DecidableEq N] {I : Finset N} {x : PartitionPath N}

private theorem partition_entropy_nonneg (I : Finset N) (Y : CoordIndex N) : 0 ≤ partitionEntropy I Y :=
  Finset.expect_nonneg fun _ _ => neg_nonneg.2 (Real.log_nonpos (by positivity) (by exact_mod_cast Finset.dens_le_one))

private theorem quantile_inner_self_nonneg (I : Finset N) (x : PartitionPath N) : 0 ≤ PartitionPath.quantileInner I x x :=
  intervalIntegral.integral_nonneg (partition_entropy_nonneg _ _) fun _ _ => mul_self_nonneg _

omit [DecidableEq N] in
private theorem comparable_self_of_adapted (h : x.Adapted2 I) : PartitionPath.Comparable3 I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun e => sup_le_sup_right (h.mono e) _) fun e => sup_le_sup_right (h.mono e) _⟩

theorem firstMoment_eq_zero_of_adapted {K : Type} [Field K] {M : FiniteRankModel.{u} K} {Q : PartitionPath N →
    Prop} {F : PartitionPath N → M.F}
    (h : GaussianStepIntersections Q F) (hx : Q x) (hI : x.Adapted2 I) : (F x).mean2 = 0 := by
  set p := √(PartitionPath.quantileInner I x x)
  have sq : p ^ 2 = PartitionPath.quantileInner I x x := Real.sq_sqrt (quantile_inner_self_nonneg I x)
  have law : (F x).extendedGroupLaw = (gaussianReal 0 1).map fun z => p * z := Filtration2.extendedGroupLaw_eq_of_tail _ fun a => by
    have corner := h I x x hx hx (comparable_self_of_adapted hI) p p 0 sq (by rw [← sq, pow_two]) (by simp [sq]) a a
    have hSetEq : {z : ℝ × ℝ | a ≤ p * z.1 ∧ a ≤ p * z.1 + 0 * z.2} = {z | a ≤ p * z} ×ˢ Set.univ := by
      ext
      simp
    rw [inf_idem, gaussianQuadrant, hSetEq, measureReal_prod_prod, probReal_univ, mul_one] at corner
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, FiniteRankModel.val_eq_dim, corner]
    rfl
  rw [Filtration2.mean2, law, integral_map (by fun_prop) (by fun_prop), integral_const_mul, integral_id_gaussianReal, mul_zero]

end AuxiliaryTheory.PlanarValuation.FunctionalUltralimits
