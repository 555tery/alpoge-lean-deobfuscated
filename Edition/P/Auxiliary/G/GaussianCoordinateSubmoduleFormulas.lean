/- Reading edition
Defines a Gaussian tail probability and an exponential maximum integral, then identifies
relative dimensions of coordinate submodules and their intersections with Gaussian
probabilities.
-/

module

public import P.Auxiliary.D.DirectionalCutsAndFiniteApproximation
public import P.Auxiliary.P.PartitionPathsAndAdmissibleFunctionals
import P.Auxiliary.P.PreorderedMatrixFunctionalWitness
import P.Auxiliary.G.GaussianCoordinateFiltrationLaws

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
open ProbabilityTheory MeasureTheory
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def gaussianExpMax (σ β β' : ℝ) : ℝ := ∫ z, Real.exp (max (σ * z + β) β') ∂gaussianReal 0 1

def gaussianTail (σ b : ℝ) : ℝ := (gaussianReal 0 1).real {z | b ≤ σ * z}

namespace IsGaussianRank
variable {r : TaggedMatrixRank E E} (h : IsGaussianRank r) (ρ : RankRealization r)
include h

theorem coordinate_rel_eq_gaussian_tail (e : E) (b : ℝ) :
    ρ.M.rel (ρ.coordinateSubmodule e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = ENNReal.ofReal (gaussianTail ‖e‖ b) := by
  obtain ⟨W⟩ := CoordinateFiltrations.nonempty_unit_interval_model h ρ
  rw [← CoordinateFiltrations.ofReal_coordinate_tail h, ← CoordinateFiltrations.measure_real_Ici_eq_tail h W,
      CoordinateFiltrations.measure_eq_scaled_gaussian,
    map_measureReal_apply (by fun_prop) measurableSet_Ici]
  rfl

theorem inf_rel_eq_gaussian_quadrant (ξ η : E) {p q s : ℝ} (hp : p ^ 2 = ‖ξ‖ ^ 2) (hq : p * q = inner ℝ ξ η)
    (hs : q ^ 2 + s ^ 2 = ‖η‖ ^ 2) (a b : ℝ) :
    ρ.M.rel (ρ.coordinateSubmodule ξ a ⟨0, 0⟩ ⊓ ρ.coordinateSubmodule η b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) =
        ENNReal.ofReal (gaussianQuadrant p q s a b) := by
  obtain ⟨W⟩ := CoordinateFiltrations.nonempty_unit_interval_model h ρ
  have corner := Filtration2.jointMeasure_Ici_prod_Ici (CoordinateFiltrations.importedProjectiveLevelBound h W ξ)
      (CoordinateFiltrations.importedProjectiveLevelBound h W η) a b
  rw [CoordinateFiltrations.joint_measure_eq_gaussian_pair h W ξ η hp hq hs, CoordinateFiltrations.step_inf_eq_read_inf,
      CoordinateFiltrations.val_read_eq_rel W
      (le_inf (CoordinateFiltrations.base_le_coordinate ρ _ _ _) (CoordinateFiltrations.base_le_coordinate ρ _ _ _))
          (inf_le_left.trans (CoordinateFiltrations.coordinate_le_const_sup_base ρ _ _ _)),
    gaussianPair, map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)] at corner
  rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top (CoordinateFiltrations.rel_coordinate_submodule_ne_top h ρ ξ a 0)
    (ρ.M.rel_mono_left inf_le_left _)), ← corner]
  rfl

theorem pairEval_col (ξ : E) (β β' : ℝ) :
    r.onesRank (fun _ : Unit => ⟨0, 0⟩) (fun o : Bool => if o then ⟨ξ, β⟩ else ⟨0, β'⟩) = gaussianExpMax ‖ξ‖ β β' := by
  obtain ⟨ρ⟩ := r.nonempty_associated_structure
  obtain ⟨W⟩ := CoordinateFiltrations.nonempty_unit_interval_model h ρ
  have len := ρ.rel_high_low_eq_ofReal (fun o : Bool => if o then ⟨ξ, β⟩ else ⟨0, β'⟩) fun _ : Unit => ⟨0, 0⟩
  have high : ρ.high (fun o : Bool => if o then ⟨ξ, β⟩ else ⟨0, β'⟩) = ρ.U ⟨ξ, β⟩ ⊔ ρ.U ⟨0, β'⟩ := by
    simp [RankRealization.high]
  have low : ρ.low (fun _ : Unit => ⟨0, 0⟩) = ρ.K ⟨0, 0⟩ := by simp [RankRealization.low]
  rw [high, low, CoordinateFiltrations.rel_sup_eq_lintegral_exp_max h W, CoordinateFiltrations.measure_eq_scaled_gaussian,
      lintegral_map (by fun_prop) (by fun_prop)] at len
  rw [gaussianExpMax, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) (by fun_prop), len]
  exact (ENNReal.toReal_ofReal (NNReal.coe_nonneg _)).symm

theorem pairEval_row (ζ : E) (β β' : ℝ) :
    r.onesRank (fun o : Bool => if o then ⟨ζ, -β⟩ else ⟨0, -β'⟩) (fun _ : Unit => ⟨0, 0⟩) = gaussianExpMax ‖ζ‖ β β' := by
  rw [← h.reflect2.pairEval_col]
  refine congrArg NNReal.toReal (Eq.trans ?_ (r.dual_rank_apply _ _ _).symm)
  congr 1
  · funext o
    cases o <;> rfl
  · funext _
    simp [Tag.neg2]

end IsGaussianRank
end AuxiliaryTheory.PlanarValuation
