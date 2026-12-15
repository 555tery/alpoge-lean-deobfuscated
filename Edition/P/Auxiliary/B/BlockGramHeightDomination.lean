/- Reading edition
Constructs local point data with arbitrarily small bound and uses the resulting
approximation to dominate the block Gram pairing by the height functional.
-/

module

public import P.Auxiliary.C.CompatibleFamilyAsymptoticStability
public import P.Auxiliary.H.HeightLowerBoundsAndFlatness
import P.Auxiliary.U.UniformResidueCoordinateStabilizers
import P.Auxiliary.R.RoundedBlockWeightsAndLocalBounds

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

namespace HeightEstimateModel
variable {R : GrowthScale} {a b c : ℕ → ℕ} (W : HeightEstimateModel R a b c) {σ : Type} [Fintype σ]

theorem exists_local_data_gram_lower_bound {Z : σ → IntegerProcess} {z} (h : R.JointBoxLaw Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.budget (z α))
    {ε : ℝ} (hε : 0 < ε) : ∃ τ : W.toHeightModel.LocalPointData, τ.bound ≤ ε ∧
      ∀ x, pairing2 x (W.K Z (blockLevelWeights o t)) - ε * norm2 x ≤ τ.auxiliary_structure_of_components x := by
  set M := norm2 (W.K Z (blockLevelWeights o t))
  have hM : 0 ≤ M := dist_nonneg
  obtain ⟨v, hWitness, hv₁, hv₂⟩ := CoprimeBlockApproximation.exists_pos_mul_and_rpow_le M (5 * (M + 2 * (ε / 4))) (half_pos hε)
  obtain ⟨τ, count, hIdealAux, auxiliary_structure_of_components⟩ := CoprimeBlockApproximation.exists_local_data_approx_blocks W h o ht (e := ε / 4) (by positivity) hWitness
  refine ⟨τ, ?_, fun x => le_trans ?_ (auxiliary_structure_of_components x)⟩
  · calc τ.bound = 5 * (M + 2 * (ε / 4)) * ((τ.m : ℝ) ^ (3 / 4 : ℝ) * v) := by
          rw [HeightModel.LocalPointData.bound, hIdealAux]
          ring
      _ ≤ 5 * (M + 2 * (ε / 4)) * v ^ (1 / 4 : ℝ) := by
          gcongr 5 * _ * ?_
          exact CoprimeBlockApproximation.rpow_three_quarters_mul_le τ.m.cast_nonneg hWitness count
      _ ≤ ε := by linarith
  · gcongr
    linarith

theorem block_gram_le_height {Z : σ → IntegerProcess} {z} (h : R.JointBoxLaw Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.budget (z α))
    (x : W.X) : pairing2 x (W.K Z (blockLevelWeights o t)) ≤ W.D x := by
  have hx : 0 ≤ norm2 x := dist_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨τ, bound, auxiliary_structure_of_components⟩ := W.exists_local_data_gram_lower_bound h o ht (ε := δ / (2 * norm2 x + 1)) (by positivity)
  have small : δ / (2 * norm2 x + 1) * (2 * norm2 x) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    gcongr
    linarith
  linarith [W.bound3 τ x, auxiliary_structure_of_components x, mul_le_mul_of_nonneg_right bound hx]

end HeightEstimateModel
end AuxiliaryTheory.EffectiveMixedShimuraModelForm
