/- Reading edition
Obtains a target dimension theory and a submodule system morphism for each positive
tolerance under unit mass and projective filtration family hypotheses.
-/

module

public import P.PrimeCoordinates.S.SupportFiberLimitWeightedShift
import P.PrimeCoordinates.U.UltralimitsOfProjectivePerturbations

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace LocalModels Matrix
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

theorem IsProjectiveTripleExtension.exists_dimension_map_of_unit_mass (hM : M.mass2 = 1) {L : OnePoint K →
    TriBits M} (hL : IsProjectiveTripleExtension p L) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M' : FiniteRankModel.{0} K) (φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel)
      (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := M') (φ.app Unit A) = FiniteRankModel.size2 A) (L' : OnePoint K → TriBits M'),
      IsProjectiveTripleExtension p L' ∧ hasAtomlessProjectiveLaws p L' ∧ (∀ s, dist (L' (embed2 p s))
          (FiniteRankModel.mapFiltration φ hφ (L (embed2 p s))) ≤ ε) ∧
      ∀ y, cancelsOnTriple L y → cancelsOnTriple L' (FiniteRankModel.mapFiltration φ hφ y) := by
  have one_lt : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨i₀, hi⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ one_lt)
  have small : ∀ n, ProjectiveTripleExtensions.powerScale p i₀ 0 - ProjectiveTripleExtensions.powerScale p i₀ n ≤ (⟨ε,
      hε.le⟩ : ℝ≥0) := fun n => by
    have : ProjectiveTripleExtensions.powerScale p i₀ 0 < ε := by simpa [ProjectiveTripleExtensions.powerScale] using hi
    exact (sub_le_self _ (ProjectiveTripleExtensions.inversePowerScale_pos i₀ n).le).trans this.le
  obtain ⟨M', φ, hφ, L', indicator_midpoint_triple_extension, law_basis_singleton_zero, hJoin, hRepresentative⟩ :=
      ProjectiveTripleExtensions.exists_dimension_preserving_extension (𝒰 := hyperfilter ℕ)
    (fun n => (ProjectiveTripleExtensions.exists_iterated_perturbation hM hL i₀ n).some) small (fun n =>
        ⟨_, mul_pos two_pos (ProjectiveTripleExtensions.inversePowerScale_pos i₀ n),
      Nat.hyperfilter_le_atTop <| (eventually_ge_atTop n).mono fun _ =>
        ProjectiveTripleExtensions.iteratedLaw_interval_bound_of_le (fun j =>
            (ProjectiveTripleExtensions.inversePowerScale_pos i₀ j).le)
            (ProjectiveTripleExtensions.twice_inversePowerScale_succ_le i₀)⟩) hM
  exact ⟨M', φ, hφ, L', indicator_midpoint_triple_extension, law_basis_singleton_zero, fun s => hJoin _, hRepresentative⟩
end AuxiliaryTheory.PrimeCoordinates
