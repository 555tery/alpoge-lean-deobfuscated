/- Reading edition
Relates centered Gaussian laws to the squared filtration norm and proves Gaussianity of
finite weighted support sums for nondegenerate inputs when p ≥ 3.
-/

module
public import P.CoordinateModels.Z.ZetaEmbeddingsOfLevelLattices
public import P.PrimeCoordinates.G.GaussianMomentsOfWeightedSupportSums
import P.CoordinateModels.S.SteinIdentityForWeightedSupportSums

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open PrimeCoordinates MetricCone
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense]

private theorem matchedGenerated_of_gaussian {L : Type} [CompleteValuedLattice L] {y : Filtration2 L} {c :
    ℝ≥0} (h : y.extendedGroupLaw = gaussianReal 0 c) :
    MatchedGenerated y := by
  have var : ∫ a, a ^ 2 ∂gaussianReal 0 c = c := by
    simpa [variance_eq_integral measurable_id.aemeasurable] using variance_id_gaussianReal (μ := 0) (v := c)
  rw [MatchedGenerated, Filtration2.norm_sq_eq_integral_sq, h, var, Real.toNNReal_coe]

theorem matchedGenerated_weightedSupportSum (D : WeightedSupportSystem W) (hp : 3 ≤ p) {σ : Type} [Fintype σ]
    [DecidableEq σ] {E : σ → SampleDomain → ZMod p}
    (hE : Uniform2 fun ω α => E α ω) (γ : σ → ℝ → ℝ≥0) (hγ : ∀ α, isAdmissibleWeight p (γ α)) :
    MatchedGenerated (coneSum Finset.univ fun α => D.fibre_interp_indicator_eq_box_add (γ α) (E α)) := by
  have hProb : IsProbabilityMeasure (D.weightedSupportSum γ E).extendedGroupLaw :=
    ⟨(ENNReal.toReal_eq_one_iff _).1 ((Filtration2.distribution_univ _).trans W.mass)⟩
  exact matchedGenerated_of_gaussian (y := D.weightedSupportSum γ E) (eq_gaussian_of_stein_identity
    (c := ⟨∑ α, norm2 (D.fibre_interp_indicator_eq_box_add (γ α) (E α)) ^ 2, Finset.sum_nonneg fun _ _ => sq_nonneg _⟩)
    ((Filtration2.memLp_two_id2 _).integrable one_le_two) fun _ _ _ h => weightedSupportSum_stein_identity D hγ hE hp h)

end AuxiliaryTheory.CoordinateModels
