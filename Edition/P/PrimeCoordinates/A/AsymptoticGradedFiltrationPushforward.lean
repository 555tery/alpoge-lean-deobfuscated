/- Reading edition
Establishes truncation distance identities and support filtration invariance, then bounds
the eventual distance between later graded filtrations and pushforwards of earlier ones.
-/

module

public import P.PrimeCoordinates.A.AsymptoticSplittingOfGeneratedFamilies
public import P.Auxiliary.F.FiltrationMomentsAndIndicators

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiltrationSplitting
open MetricCone LocalModels
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem dist_truncate_eq_of_same_law {L L' : Type*} [CompleteValuedLattice L] [CompleteValuedLattice L'] {x :
    Filtration2 L} {y : Filtration2 L'} (h : x.extendedGroupLaw = y.extendedGroupLaw) (A : ℝ≥0) :
    dist x (x.truncate2 A) = dist y (y.truncate2 A) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, Filtration2.dist_truncate_sq, Filtration2.dist_truncate_sq, h]

theorem chart_support_step_map_le (T : Finset (OnePoint K)) (z : OnePoint K → M.F) (R : ℕ) (u : M.toSubmoduleModel.endomorphismAlgebra)
    (hu : ∀ v ∈ T, ∀ a, ((z v).step a).mapEnd u ≤ (z v).step a) (a : ℝ) (q : ℕ) :
    (((chartSupportData T z R).supportFiltration.step a).b q).mapEnd u ≤ ((chartSupportData T z R).supportFiltration.step a).b q := by
  refine (endo_preserves_sections_and_fibers _ u fun v b => ?_).2.1 _ q
  simp only [chartSupportData, normalizeTrunc, Filtration2.step_discretize, Filtration2.step_truncate]
  split_ifs
  · exact le_top
  · exact hu _ (T.equivFin.symm v).2 _
  · exact invariant_iff_map_le.1 fun _ hx =>
      SubmoduleModel.Sub.mem_bot2.2 (funext fun i => by rw [SubmoduleModel.Sub.mem_bot2.1 hx]; exact map_zero _)
theorem scaled_support_step_map_le (T : Finset (OnePoint K)) (z : OnePoint K → M.F) (f : ℕ) (u : M.toSubmoduleModel.endomorphismAlgebra)
    (hu : ∀ v ∈ T, ∀ a, ((z v).step a).mapEnd u ≤ (z v).step a) (a : ℝ) (q : ℕ) :
    (((scaledSupportData (FrobeniusData.iterateFrobenius2 K p) T z f).supportFiltration.step a).b q).mapEnd u ≤
        ((scaledSupportData (FrobeniusData.iterateFrobenius2 K p) T z f).supportFiltration.step a).b q := by
  refine chart_support_step_map_le _ _ _ u (fun v hVMemImage b => ?_) a q
  simp only [Finset.mem_image] at hVMemImage
  obtain ⟨w, hw, rfl⟩ := hVMemImage
  rw [FrobeniusData.up_down2, Filtration2.smul_step_of_ne_zero ((FrobeniusData.iterateFrobenius2 K p).qpow_pos f).ne']
  exact hu w hw _

theorem eventually_dist_graded_pushforward_le (hM : M.mass2 = 1) {α α' : M.F} (h : Filtration2.IsOpposite α α')
    (ϱ f : ℕ) (b : SaturatedFiltration M) {t : ℝ≥0} (ht : t ≠ 0)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ (e c : LocalModels.CellDecomposition M) (τ : ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) →
      (∀ u : M.toSubmoduleModel.endomorphismAlgebra, (∀ S, Filtration2.IsCellSplit e.z e.z' S → S.mapEnd u ≤ S) →
        ∀ a q, ((b.step a).b q).mapEnd u ≤ (b.step a).b q) →
      Filtration2.CancelsOnSteps e.z e.z' α → Filtration2.CancelsOnSteps e.z e.z' α' → GluedAlongPieces e c (fun m =>
          primePowerCell p h j (τ m) ϱ) → ∀ᶠ j' in atTop,
        dist (ProjectiveFiltration.gradedJetSpace (t • b.generatedFiltration (FrobeniusData.iterateFrobenius2 K p) f) j'
            (0 : K) (primePowerCell p h j' 0 ϱ))
          ((primePowerCell p h j' 0 ϱ).pushforward2.toFiltration3 (ProjectiveFiltration.gradedJetSpace (t •
              b.generatedFiltration (FrobeniusData.iterateFrobenius2 K p) f) j (0 : K) c)) ≤ ε := by
  obtain ⟨A, hA⟩ := ((Filtration2.tendsto_dist_truncate (t • b.generatedFiltration
      (FrobeniusData.iterateFrobenius2 K p) f)).eventually_le_const
    (show 0 < ε / 4 by positivity)).exists
  have hη : 0 < ε / (4 * (A + 1)) := by positivity
  have := b.fin.to_subtype
  have all := eventually_all.2 fun X : Set.range b.step =>
    eventually_dist_generated_split_le (p := p) h ϱ f (X := X) (X.2.elim fun a ha => ha ▸ b.deg a) (pow_pos hη 2)
  filter_upwards [all] with j hj e c τ hτ hb h₁ h₂ hc
  have all' := eventually_all.2 fun X : Set.range b.step =>
    hj X e c τ hτ (fun u hu => X.2.elim fun a ha => ha ▸ hb u hu a) h₁ h₂ hc
  filter_upwards [all'] with j' hj'
  refine (dist_le_trunc_errors_of_step_dist hM (η := (ε / (4 * (A + 1))) ^ 2) (fun a => ?_) A).trans ?_
  · have step : (t • b.generatedFiltration (FrobeniusData.iterateFrobenius2 K p) f).step a =
      ApproximableFamily.gen _ f (b.step (a / t)) (b.deg _) := Filtration2.smul_step_of_ne_zero ht _ a
    have := hj' ⟨_, a / t, rfl⟩
    rw [← step] at this
    exact this
  · rw [dist_truncate_eq_of_same_law (ProjectiveFiltration.distribution_gradedJetSpace ..),
      dist_truncate_eq_of_same_law (x := FiniteRankModel.DimensionPreservingMap.toFiltration3 ..)
          ((Filtration2.distribution_map ..).trans (ProjectiveFiltration.distribution_gradedJetSpace ..)),
      Real.sqrt_sq hη.le]
    have : 2 * (A : ℝ) * (ε / (4 * (A + 1))) ≤ ε / 2 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]; nlinarith
    simp only [NNReal.coe_natCast]
    linarith
end AuxiliaryTheory.PrimeCoordinates.FiltrationSplitting
