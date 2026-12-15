/- Reading edition
Constructs a common compatible family preserving both joint box laws under partial
replacement and proves a uniform sublinear distance bound for block weights.
-/

module

public import P.Auxiliary.S.SingleLevelElementsAndShearBounds
public import P.Auxiliary.C.CongruenceDistanceBoundsForSmallFamilies
import P.Auxiliary.R.ResidueReplacementAndJointBoxLaws
import P.Auxiliary.B.BlockDistanceByCoordinateReplacement

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

namespace GrowthScale
variable {R : GrowthScale} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem exists_common_compatible_family {Z Z₂ : σ → IntegerProcess} {z} (h : R.JointBoxLaw Z z) (h₂ : R.JointBoxLaw Z₂ z) (Q : σ → ℕ → ℕ)
    (hQ : ∀ α, ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q α i ∧ R.J i * Q α i ≤ Real.exp (z α i))
    (hc : ∀ α, R.CompatibleOrder (Q α) (Z α) (Z₂ α)) :
    ∃ Z₃ : σ → IntegerProcess, (∀ α, R.CompatibleOrder (Q α) (Z α) (Z₃ α) ∧ R.CompatibleOrder (Q α) (Z₂ α) (Z₃ α)) ∧
      ∀ s : Finset σ, R.JointBoxLaw (s.piecewise Z₃ Z) z ∧ R.JointBoxLaw (s.piecewise Z₃ Z₂) z := by
  obtain ⟨C, -, auxiliaryOffset, hDataZ, hZNondeg3⟩ := RenamingInvariance.exists_compatible_family_on_finset h h₂ Q hQ hc Finset.univ
  exact ⟨C, fun α => ⟨auxiliaryOffset α, RenamingInvariance.trans3 (RenamingInvariance.symm5 (hc α)) (auxiliaryOffset α)⟩,
    fun s => ⟨hDataZ s s.subset_univ, hZNondeg3 s s.subset_univ⟩⟩

end GrowthScale

namespace HeightModel
variable {R : GrowthScale} (W : HeightModel R)

theorem eventually_block_dist_le_epsilon_mul {σ : Type} [Fintype σ] (T : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ r : ℕ in atTop,
    ∀ (o : σ → Fin R.n) (k : σ → ℕ) {𝔖} {P : ℕ → ℕ} {z : σ → ℕ → ℝ} {Z Z₂ : σ → IntegerProcess}, (∀ α, (k α : ℝ) ≤ r * T) →
      (∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.joinShiftedUnit i) → W.Good 𝔖 P → (∀ α, TowerConstants2 R 𝔖 (z α)) → R.JointBoxLaw Z z →
      R.JointBoxLaw Z₂ z → (∀ α, R.CompatibleOrder (fun i => P i ^ k α) (Z α) (Z₂ α)) →
      dist (W.ν (.fin P) (W.K Z (blockLevelWeights o fun α => k α))) (W.ν (.fin P) (W.K Z₂ (blockLevelWeights o fun α => k α))) ≤
        ε * r := by
  classical
  have hη : 0 < ε / (2 * Fintype.card σ + 1) := by positivity
  filter_upwards [RenamingInvariance.eventually_exists_delta_sq_bounds (32 * R.n * T * W.topGram) (64 * R.n ^ 2 * W.topGram)
    (Real.sqrt_nonneg (Fintype.card σ * (T ^ 2 * W.topGram))) hη] with r ⟨δ, hDeltaNonneg, hδ, he⟩ o k 𝔖 P z Z Z₂ hk hP hg hz h h₂ hc
  obtain ⟨C, auxiliaryOffset, hC⟩ := GrowthScale.exists_common_compatible_family h h₂ _ (fun α => AuxiliarySummandComparison.eventually_prime_pow_exp_bounds hP (h.2.1 α) (k α)) hc
  have hDeltaPos : (32 * R.n * (r * T) + 64 * R.n ^ 2) * W.topGram ≤ δ ^ 2 := hδ.trans_eq' (by ring)
  have scale : √(Fintype.card σ * ((r * T) ^ 2 * W.topGram)) = √(Fintype.card σ * (T ^ 2 * W.topGram)) * r := by
    rw [← Real.sqrt_sq (r.cast_nonneg (α := ℝ)), ← Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq r.cast_nonneg]
    congr 1
    ring
  rw [← scale] at he
  have left := RenamingInvariance.dist_block_le_card_mul_error W hP hg hz o k (fun s => (hC s).1) (fun α => (auxiliaryOffset α).1) hk hDeltaNonneg hDeltaPos (by positivity) he
  have right := RenamingInvariance.dist_block_le_card_mul_error W hP hg hz o k (fun s => (hC s).2) (fun α => (auxiliaryOffset α).2) hk hDeltaNonneg hDeltaPos (by positivity) he
  refine (dist_triangle_right _ _ _).trans ((add_le_add left right).trans ?_)
  calc _ = 2 * Fintype.card σ * (ε / (2 * Fintype.card σ + 1)) * r := by ring
    _ ≤ (2 * Fintype.card σ + 1) * (ε / (2 * Fintype.card σ + 1)) * r := by gcongr; linarith
    _ = ε * r := by field_simp

end HeightModel
end AuxiliaryTheory.EffectiveMixedShimuraModelForm
