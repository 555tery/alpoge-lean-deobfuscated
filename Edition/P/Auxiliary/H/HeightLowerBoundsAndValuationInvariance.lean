/- Reading edition
Derives a lower bound on heights of points from weighted masses and distance to a
combination. Uses it to show valuations are unchanged when one coordinate family is
replaced by a related update.
-/

module

public import P.Auxiliary.H.HeightLowerBoundsAndFlatness
public import P.Auxiliary.P.PairSplittingOfIndexTypes

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.PairSplit

open HeightModel

variable {R : GrowthScale} {a b c : ℕ → ℕ} (W : HeightEstimateModel R a b c)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z F : σ → IntegerProcess} {z f : σ → ℕ → ℝ} {α γ : σ}

omit [DecidableEq σ] in
theorem normFromZero_K_eq (hDataZ : StructuralData R Z) (hF : StructuralData R F) (w : σ × Fin R.n →
    ℝ≥0) : norm2 (W.K F w) = norm2 (W.K Z w) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, GramCone.norm_sq_eq_weighted_step_sum, GramCone.norm_sq_eq_weighted_step_sum,
      W.toHeightModel.gram_combination_eq_sum hDataZ, W.toHeightModel.gram_combination_eq_sum hF]

omit [DecidableEq σ] in
theorem height_lower_bound_of_comb (hn : 0 < R.n) (hF : ∀ δ, R.BoxLaw (F δ) (f δ)) (hi : R.UniformPrimePowerResidues F) {t : σ → ℝ}
    (ht : ∀ δ, 0 ≤ t δ ∧ t δ ≤ R.budget (f δ)) (hu : R.UniformResiduesBelowDepth F t) (w : σ × Fin R.n → ℝ≥0) (x : W.X) :
    ∑ δ, t δ * mass2 R.n W.κ (fun j => w (δ, j)) - (∑ δ, t δ) * √W.toHeightModel.topGram * dist x (W.K F w) ≤ W.D x := by
  have weightedColumnBlocks : StructuralData R F := ⟨fun δ => ⟨_, hF δ⟩, hi⟩
  refine le_trans ?_ (W.sum_weighted_inner_le_height hn hF ht hu x)
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun δ _ => ?_
  have distBound2 := GramCone.gram_sub_le_norm_mul_dist (W.toHeightModel.ζ 1 (F δ)) (W.K F w) x
  rw [W.toHeightModel.norm_zeta (hF δ), NNReal.coe_one, one_mul, GramCone.inner_comm,
      W.toHeightModel.gram_combination_zeta_eq_mass weightedColumnBlocks,
    GramCone.inner_comm, dist_comm] at distBound2
  rw [mul_assoc, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith) (ht δ).1

theorem cycleContraction {𝔭 : Place2} (h : 𝔭.withinBounds R) (hd : 0 < 𝔭.depth R) (hDataZ : R.JointBoxLaw Z z) (hNonzero : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) {w : σ × Fin R.n → ℝ≥0}
    (hw : InterlacingTails (fun j => w (α, j)) fun j => w (γ, j)) (hL : ∃ levelProfile, R.BoxLaw (𝔭.tripleForm (Z α) (Z γ)) levelProfile)
    {s : W.X} (hs : W.K (Function.update Z α (𝔭.tripleForm (Z α) (Z γ))) w = s) (hn : norm2 s = norm2 (W.K Z w))
    {C : ℝ} (hC : 0 ≤ C) (low : ∀ x, W.D (W.K Z w) + 𝔭.depth R *
      (mass2 R.n W.κ (fun j => w (α, j)) - mass2 R.n W.κ fun j => w (γ, j)) - C * dist x s ≤ W.D x) :
    W.ν 𝔭 s = W.ν 𝔭 (W.K Z w) := by
  refine W.toHeightModel.proj_eq_of_pairing_ge h hn (le_of_mul_le_mul_left (le_of_forall_pos_le_add fun η hη => ?_) hd)
  set N := norm2 (W.K Z w) with hN
  have hNNonneg : 0 ≤ N := dist_nonneg
  have hM : 0 < 1 + C + 𝔭.depth R * N := by positivity
  obtain ⟨x, hApproxBound, hFactorProperty⟩ := W.busemannSlope_lower_bound Z z α γ w 𝔭 hNonzero hDataZ hz h hw hL (η /
      (1 + C + 𝔭.depth R * N)) (by positivity)
  set ε := η / (1 + C + 𝔭.depth R * N) with hε
  have hEtaEq : η = ε * (1 + C + 𝔭.depth R * N) := (div_mul_cancel₀ η hM.ne').symm
  rw [hs] at hApproxBound
  have distBound2 := W.toHeightModel.pairing_sub_le_dist_mul h x s (W.ν 𝔭 (W.K Z w))
  rw [W.busemann 𝔭 _ h, ← hN] at distBound2
  have hScaledBound := mul_le_mul_of_nonneg_left (distBound2.trans (mul_le_mul_of_nonneg_right hApproxBound hNNonneg)) hd.le
  linarith [low x, mul_le_mul_of_nonneg_left hApproxBound hC]

theorem valuation_update_eq (hn : 0 < R.n) {𝔭 : Place2} (h : 𝔭.withinBounds R) (hd : 0 < 𝔭.depth R) (hDataZ : R.JointBoxLaw Z z)
    (hNonzero : α ≠ γ) (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i)
    (hAtomCount2 : R.budget (z α) = R.budget (z γ)) (hdt : 𝔭.depth R ≤ R.budget (z γ)) {w : σ × Fin R.n → ℝ≥0}
    (hw : InterlacingTails (fun j => w (α, j)) fun j => w (γ, j)) {levelProfile : ℕ →
        ℝ} (hL : R.BoxLaw (𝔭.tripleForm (Z α) (Z γ)) levelProfile)
    (hUpdateBound : R.budget levelProfile = R.budget (z γ) + 𝔭.depth R) {Y : IntegerProcess} {y : ℕ →
        ℝ} (hY : R.BoxLaw Y y) (hy : R.budget y = R.budget (z γ))
    (hF : F = Function.update (Function.update Z γ Y) α (𝔭.tripleForm (Z α) (Z γ))) (hi : R.UniformPrimePowerResidues F)
    (hu : R.UniformResiduesBelowDepth F (Function.update (Function.update (fun δ => R.budget (z δ)) γ (R.budget (z γ) - 𝔭.depth R)) α
      (R.budget (z γ) + 𝔭.depth R)))
    (hK : W.K (Function.update Z α (𝔭.tripleForm (Z α) (Z γ))) w = W.K F w) :
    W.ν 𝔭 (W.K (Function.update Z α (𝔭.tripleForm (Z α) (Z γ))) w) = W.ν 𝔭 (W.K Z w) := by
  set t := Function.update (Function.update (fun δ => R.budget (z δ)) γ (R.budget (z γ) - 𝔭.depth R)) α
    (R.budget (z γ) + 𝔭.depth R) with ht
  let f := Function.update (Function.update z γ y) α levelProfile
  have data : ∀ δ, R.BoxLaw (F δ) (f δ) ∧ 0 ≤ t δ ∧ t δ ≤ R.budget (f δ) := fun δ => by
    by_cases h₁ : δ = α
    · simp only [hF, ht, f, h₁, Function.update_self]
      exact ⟨hL, by linarith, hUpdateBound.ge⟩
    · by_cases h₂ : δ = γ
      · simp only [hF, ht, f, h₂, Function.update_of_ne hNonzero.symm, Function.update_self]
        exact ⟨hY, by linarith, by linarith⟩
      · simp only [hF, ht, f, Function.update_of_ne h₁, Function.update_of_ne h₂]
        exact ⟨hDataZ.coordinate2 δ, (hDataZ.2.1 δ).budget_mem_Ico.1, le_rfl⟩
  have weightedColumnBlocks : StructuralData R F := ⟨fun δ => ⟨_, (data δ).1⟩, hi⟩
  have hC : 0 ≤ (∑ δ, t δ) * √W.toHeightModel.topGram :=
    mul_nonneg (Finset.sum_nonneg fun δ _ => (data δ).2.1) (Real.sqrt_nonneg _)
  rw [hK]
  refine cycleContraction W h hd hDataZ hNonzero hz hw ⟨_, hL⟩ hK (normFromZero_K_eq W
      (StructuralData.of_joint_box_law hDataZ) weightedColumnBlocks w) hC fun x => ?_
  have low := height_lower_bound_of_comb W hn (fun δ => (data δ).1) hi (fun δ => (data δ).2) hu w x
  rwa [ht, sum_update_pair_mul hNonzero (fun δ => R.budget (z δ)) _ _ hAtomCount2, ← W.height_combination_eq_sum hn hDataZ, ← ht] at low

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.PairSplit
