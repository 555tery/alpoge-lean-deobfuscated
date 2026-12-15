/- Reading edition
Relates restricted heights to block matrix heights, establishes a corrected
supermodularity inequality, and bounds evaluation heights for bounded integral
filtrations.
-/

module

public import P.Auxiliary.R.RationalVolumeIdentitiesAndBounds
import P.Auxiliary.R.RestrictedVolumeSubmodularity
import P.Auxiliary.G.GeometricRowTowerDegreeBounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace DegreeTheory
open ArithmeticModel
variable {A : ArithmeticModel} (d : DegreeTheory A) {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  {S : A.M.Sub ι} {S' : A.M.Sub ι'}

theorem degree_le_of_bounded_shear (hS : A.Generated S) (hS' : A.Generated S') {t : Matrix κ ι ℚ} {t' :
    Matrix κ ι' ℚ} {g : Matrix ι ι' ℚ} {N : ℝ}
    (hN : 0 < N) (hg : entriesBoundedBy g N) (h₁ : (S'.map g : A.M.Sub ι) ≤ S) (h₂ : S' ≤ SubmoduleModel.Sub.comap2 (t' - t * g) ⊥)
    (h₃ : (S'.map t' : A.M.Sub κ) = S.map t) :
    d.rationalVolume S' t' ≤ d.rationalVolume S t + FiniteRankModel.size2 (M := A.M) (S.map t) * Real.log N +
      3 * sizeLogCost (Fintype.card ι + Fintype.card ι') :=
  DegreeEstimates2.degree_le_of_bounded_shear d hS hS' hN hg h₁ h₂ h₃
theorem degree_blockSum_ge (hS : A.Generated S) (hS' : A.Generated S') {t₁ : Matrix κ ι ℚ} {t₂ : Matrix κ' ι' ℚ} (t₃ : Matrix κ ι' ℚ)
    (h₁ : (S.map t₁ : A.M.Sub κ) = ⊤) (h₂ : (S'.map t₂ : A.M.Sub κ') = ⊤) :
    d.rationalVolume S t₁ + d.rationalVolume S' t₂ - sizeLogCost (Fintype.card ι + Fintype.card ι') ≤
      d.rationalVolume (blockSum2 S S') (Matrix.fromBlocks t₁ t₃ 0 t₂) :=
  DegreeEstimates2.degree_blockSum_ge d hS hS' t₃ h₁ h₂

theorem degree_scaleCols_add_eq [DecidableEq ι] (hS : A.Generated S) (hS' : A.Generated S') (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ)
    {x : ℚ} (hx : x ≠ 0) :
    d.rationalVolume (blockSum2 S S') (Matrix.fromCols t (x • t')) +
        d.rationalVolume (blockSum2 S S' ⊓ SubmoduleModel.Sub.comap2 (Matrix.fromCols t (x • t')) ⊥)
          (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) =
      d.rationalVolume (blockSum2 S S') (Matrix.fromCols t t') +
        d.rationalVolume (blockSum2 S S' ⊓ SubmoduleModel.Sub.comap2 (Matrix.fromCols t t') ⊥)
          (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) +
        FiniteRankModel.size2 (M := A.M) (S'.map t') * Real.log |(x : ℝ)| :=
  DegreeEstimates2.degree_scaleCols_add_eq d hS hS' t t' hx
theorem height_fst_le [DecidableEq ι] {X : A.M.Sub (ι ⊕ ι')} (hX : A.Generated X) :
    d.rationalVolume X (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) ≤ sizeLogCost (Fintype.card ι + Fintype.card ι') :=
  DegreeEstimates2.height_fst_le d hX

variable {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ} {U U' : A.M.Sub Unit}
theorem restrictedHeight_bot (h₀ : A.Generated S₀) : d.restrictedVolume S₀ t ⊥ = 0 :=
  d.rationalVolume_eq_zero_of_map_bot (DegreeEstimates2.generated_inf_kernel h₀ t) (le_bot_iff.1
      (SubmoduleModel.Sub.map_le_iff_le_comap3.2 inf_le_right))
theorem restrictedHeight_top : d.restrictedVolume S₀ t ⊤ = d.rationalVolume S₀ t := by
  rw [restrictedVolume, SubmoduleModel.Sub.comap_top2, inf_top_eq]
theorem restrictedHeight_block_error_le (h₀ : A.Generated S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU :
    A.Generated U) {q : ℚ} (hq : 0 < q)
    (hn : entriesBoundedBy t q) : |d.restrictedVolume S₀ t U - (d.rationalVolume S₀ t - d.rationalVolume (blockSum2 S₀ U)
        (Matrix.fromCols t (q • 1)) +
      FiniteRankModel.size2 U * Real.log q)| ≤ 3 * sizeLogCost (2 * Fintype.card ι + 1) :=
  DegreeEstimates2.restrictedHeight_block_error_le d h₀ ht hU hq hn
theorem height_le_restrictedHeight_of_factor (h₀ : A.Generated S₀) (hS' : A.Generated S') {t' : Matrix Unit ι' ℚ}
    {g : Matrix ι ι' ℚ} {q : ℚ} (hq : q ≠ 0)
    (hg : entriesBoundedBy g 1) (h₁ : (S'.map g : A.M.Sub ι) ≤ S₀) (h₂ : S' ≤ SubmoduleModel.Sub.comap2 (t' - q • (t * g)) ⊥) :
    d.rationalVolume S' t' ≤ d.restrictedVolume S₀ t (S'.map t') + FiniteRankModel.size2 (M := A.M) (S'.map t') * Real.log |(q : ℝ)| +
      3 * sizeLogCost (Fintype.card ι + Fintype.card ι') :=
  DegreeEstimates2.height_le_restrictedHeight_of_factor d h₀ hS' hq hg h₁ h₂
theorem restrictedHeight_deg_sup_inf_bound (h₀ : A.Generated S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU :
    A.Generated U) (hU' : A.Generated U') :
    (d.restrictedVolume S₀ t U + d.deg U) + (d.restrictedVolume S₀ t U' + d.deg U') + ∑' ℓ : Nat.Primes,
        Real.log ℓ * A.localJoinDefect ℓ U U' -
      4 * Fintype.card ι ≤ (d.restrictedVolume S₀ t (U ⊔ U') + d.deg (U ⊔ U')) + (d.restrictedVolume S₀ t (U ⊓ U') + d.deg (U ⊓ U')) :=
  DegreeEstimates2.restrictedHeight_deg_sup_inf_bound d h₀ ht hU hU'
theorem _root_.AuxiliaryTheory.ArithmeticModel.generated_of_integral_steps {z : A.M.F} (hz : A.isFiniteBasic z)
    (R : ℕ) : A.Generated (stepTensor z R) :=
  generated_sigma_tensor fun _ => hz.2 _
theorem _root_.AuxiliaryTheory.ArithmeticModel.map_tower_eq_top {z : A.M.F} {R : ℕ} (hz : LocalModels.IsIntegerStep z R)
    {x : ℚ} (hx : x ≠ 0) :
    ((stepTensor z R).map (laurentEvaluation x R) : A.M.Sub Unit) = ⊤ :=
  DegreeEstimates2.map_tower_eq_top hz hx
theorem degree_tower_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : A.M.F) (R : ℕ) (x : ℚ), A.isFiniteBasic z → LocalModels.IsIntegerStep z R → 1 ≤ |x| →
    d.rationalVolume (stepTensor z R) (laurentEvaluation x R) ≤ z.mean2 * Real.log |(x : ℝ)| + C * R ^ 2 * Real.log (2 * R) :=
  ⟨160, by norm_num, fun _ _ _ hfin hz hx => DegreeEstimates2.degree_tower_le d hfin hz hx⟩

end DegreeTheory
end AuxiliaryTheory
