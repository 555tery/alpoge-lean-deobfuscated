/- Reading edition
Proves scaling identities for paired filtrations and translations, then shows how graded
jet spaces depend on filtration data and transform under coordinate changes.
-/

module

public import P.Auxiliary.S.SaturatedFamilyGradedJetIdentities
public import P.Auxiliary.U.UnitIndexedSubobjectsAsSubmodules

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace SubmoduleModel SubmoduleModel.Sub
namespace LocalModels.LevelMap
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem det_ne_zero2 (s : OnePoint K) : (chartMatrix s).det ≠ 0 := by rw [det_chartMatrix]; exact one_ne_zero

theorem smul_fst_filtration (c : CellDecomposition M) (n : ℕ) : (c.smul n).z = (n : ℝ≥0) • c.z := rfl
theorem smul_snd_filtration (c : CellDecomposition M) (n : ℕ) : (c.smul n).z' = (n : ℝ≥0) • c.z' := rfl

theorem nat_smul_translate {n : ℕ} (hn : n ≠ 0) (x : M.F) (a : ℝ) :
    (n : ℝ≥0) • x.translate2 a = ((n : ℝ≥0) • x).translate2 (n * a) := by
  have hn' : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hn'' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  ext b
  rw [Filtration2.smul_step_of_ne_zero hn', Filtration2.step_translate, Filtration2.step_translate,
      Filtration2.smul_step_of_ne_zero hn', NNReal.coe_natCast, sub_div,
    mul_div_cancel_left₀ a hn'']

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M) {c c' : CellDecomposition M}
include hg

theorem gradedJetSpace_congr2 (hz : c'.z = c.z) (hz' : c'.z' = c.z') : 𝔟.gradedJetSpace g c' = 𝔟.gradedJetSpace g c :=
  𝔟.gradedJetSpace_translate hg c hg (one_smul K _).symm c' 0 (by simpa using hz) (by simpa using hz')

omit hg in
theorem gradedJetSpace_changeCoordinates [DecidableEq K] (γ : GL (Fin 2) K) (s : OnePoint K) (c : CellDecomposition M) :
    (𝔟.changeCoordinates γ).gradedJetSpace (chartMatrix s) c = 𝔟.gradedJetSpace (chartMatrix (γ • s)) c := by
  have det : (chartMatrix (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (det_ne_zero2 _) γ.det_ne_zero
  obtain ⟨u, -, hu⟩ := exists_smul_pointToModel_action γ s
  have zero := (chart_first_coord_eq_zero_iff (γ • s) (γ • s)).2 rfl
  have hFirstRowIdentity : (chartMatrix (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0 0 * (point2 s).1 +
      (chartMatrix (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0 1 * (point2 s).2 = 0 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    have h₁ := congrArg Prod.fst hu
    have h₂ := congrArg Prod.snd hu
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h₁ h₂
    linear_combination chartMatrix (γ • s) 0 0 * h₁ + chartMatrix (γ • s) 0 1 * h₂ + u * zero
  obtain ⟨a, ha⟩ : ∃ a : K, (chartMatrix (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0 = a • chartMatrix s 0 := by
    generalize chartMatrix (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K) = t at hFirstRowIdentity
    cases s with
    | infty => exact ⟨t 0 1, funext (Fin.forall_fin_two.2 ⟨by simpa [point2,
        chartMatrix] using hFirstRowIdentity, by simp [chartMatrix]⟩)⟩
    | coe b =>
      refine ⟨t 0 0, funext (Fin.forall_fin_two.2 ⟨by simp [chartMatrix], ?_⟩)⟩
      simpa [point2, chartMatrix] using eq_neg_of_add_eq_zero_right hFirstRowIdentity
  rw [← 𝔟.gradedJetSpace_changeCoordinates (det_ne_zero2 _) c γ]
  exact ((𝔟.changeCoordinates γ).gradedJetSpace_translate (det_ne_zero2 s) c det ha c 0 (by simp) (by simp)).symm

end LocalModels.LevelMap
end AuxiliaryTheory
