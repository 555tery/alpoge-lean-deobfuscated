/- Reading edition
Shows λ·log u tends to infinity when λ grows and λ² ≤ c·log u eventually. This yields cone
limit data along any ultrafilter finer than the cofinite filter.
-/

module

public import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimates
import P.Auxiliary.S.StageRepresentativeSuperadditivity

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace DegreeTheory
variable {A : ArithmeticModel} (d : DegreeTheory A)

theorem tendsto_lam_mul_log {𝒰 : Filter ℕ} {u lam : ℕ → ℕ} (hLamLowerBound : Tendsto lam 𝒰 atTop)
    (hu : ∃ c : ℝ, ∀ᶠ J in 𝒰, (lam J : ℝ) ^ 2 ≤ c * Real.log (u J)) :
    Tendsto (fun J => lam J * Real.log (u J)) 𝒰 atTop := by
  obtain ⟨c, hc⟩ := hu
  have h₁ : Tendsto (fun J => (lam J : ℝ) * (1 / (|c| + 1))) 𝒰 atTop :=
    (tendsto_natCast_atTop_atTop.comp hLamLowerBound).atTop_mul_const (by positivity)
  refine tendsto_atTop_mono' _ ?_ h₁
  filter_upwards [hc, hLamLowerBound.eventually_ge_atTop 1] with J hIndexJ h1
  have hOneLeLam : (1 : ℝ) ≤ lam J := by exact_mod_cast h1
  have hl : 0 ≤ Real.log (u J) := Real.log_natCast_nonneg _
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [le_abs_self c]

theorem coneLimitData_nonempty (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (u lam : ℕ → ℕ)
    (hLamLowerBound : Tendsto lam 𝒰 atTop) (hu : ∃ c : ℝ, ∀ᶠ J in (𝒰 : Filter ℕ), (lam J : ℝ) ^ 2 ≤ c * Real.log (u J)) :
    Nonempty (d.ConeLimitData 𝒰 u lam) := by
  let σ : UltrafilterScale := ⟨𝒰, h𝒰, fun J => lam J * Real.log (u J), tendsto_lam_mul_log hLamLowerBound hu⟩
  have hl : StageRepresentative.AdmissibleScale σ lam := ⟨hLamLowerBound, hu.imp fun c hc => hc.mono fun J hIndexJ => by
    have := mul_le_mul_of_nonneg_left hIndexJ (Nat.cast_nonneg (α := ℝ) (lam J))
    change (lam J : ℝ) ^ 3 ≤ c * (lam J * Real.log (u J))
    nlinarith⟩
  have e : ∀ J, (lam J : ℝ) ^ 2 * Real.log (u J) = lam J * σ.u J := fun J => by simp only [σ]; ring
  obtain ⟨R⟩ := (StageRepresentative.rankStructure d σ).exists_realization_of_equivalence
  obtain ⟨𝔏, _, ⟨𝔘⟩⟩ := CompleteValuedLattice.exists_ultraproduct_of_bdd σ.𝒰 (fun _ => A.M.Sub Unit) 1 (StageRepresentative.mass_le_one A)
  obtain ⟨a, ha⟩ := StageRepresentative.exists_lifted_group_action R
  obtain ⟨mv, hMvSpec⟩ := a.exists_isometry_action_hom
  have hUniformBound : ∀ c y (g : ℕ → finiteRenamingGroup CoordSlot), A.UniformlyBounded lam c y → ∀ n,
      (StageRepresentative.stageFactor R 𝔘).nu2 (StageRepresentative.weightLevelSet 𝔘 lam fun J =>
          A.toEquivariantModel.modularAction (g J) (y J)) =
        a.actOnChains g ((StageRepresentative.stageFactor R 𝔘).nu2 (StageRepresentative.weightLevelSet 𝔘 lam y)) ∧
      (StageRepresentative.stageFactor R 𝔘).b (StageRepresentative.weightLevelSet 𝔘 lam fun J =>
          A.toEquivariantModel.modularAction (g J) (y J)) (a.actOnChains g n) =
        (StageRepresentative.stageFactor R 𝔘).b (StageRepresentative.weightLevelSet 𝔘 lam y) n := fun c y g hy n => by
    obtain ⟨γ₀, γ, h₀, h₁, -, h₂⟩ := StageRepresentative.exists_equivariant_renaming_isometry R 𝔘 a ha g
    have : (StageRepresentative.weightLevelSet 𝔘 lam fun J => A.toEquivariantModel.modularAction (g J) (y J)) =
        γ (StageRepresentative.weightLevelSet 𝔘 lam y) :=
      Filtration2.ext (funext fun β => by rw [h₁, StageRepresentative.scaled_ultralimit_action_step 𝔘 hl hy g h₀])
    rw [this]
    exact h₂ _ n
  refine ⟨{ 𝔏 := 𝔏, v := StageRepresentative.stageFactor R 𝔘, cls := StageRepresentative.weightLevelSet 𝔘 lam, mv := mv
            map_mem_base := fun g n hn => (hMvSpec g n).symm ▸ StageRepresentative.renaming_mem_closure_points R a ha g hn
            volumeCompat := fun g n => (hMvSpec g n).symm ▸ a.volume3 g n.pt.2
            modularAction_unit := fun g => (hMvSpec g _).trans (a.actOnChains_origin g)
            tendsto_scaled_inner2 := fun c y z => StageRepresentative.tendsto_scaled_inner2 𝔘 hl
            tendsto_scaled_degree := fun c y => StageRepresentative.tendsto_scaled_degree 𝔘 hl
            scaled_ultralimit_add := fun c y z => StageRepresentative.scaled_ultralimit_add 𝔘 hl
            tendsto_scaled_dist_smul := fun c y z ξ hy hz => StageRepresentative.tendsto_scaled_dist_smul 𝔘 hl hy hz ξ
            nu_action := fun c y g hy => (hUniformBound c y g hy ImportedChain.o).1.trans (hMvSpec g _).symm
            pairing_action_invariant := fun c y g n hy => (hMvSpec g n).symm ▸ (hUniformBound c y g hy n).2
            logLimit := fun c y z r' r x ξ h hx => ?_
            kappaBound := fun c y z κ hy hz h => StageRepresentative.stageFactor_add_lower_bound_of_mem R 𝔘 hl hy hz
                (by simpa only [e] using h) }⟩
  simp only [e]
  refine StageRepresentative.tendsto_laurentVolumeCorrection R 𝔘 hl h (hx.congr' ?_)
  filter_upwards [hLamLowerBound.eventually_ge_atTop 1] with J h1
  have : (lam J : ℝ) ≠ 0 := by positivity
  simp only [σ]
  rw [mul_div_mul_left _ _ this]

end DegreeTheory
end AuxiliaryTheory
