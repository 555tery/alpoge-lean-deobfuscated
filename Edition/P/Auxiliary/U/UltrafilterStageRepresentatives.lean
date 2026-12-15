/- Reading edition
Proves ultrafilter limit lemmas for rational exponentials, bounds rational volumes, and
shows stage representatives from generated sequences are monotone, saturated and have
growth rate equal to the ultralimit dimension.
-/

module

public import P.Auxiliary.E.EventualLinearDominationOrder
public import P.Auxiliary.C.ConvexClosureOfBoundedSublattices

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace

theorem rationalExp_neg_le_one (u : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) : rationalExp u (-φ) ≤ 1 := by
  unfold rationalExp
  split_ifs with h
  · simp [le_antisymm (neg_nonneg.1 h) hφ]
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast Int.one_le_ceil_iff.2 (Real.exp_pos _))

theorem UltrafilterScale.tendsto_div_scale_of_sizeLogCost_bound (σ : UltrafilterScale) (c : ℝ) : Tendsto (fun J => c / σ.u J) σ.𝒰 (𝓝 0) :=
  σ.first_supplement_of_conjugation.const_div_atTop c

theorem UltrafilterScale.tendsto_div_of_bounded_diff (σ : UltrafilterScale) {f g : ℕ → ℝ} {a c : ℝ}
    (hg : Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 a)) (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), |f J - g J| ≤ c) :
    Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a) := by
  refine hg.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (σ.tendsto_div_scale_of_sizeLogCost_bound c))
  filter_upwards [h, σ.eventually_pos_scale] with J hIndexJ pos
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos pos, abs_sub_comm]
  gcongr

theorem UltrafilterScale.tendsto_log_rationalExp_div (σ : UltrafilterScale) (ϑ : ℝ) :
    Tendsto (fun J => Real.log (rationalExp (σ.u J) ϑ) / σ.u J) σ.𝒰 (𝓝 ϑ) := by
  refine σ.tendsto_div_of_bounded_diff (g := fun J => ϑ * σ.u J) (tendsto_const_nhds.congr' ?_)
    (σ.eventually_pos_scale.mono fun J hIndexJ => abs_log_scaleFactor_sub_le hIndexJ.le ϑ)
  filter_upwards [σ.eventually_pos_scale] with J hIndexJ using (mul_div_cancel_right₀ _ hIndexJ.ne').symm

namespace StageRepresentative
open ArithmeticModel
variable {A : ArithmeticModel} {σ : UltrafilterScale}

theorem abs_rationalVolume_sub_le (d : DegreeTheory A) {S : A.M.Sub Unit} (hS : A.Generated S) {n : ℚ} (h₀ : 0 < n) (h₁ : n ≤ 1) :
    |d.rationalVolume (blockSum2 S (⊤ : A.M.Sub Unit)) (Matrix.fromCols 1 (n • (1 : Matrix Unit Unit ℚ))) -
      (1 - FiniteRankModel.size2 S) * Real.log n| ≤ 3 * sizeLogCost 3 := by
  have unit : IsUnit n := h₀.ne'.isUnit
  have volume3 : ∀ {U : A.M.Sub Unit}, A.Generated U → d.rationalVolume U (n • (1 : Matrix Unit Unit ℚ)) =
      FiniteRankModel.size2 U * Real.log n :=
    fun hU => by rw [d.rationalVolume_smul hU _ h₀.ne', d.rationalVolume_one hU, SubmoduleModel.Sub.map_one2,
        zero_add, ← Rat.cast_abs, abs_of_pos h₀]
  have swap : d.rationalVolume (blockSum2 S (⊤ : A.M.Sub Unit)) (Matrix.fromCols 1 (n • (1 : Matrix Unit Unit ℚ))) =
      d.rationalVolume (blockSum2 (⊤ : A.M.Sub Unit) S) (Matrix.fromCols (n • (1 : Matrix Unit Unit ℚ)) ((1 : ℚ) • 1)) :=
    height_reindex_eq d (Equiv.sumComm _ _) (generated_direct_sum generated_top hS) (fun _ => and_comm) (by rintro _ (_ | _) <;> simp)
  have key := d.restrictedHeight_block_error_le (t := n • (1 : Matrix Unit Unit ℚ)) generated_top
    (by rw [SubmoduleModel.Sub.map_smul_of_isUnit unit, SubmoduleModel.Sub.map_one2]) hS one_pos
    (fun _ _ => by
      simpa [abs_of_pos (show (0 : ℝ) < n by exact_mod_cast h₀)] using (show (n : ℝ) ≤ 1 by exact_mod_cast h₁))
  rw [DegreeTheory.restrictedVolume, top_inf_eq, SubmoduleModel.Sub.comap_smul_of_isUnit unit,
      SubmoduleModel.Sub.comap_one, volume3 hS, volume3 generated_top,
    ← swap] at key
  have mass : FiniteRankModel.size2 (⊤ : A.M.Sub Unit) = 1 := A.mass
  refine (congrArg abs ?_).trans_le key
  simp only [mass, Rat.cast_one, Real.log_one]
  ring

theorem sub_mono {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.Generated (S J)) (h' : ∀ J, A.Generated (S' J))
    (le : ∀ J, S J ≤ S' J) : (sub2 S h : StageRepresentative A σ) ≤ sub2 S' h' :=
  mk_le_mk_iff.2 ⟨fun _ => selectionMatrix ℚ id, boundedStructure_ofFun _, .of_forall fun J x hx => by
    rw [arithmeticAction_selection_apply]
    exact ⟨le J hx, rfl⟩⟩

theorem sub_le_top {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.Generated (S J)) : (sub2 S h : StageRepresentative A σ) ≤ o :=
  sub_mono h _ fun _ => le_top

theorem tendsto_eval_dim (S : ℕ → A.M.Sub Unit) :
    Tendsto (fun J => FiniteRankModel.size2 (S J)) σ.𝒰 (𝓝 (exists_ultrafilter_limit σ.𝒰 fun J => FiniteRankModel.size2 (S J))) :=
  tendsto_ultrafilterLimit_of_bounded σ.𝒰 (C := 1) (.of_forall fun J => by
    rw [abs_of_nonneg (FiniteRankModel.dim_nonneg _), ← A.mass]
    exact FiniteRankModel.dim_mono le_top)

variable {d : DegreeTheory A} (R : (rankStructure d σ).Real)

theorem U_sub_le_pow {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.Generated (S J)) : R.U (sub2 S h) ≤ R.C.o.pow Unit := by
  rw [Closed2.pow_unit, ← R.origin2]
  exact R.mono (sub_le_top h)

theorem shiftOverlap_U_sub {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.Generated (S J)) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.C.shiftOverlap (R.U (sub2 S h)) φ = φ * exists_ultrafilter_limit σ.𝒰 fun J => FiniteRankModel.size2 (S J) := by
  have lim := σ.tendsto_div_of_bounded_diff (a := (1 - exists_ultrafilter_limit σ.𝒰 fun J => FiniteRankModel.size2 (S J)) * -φ) ?_
    (.of_forall fun J => abs_rationalVolume_sub_le d (h J) (scaleFactor_pos (σ.u J) (-φ)) (rationalExp_neg_le_one _ hφ))
  · have volume3 := tendsto_nhds_unique (tendsto_height_mk R φ (w := h) (r := unit_rank_bound σ) (n := unit_identity_norm_bound σ)) lim
    have hUnitAux := R.C.base_mem_closed Unit
    rw [Closed2.shiftOverlap, ← MeasuredSystem.rel_sup_left, Closed2.rel_toReal_eq_volume_sub (R.C.supShiftedOriginMem φ _ (R.mem _))
      (Closed2.shift_mem_lattice φ hUnitAux) le_sup_right, Closed2.volume_shift φ hUnitAux, MeasuredLattice.height_origin]
    refine (congrArg (· - _) volume3).trans ?_
    simp only [Fintype.card_unit, Nat.cast_one]
    ring
  · simpa only [mul_div_assoc] using (tendsto_const_nhds.sub (tendsto_eval_dim S)).mul (σ.tendsto_log_rationalExp_div (-φ))

theorem growthRate_U_sub {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.Generated (S J)) :
    R.C.growthRate (R.U (sub2 S h)) = exists_ultrafilter_limit σ.𝒰 fun J => FiniteRankModel.size2 (S J) :=
  (shiftOverlap_U_sub R h zero_le_one).trans (one_mul _)

theorem isIntegralSaturated_U_sub {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.Generated (S J)) : R.C.isIntegralSaturated (R.U (sub2 S h)) :=
  (Closed2.saturated_iff_growth_eq_mul (R.mem _) (U_sub_le_pow R h)).2 fun φ hφ => by rw [shiftOverlap_U_sub R h hφ, growthRate_U_sub]

theorem U_sub_inf_eq_of_tendsto {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.Generated (S J)) (h' : ∀ J, A.Generated (S' J))
    (e : Tendsto (fun J => ValuedLattice.rel (S J) (S' J)) σ.𝒰 (𝓝 0)) :
    R.U (sub2 (fun J => S J ⊓ S' J) fun J => generated_inf (h J) (h' J)) = R.U (sub2 S h) := by
  refine (isIntegralSaturated_U_sub R _).eq_of_le_of_growth_rate_ge (isIntegralSaturated_U_sub R h)
      (R.mono (sub_mono _ _ fun _ => inf_le_left)) ?_
  rw [growthRate_U_sub, growthRate_U_sub]
  exact (sub_eq_zero.1 (tendsto_nhds_unique ((tendsto_eval_dim S).sub (tendsto_eval_dim fun J => S J ⊓ S' J)) e)).le

end StageRepresentative
end AuxiliaryTheory
