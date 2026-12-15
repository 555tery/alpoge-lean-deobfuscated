/- Reading edition
Uses identity columns to equate interval integrals of growth and dimension profiles, then
applies Gaussian tail bounds to prove equality at zero.
-/

module

public import P.Auxiliary.P.PairSchemeGaussianComparison
public import P.Auxiliary.S.SaturatedColumnSpanGrowthBounds

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.SchemeComparison

variable (Z : Full2) {ℓ : ℕ} (hℓ : ℓ.Prime) (R : Realization PartitionPath.IsAdapted2 (Z.Δ ℓ)) (hp :
    SatisfiesHingeLaw PartitionPath.IsAdapted2 (Z.Δ ℓ))
  {ρ κ : Type} [Fintype ρ] [Fintype κ]
include hℓ hp

theorem upper_ray_saturated_and_growth {x : PartitionPath CoordSlot} (hx : x.IsAdapted2) (β : ℝ) :
    R.T.isIntegralSaturated (R.upperRay x β) :=
  (R.upper_ray_saturated_and_growth finite_support_chain_closure (Z.model.transfer_prime_family_laws.additionLawsExistIff ℓ hℓ) hp hx β).1

theorem upperRay_span_mem_and_le_base (v : Matrix ρ κ ℤ) {x : κ → PartitionPath CoordSlot} (hx : ∀ i, (x i).IsAdapted2) (b : κ → ℝ) :
    SubmoduleModel.Sub.span_bounded_elements_eq_top v (fun i => R.upperRay (x i) (b i)) ∈ R.T.C ρ ∧
      SubmoduleModel.Sub.span_bounded_elements_eq_top v (fun i => R.upperRay (x i) (b i)) ≤ R.T.o.pow ρ :=
  ⟨Closed2.matrixSpan_mem_closed v fun i => (upper_ray_saturated_and_growth Z hℓ R hp (hx i) _).1,
    matrix_span_le_pow v fun i => (upper_ray_saturated_and_growth Z hℓ R hp (hx i) _).2.1.trans (SubmoduleModel.Sub.pow_unit _).le⟩

theorem integral_growth_sub_rank_eq_J [DecidableEq ρ] {s : Scheme2 CoordSlot ρ κ} (hs : s.IsStandard PartitionPath.IsAdapted2) :
    ∫ b, (R.T.growthRate (R.T.hom_isSaturated (R.towerSpan s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) = Z.J s := by
  obtain ⟨int, hIntSpec⟩ := R.integrable_and_bounds_scaled_scheme finite_support_chain_closure
      (Z.model.transfer_prime_family_laws.additionLawsExistIff ℓ hℓ) hp s hs
  have valid : ∀ {ξ : ℝ}, 0 < ξ → (s.scale_transfer_props ξ).IsStandard PartitionPath.IsAdapted2 :=
    fun hξ => ⟨fun i => finite_support_chain_closure.scale (hs.1 i) hξ, hs.2⟩
  refine le_antisymm ?_ ?_
  ·
    have pos : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => n.cast_add_one_pos
    have mem := fun b => upperRay_span_mem_and_le_base Z hℓ R hp s.v hs.1 fun i => b - s.β i
    refine le_of_tendsto' (integral_tendsto_of_tendsto_of_monotone (fun n : ℕ => (hIntSpec _ 1 (pos n) one_pos).1) int
      (.of_forall fun b n n' h => ?_) (.of_forall fun b => ?_)) fun n => le_of_mul_sub_const_le_mul fun ξ hξ =>
        (hIntSpec _ ξ (pos n) hξ).2.1.trans ((Z.model.transfer_prime_family_laws.le ℓ hℓ _ (valid hξ)).trans (Z.model.scale s ξ hξ hs).le)
    · exact sub_le_sub_right (shiftOverlap_div_monotoneOn (mem b).1 (mem b).2 (pos n) (pos n') (by simpa using h)) _
    · exact ((Closed2.saturation_and_growth_limit (mem b).1 (mem b).2).2.2.comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).sub_const _
  ·
    obtain ⟨C, hC⟩ := exists_matrix_value_upper_bound s.v
    refine le_of_mul_sub_const_le_mul (C := C / Real.log ℓ) fun ξ hξ => le_trans ?_ (hIntSpec 1 ξ one_pos hξ).2.2
    rw [← Z.model.scale s ξ hξ hs, sub_le_comm, le_div_iff₀' (Real.log_pos (by exact_mod_cast hℓ.one_lt))]
    exact log_mul_J_sub_delta_le_of_entropy Z hℓ (valid hξ) hC

variable (v : Matrix ρ κ ℤ) {x : κ → PartitionPath CoordSlot} (hx : ∀ i, (x i).IsAdapted2) (b : κ → ℝ)

omit hℓ hp in
variable (x) in
def upperRayGrowthProfile (t : ℝ) : ℝ := R.T.growthRate (R.T.hom_isSaturated
    (SubmoduleModel.Sub.span_bounded_elements_eq_top v fun i => R.upperRay (x i) (t + b i)))

omit hℓ hp in
variable (x) in
def columnSpanProfile (t : ℝ) : ℝ := FiniteRankModel.size2 (M := Z.M) (SubmoduleModel.Sub.span_bounded_elements_eq_top
    (intMatrixCast ℚ v) fun i => (Z.F (x i)).step (t + b i))

include hx
theorem upperRayGrowthProfile_antitone : Antitone (upperRayGrowthProfile Z R v x b) := fun _ _ h =>
  growthRate_saturation_mono (upperRay_span_mem_and_le_base Z hℓ R hp v hx _).1 (upperRay_span_mem_and_le_base
      Z hℓ R hp v hx _).1 (upperRay_span_mem_and_le_base Z hℓ R hp v hx _).2
    (shift_span_mono v fun i => R.antitone_upper_ray finite_support_chain_closure
        (Z.model.transfer_prime_family_laws.additionLawsExistIff ℓ hℓ) hp (hx i) (add_le_add h le_rfl))

omit hℓ hp hx in
theorem columnSpanProfile_antitone : Antitone (columnSpanProfile Z v x b) := fun _ _ h =>
  FiniteRankModel.dim_mono (shift_span_mono _ fun i => (Z.F (x i)).anti (add_le_add h le_rfl))

theorem growthProfile_drop_le_sum_tail_drop {ε : ℝ} (hε : 0 < ε) : upperRayGrowthProfile Z R v x b (-ε) -
    upperRayGrowthProfile Z R v x b 0 ≤
    ∑ i, (scaledGaussianTail (x i).norm (b i - ε) - scaledGaussianTail (x i).norm (b i)) := by
  have hf := Z.model.transfer_prime_family_laws.additionLawsExistIff ℓ hℓ
  refine (growth_columnSpan_sub_le_sum_sub v (fun i => upper_ray_saturated_and_growth Z hℓ R hp (hx i) _) (fun i =>
      upper_ray_saturated_and_growth Z hℓ R hp (hx i) _)
    fun i => R.antitone_upper_ray finite_support_chain_closure hf hp (hx i) (by linarith)).trans_eq ?_
  simp only [(R.upper_ray_saturated_and_growth finite_support_chain_closure hf hp (hx _) _).2, zero_add, neg_add_eq_sub]

omit hℓ hp in
theorem dimProfile_drop_le_sum_tail_drop {ε : ℝ} (hε : 0 < ε) : columnSpanProfile Z v x b (-ε) - columnSpanProfile Z v x b 0 ≤
    ∑ i, (scaledGaussianTail (x i).norm (b i - ε) - scaledGaussianTail (x i).norm (b i)) := by
  refine (dim_columnSpan_sub_le_sum_sub2 _ fun i => (Z.F (x i)).anti (by linarith)).trans_eq ?_
  simp only [Z.rep.val_step_embed finite_support_chain_closure Z.model (hx _), zero_add, neg_add_eq_sub]

section Cut
variable [DecidableEq ρ]

omit hℓ hp hx in
variable (x) in
def cut2 (δ : ℝ) : Scheme2 CoordSlot ρ (κ ⊕ ρ) :=
  ⟨Matrix.fromCols v 1, Sum.elim x fun _ => PartitionPath.topPath, Sum.elim (fun i => -b i) fun _ => δ⟩

omit hℓ hp [Fintype ρ] [Fintype κ] in
theorem cutoffScheme_isStandard (δ : ℝ) : (cut2 v x b δ).IsStandard PartitionPath.IsAdapted2 :=
  ⟨by rintro (i | j); exacts [hx i, finite_support_chain_closure.zero], fun j => ⟨.inr j, fun _ => Matrix.one_apply⟩⟩

theorem growth_cutoffScheme (δ t : ℝ) : R.T.growthRate (R.T.hom_isSaturated (R.towerSpan (cut2 v x b δ) t)) =
    if t ≤ δ then (Fintype.card ρ : ℝ) else upperRayGrowthProfile Z R v x b t := by
  rw [Realization.towerSpan, cut2, columnSpan_fromCols_one v fun _ => R.upper_ray_top_path finite_support_chain_closure
      (Z.model.transfer_prime_family_laws.additionLawsExistIff ℓ hℓ) hp (t - δ)]
  simp only [Sum.elim_inl, sub_neg_eq_add, sub_nonpos]
  split_ifs
  · rw [sup_eq_right.2 (upperRay_span_mem_and_le_base Z hℓ R hp v hx _).2, growthRate_saturation_base]
  · rw [SubmoduleModel.Sub.pow_bot, sup_bot_eq, upperRayGrowthProfile]

omit hℓ hp hx in
theorem integrand_cutoffScheme (δ t : ℝ) : normalizedStepDimension (cut2 v x b δ).v (fun i =>
    Z.F ((cut2 v x b δ).x i)) (cut2 v x b δ).β t =
    (if t ≤ δ then (Fintype.card ρ : ℝ) else columnSpanProfile Z v x b t) - if t < 0 then (Fintype.card ρ : ℝ) else 0 := by
  have e : intMatrixCast ℚ (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) = Matrix.fromCols (intMatrixCast ℚ v) 1 := by
    rw [intMatrixCast, Matrix.fromCols_map, Matrix.map_one _ Int.cast_zero Int.cast_one]
  rw [normalizedStepDimension, columnSpan_eq_span_cast, cut2, e, columnSpan_fromCols_one (V :=
      (Z.F PartitionPath.topPath).step (t - δ)) _ fun _ => rfl,
    Z.rep.zero, Filtration2.zero_step]
  simp only [Sum.elim_inl, sub_neg_eq_add, sub_nonpos]
  congr 1
  split_ifs
  · rw [SubmoduleModel.Sub.pow_top, sup_top_eq, FiniteRankModel.dim_top, Z.rep.mass, mul_one]
  · rw [SubmoduleModel.Sub.pow_bot, sup_bot_eq, columnSpanProfile]

theorem integral_growthProfile_eq_dimProfile {s t : ℝ} (h : s ≤ t) :
    ∫ r in s..t, upperRayGrowthProfile Z R v x b r = ∫ r in s..t, columnSpanProfile Z v x b r := by
  refine interval_integral_eq_of_cutoffs (e := fun t => if t < 0 then (Fintype.card ρ : ℝ) else 0) (m := Fintype.card ρ)
    (upperRayGrowthProfile_antitone Z hℓ R hp v hx b) (columnSpanProfile_antitone Z v b) (fun δ => ?_) (fun δ => ?_) (fun δ => ?_) h
  · simpa only [growth_cutoffScheme Z hℓ R hp v hx] using
      (R.integrable_and_bounds_scaled_scheme finite_support_chain_closure
          (Z.model.transfer_prime_family_laws.additionLawsExistIff ℓ hℓ) hp _ (cutoffScheme_isStandard v hx b δ)).1
  · simp only [← integrand_cutoffScheme]
    exact integrable_centered_column_dim Z.rep.mass (cutoffScheme_isStandard v hx b δ).2 _ _
  · simp only [← integrand_cutoffScheme, ← growth_cutoffScheme Z hℓ R hp v hx]
    rw [integral_growth_sub_rank_eq_J Z hℓ R hp (cutoffScheme_isStandard v hx b δ),
        ← Z.rep.deg _ (cutoffScheme_isStandard v hx b δ), integrated_column_dimension_eq_integral,
        integratedStepDimension]
end Cut

theorem growthProfile_zero_eq_dimProfile_zero : upperRayGrowthProfile Z R v x b 0 = columnSpanProfile Z v x b 0 := by
  classical
  have tail := tendsto_finsetSum Finset.univ fun i _ =>
    (tendsto_gaussianTail_sub (x i).norm (b i)).sub_const (scaledGaussianTail (x i).norm (b i))
  simp only [sub_self, Finset.sum_const_zero] at tail
  exact le_antisymm
    (le_at_zero_of_interval_integral_eq (upperRayGrowthProfile_antitone Z hℓ R hp v hx b) (columnSpanProfile_antitone Z v b)
      (integral_growthProfile_eq_dimProfile Z hℓ R hp v hx b) tail fun _ => dimProfile_drop_le_sum_tail_drop Z v hx b)
    (le_at_zero_of_interval_integral_eq (columnSpanProfile_antitone Z v b) (upperRayGrowthProfile_antitone Z hℓ R hp v hx b)
      (fun h => (integral_growthProfile_eq_dimProfile Z hℓ R hp v hx b h).symm) tail fun _ =>
          growthProfile_drop_le_sum_tail_drop Z hℓ R hp v hx b)

end AuxiliaryTheory.SchemeComparison
