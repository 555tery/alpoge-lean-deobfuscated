/- Reading edition
Builds extremal witnesses by geometric rounding of bounded profiles and expresses squared
star norms and profile differences through rounding error integrals.
-/

module

public import P.PrimeCoordinates.B.BoundedProfilesAndIntegralRealizations
public import P.PrimeCoordinates.E.ExtremalPairOrderAndStarSplitting
import P.PrimeCoordinates.P.PairingSumCertificateLemmas
import P.PrimeCoordinates.B.BoundedProfileRoundingIdentities
import P.PrimeCoordinates.P.ProjectiveCoordinateMetricIdentities

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {b : GroupAction2 (finitaryGL p) N}
namespace ProfileRealization
open EquivariantFiltrationPair FiltrationIntegration
variable [IsAlgClosed K] (hM : M.mass2 = 1) {X : EquivariantFiltrationPair a} (B : ProfileRealization X)
include hM
private theorem is_extremal_on_weight_level_subset (γ : BoundedProfile) {A : Set ℝ} (hA : MeasurableSet A) {n :
    ℤ} (h : A ⊆ γ.weightLevelSet n) :
    (B.weight3 (γ.on hA)).IsExtremal := by
  have hWeightAux := (B.indicator_profile A (BoundedProfile.id2.on hA) fun _ => rfl).smul_zpow_p hM n
  refine hWeightAux.congr hM (eqv_symm (B.realize_smul_on_interval fun μ hμ => ?_))
  change A.indicator γ.1 μ = _ * A.indicator Real.toNNReal μ
  by_cases hμA : μ ∈ A
  · rw [Set.indicator_of_mem hμA, Set.indicator_of_mem hμA]
    apply NNReal.coe_injective
    rw [h hμA, NNReal.coe_mul, Real.coe_toNNReal _ (zero_le_one.trans hμ.1), mul_comm]
    simp
  · rw [Set.indicator_of_notMem hμA, Set.indicator_of_notMem hμA, mul_zero]
private theorem is_extremal_on_disjoint_union (γ : BoundedProfile) {A A' : Set ℝ} (hA : MeasurableSet A) (hA' : MeasurableSet A')
    (h : Disjoint A A') (h₁ : (B.weight3 (γ.on hA)).IsExtremal) (h₂ : (B.weight3 (γ.on hA')).IsExtremal) :
    (B.weight3 (γ.on (hA.union hA'))).IsExtremal := by
  refine IsExtremal.sum2 hM (B.add (γ.on hA) (γ.on hA') _ (congrFun (Set.indicator_union_of_disjoint h γ.1))) ?_ h₁ h₂
  rw [B.inner_eq_integral_mul]
  refine integral_eq_zero_of_ae (.of_forall fun μ => ?_)
  change ((A.indicator γ.1 μ : ℝ≥0) * (A'.indicator γ.1 μ : ℝ≥0) : ℝ) = 0
  by_cases hμ : μ ∈ A
  · simp [Set.indicator_of_notMem (Set.disjoint_left.1 h hμ)]
  · simp [Set.indicator_of_notMem hμ]
private theorem is_extremal_on_finite_weight_levels (γ : BoundedProfile) (s : Finset ℤ) :
    (B.weight3 (γ.on (s.measurableSet_biUnion fun n _ => γ.measurableSet_weight_level n))).IsExtremal := by
  induction s using Finset.induction_on with
  | empty => exact B.is_extremal_on_weight_level_subset hM γ _ (n := 0) (by simp)
  | insert n s _ ih =>
    have hs := s.measurableSet_biUnion fun n _ => γ.measurableSet_weight_level n
    have h := B.is_extremal_on_disjoint_union hM γ hs ((γ.measurableSet_weight_level n).diff hs) Set.disjoint_sdiff_right ih
      (B.is_extremal_on_weight_level_subset hM γ _ Set.sdiff_subset)
    simpa only [Finset.set_biUnion_insert, Set.union_sdiff_self, Set.union_comm] using h
omit [IsAlgClosed K] hM in
private theorem tagged_matrix_limit_of_eventual_cover (γ : BoundedProfile) {A : ℕ → Set ℝ} (hA : ∀ n, MeasurableSet (A n))
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ = 0 ∨ ∀ᶠ n in atTop, μ ∈ A n) :
    HasTaggedMatrixLimit (fun n => B.weight3 (γ.on (hA n))) (B.weight3 γ) := by
  have lim : Tendsto (fun n => ∫ μ, ((γ.on (hA n)).1 μ - γ.1 μ : ℝ) ^ 2 ∂B.m) atTop (𝓝 (∫ _, 0 ∂B.m)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) (B.integrable_mul_comp γ γ)
      (fun n => .of_forall fun μ => ?_) (B.ae_mem_interval.mono fun μ hμ => tendsto_const_nhds.congr' ?_)
    · exact (((γ.on (hA n)).2.1.coe_nnreal_real.sub γ.2.1.coe_nnreal_real).pow_const 2).aestronglyMeasurable
    · by_cases hμ : μ ∈ A n
      · simp [BoundedProfile.on, hμ, mul_self_nonneg]
      · simp [BoundedProfile.on, hμ, sq]
    · rcases h μ hμ with h | h
      · exact .of_forall fun n => by by_cases hn : μ ∈ A n <;> simp [BoundedProfile.on, hn, h]
      · exact h.mono fun n hn => by simp [BoundedProfile.on, hn]
  have root := lim.sqrt
  rw [integral_zero, Real.sqrt_zero] at root
  constructor <;> refine tendsto_iff_dist_tendsto_zero.2 (root.congr fun n => ?_)
  · rw [← (B.dist_sq_eq_integral_shiftOverlap _ _).1, Real.sqrt_sq dist_nonneg]
  · rw [← (B.dist_sq_eq_integral_shiftOverlap _ _).2, Real.sqrt_sq dist_nonneg]
theorem is_extremal_of_geometric_values (γ : BoundedProfile) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ = 0 ∨ ∃ n : ℤ, γ.1 μ = μ * (p : ℝ) ^ n) :
    (B.weight3 γ).IsExtremal := by
  have lim := B.tagged_matrix_limit_of_eventual_cover γ (fun N : ℕ => (Finset.Icc (-N :
      ℤ) N).measurableSet_biUnion fun n _ => γ.measurableSet_weight_level n)
    fun μ hμ => (h μ hμ).imp_right fun ⟨n, hn⟩ => (eventually_ge_atTop n.natAbs).mono fun N hN =>
      Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨by omega, by omega⟩)) hn
  exact IsExtremal.of_tendsto hM (fun N => B.is_extremal_on_finite_weight_levels hM γ _) lim.1 lim.2
theorem is_extremal_rounded_profile (γ : BoundedProfile) : (B.weight3 γ.roundedProfile).IsExtremal :=
    B.is_extremal_of_geometric_values hM _ fun _ => γ.rounded_eq_zero_or_geometric
theorem star_eq_rounding_error_coordinate (γ : BoundedProfile) (s) :
    (B.weight3 γ).star 1 (embed2 p s) = (B.weight3 ((γ.roundingExcess.add γ.roundingDeficit).smul 2)).coordinateSetoid s := by
  have smul := fun c (δ : BoundedProfile (p := p)) => B.smul c δ (δ.smul c) fun _ => rfl
  have le : ∀ {c} {δ δ' : BoundedProfile (p := p)}, (∀ μ ∈ Set.Ico (1 : ℝ) p, δ.1 μ ≤ c * δ'.1 μ) →
      Le (B.weight3 δ) (c • B.weight3 δ') := fun h => (B.realize_le_of_le_on_interval (γ' := .smul _ _) h).congr (eqv_refl _) (smul _ _)
  have hW := B.add (γ.smul (p + 1)) (γ.roundingExcess.smul 2) (.add _ _) fun _ => rfl
  have hW' : IsCompatibleDecomposition (B.weight3 (γ.roundedProfile.smul 2)) (B.weight3 (γ.roundingDeficit.smul 2)) _ :=
    B.realize_add_on_interval (sumProfile := (γ.smul (p + 1)).add (γ.roundingExcess.smul 2)) fun _ => γ.rounding_balance_identity
  have hOrthogonal : pairing4 (B.weight3 (γ.roundingDeficit.smul 2)) (B.weight3 (γ.roundingExcess.smul 2)) = 0 := by
    rw [B.inner_eq_integral_mul]
    refine integral_eq_zero_of_ae (.of_forall fun μ => ?_)
    change ((2 * γ.roundingDeficit.1 μ : ℝ≥0) * (2 * γ.roundingExcess.1 μ : ℝ≥0) : ℝ) = 0
    rw [← NNReal.coe_mul, mul_mul_mul_comm, γ.rounding_deficit_mul_excess_eq_zero, mul_zero, NNReal.coe_zero]
  rw [star_eq_add_of_orthogonal_certificates hM (B.is_extremal_rounded_profile hM γ) (B.realize_le_of_le_on_interval fun _ =>
      γ.le_rounded_profile) (le fun _ => γ.eventually_ceil_mul_lambda_le)
    (le fun _ => γ.twice_deficit_le_mul_rounded) (le fun μ _ => γ.twice_excess_le_mul_rounded μ)
        (B.realizations_compatible _ _) hOrthogonal
    (sum_certificate_congr_eqv hW (smul _ _) (eqv_refl _) (eqv_refl _)) (sum_certificate_congr_eqv hW' (smul _ _)
        (eqv_refl _) (eqv_refl _))]
  exact ((B.add _ _ _ fun μ => (mul_add _ _ _).trans (add_comm _ _)).coordinateSetoid s).symm
theorem S_sq_eq_rounding_error_integral (γ : BoundedProfile) : (B.weight3 γ).S ^ 2 = γ.roundingErrorIntegral B.m := by
  rw [← EquivariantFiltrationPair.one_smul3 (B.weight3 γ), ← norm_star_eq_S_smul hM _ 1 (embed2 p OnePoint.infty),
      B.star_eq_rounding_error_coordinate hM, norm_coordinate_sq_eq_half,
    ← pairing_self, B.inner_eq_integral_mul, ← integral_div]
  refine B.integral_congr_on_interval fun μ hμ => ?_
  rw [← γ.rounding_excess_add_deficit_sq hμ]
  change ((2 * (γ.roundingExcess.1 μ + γ.roundingDeficit.1 μ) : ℝ≥0) * (2 * (γ.roundingExcess.1 μ +
      γ.roundingDeficit.1 μ) : ℝ≥0) : ℝ) / 2 = _
  push_cast
  ring
private theorem extremal_witness_of_sq_error_eq {γ δ : BoundedProfile} (hδ : (B.weight3 δ).IsExtremal) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p,
    ((p + 1) * γ.1 μ / 2 - δ.1 μ : ℝ) ^ 2 = ((p + 1) * γ.1 μ / 2 - BoundedProfile.geometricCeil p (γ.1 μ) μ) ^ 2) :
    IsExtremalWitness (B.weight3 γ) (B.weight3 δ) := by
  refine ⟨B.realizations_compatible γ δ, hδ, (sq_eq_sq₀ (normOf_nonneg _) dist_nonneg).1 ?_⟩
  change (B.weight3 γ).S ^ 2 = importedHeightGapProof _ _ ^ 2
  have e : γ.roundingErrorIntegral B.m = (∫ μ, ((p + 1) * γ.1 μ - 2 * δ.1 μ : ℝ) ^ 2 ∂B.m) / 2 := by
    rw [← integral_div]
    exact B.integral_congr_on_interval fun μ hμ => by rw [← h μ hμ]; ring
  rw [B.S_sq_eq_rounding_error_integral hM, scaled_coordinate_dist_sq (B.realizations_compatible γ δ), e,
      integral_scaled_sub_sq_eq, pairing_self, pairing_self]
  ring
theorem rounded_profile_extremal_witness (γ : BoundedProfile) : IsExtremalWitness (B.weight3 γ) (B.weight3 γ.roundedProfile) :=
  B.extremal_witness_of_sq_error_eq hM (B.is_extremal_rounded_profile hM γ) fun _ hμ => by rw [γ.coe_rounded_profile hμ]
set_option linter.unusedSectionVars false in
theorem rounding_difference_norm_sq (γ : BoundedProfile) (i) : norm2 (B.level2 γ.roundingExcess γ.roundingDeficit i) ^ 2 =
    γ.roundingErrorIntegral B.m / 2 := by
  rw [profile_difference_norm_sq_eq, BoundedProfile.roundingErrorIntegral, ← integral_div]
  exact B.integral_congr_on_interval fun μ hμ => by rw [← γ.rounding_deficit_sub_excess hμ]; ring
theorem rounded_const_extremal_witness {l l' : ℝ≥0} (h0 : 0 < l) (h : l < l') (h' : l' < p * l) :
    IsExtremalWitness (B.weight3 (BoundedProfile.const l).roundedProfile) (B.weight3 (BoundedProfile.const l').roundedProfile) := by
  refine B.extremal_witness_of_sq_error_eq hM (B.is_extremal_rounded_profile hM _) fun μ hμ => ?_
  have hμ0 := one_pos.trans_le hμ.1
  rw [BoundedProfile.coe_rounded_profile _ hμ, BoundedProfile.coe_rounded_profile _ hμ]
  simp only [BoundedProfile.const]
  rw [BoundedProfile.geometricCeil_idempotent (t := l) h0 hμ0]
  rcases BoundedProfile.geometricCeil_eq_or_mul (p := p) (t := l) (t' := l') h0 hμ0 h h' with e | e
  · rw [e]
  · rw [e]
    ring
theorem star_infty_norm_sq_eq_log_integral (l : ℝ≥0) (hl : 0 < l) : norm2 (X.star l OnePoint.infty) ^ 2 =
    ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂B.m := by
  rw [norm_star_eq_S_smul hM, ← (B.realize_const_eqv_smul l).S hM, B.S_sq_eq_rounding_error_integral hM]
  simp only [BoundedProfile.roundingErrorIntegral, BoundedProfile.const, BoundedProfile.geometricCeil,
      NNReal.coe_eq_zero, hl.ne', ↓reduceIte]
end ProfileRealization

end AuxiliaryTheory.PrimeCoordinates
