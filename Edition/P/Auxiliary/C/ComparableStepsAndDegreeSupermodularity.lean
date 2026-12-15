/- Reading edition
Combines additivity for comparable filtration steps with limits of normalized degree
defects to prove supermodularity of adjusted degree with a nonnegative prime-weighted
correction.
-/

module

public import P.Filtrations.U.UltralimitCenteredSubspaceIndicators
import P.Auxiliary.B.BoxSumAdditivityOfStepFiltrations
import P.Auxiliary.C.ConeNormalizationGrowthEstimates
import P.Auxiliary.U.UltralimitRepresentatives
import P.Auxiliary.W.WeightedLocalDegreeDefectBound

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm
open MetricCone ValuedLattice

namespace FinitePlace2
variable {R : GrowthScale} {S : FinitePlace2 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.SubmoduleSequence}

theorem box_steps_and_sum_of_comparable {y y' : S.A.M.F} {ρ ρ' : ℕ} (h : LocalModels.IsIntegerStep y ρ) (h' : LocalModels.IsIntegerStep y' ρ')
    (hc : StepsComparable y y') (φ : S.A.M.Sub Unit → ℝ) :
    LocalModels.IsIntegerStep (y ⊞₂ y') (ρ + ρ') ∧ ∑ i ∈ Finset.Ioc (-((ρ + ρ' : ℕ) : ℤ)) (ρ + ρ' : ℕ), φ ((y ⊞₂ y').step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + ∑ i ∈ Finset.Ioc (-(ρ' : ℤ)) ρ', φ (y'.step i) :=
  ⟨h.box h', BoxAdditivity.sum_steps_box_eq h h' hc φ⟩

theorem DegreeCompatible.height_box_eq_add_of_comparable (h : S.DegreeCompatible y x.1) (h' : S.DegreeCompatible y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), StepsComparable (y i) (y' i)) : S.ht (fun i => y i ⊞₂ y' i) = S.ht y + S.ht y' := by
  obtain ⟨ρ, component2, -⟩ := h.1.range
  obtain ⟨ρ', hRho, -⟩ := h'.1.range
  refine ultrafilterLimit_eq_of_tendsto (((IsAdmissibleExtension.tendsto_height_and_nonneg h.1).1.add (IsAdmissibleExtension.tendsto_height_and_nonneg h'.1).1).congr' ?_)
  filter_upwards [hc] with i hi
  rw [BoxAdditivity.height_box_le_add S.d (h.1.fin i) (h'.1.fin i) (component2 i) (hRho i) hi, add_div]

private theorem DegreeCompatible.exists_truncation_approx (h : S.DegreeCompatible y x.1) (a : ℕ) : ∃ w, S.DegreeCompatible w (S.truncate2 a x).1 ∧
    (∀ i, LocalModels.IsIntegerStep (w i) (2 * a * S.lam i)) ∧ ∀ i, BoxAdditivity.StepsIn (w i) (y i) := by
  obtain ⟨ρ, component2, -⟩ := h.1.range
  obtain ⟨v, hWitness, le, close, -⟩ := DegreeCompatible.truncate2 h a
  choose w fin hD controlled_approx_of_same_point int steps using fun i => BoxAdditivity.exists_truncation_approx S.d (h.1.fin i) (component2 i) (a * S.lam i)
  have boundedBy_dual : ∀ i, LocalModels.IsIntegerStep (w i) (2 * a * S.lam i) := fun i => by
    simpa only [NNReal.coe_mul, NNReal.coe_natCast, ← Nat.cast_mul, Nat.ceil_natCast, mul_assoc] using int i
  refine ⟨w, (UltralimitRepresentation.represents_of_close hWitness fin boundedBy_dual ?_ (FiltrationApproximation.tendsto_div_lambda_of_bounded S (c := 5) (.of_forall fun i => ?_))
    (c := S.ht y) fun ε hε => ?_).1, boundedBy_dual, steps⟩
  · simpa only [Nat.cast_mul] using (FiltrationApproximation.lambda_isBigO_J_tenth S).const_mul_left ((2 : ℕ) * a : ℝ)
  · rw [abs_of_nonneg dist_nonneg]
    linarith [dist_triangle_right (v i) (w i) ((y i).truncate2 (a * S.lam i)).center2, close i, controlled_approx_of_same_point i]
  · filter_upwards [(IsAdmissibleExtension.tendsto_height_and_nonneg h.1).1.eventually_le_const (lt_add_of_pos_right _ hε), FiltrationApproximation.eventually_pos_lam_sq_mul_J S]
      with i hi pos
    exact (div_le_div_of_nonneg_right (hD i) pos.le).trans hi

private theorem tendsto_laurentCorrection_basePairing {w : ℕ → S.A.M.F} (h : S.DegreeCompatible y x.1) (hw : S.DegreeCompatible w z.1) {ρ r : ℕ → ℕ} {c : ℕ}
    (int : ∀ i, LocalModels.IsIntegerStep (y i) (ρ i)) (boundedBy_dual : ∀ i, LocalModels.IsIntegerStep (w i) (r i)) (hρ : ∀ i, ρ i ≤ c * S.lam i)
    (hr : ∀ i, r i ≤ c * S.lam i) :
    Tendsto (fun i => S.d.laurentVolumeCorrection (y i) (w i) (ρ i) (r i) (u₀ R i) / ((S.lam i : ℝ) ^ 2 * Real.log (u₀ R i)))
      (R.U : Filter ℕ) (𝓝 (S.basePairing x z)) := by
  have ok : (P₀ R).withinBounds R := inf_u0_withinBounds_and_depth.1
  have lim := (S.infinite_stage_factor_spec ok).laurentVolumeCorrection x z y w ρ r c (fun i => u₀ R i) 1 h hw ?_ (tendsto_const_nhds.congr' ?_)
  · rwa [one_smul] at lim
  · filter_upwards [ok.1] with i hi
    refine ⟨int i, boundedBy_dual i, by exact_mod_cast hρ i, by exact_mod_cast hr i, ?_⟩
    rw [Nat.abs_cast]
    exact_mod_cast one_le_two.trans hi
  · filter_upwards [ok.eventually_log_pos] with i hi
    rw [Rat.cast_natCast, Nat.abs_cast, NNReal.coe_one]
    exact (div_self hi.ne').symm

private theorem basePairing_truncate_box_add (h : S.DegreeCompatible y x.1) (h' : S.DegreeCompatible y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), StepsComparable (y i) (y' i)) (z : S.X) (a : ℕ) :
    S.basePairing (S.truncate2 a x ⊞ S.truncate2 a x') (S.truncate2 a z) =
      S.basePairing (S.truncate2 a x) (S.truncate2 a z) + S.basePairing (S.truncate2 a x') (S.truncate2 a z) := by
  obtain ⟨v, hWitness, int, steps⟩ := h.exists_truncation_approx a
  obtain ⟨v', hv', boundedBy_dual, steps'⟩ := h'.exists_truncation_approx a
  obtain ⟨w, hw, hBoxBound, -⟩ := (S.rep_spec2 z).exists_truncation_approx a
  have hScaleLe : ∀ i, 2 * a * S.lam i ≤ 4 * a * S.lam i := fun i => by gcongr; norm_num
  have hBoxBound2 := tendsto_laurentCorrection_basePairing (x := S.truncate2 a x ⊞ S.truncate2 a x') (hWitness.box hv').1 hw (c := 4 * a)
    (fun i => (int i).box (boundedBy_dual i)) hBoxBound (fun i => le_of_eq (by ring)) hScaleLe
  refine tendsto_nhds_unique hBoxBound2 (((tendsto_laurentCorrection_basePairing hWitness hw int hBoxBound hScaleLe hScaleLe).add
    (tendsto_laurentCorrection_basePairing hv' hw boundedBy_dual hBoxBound hScaleLe hScaleLe)).congr' ?_)
  filter_upwards [hc] with i hi
  rw [BoxAdditivity.laurentVolumeCorrection_box_add S.d (int i) (boundedBy_dual i) ((steps i).comparable_of_steps_from (steps' i) hi), add_div]

theorem DegreeCompatible.basePairing_box_add_of_comparable (h : S.DegreeCompatible y x.1) (h' : S.DegreeCompatible y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), StepsComparable (y i) (y' i)) (z : S.X) : S.basePairing (x ⊞ x') z = S.basePairing x z + S.basePairing x' z := by
  have additionLawsExistIff := S.additionLawsExistIff (inf_u0_withinBounds_and_depth (R := R)).1
  have clip : ∀ x : S.X, Tendsto (fun a : ℕ => S.truncate2 a x) atTop (𝓝 x) := fun x =>
    (S.tendsto_truncate2 x).comp tendsto_natCast_atTop_atTop
  have point := (additionLawsExistIff.continuous_map3.tendsto z).comp (clip z)
  have box : Tendsto (fun a : ℕ => S.truncate2 a x ⊞ S.truncate2 a x') atTop (𝓝 (x ⊞ x')) :=
    (GramCone.continuous_box.tendsto (x, x')).comp (f := fun a : ℕ => (S.truncate2 a x, S.truncate2 a x'))
      ((clip x).prodMk_nhds (clip x'))
  exact tendsto_nhds_unique (additionLawsExistIff.tendsto_pairing2 box point)
    (((additionLawsExistIff.tendsto_pairing2 (clip x) point).add (additionLawsExistIff.tendsto_pairing2 (clip x') point)).congr fun a =>
      (basePairing_truncate_box_add h h' hc z a).symm)

private theorem weighted_join_defect_nonneg (U U' : S.A.M.Sub Unit) :
    0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.localJoinDefect ℓ U U' :=
  tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

private theorem eventually_one_le_scale_product : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ S.lam i * R.J i :=
  S.eventually_one_le_lam_and_J.mono fun _ hi => one_le_mul_of_one_le_of_one_le hi.1 hi.2

theorem AdmissibleSubspaceSequence.tendsto_normalized_join_defect (h : S.AdmissibleSubspaceSequence T) (h' : S.AdmissibleSubspaceSequence T') : Tendsto (fun i =>
    (∑' ℓ : Nat.Primes, Real.log ℓ * S.A.localJoinDefect ℓ (T i) (T' i)) / (S.lam i * R.J i)) (R.U : Filter ℕ)
    (𝓝 (S.joinDefect T T')) := by
  obtain ⟨C, hC⟩ := h.deg
  obtain ⟨C', hC'⟩ := h'.deg
  refine tendsto_ultrafilterLimit_of_bounded R.U (C := C + C' + 4) ?_
  filter_upwards [hC, hC', eventually_one_le_scale_product (S := S)] with i hi hi' one
  have sup := S.d.sup_left (h.word i) (h'.word i)
  rw [Fintype.card_unit, Nat.cast_one] at sup
  rw [abs_of_nonneg (div_nonneg (weighted_join_defect_nonneg _ _) (by linarith)), div_le_iff₀ (by linarith)]
  linarith [S.d.nonpos _ ((h.word i).sup (h'.word i)), S.d.nonpos _ ((h.word i).inf (h'.word i))]

theorem AdmissibleSubspaceSequence.joinDefect_nonneg (h : S.AdmissibleSubspaceSequence T) (h' : S.AdmissibleSubspaceSequence T') : 0 ≤ S.joinDefect T T' :=
  ge_of_tendsto (h.tendsto_normalized_join_defect h') ((eventually_one_le_scale_product (S := S)).mono fun _ one =>
    div_nonneg (weighted_join_defect_nonneg _ _) (by linarith))

private theorem AdmissibleSubspaceSequence.tendsto_indicator_box_degree_defect (h : S.AdmissibleSubspaceSequence T) (h' : S.AdmissibleSubspaceSequence T') :
    Tendsto (fun i => S.d.boxDegreeDefect (S.shiftedIndicator T i) (S.shiftedIndicator T' i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (S.degree4 (T ⊔ T') + S.degree4 (T ⊓ T') - S.degree4 T - S.degree4 T' - S.joinDefect T T')) := by
  refine ((((((h.sup2 h').tendsto_normalized_degree.add (h.inf2 h').tendsto_normalized_degree).sub h.tendsto_normalized_degree).sub h'.tendsto_normalized_degree).sub
    (h.tendsto_normalized_join_defect h'))).congr' ?_
  filter_upwards [S.eventually_one_le_lam] with i one
  rw [shiftedIndicator, shiftedIndicator, BoxAdditivity.boxDegreeDefect_scaled_indicator S.d (h.word i) (h'.word i), NNReal.coe_natCast, sq, mul_assoc,
    mul_div_mul_left _ _ (by linarith)]
  simp only [← add_div, ← sub_div, Pi.sup_apply, Pi.inf_apply]

private theorem indicator_steps_comparable_of_le (le : T' ≤ T) (i : ℕ) : StepsComparable (S.shiftedIndicator T i) (S.shiftedIndicator T' i) :=
  ((BoxAdditivity.stepsIn_smul _ _).translate2 _).comparable_of_steps_from ((BoxAdditivity.stepsIn_smul _ _).translate2 _) (BoxAdditivity.indicator_comparable_of_le (le i))

theorem AdmissibleSubspaceSequence.adjustedDegree_supermodular (h : S.AdmissibleSubspaceSequence T) (h' : S.AdmissibleSubspaceSequence T') (z : S.X) :
    S.adjustedDegree z T + S.adjustedDegree z T' + S.joinDefect T T' ≤ S.adjustedDegree z (T ⊔ T') + S.adjustedDegree z (T ⊓ T') := by
  have col := infinite_defect_le_limit (c := 1) inf_u0_withinBounds_and_depth.1 rfl (S.exists_geometric_base_change.ν (P₀ R) z) h.shiftedIndicator_represents h'.shiftedIndicator_represents
    (fun i => (one_mul (S.lam i)).symm ▸ shiftedIndicator_isIntegerStep T i) (fun i => (one_mul (S.lam i)).symm ▸ shiftedIndicator_isIntegerStep T' i)
    (.of_forall fun _ => le_rfl) (h.tendsto_indicator_box_degree_defect h')
  rw [inf_u0_withinBounds_and_depth.2, one_mul, h.subspace_add_eq_sup_add_inf h'] at col
  have chain := (h.sup2 h').shiftedIndicator_represents.basePairing_box_add_of_comparable (h.inf2 h').shiftedIndicator_represents (.of_forall (indicator_steps_comparable_of_le inf_le_sup)) z
  change S.basePairing _ z + S.basePairing _ z - S.basePairing _ z ≤ _ at col
  simp only [adjustedDegree]
  linarith

theorem scale_transfer_props (S : FinitePlace2 R) : S.exists_geometric_base_change.InfiniteDepthScaling := by
  intro u u' ξ hXi x z hu hu' e
  have size : R.budget (fun i => Real.log (u₀ R i / (1 : ℕ))) = 1 := by
    simp only [Nat.cast_one, div_one]
    exact inf_u0_withinBounds_and_depth.2
  have hDepth : ∀ {u : ℕ → ℕ} (ξ 𝔡 : ℝ≥0), (Place2.inf u).withinBounds R → (𝔡 : ℝ) = (Place2.inf u).depth R →
      (Place2.inf u).depth R * (S.stageFactor _).busemannSlope x ((S.stageFactor (.inf u)).ν (ξ • z)) =
        S.logRatioPairing (fun _ => 1) (u₀ R) x ((ξ * 𝔡) • z) := fun {u} ξ 𝔡 hu hDualNeZero => by
    have ne : 𝔡 ≠ 0 := (NNReal.coe_pos.1 (hDualNeZero ▸ hu.2.2 u rfl)).ne'
    rw [S.laurent_limit_eq_depth_mul_pairing (c := u₀ R) (fun i => ⟨one_pos, Nat.ceil_pos.2 (Real.exp_pos _)⟩) inf_u0_withinBounds_and_depth.1.2.1 u 𝔡⁻¹ x _ hu
      (by rw [size, ← hDualNeZero, ← NNReal.coe_mul, inv_mul_cancel₀ ne, NNReal.coe_one]), ← mul_smul, mul_comm ξ,
      inv_mul_cancel_left₀ ne]
  lift (Place2.inf u).depth R to ℝ≥0 using (hu.2.2 u rfl).le with 𝔡 hDualNeZero
  lift (Place2.inf u').depth R to ℝ≥0 using (hu'.2.2 u' rfl).le with depthVal hDepthEq
  rw [hDualNeZero, hDepthEq]
  refine (hDepth ξ 𝔡 hu hDualNeZero).trans (Eq.trans ?_ (hDepth hXi depthVal hu' hDepthEq).symm)
  rw [show ξ * 𝔡 = hXi * depthVal by exact_mod_cast e]

end FinitePlace2
end AuxiliaryTheory.EffectiveMixedShimuraModelForm
