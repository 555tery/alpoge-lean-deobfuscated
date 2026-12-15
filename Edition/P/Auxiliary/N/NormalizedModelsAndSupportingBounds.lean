/- Reading edition
Derives metric identities and model laws from normalization, passes supporting
inequalities to limits, and bounds admissible matrix values and heights with identity
columns.
-/

module

public import P.Auxiliary.M.ModelStructuresAndStepSets
import P.Auxiliary.G.GaussianPartitionPathIdentities
import P.Auxiliary.I.IndependentCommonFiltrationShift
import P.Auxiliary.T.TransportEntropyLimitWitnesses
import P.Auxiliary.P.PartitionPathSupportCalculus

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {N : Type} [SizedIndex N] [DecidableEq N]

theorem MetricCone.eq_box_of_dist_double {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {w x y : X}
    (h₁ : dist w ((2 : ℝ≥0) • x) = dist x y) (h₂ : dist w ((2 : ℝ≥0) • y) = dist x y) : w = x ⊞₂ y := by
  have hHalfDistDouble : (1 / 2 : ℝ) * dist ((2 : ℝ≥0) • x) ((2 : ℝ≥0) • y) = dist x y := by
    rw [MetricCone.dist_smul_smul, NNReal.coe_ofNat]
    ring
  rw [box, mid, MetricCone.smul_geodesic _ _ _ (by norm_num)]
  exact eq_geodesic_of_dist_le (by norm_num) (by rw [hHalfDistDouble, dist_comm, h₁]) (by rw [h₂, ← hHalfDistDouble]; norm_num)
theorem GaussianStepIntersections.normalized_model_identities {K : Type} [Field K] {M : FiniteRankModel.{u} K} (hm : M.mass2 = 1) {Q : PartitionPath N → Prop}
    (hQ : ChainClosure Q) {F : PartitionPath N → M.F} (h : GaussianStepIntersections Q F) :
    F PartitionPath.topPath = 0 ∧ (∀ x, Q x → (F x).mean2 = 0 ∧ norm2 (F x) = x.norm ∧
      (∀ b, FiniteRankModel.size2 ((F x).step b) = scaledGaussianTail x.norm b) ∧
      ∀ ξ : ℝ≥0, ξ ≠ 0 → F (x.scale_transfer_props ξ) = ξ • F x) ∧
    ∀ I x x', Q x → Q x' → PartitionPath.Comparable3 I x x' →
      pairing2 (F x) (F x') = PartitionPath.quantileInner I x x' ∧ dist (F x) (F x') = PartitionPath.quantileDist I x x' ∧
      ∀ ϑ, integratedColumnDimension F (Scheme2.pair2 x x' ϑ) = ϑ + gaussianHinge (PartitionPath.quantileDist I x x') ϑ := by
  refine ⟨TransportEntropy.embed_base_eq_zero h hQ.zero, fun x hx => ?_, fun I x x' hx hx' hc =>
    ⟨TransportEntropy.inner_eq_integral_mul h hx hx' hc, TransportEntropy.dist_eq2 h hx hx' hc, TransportEntropy.integratedColumnDimension_pair h hm hx hx' hc⟩⟩
  obtain ⟨I, hI⟩ := hQ.plus hx
  exact ⟨TransportEntropy.state_comparison_of_same_subset h hx hI, TransportEntropy.norm_eq2 h hx hI, TransportEntropy.val_step_embed h hx hI, fun _ => TransportEntropy.scale_eq_smul h hQ hx⟩
private theorem lift_preserves_chain {I : Finset N} {x : PartitionPath N} (hx : x.ImportedChain) (h : x.Adapted2 I) {ϱ : ℝ} (hGammaLe10 : 0 ≤ ϱ) :
    (x.lift ϱ I).ImportedChain :=
  ⟨⟨I, h.lift hGammaLe10⟩, fun t ht => by
    rw [PartitionPath.lift, ite_eq_left ht, PartitionPath.joinAt, hx.2 _ (by linarith), bot_sup_eq, PartitionQuantiles.agreeOn_inf_agreeOff]⟩
theorem PointModel.map_lift_eq_box (m : PointModel N) {I : Finset N} {x : PartitionPath N} (hx : x.ImportedChain) (h : x.Adapted2 I) (ϱ : ℝ≥0) :
    m.F (x.lift ϱ I) = (ϱ • m.F (PartitionPath.F (agreeOn I))) ⊞₂ m.F x := by
  have below := (h.compatible_lifts_and_steps ϱ.2 le_rfl).1
  have top := (h.compatible_lifts_and_steps le_rfl le_rfl).2.1
  rw [h.lift_zero] at below top
  exact TransportEntropy.map_box_of_quantile_inner_add m.normal (lift_preserves_chain hx h ϱ.2) hx (PartitionPath.admissible_F (I := I) le_rfl) below
    (h.compatible_lifts_and_steps ϱ.2 le_rfl).2.1 top fun u hu => PartitionPath.pairing_lift_left h hu ϱ.2
theorem PointModel.rep (m : PointModel N) : DegreeCompatible PartitionPath.ImportedChain (integratedColumnDimension m.F) m.M m.F :=
  ⟨m.mass, (GaussianStepIntersections.normalized_model_identities m.mass admissible_chain_closure m.normal).1, fun _ _ => rfl⟩
private theorem PointModel.eval_move_eq (m : PointModel N) {ρ κ : Type} [Fintype ρ] [Fintype κ] (s : Scheme2 N ρ κ)
    (g : Equiv.Perm (Config N)) (hs : ∀ i, (s.x i).ImportedChain) (hg : IsLocalRenaming g) :
    integratedColumnDimension m.F (s.mapPaths (PartitionPath.move g)) = integratedColumnDimension m.F s := by
  rw [integrated_column_dimension_eq_integral, integrated_column_dimension_eq_integral]
  refine integral_congr_ae (.of_forall fun b => ?_)
  exact congrArg (· - _) (m.move s.v s.x (fun i => b - s.β i) g hs hg)
private theorem PointModel.eval_add_disjoint_eq (m : PointModel N) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    (s : Scheme2 N ρ κ) (I I' : Finset N) (x' : PartitionPath N) (hs : s.IsStandard PartitionPath.ImportedChain) (on : s.On2 I) (hx' : x'.ImportedChain)
    (hOnOther : x'.Adapted2 I') (hd : Disjoint I I') : integratedColumnDimension m.F (s.mapPaths fun x => x.add x') = integratedColumnDimension m.F s := by
  have box := TransportEntropy.integral_box_independent_common m.mass hs.2 (m.prod.linear_independent_of_cover hd) (SubmoduleModel.closed_generated _) (SubmoduleModel.closed_generated _)
    (y := fun i => m.F (s.x i)) (z := m.F x') (fun i a => .gen ⟨_, a, hs.1 i, on i, rfl⟩)
    (fun a => .gen ⟨_, a, hx', hOnOther, rfl⟩) s.β
  rw [TransportEntropy.state_comparison_of_same_subset m.normal hx' hOnOther, mul_zero, add_zero] at box
  rw [integrated_column_dimension_eq_integral, integrated_column_dimension_eq_integral, ← box]
  simp only [Scheme2.mapPaths, fun i => m.add I I' _ _ (hs.1 i) hx' (on i) hOnOther hd]
private theorem PointModel.additionLawsExistIff (m : PointModel N) : BoxEstimates PartitionPath.ImportedChain (integratedColumnDimension m.F) where
  add := integrated_column_dimension_sum m.mass _ _
  diag x β hx := by
    rw [integrated_column_dimension_eq_integral]
    refine (identity_column_integral_eq_sum m.mass _ β).trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [show (Scheme2.diagonal2 x β).x j = x j from rfl, TransportEntropy.state_comparison_of_same_subset m.normal (hx j) (hx j).1.choose_spec, zero_add]
  mono := column_dimension_le_of_factorization m.mass _ _
  degree_blockSum_ge := column_dimension_sum_le_glue m.mass _ _
  move s g hs := m.eval_move_eq s g hs.1
  context := m.eval_add_disjoint_eq
  raise := column_dimension_add_constant_shift m.mass _ _
theorem PointModel.isModelIff (m : PointModel N) : importedIsModel PartitionPath.ImportedChain (integratedColumnDimension m.F) m.Δ where
  additionLawsExistIff := m.additionLawsExistIff
  transfer_prime_family_laws := m.transfer_prime_family_laws
  unit s i q hq _ _ := column_dimension_scale_column m.mass _ s i q hq
  scale s ξ hξ hs := by
    lift ξ to ℝ≥0 using hξ.le
    have smul : ∀ i, m.F ((s.x i).scale_transfer_props ξ) = ξ • m.F (s.x i) := fun i =>
      TransportEntropy.scale_eq_smul m.normal admissible_chain_closure (hs.1 i) (NNReal.coe_pos.1 hξ).ne'
    rw [integrated_column_dimension_eq_integral, integrated_column_dimension_eq_integral, ← column_integral_smul m.mass hs.2]
    simp only [Scheme2.scale_transfer_props, smul]
  convex s hs := (convex_on_column_integral_shifts m.mass hs.2 fun i => m.F (s.x i)).congr fun β _ => (integrated_column_dimension_eq_integral m.F (s.withShifts β)).symm
  pair _ _ _ ϑ hx hx' hc := TransportEntropy.integratedColumnDimension_pair m.normal m.mass hx hx' hc ϑ

theorem exists_support_of_tendsto {I : Type*} (l : Filter I) [l.NeBot] {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) (β₀ : κ → ℝ) (J : I → (κ → ℝ) → ℝ) (J' : (κ → ℝ) → ℝ) (d : I → ℝ) (d' : ℝ)
    (hIndexJ : ∀ β, Tendsto (fun i => J i β) l (𝓝 (J' β))) (hd : Tendsto d l (𝓝 d'))
    (h : ∀ᶠ i in l, ∀ ε > 0, ∃ sh w, (∀ β, J i β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J i β) ∧ IsTransport v sh w ∧
      d i ≤ transportEntropy v w + ε) :
    ∃ sh w, (∀ β, J' β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J' β) ∧ IsTransport v sh w ∧ d' ≤ transportEntropy v w := by
  refine TransportEntropy.exists_transport_of_tendsto (l := l ×ˢ 𝓝[>] (0 : ℝ)) (J := fun p => J p.1) (d := fun p => d p.1)
    (e := Prod.snd) (fun β => (hIndexJ β).comp tendsto_fst) (hd.comp tendsto_fst)
    (tendsto_snd.mono_right nhdsWithin_le_nhds) ?_
  filter_upwards [tendsto_fst.eventually h, tendsto_snd.eventually self_mem_nhdsWithin] with p hp hε using hp _ hε
theorem exists_matrix_value_upper_bound {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) :
    ∃ C : ℝ, ∀ sh w, IsTransport v sh w → transportEntropy v w ≤ C :=
  let ⟨C, hC⟩ := TransportEntropy.isCompact_unitCube.bddAbove_image (TransportEntropy.continuous_transportEntropy2 v).continuousOn
  ⟨C, fun _ w h => hC ⟨w, TransportEntropy.mem_of_transport h, rfl⟩⟩
theorem unit_bool_value_le_log_two {sh : Bool → ℝ} {w : Matrix Unit Bool ℝ} (h : IsTransport (fun _ _ => 1) sh w) :
    transportEntropy (fun (_ : Unit) (_ : Bool) => 1) w ≤ Real.log 2 := by
  have row : w () false = 1 - w () true := by linarith [h.row (), Fintype.sum_bool (w ())]
  simpa [transportEntropy, row, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub] using
    Real.binEntropy_le_log_two (p := w () true)
theorem BoxEstimates.sum_weights_le_of_identity_columns {Q : PartitionPath N → Prop} {f : Functional N} (h : BoxEstimates Q f) {ρ κ : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] (s : Scheme2 N ρ κ) (c : ρ → κ) (hs : s.IsStandard Q)
    (hc : ∀ j j', s.v j' (c j) = if j' = j then 1 else 0) : ∑ j, s.β (c j) ≤ f s := by
  classical
  rw [← h.diag (fun j => s.x (c j)) _ fun j => hs.1 _]
  refine h.mono s _ 1 1 (.of fun i j => if i = c j then 1 else 0) hs
    ⟨fun j => hs.1 _, fun j => ⟨j, fun _ => rfl⟩⟩ (one_mul _) (one_mul _) ?_ fun i j hq => ?_
  · ext j' j
    simp [Scheme2.diagonal2, Matrix.mul_apply, Matrix.one_apply, hc]
  · obtain rfl : i = c j := by simpa using hq
    exact ⟨rfl, le_rfl⟩

end AuxiliaryTheory
