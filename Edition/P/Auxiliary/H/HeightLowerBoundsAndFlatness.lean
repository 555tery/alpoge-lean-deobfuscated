/- Reading edition
Uses small parameter choices and local approximations to show weighted inner-product
functionals are bounded by the height, computes heights of combinations exactly, and
deduces flatness of the whole space for positive depth.
-/

module

public import P.Auxiliary.C.CongruenceDistanceBoundsForSmallFamilies
public import P.Auxiliary.L.LinearCombinationScaleAndModuliBounds
import P.Auxiliary.L.LocalPointApproximationByBlocks

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

private theorem exists_secondErrorBound_small (n : ℕ) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, 0 < r ∧ secondErrorBound n r ≤ 1 ∧ c * secondErrorBound n r ≤ ε := by
  have h : Tendsto (fun r => c * secondErrorBound n r) atTop (𝓝 0) := by simpa using (tendsto_family_error_zero n).const_mul c
  exact ((eventually_gt_atTop 0).and (((tendsto_family_error_zero n).eventually_le_const one_pos).and
    (h.eventually_le_const hε))).exists

private theorem exists_small_param (M A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℝ, 0 < v ∧ v * M ≤ ε ∧ A * v ^ (1 / 4 : ℝ) ≤ ε := by
  have h₁ : Tendsto (fun v : ℝ => v * M) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun v : ℝ => v * M).tendsto' 0 0 (by simp)
  have h₂ : Tendsto (fun v : ℝ => A * v ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 0) :=
    (by fun_prop (disch := norm_num) : Continuous fun v : ℝ => A * v ^ (1 / 4 : ℝ)).tendsto' 0 0 (by simp)
  have h := ((h₁.eventually_le_const hε).and (h₂.eventually_le_const hε)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  exact (eventually_mem_nhdsWithin.and h).exists

private theorem rpow_three_quarters_le {m v T : ℝ} (hm : 0 ≤ m) (hWitness : 0 < v) (h : m * v ≤ T) :
    m ^ (3 / 4 : ℝ) * v ≤ T ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
  have split : v = v ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hWitness]
    norm_num
  conv_lhs => rw [split, ← mul_assoc, ← Real.mul_rpow hm hWitness.le]
  gcongr

namespace HeightEstimateModel
variable {R : GrowthScale} {a b c : ℕ → ℕ} (W : HeightEstimateModel R a b c)
set_option linter.unusedVariables false in
theorem exists_local_approx (hn : 0 < R.n) (d : Datum3 R) : ∃ C : ℝ, ∀ (N : ℕ → ℕ), R.ExpBounded (constantLift N) →
    (∀ i, 0 < N i) → ∀ ε > 0,
    ∃ τ : W.toHeightModel.LocalPointData, (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (N i)) ∧ τ.bound ≤ ε ∧
      τ.m * τ.𝔞 ≤ C ∧ ∀ x, W.heightFunctional d x - ε * norm2 x ≤ τ.auxiliary_structure_of_components x := by
  set T := ∑ k, d.t k
  set M := ∑ k, norm2 (BlockLocalApproximation.logDeriv2 W d k)
  set s := √W.toHeightModel.topGram
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => dist_nonneg
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  refine ⟨T * (M + s), fun N hN hNAux ε hε => ?_⟩
  obtain ⟨r, hr, hr₁, hr₂⟩ := exists_secondErrorBound_small R.n (T * s) (half_pos hε)
  obtain ⟨v, hWitness, hv₁, hv₂⟩ := exists_small_param M (5 * T ^ (3 / 4 : ℝ) * (M + s)) (half_pos hε)
  obtain ⟨τ, off, count, hTauSpec, auxiliary_structure_of_components⟩ :=
      BlockLocalApproximation.exists_local_data_approx_blocks W d hN hNAux hr hWitness
  have hTauLe4 : τ.𝔞 ≤ v * (M + s) := by
    rw [hTauSpec]
    gcongr
    exact mul_le_of_le_one_left hs hr₁
  refine ⟨τ, fun k => Eventually.of_forall (off k), ?_, ?_, fun x => le_trans ?_ (auxiliary_structure_of_components x)⟩
  · calc τ.bound ≤ 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * (v * (M + s)) := by
          rw [HeightModel.LocalPointData.bound]
          gcongr
      _ = 5 * ((τ.m : ℝ) ^ (3 / 4 : ℝ) * v) * (M + s) := by ring
      _ ≤ 5 * (T ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ)) * (M + s) := by
          gcongr 5 * ?_ * _
          exact rpow_three_quarters_le τ.m.cast_nonneg hWitness count
      _ ≤ ε := by linarith
  · calc τ.m * τ.𝔞 ≤ τ.m * (v * (M + s)) := by gcongr
      _ = τ.m * v * (M + s) := by ring
      _ ≤ T * (M + s) := by gcongr
  · gcongr
    linarith

theorem weightedInner_le_height (hn : 0 < R.n) (d : Datum3 R) (x : W.X) : W.heightFunctional d x ≤ W.D x := by
  obtain ⟨C, hC⟩ := W.exists_local_approx hn d
  have hx : 0 ≤ norm2 x := dist_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨τ, -, bound, -, auxiliary_structure_of_components⟩ := hC 1 (GrowthScale.exponential_bound_const 1) (fun _ =>
      one_pos) (δ / (2 * norm2 x + 1)) (by positivity)
  have small : δ / (2 * norm2 x + 1) * (2 * norm2 x) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    gcongr
    linarith
  linarith [W.bound3 τ x, auxiliary_structure_of_components x, mul_le_mul_of_nonneg_right bound hx]

theorem sum_weighted_inner_le_height (hn : 0 < R.n) {σ : Type} [Fintype σ] {Z : σ → IntegerProcess} {z : σ → ℕ → ℝ}
    (h : ∀ α, R.BoxLaw (Z α) (z α)) {t : σ → ℝ}
    (ht : ∀ α, 0 ≤ t α ∧ t α ≤ R.budget (z α)) (hu : R.UniformResiduesBelowDepth Z t) (x : W.X) :
    ∑ α, t α * pairing2 x (W.toHeightModel.ζ 1 (Z α)) ≤ W.D x := by
  classical
  let e : ∀ k : {α // 0 < t α}, Unit ≃ {α // id α = k} := fun k =>
    ⟨fun _ => ⟨k, rfl⟩, fun _ => (), fun _ => rfl, fun α => Subtype.ext α.2.symm⟩
  have hCoordFamily : ∀ k : {α // 0 < t α}, R.JointBoxLaw (fun α : {α // id α = k} => Z α.1) fun α => z α.1 := fun k => by
    convert GrowthScale.JointBoxLaw.comp (h k) (e k).symm.toEmbedding using 2 with α α
    exacts [congrArg (fun β => Z β.1) α.2, congrArg (fun β => z β.1) α.2]
  let d : Datum3 R :=
    { σ := {α // 0 < t α}, ι := {α // 0 < t α}, matrixBlock := id, Z := fun α => Z α, z := fun α => z α,
      t := fun α => t α, t_pos := fun k => k.2, hCoordFamily := hCoordFamily
      card := fun k => (Finset.card_le_one.2 fun α hα β hβ =>
        (Finset.mem_filter.1 hα).2.trans (Finset.mem_filter.1 hβ).2.symm).trans one_le_two
      lowerLt := fun α => α.2.trans_le (ht α).2
      exists_uniform_multiplier_of_lifts := fun Q h1 hQ => hu.comp (fun α => (h α).1 ()) (Function.Embedding.subtype _) Q h1
        (fun k => (hQ k).1) fun k => Or.inr (hQ k).2 }
  refine le_trans (le_of_eq ?_) (W.weightedInner_le_height hn d x)
  rw [← Finset.sum_filter_of_ne (p := fun α => 0 < t α) fun α _ hα =>
    (ht α).1.lt_of_ne' (left_ne_zero_of_mul hα), Finset.sum_subtype _ (p := fun α => 0 < t α) (by simp)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← W.toHeightModel.combination_reindex_equiv (HeightModel.StructuralData.of_joint_box_law (hCoordFamily k)) (e k)]
  rfl

theorem height_combination_eq_sum (hn : 0 < R.n) {σ : Type} [Fintype σ] {Z : σ → IntegerProcess} {z} (h :
    R.JointBoxLaw Z z) (w : σ × Fin R.n → ℝ≥0) :
    W.D (W.K Z w) = ∑ α, mass2 R.n W.κ (fun j => w (α, j)) * R.budget (z α) := by
  refine le_antisymm (W.toHeightModel.height_combination_le_sum h.coordinate2 h.prime_power_equidistribution w) (le_trans (le_of_eq ?_)
    (W.sum_weighted_inner_le_height hn h.coordinate2 (fun α => ⟨(h.2.1 α).budget_mem_Ico.1, le_rfl⟩) h.modular_uniform_below_budget _))
  exact Finset.sum_congr rfl fun α _ => by rw [W.toHeightModel.gram_combination_zeta_eq_mass
      (HeightModel.StructuralData.of_joint_box_law h), mul_comm]

theorem flat_univ_of_depth_pos (hn : 0 < R.n) {𝔭 : Place2} (h : 𝔭.withinBounds R) (hd : 0 < 𝔭.depth R) :
    W.toHeightModel.DefectFreeFamilies 𝔭 Set.univ := by
  intro σ _ Z z hJointBoxLaw _
  have hGradedFamily := HeightModel.StructuralData.of_joint_box_law hJointBoxLaw
  refine W.toHeightModel.isFlat_of_additive_height h hd ?_
  rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩ t
  rw [← W.toHeightModel.combination_smul hGradedFamily, ← W.toHeightModel.combination_add hGradedFamily,
      W.height_combination_eq_sum hn hJointBoxLaw, W.height_combination_eq_sum hn hJointBoxLaw,
      W.height_combination_eq_sum hn hJointBoxLaw,
    ← Finset.sum_add_distrib]
  simp only [mass2, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]
end HeightEstimateModel

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
