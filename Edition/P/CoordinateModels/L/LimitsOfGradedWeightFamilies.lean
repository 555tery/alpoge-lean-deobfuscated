/- Reading edition
Constructs level functions as limits of graded approximations and proves their Gram
formulas, symmetry, unit invariance, shift relations and agreement with existing graded
families.
-/

module
public import P.CoordinateModels.G.GradedWeightFamilyApproximation
import P.PrimeCoordinates.P.PrimePowerReductionAndLevelLifts

@[expose] public section
open Filter Topology
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.GradedWeightFamilies
open MetricCone PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {n j j' : ℕ}

structure GradedApproximationSequence (D : WeightedSupportSystem W) (γ : ℝ → ℝ≥0) where
  δ : ℕ → ℝ → ℝ≥0
  X : ℕ → ∀ j, LevelFunction W j
  hScaledBound8 : 7 ≤ p
  weight3 : isAdmissibleWeight p γ
  weightedColumnBlocks : ∀ k, StructuralData D (δ k) (X k)
  lim : Tendsto (fun k => logDistSq p γ (δ k)) atTop (𝓝 0)

variable {D : WeightedSupportSystem W} {γ γ' : ℝ → ℝ≥0}

def GradedApproximationSequence.Z (A : GradedApproximationSequence D γ) (j : ℕ) : LevelFunction W j := fun E => limUnder atTop fun k => A.X k j E

theorem controlled_approx_of_tendsto {Ξ a b : W.M.F} {x y : ℕ → W.M.F} (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b))
    (h : ∀ k, ControlledApprox Ξ (x k) (y k)) : ControlledApprox Ξ a b := by
  refine le_antisymm (ge_of_tendsto' (x := atTop) (f := fun k => dist a (x k) + dist b (y k)) ?_ fun k => ?_)
    (asymptotic_dist_nonneg _ _ _)
  · simpa using ((tendsto_const_nhds (x := a)).dist hx).add ((tendsto_const_nhds (x := b)).dist hy)
  · have h₁ := asymptotic_dist_triangle Ξ a (x k) b
    rw [(h k).asymptotic_dist_eq_map_dist] at h₁
    linarith [asymptotic_dist_le_dist Ξ a (x k), asymptotic_dist_le_dist Ξ (y k) b, dist_comm b (y k)]

section Cone
variable {Y : Type} [MetricSpace Y] [MetricCone Y] [CompleteCATZeroSpace Y] {a b : Y} {x y : ℕ → Y}
omit [CompleteCATZeroSpace Y] in
theorem tendsto_scaled_inner (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun k => pairing2 (x k) (y k)) atTop (𝓝 (pairing2 a b)) := by
  have := ((MetricCone.continuous_inner2 (X := Y)).tendsto (a, b)).comp (hx.prodMk_nhds hy)
  simpa only [Function.comp_def] using this
theorem tendsto_box_add2 (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun k => x k ⊞₂ y k) atTop (𝓝 (a ⊞₂ b)) := by
  have := ((MetricCone.continuous_box (X := Y)).tendsto (a, b)).comp (hx.prodMk_nhds hy)
  simpa only [Function.comp_def] using this
end Cone

variable [W.IsDense]
variable (D) in
theorem nonempty_graded_approximation (hp : 7 ≤ p) (h : isWindowWeight p γ) : Nonempty (GradedApproximationSequence D γ) := by
  choose δ X F lt using fun k : ℕ => exists_graded_family_approx D hp h (Nat.one_div_pos_of_nat (n := k))
  exact ⟨⟨δ, X, hp, h.1, F, squeeze_zero (fun _ => MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
    (fun k => (lt k).le) tendsto_one_div_add_atTop_nhds_zero_nat⟩⟩

theorem dist_low_eq_of_additivity (hp : 7 ≤ p) {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) (h : isAdmissibleWeight p γ) (h' : isAdmissibleWeight p γ') (hj : j ≤ n) :
    dist (low D n γ j E) (low D n γ' j E) ^ 2 = j * logDistSq p γ γ' := by
  rw [dist_sq_eq_norm_sq_sub_inner, ← inner_self, ← inner_self, gram_image_translated_image hp hE h h hj, gram_image_translated_image hp hE h' h' hj, gram_image_translated_image hp hE h h' hj,
    logDistSq_eq h h', min_self]
  ring

namespace GradedApproximationSequence
variable (A : GradedApproximationSequence D γ) {E : SampleDomain → ZMod (p ^ n)}

theorem tendsto_low (hj : j ≤ n) (hE : Uniform2 E) :
    Tendsto (fun k => low D n (A.δ k) j E) atTop (𝓝 (low D n γ j E)) := by
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  have := (A.lim.const_mul (j : ℝ)).sqrt
  simp only [← dist_low_eq_of_additivity (D := D) A.hScaledBound8 hE A.weight3 (A.weightedColumnBlocks _).weight3 hj, Real.sqrt_sq dist_nonneg] at this
  simpa only [dist_comm, mul_zero, Real.sqrt_zero] using this

theorem tendsto_level_function {E : SampleDomain → ZMod (p ^ j)} (hE : Uniform2 E) : Tendsto (fun k => A.X k j E) atTop (𝓝 (A.Z j E)) := by
  refine CauchySeq.tendsto_limUnder (Metric.cauchySeq_iff.2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (A.tendsto_low (le_refl j) hE).cauchySeq ε hε
  refine ⟨N, fun a ha b hb => ?_⟩
  have := (A.weightedColumnBlocks a).dist_eq2 A.hScaledBound8 (A.weightedColumnBlocks b) le_rfl hE
  rw [up_self, up_self] at this
  exact this.trans_lt (hN a ha b hb)
theorem tendsto_lifted_level_function (hj : j ≤ n) (hE : Uniform2 E) :
    Tendsto (fun k => (A.X k j).up n E) atTop (𝓝 ((A.Z j).up n E)) := A.tendsto_level_function (RowInterpolation.nondegenerate_reduce hj hE)

theorem approx_pull (hj : j ≤ n) (hE : Uniform2 E) : ControlledApprox (prefixPartitionSum W n E) ((A.Z j).up n E) (low D n γ j E) :=
  controlled_approx_of_tendsto (A.tendsto_lifted_level_function hj hE) (A.tendsto_low hj hE) fun k => (A.weightedColumnBlocks k).controlled_approx_of_same_point A.hScaledBound8 hj hE
theorem controlled_approx_of_same_point {E : SampleDomain → ZMod (p ^ j)} (hE : Uniform2 E) : ControlledApprox (prefixPartitionSum W j E) (A.Z j E) (weightedDigitConeSum D j (fun _ => γ) E) := by
  have := A.approx_pull le_rfl hE
  rwa [up_self, low, DigitCombination.weighted_digit_sum_congr (γ' := fun _ => γ) fun i hi => by simp [initialDigitWeights, hi]] at this

theorem blockMinGram (A' : GradedApproximationSequence D γ') (hj : j ≤ n) (hj' : j' ≤ n) (hE : Uniform2 E) :
    pairing2 ((A.Z j).up n E) ((A'.Z j').up n E) = (min j j' : ℕ) * logInner p γ γ' := by
  rw [← gram_image_translated_image (D := D) A.hScaledBound8 hE A.weight3 A'.weight3 hj]
  refine tendsto_nhds_unique (tendsto_scaled_inner (A.tendsto_lifted_level_function hj hE) (A'.tendsto_lifted_level_function hj' hE)) ?_
  simp only [fun k => (A.weightedColumnBlocks k).inner_eq_integral_mul A.hScaledBound8 (A'.weightedColumnBlocks k) hj hj' hE]
  exact tendsto_scaled_inner (A.tendsto_low hj hE) (A'.tendsto_low hj' hE)

theorem mass2 {E : SampleDomain → ZMod (p ^ j)} (hE : Uniform2 E) : pairing2 (partitionValue W E) (A.Z j E) = j * logIntegral p γ := by
  rw [← gram_partition_low (D := D) A.hScaledBound8 hE A.weight3 le_rfl, ← up_self (A.Z j)]
  refine tendsto_nhds_unique (tendsto_scaled_inner tendsto_const_nhds (A.tendsto_lifted_level_function le_rfl hE)) ?_
  simp only [fun k => (A.weightedColumnBlocks k).mass2 A.hScaledBound8 le_rfl hE]
  exact tendsto_scaled_inner tendsto_const_nhds (A.tendsto_low le_rfl hE)

theorem topPath {E : SampleDomain → ZMod (p ^ 0)} (hE : Uniform2 E) : A.Z 0 E = 0 := by
  have := A.blockMinGram A le_rfl le_rfl hE
  rw [up_self, inner_self, min_self, Nat.cast_zero, zero_mul] at this
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

theorem symmetric2 (j : ℕ) : EquivariantPolarFamily (A.Z j) where
  eqv g E hE := by
    refine tendsto_nhds_unique ((A.tendsto_level_function hE).const_smul g) ?_
    simp only [fun k => (A.weightedColumnBlocks k).eqv j g E hE]
    exact A.tendsto_level_function (hE.rename2 g)
  outputNode E hE := in_fixed_polar_of_controlled_digit_sum A.hScaledBound8 hE (fun _ => A.weight3) (A.controlled_approx_of_same_point hE)

omit [W.IsDense] in
theorem scaleParameter (β : (ZMod (p ^ j))ˣ) {E : SampleDomain → ZMod (p ^ j)} (hE : Uniform2 E) : A.Z j (fun ω => β * E ω) = A.Z j E := by
  simp only [Z, fun k => (A.weightedColumnBlocks k).unit j β E hE]

theorem shift2 (i : Fin 2) (hj : j ≤ n) (hj' : j' ≤ n) (hi : j ≤ j' + i) :
    DigitCombination.TaggedSlotIndex ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((A.Z j).up n) ((A.Z j').up n) := fun E E' hE => by
  obtain ⟨h₁, h₂, -⟩ := nondegenerate_pair_iff.1 hE
  refine tendsto_nhds_unique (tendsto_box_add2 (A.tendsto_lifted_level_function hj (nondegenerate_pair_iff.1 (DigitCombination.nondegenerate_shear2 hE _)).1)
    (A.tendsto_lifted_level_function hj' h₂)) ?_
  simp only [fun k => (A.weightedColumnBlocks k).sh n j j' i hj hj' hi E E' hE]
  exact tendsto_box_add2 (A.tendsto_lifted_level_function hj h₁) (A.tendsto_lifted_level_function hj' h₂)

theorem limit_eq_of_graded_family {X : ∀ j, LevelFunction W j} (F : StructuralData D γ X) {E : SampleDomain → ZMod (p ^ j)} (hE : Uniform2 E) : A.Z j E = X j E := by
  rw [← up_self (A.Z j), ← up_self (X j)]
  refine tendsto_nhds_unique (A.tendsto_lifted_level_function le_rfl hE) (tendsto_iff_dist_tendsto_zero.2 ?_)
  simp only [fun k => (A.weightedColumnBlocks k).dist_eq2 A.hScaledBound8 F le_rfl hE]
  exact tendsto_iff_dist_tendsto_zero.1 (A.tendsto_low le_rfl hE)

end GradedApproximationSequence

end AuxiliaryTheory.CoordinateModels.GradedWeightFamilies
