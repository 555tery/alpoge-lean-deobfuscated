/- Reading edition
Constructs stage representatives from Laurent evaluations of integer-step filtrations and
uses explicit coefficient bounds to establish shifted lower bounds and a limiting volume
estimate.
-/

module

public import P.Auxiliary.I.IntegerStepBoundedFiltrations
public import P.Auxiliary.U.UltrafilterScaleGrowthAndJoinVolumes
import P.Auxiliary.C.ConeSubmoduleReindexing

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace StageRepresentative
open ArithmeticModel
variable {A : ArithmeticModel} {σ : UltrafilterScale}

theorem abs_rat_zpow_eq_exp_log {x : ℚ} (hx : x ≠ 0) (i : ℤ) :
    |((x ^ i : ℚ) : ℝ)| = Real.exp (i * Real.log |(x : ℝ)|) := by
  rw [← Real.log_zpow, Real.exp_log (zpow_pos (by positivity) i), Rat.cast_zpow, abs_zpow]

def laurentStepColumn (x : ℚ) (r : ℕ) (a : ℝ) (N : ℚ) : Matrix (Fin (2 * r + 1)) Unit ℚ :=
  .of fun i _ => if ((i : ℕ) : ℤ) - r = max ⌈a⌉ (-r) then N * x ^ (-(((i : ℕ) : ℤ) - r)) else 0

theorem laurentStepColumn_entriesBoundedBy {x : ℚ} (hx : 1 ≤ |x|) (r : ℕ) (a : ℝ) {N : ℚ} (hN : 0 < N) :
    entriesBoundedBy (laurentStepColumn x r a N) (Real.exp (Real.log N - a * Real.log |(x : ℝ)|)) := fun i _ => by
  have hx' : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast hx
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [laurentStepColumn, Matrix.of_apply]
  split_ifs with h
  · rw [Rat.cast_mul, abs_mul, abs_rat_zpow_eq_exp_log (abs_pos.1 (one_pos.trans_le hx)), abs_of_pos hN',
      sub_eq_add_neg (Real.log N), Real.exp_add, Real.exp_log hN', ← neg_mul]
    gcongr
    · exact Real.log_nonneg hx'
    · rw [h, Int.cast_neg, neg_le_neg_iff]
      exact (Int.le_ceil a).trans (Int.cast_le.2 (le_max_left _ _))
  · simpa using (Real.exp_pos _).le

theorem laurentStepColumn_affineCompatible {z : A.M.F} {r : ℕ} (hz : LocalModels.IsIntegerStep z r) {x : ℚ} (hx : x ≠ 0) (a : ℝ) (N : ℚ)
    {S : A.M.Sub Unit} (hS : S ≤ z.step a) :
    AffineCompatible (laurentStepColumn x r a N) S (N • 1) (stepTensor z r) (laurentEvaluation x r) := fun w hw => by
  have col : ∀ i, act2 A.M.W (laurentStepColumn x r a N) w i = laurentStepColumn x r a N i () • w () :=
      fun i => by simp [arithmeticAction_apply]
  constructor
  · refine SubmoduleReindexing.mem_sigmaTensor_iff.2 fun i => ?_
    rw [col, laurentStepColumn, Matrix.of_apply]
    split_ifs with h
    · have le : z.step a ≤ z.step (((i : ℕ) : ℝ) - r) := by
        have e : ((i : ℕ) : ℝ) - r = (max ⌈a⌉ (-r) : ℤ) := by exact_mod_cast h
        rcases max_choice ⌈a⌉ (-r) with h' | h' <;> rw [e, h']
        · exact (hz.1 a).le
        · exact_mod_cast hz.2.1.ge.trans' le_top
      exact Submodule.smul_mem _ _ (le (hS hw))
    · rw [zero_smul]
      exact Submodule.zero_mem _
  · rcases le_or_gt a r with h | h
    · have h' : ⌈a⌉ ≤ r := Int.ceil_le.2 (by exact_mod_cast h)
      let j : Fin (2 * r + 1) := ⟨(max ⌈a⌉ (-r) + r).toNat, by omega⟩
      have hj : ((j : ℕ) : ℤ) - r = max ⌈a⌉ (-r) := by simp only [j]; omega
      funext u
      rw [arithmeticAction_smul_apply, arithmeticAction_one_apply, arithmeticAction_apply,
          Finset.sum_eq_single j (fun i _ hi => ?_) (by simp), col, smul_smul, laurentStepColumn,
        Matrix.of_apply, ite_eq_left hj, laurentEvaluation, mul_left_comm, ← zpow_add₀ hx, add_neg_cancel, zpow_zero, mul_one]
      · rfl
      · rw [col, laurentStepColumn, Matrix.of_apply, ite_eq_right fun e => hi (Fin.ext (by omega)), zero_smul, _root_.smul_zero]
    · rw [SubmoduleReindexing.mem_bot2.1 ((hz.bounded2.high a h).le (hS hw)), map_zero, map_zero, map_zero]

variable {lam r : ℕ → ℕ} {c : ℕ} {z : ℕ → A.M.F} {x : ℕ → ℚ} {ξ : ℝ}

theorem laurent_width_scale_bound (hl : σ.CubicGrowthBound lam) (hr : ∀ J, r J ≤ c * lam J) : σ.CubicGrowthBound fun J => 2 * r J + 1 :=
  (((hl.const_mul2 c).mono hr).const_mul2 2).add σ.cubicGrowthBound_one

theorem eventually_laurentEvaluation_bounded (hr : ∀ J, r J ≤ c * lam J) (h₁ : ∀ J, 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    ∃ C : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), entriesBoundedBy (laurentEvaluation (x J) (r J)) (Real.exp (C * σ.u J)) := by
  refine ⟨c * (ξ + 1), ?_⟩
  filter_upwards [hx.eventually_le_const (lt_add_one ξ), σ.eventually_pos_scale] with J hIndexJ hu k i
  have log : 0 ≤ Real.log |(x J : ℝ)| := Real.log_nonneg (by exact_mod_cast h₁ J)
  have le : ((((i : ℕ) : ℤ) - r J : ℤ) : ℝ) ≤ c * lam J := by
    have := i.2
    have := hr J
    exact_mod_cast (by omega : ((i : ℕ) : ℤ) - r J ≤ (c * lam J : ℕ))
  rw [laurentEvaluation, abs_rat_zpow_eq_exp_log (abs_pos.1 (one_pos.trans_le (h₁ J))), Real.exp_le_exp]
  rw [div_le_iff₀ hu] at hIndexJ
  refine (mul_le_mul_of_nonneg_right le log).trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left hIndexJ c.cast_nonneg

structure LaurentStageData (σ : UltrafilterScale) (lam : ℕ → ℕ) (c : ℕ) (z : ℕ → A.M.F) (r : ℕ → ℕ) (x : ℕ → ℚ) (ξ : ℝ) : Prop where
  hHeight12 : σ.CubicGrowthBound lam
  fin : ∀ J, A.isFiniteBasic (z J)
  int : ∀ J, LocalModels.IsIntegerStep (z J) (r J)
  range : ∀ J, r J ≤ c * lam J
  one_le : ∀ J, 1 ≤ |x J|
  lim : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)

namespace LaurentStageData
variable (h : LaurentStageData σ lam c z r x ξ)
def laurentRepresentative : StageRepresentative A σ :=
  ⟨fun J => 2 * r J + 1, fun J => stepTensor (z J) (r J), fun J => laurentEvaluation (x J) (r J),
    fun J => generated_of_integral_steps (h.fin J) _, laurent_width_scale_bound h.hHeight12 h.range,
        eventually_laurentEvaluation_bounded h.range h.one_le h.lim⟩

theorem shift_sub_le_laurentRepresentative (b : ℝ) {S : ℕ → A.M.Sub Unit} (hS : ∀ J, A.Generated (S J))
    (le : ∀ J, S J ≤ (z J).step (b * lam J)) : shift2 (ξ * b) (sub2 S hS) ≤ h.laurentRepresentative := by
  refine shift_sub_le_iff_importedBelow.2 ⟨fun J => laurentStepColumn (x J) (r J) (b * lam J) (rationalExp (σ.u J)
      (ξ * b)), fun ε hε => ?_,
    .of_forall fun J => laurentStepColumn_affineCompatible (h.int J) (abs_pos.1 (one_pos.trans_le (h.one_le J))) _ _ (le J)⟩
  have lim := (σ.tendsto_log_rationalExp_div (ξ * b)).sub (h.lim.const_mul b)
  rw [mul_comm b ξ, sub_self] at lim
  filter_upwards [lim.eventually_le_const hε, σ.eventually_pos_scale] with J hIndexJ hu k i
  refine (laurentStepColumn_entriesBoundedBy (h.one_le J) _ _ (scaleFactor_pos _ _) k i).trans (Real.exp_le_exp.2 ?_)
  rwa [← mul_div_assoc, ← sub_div, div_le_iff₀ hu, ← mul_assoc] at hIndexJ

theorem shift_origin_le_laurentRepresentative : shift2 (ξ * -c) o ≤ h.laurentRepresentative :=
  h.shift_sub_le_laurentRepresentative (-c) _ fun J => ((h.int J).bounded2.low _ (by
    rw [neg_mul, neg_le_neg_iff]
    exact_mod_cast h.range J)).ge

theorem laurentRepresentative_boundedBelow : h.laurentRepresentative.BoundedBelowByShift :=
    ⟨ξ * c, by simpa only [mul_neg] using h.shift_origin_le_laurentRepresentative⟩

theorem volume_le_image_dim_log_add_cost {d : DegreeTheory A} (R : (rankStructure d σ).Real) {μ : ℝ}
    (hμ : Tendsto (fun J => (z J).mean2 * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 μ)) :
    R.C.toMeasuredLattice.volume3 (R.U h.laurentRepresentative) ≤ μ := by
  obtain ⟨C, hC, hCBound⟩ := d.degree_tower_le
  have err : Tendsto (fun J => C * (r J : ℝ) ^ 2 * Real.log (2 * r J) / σ.u J) σ.𝒰 (𝓝 0) := by
    refine ((h.hHeight12.const_mul2 c).mono h.range).tendsto_div_scale_of_sizeLogCost_bound (C := C) (.of_forall fun J => le_of_eq ?_)
    rw [show C * (r J : ℝ) ^ 2 * Real.log (2 * r J) = C * (r J * sizeLogCost (r J)) by rw [sizeLogCost]; ring]
    exact abs_of_nonneg (mul_nonneg hC (mul_nonneg (r J).cast_nonneg (sizeLogCost_nonneg _)))
  refine le_of_tendsto_of_tendsto (h.laurentRepresentative_boundedBelow.U R).2.2 (add_zero μ ▸ hμ.add err) ?_
  filter_upwards [σ.eventually_pos_scale] with J hu
  rw [← add_div]
  gcongr
  exact hCBound _ _ _ (h.fin J) (h.int J) (h.one_le J)
end LaurentStageData

end StageRepresentative
end AuxiliaryTheory
