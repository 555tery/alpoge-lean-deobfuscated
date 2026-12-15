/- Reading edition
Defines a three-point support limit from an opposing grading pair and bounds its
approximation by inverse torus action with error 3 divided by pᴰ.
-/

module

public import P.CoordinateModels.F.FunctionalCalculusForGradings
public import P.CoordinateModels.Z.ZetaEmbeddingsOfLevelLattices
public import P.PrimeCoordinates.B.BinomialStepFiltrationBounds
import P.CoordinateModels.G.GradedThreePointLimitAction
import P.Auxiliary.F.FiltrationDiscretizationAndMetricBounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.LocalModels
variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {N : GradingRep M} {y : M.F}

def gradingThreePointLimit (N : GradingRep M) (y : M.F) (s : OnePoint (PrimeFieldClosure p)) : M.F :=
    supportFiberLimit p (threePoints p) (threePointFun N.up y N.down2) s

variable (law_basis_singleton_zero : ∀ a, N.up.extendedGroupLaw {a} = 0) (fix : gradingThreePointLimit N y (1 : PrimeFieldClosure p) = y)
include law_basis_singleton_zero fix

theorem localPairScore (j i : ℕ) :
    IsEigen (N.subst_computed_inputs fun a => binomialSequence (PrimeFieldClosure p) (-1)
        (-1) i (scaledFloor p j a)) y y (i / (p : ℝ) ^ j) := fun β => by
  obtain ⟨G, -, fn, ge, lt⟩ := N.exists_grading_of_opposite (Fact.out : p.Prime).ne_zero j
  have compl := fun a => FiniteRankModel.isCompl_step_one_sub_ceil N.of_equiv2 (law_basis_singleton_zero a)
  have hStepEq2 : ∀ l : ℤ, G.lowerTail l = N.down2.step (-(l / (p : ℝ) ^ j)) := fun l => by
    refine FiniteRankModel.eq_of_le_of_dim_le ((lt l).trans_le (iSup₂_le fun b hb => N.down2.anti (le_of_lt hb))) ?_
    linarith [FiniteRankModel.dim_add_eq_mass_of_isCompl (compl (l / (p : ℝ) ^ j)),
        FiniteRankModel.dim_add_eq_mass_of_isCompl (ge l ▸ G.isCompl_step_of_no_atom l)]
  let S : BinomialFiltrationBounds.AffineWeightedSystem M := ⟨N.up, N.down2, y, G, 1 / p ^ j, compl, fun l => by rw [ge, mul_one_div],
    fun l => by rw [hStepEq2, mul_one_div]⟩
  have fixed : ∀ e, S.GenericFiberDistBound (1, 1) ((p : ℝ≥0) ^ e) := fun e T => by
    have h := GradedThreePointLimits.dist_threePointLimit_le T.x₀ T.x₁ T.x' ((p : ℝ≥0) ^ e • N.up) ((p :
        ℝ≥0) ^ e • y) ((p : ℝ≥0) ^ e • N.down2)
      (1 : PrimeFieldClosure p)
    rwa [GradedThreePointLimits.threePointLimit_eq_genericFiber, GradedThreePointLimits.threePointLimit_prime_pow_smul,
        one_pow, show supportFiberLimit p _ _ _ = y from fix] at h
  rw [← fn, ← mul_one_div]
  exact S.localPairScore p rfl law_basis_singleton_zero (v := (1, 1)) (by simp) fixed i β

private theorem controlled_approx_torus_pow (D : ℕ) {t : (PrimeFieldClosure p)ˣ} (ht : t ≠ 1) :
    ControlledApprox ((p : ℝ≥0) ^ D • gradingThreePointLimit N y ((t : PrimeFieldClosure p) ^ p ^ D :
        PrimeFieldClosure p)) (unitAction2 (N.tor p D t)⁻¹ • (p : ℝ≥0) ^ D • y) 2 := by
  have hp := (Fact.out : p.Prime).ne_zero
  obtain ⟨G, -, fn, ge, lt⟩ := N.exists_grading_of_opposite hp D
  have hΛ : (p : ℝ≥0) ^ D ≠ 0 := by positivity
  have pos : (0 : ℝ) < p ^ D := by positivity
  have step : ∀ (z : M.F) a, ((p : ℝ≥0) ^ D • z).step a = z.step (a / p ^ D) := fun z a => by
    rw [Filtration2.smul_step_of_ne_zero hΛ, NNReal.coe_pow, NNReal.coe_natCast]
  have anti : ∀ (z : M.F) {a a' : ℝ}, a ≤ a' → z.step (a' / p ^ D) ≤ z.step (a / p ^ D) := fun z _ _ h =>
    z.anti (div_le_div_of_nonneg_right h pos.le)
  have ceil : ∀ a : ℝ, (⌈a - 1⌉ : ℝ) ≤ a := fun a => by
    linarith [Int.ceil_lt_add_one (a - 1)]
  set b : M.F := ((p : ℝ≥0) ^ D • y).discretize 1 0 one_pos
  have hStepEq : ∀ a, b.step a = y.step (⌈a⌉ / p ^ D) := fun a => by simp [b, step]
  have low : ∀ n, BinomialFiltrationBounds.HasShiftBound (fun l : ℤ => b.step l) n (G.subst_computed_inputs
      (binomialSequence (PrimeFieldClosure p) (-1) (-1) n)) := fun n l => by
    simp only [hStepEq, Int.ceil_intCast, fn]
    rw [Int.cast_sub, Int.cast_natCast, sub_div]
    exact localPairScore law_basis_singleton_zero fix D n _
  have fib : supportFiberLimit p (threePoints p) (threePointFun (GradedThreePointLimits.affineLineGrading G) b
      (GradedThreePointLimits.oppositeAffineGrading G)) (t : PrimeFieldClosure p) = unitAction (N.tor p D t)⁻¹ b :=
    GradedThreePointLimits.threePointLimit_eq_unitAction G (fun a => by rw [hStepEq, hStepEq, Int.ceil_intCast]) low t.ne_zero
      (fun h => ht (Units.ext h)) (by rw [← map_inv, N.tor_val, fn, Units.val_inv_eq_inv_val])
  rw [gradingThreePointLimit, ← GradedThreePointLimits.threePointLimit_prime_pow_smul]
  refine ⟨fun a => ?_, fun a => ?_⟩
  · refine (GradedThreePointLimits.threePointLimit_step_le_shift (a' := GradedThreePointLimits.affineLineGrading G) (b' :=
      b) (c' := GradedThreePointLimits.oppositeAffineGrading G) (α := 1) (β := 1) (γ := 0)
      (fun r => ?_) (fun r => ?_) (fun r => ?_) _ a).trans ?_
    · rw [step, GradedThreePointLimits.affineLineGrading_step, ge]
      exact anti _ (ceil r)
    · rw [step, hStepEq]
      exact anti _ (ceil r)
    · rw [step, GradedThreePointLimits.oppositeAffineGrading_step, lt, sub_zero]
      refine le_iSup₂_of_le (r / p ^ D) ?_ le_rfl
      rw [← neg_div, gt_iff_lt, div_lt_div_iff_of_pos_right pos]
      push_cast
      linarith [Int.ceil_lt_add_one r]
    · rw [fib, unitAction_step, unitAction_step2, hStepEq, step]
      exact SubmoduleModel.Sub.map_end_mono _ (anti _ (le_trans (by linarith) (Int.le_ceil _)))
  · refine le_trans ?_ ((GradedThreePointLimits.threePointLimit_step_le_shift (a :=
      GradedThreePointLimits.affineLineGrading G) (b := b) (c := GradedThreePointLimits.oppositeAffineGrading G) (α :=
      0) (β := 0) (γ := 1)
      (fun r => ?_) (fun r => ?_) (fun r => ?_) _ (a - 1)).trans (Filtration2.anti _ (by linarith)))
    · rw [fib, unitAction_step, unitAction_step2, hStepEq, step]
      exact SubmoduleModel.Sub.map_end_mono _ (anti _ (ceil a))
    · rw [step, GradedThreePointLimits.affineLineGrading_step, ge, sub_zero]
      exact anti _ (Int.le_ceil r)
    · rw [step, hStepEq, sub_zero]
      exact anti _ (Int.le_ceil r)
    · rw [step, GradedThreePointLimits.oppositeAffineGrading_step, lt]
      refine iSup₂_le fun c hc => N.down2.anti (le_trans ?_ (le_of_lt hc))
      rw [← neg_div, div_le_div_iff_of_pos_right pos]
      push_cast
      linarith [Int.le_ceil r]

theorem controlled_limit_inverse_torus (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    ControlledApprox (gradingThreePointLimit N y ((t : PrimeFieldClosure p) ^ p ^ D : PrimeFieldClosure p))
        (unitAction2 (N.tor p D t)⁻¹ • y) (3 / (p : ℝ) ^ D) := by
  have hp := (Fact.out : p.Prime).pos
  rcases eq_or_ne t 1 with rfl | ht
  · rw [map_one, inv_one, map_one, one_smul, Units.val_one, one_pow, fix]
    exact ControlledApprox.refl2 y (by positivity)
  have hΛ : (p : ℝ≥0) ^ D ≠ 0 := by positivity
  have pos : (0 : ℝ) < p ^ D := by positivity
  have up : ∀ a : ℝ, a * p ^ D / ((p : ℝ≥0) ^ D : ℝ≥0) = a := fun a => by push_cast; field_simp
  have down : ∀ a : ℝ, a - 3 / (p : ℝ) ^ D ≤ (a * p ^ D - 2) / ((p : ℝ≥0) ^ D : ℝ≥0) := fun a => by
    rw [sub_div, up]
    push_cast
    gcongr
    norm_num
  obtain ⟨h₁, h₂⟩ := controlled_approx_torus_pow law_basis_singleton_zero fix D ht
  refine ⟨fun a => ?_, fun a => ?_⟩
  · have := h₁ (a * p ^ D)
    rw [unitAction_step2, Filtration2.smul_step_of_ne_zero hΛ, Filtration2.smul_step_of_ne_zero hΛ, up] at this
    exact this.trans (SubmoduleModel.Sub.map_end_mono _ (y.anti (down a)))
  · have := h₂ (a * p ^ D)
    rw [unitAction_step2, Filtration2.smul_step_of_ne_zero hΛ, Filtration2.smul_step_of_ne_zero hΛ, up] at this
    exact this.trans (Filtration2.anti _ (down a))

end AuxiliaryTheory.CoordinateModels
