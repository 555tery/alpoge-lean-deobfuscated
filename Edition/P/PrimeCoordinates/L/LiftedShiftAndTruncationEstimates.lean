/- Reading edition
Constructs invariant prime power approximations for box shifts, bounds wraparound errors
and establishes eventual continuity and truncation estimates for tower and Gaussian
filtrations.
-/

module

public import P.PrimeCoordinates.C.ConstrainedLineShiftTransfer
public import P.PrimeCoordinates.C.ContractionScaleAndBudgetBounds
public import P.PrimeCoordinates.H.HeightTransferPushforwardsAndBoxEstimates
import P.PrimeCoordinates.E.EvaluationTransferConstruction

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.EventMeasure
open MetricCone

section PrimePowerApproximation
variable {q q' m : ℕ} [NeZero q] [NeZero q'] [NeZero m]

omit [NeZero q] [NeZero q'] in
theorem exists_invariant_box_approximation {s : Sc} (B : Box q q') {E₀ : SampleDomain → ZMod m} (h₀ :
    PrimePowerApproximation s E₀ (lift2 B.Y)) :
    ∃ E : SampleDomain → ZMod m, PrimePowerApproximation s E (lift2 B.Y) ∧ Indep B.X (pair2 B.Y E) ∧ ∀ v, rename2 (B.g v) E = E := by
  classical
  have hYLoc : Loc B.Y := ⟨_, coord_dependsOn_singleton _ _⟩
  have unit : Indep E₀ fun _ => () := ⟨h₀.1.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z => by simp [prob]⟩
  obtain ⟨E, U, hd, hE, -, controlled_approx_of_same_point, hDetermined⟩ := exists_independent_fresh_realization (V :=
      project2 m (lift2 B.Y))
    (hYLoc.of_determined fun _ _ e => by simp only [project2, lift2, e]) h₀.1 unit B.I
  have hEDeterminedByPair : determinedBy E (pair2 B.Y (restrictTo U)) := fun _ _ e => hDetermined _ _ <| by
    simp only [pair2, project2, lift2, (Prod.mk.inj e).1, (Prod.mk.inj e).2]
  refine ⟨E, ⟨hE, controlled_approx_of_same_point.trans h₀.2⟩, ?_, fun v =>
      rename_eq_of_determinedBy hEDeterminedByPair (funext fun ω => Prod.ext
    (congrFun (B.rename_invariant v) ω) (congrFun (Renaming.rename_eq_of_disjoint (B.reindex2 v) hd (restrict_dependsOn U)) ω))⟩
  refine (indep_of_disjoint_supports (Z' := pair2 B.Y (restrictTo U)) (I' := insert (digitIndex q' B.secondIndex) U)
      (coord_dependsOn_singleton _ _)
    (fun ω ω' h => Prod.ext (coord_dependsOn_singleton _ _ fun n hn => h n ?_) (restrict_dependsOn U fun n hn => h n ?_)) ?_).mono
    factors_through_self (pair_determinedBy_restrict_union fst_factors_through_pair hEDeterminedByPair)
  · simp [show n = _ by simpa using hn]
  · simp [Finset.mem_coe.1 hn]
  · rw [Finset.disjoint_singleton_left, Finset.mem_insert, not_or]
    exact ⟨B.ne, Finset.disjoint_left.1 hd (by simp)⟩

theorem event_measure_le_add_of_imp_or {A B C : SampleDomain → Prop} (h : ∀ ω, A ω → B ω ∨ C ω) : prob A ≤ prob B + prob C :=
  (measureReal_mono (s₂ := {ω | B ω} ∪ {ω | C ω}) h).trans (measureReal_union_le _ _)

omit [NeZero m] in
theorem shift_lift_error_le {X : SampleDomain → ZMod q} {Y : SampleDomain → ZMod q'} {E : SampleDomain →
    ZMod m} (hX : Uniform2 X) (hi : Indep X Y) (v : ℕ) :
    prob (fun ω => ((X ω).val : ZMod m) + ((v : ℤ) : ZMod m) * E ω ≠ ((shift2 X (fun ω => v * lift2 Y ω) ω).val : ZMod m)) ≤
      prob (fun ω => E ω ≠ project2 m (lift2 Y) ω) + v * q' / q := by
  have wrap := shift_wraparound_prob_le (V := fun ω => v * lift2 Y ω) (m := v * q') hX
    (hi.mono factors_through_self fun _ _ e => by simp only [lift2, e]) fun ω => by
      have : ((Y ω).val : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt _).le
      simp only [lift2, Int.cast_mul, Int.cast_natCast]
      rw [abs_of_nonneg (by positivity)]
      gcongr
  refine (event_measure_le_add_of_imp_or fun ω h => ?_).trans (add_le_add le_rfl wrap)
  by_contra! e
  have cast := congrArg (Int.cast : ℤ → ZMod m) e.2
  simp only [lift2, Int.cast_add, Int.cast_mul, Int.cast_natCast] at cast
  exact h (by simp only [e.1, project2, lift2, Int.cast_natCast, cast])
end PrimePowerApproximation

theorem eventually_exists_indep_box_approx (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in scaleFilter,
    ∀ (p : PowerOfTwoConstraints C₀ s.J) (k : ℕ), k ≠ 0 →
    ∀ B : Box (s.budget n C₀ (k + 1)) (s.budget n C₀ k), ∃ E : SampleDomain → ZMod ((p.1 : ℕ) ^ n),
        PrimePowerApproximation s E (lift2 B.Y) ∧
      Indep B.X (pair2 B.Y E) ∧ (∀ v, rename2 (B.g v) E = E) ∧ ∀ v ≤ s.floorJPower C₀ + 1,
      prob (fun ω => upper_companion p.1 n (B.X ω) + ((v : ℤ) : ZMod _) * E ω ≠ upper_companion p.1 n (shift2 B.X
          (fun ω => v * lift2 B.Y ω) ω)) ≤
        s.J⁻¹ ^ 3 := by
  filter_upwards [eventually_integerLift_sizeParams n (C₀ := C₀) (by omega), SizeParams.hat,
      eventually_budget_ratio_le n h₀, eventually_le_J 2] with s eventually_sizeParams_of_large_radius hat
      wrap hIndexJ p k hk B
  obtain ⟨hX, hY, hi⟩ := nondegenerate_pair_iff.1 (B.exists_uniform_multiplier_of_lifts (s.two_le_budget _ _ _) (s.two_le_budget _ _ _))
  obtain ⟨E₀, hEZero⟩ := hat (eventually_sizeParams_of_large_radius _ B.Y ((Nat.le_self_pow hk _).trans (Nat.le_add_right _ _)) hY) p
  obtain ⟨E, hE, hAlgE, hApproxE⟩ := exists_invariant_box_approximation B hEZero
  refine ⟨E, hE, hAlgE, hApproxE, fun v hv => (shift_lift_error_le hX hi v).trans ?_⟩
  calc _ ≤ s.J⁻¹ ^ 4 + ((s.floorJPower C₀ + 1 : ℕ) * (s.budget n C₀ k : ℝ)) / s.budget n C₀ (k + 1) := by gcongr; exact hE.2
    _ ≤ s.J⁻¹ ^ 3 * (2 * s.J⁻¹) := by linarith [wrap k]
    _ ≤ s.J⁻¹ ^ 3 := mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one]        <;> linarith)

theorem eventually_tower_dist_le_one (n C₀ : ℕ) : ∀ᶠ s : Sc in scaleFilter, ∀ (p : PowerOfTwoConstraints C₀ s.J)
    (W : ResidueClosureModel p.1) [W.IsDense]
    (T : TowerConstants2 W n s.lam s.etaOfScale), ∀ j < n, ∀ L L', Uniform2 L → Uniform2 L' → prob (fun ω => L ω ≠ L' ω) ≤ s.J⁻¹ ^ 3 →
    dist (T.q j L) (T.q j L') ≤ 1 := by
  filter_upwards [eventually_entropy_error_le 2, eventually_log_prime_power_le n C₀, eventually_variance_and_scale_le,
      eventually_le_lambda 8, eventually_le_J 2] with s conditionalEntropy_le_error_bound log ⟨_, hi⟩ hl hIndexJ p W _
    T j hj L L' hL hL' h
  have hInvCubeLeHalf : s.J⁻¹ ^ 3 ≤ 1 / 2 :=
    calc s.J⁻¹ ^ 3 ≤ 2⁻¹ ^ 3 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  have controlled_approx_of_same_point := dist_le_of_close_partitions (T.q_equivariant j hj).eqv (app_le_app_iff.1
      (T.q_le_integrated_column_dimension j hj)) hL hL' h hInvCubeLeHalf
  have hLogBound := conditionalEntropy_le_error_bound _ _ (by positivity) le_rfl (log p)
  have small : s.invLambdaPow 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  rw [ZMod.card, mul_zero, zero_add] at controlled_approx_of_same_point
  refine controlled_approx_of_same_point.trans (le_trans ?_ (hLogBound.trans small))
  gcongr
  nlinarith

theorem eventually_constrained_trunc_error_le (n C₀ : ℕ) : ∀ᶠ s : Sc in scaleFilter,
    ∀ (p : PowerOfTwoConstraints C₀ s.J) (W : ResidueClosureModel p.1) [W.IsDense]
    (T : TowerConstants2 W n s.lam s.etaOfScale), ∀ j < n, ∀ a : ℝ≥0, s.lam * s.t ≤ a → a ≤ s.lam ^ 17 →
        ∀ E₁ E₂ c, Uniform2 (pair2 E₁ E₂) →
    dist (constrainedValue T j E₁ E₂ c) ((constrainedValue T j E₁ E₂ c).truncate2 a) ≤ s.invLambdaPow 17 := by
  filter_upwards [eventually_dist_truncate_le_rate 17, eventually_variance_and_scale_le, eventually_scale_pos,
      eventually_le_log (1600 * (n + 1))] with s clip ⟨hw, hi⟩ ⟨h2, hl, _⟩ ht p W _
    T j hj a ha ha' E₁ E₂ c hE
  have hL := nondegenerate_line_point_pair hE c
  obtain ⟨h₁, h₂, -⟩ := nondegenerate_pair_iff.1 hL
  have hG : norm2 (T.G j E₂) ≤ √(n + 1) := Real.le_sqrt_of_sq_le <| by
    have : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    rw [(T.G_norm_sq_and_gaussian_moments j hj.le E₂ h₂).1]
    nlinarith [j.cast_nonneg (α := ℝ)]
  have hΦ : norm2 (constrainedValue T j E₁ E₂ c) ≤ 4 * s.lam * √(n + 1) := by
    have := mul_le_mul hi hG (normOf_nonneg _) (by linarith)
    linarith [norm_box_le_add (T.q j (linearCombo E₁ E₂ c)) (upperScaleNN s.etaOfScale s.lam • T.G j E₂),
        normOf_smul (upperScaleNN s.etaOfScale s.lam) (T.G j E₂),
      T.q_norm_le j hj _ h₁]
  have root : 40 * √(n + 1) ≤ √s.t := Real.le_sqrt_of_sq_le (by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith)
  refine clip _ a (T.q_join_G_gaussian_moments j hj _ _ hL) ha' (le_trans ?_ ha)
  calc _ ≤ 10 * √s.t * (4 * s.lam * √(n + 1)) := by gcongr
    _ = s.lam * (√s.t * (40 * √(n + 1))) := by ring
    _ ≤ s.lam * (√s.t * √s.t) := by gcongr; linarith
    _ = s.lam * s.t := by rw [Real.mul_self_sqrt (by linarith)]

theorem eventually_gaussian_trunc_error_le : ∀ᶠ s : Sc in scaleFilter, ∀ {L : Type} [CompleteValuedLattice L]
    (x : Filtration2 L) (a : ℝ≥0), HasGaussianMoments x → (a : ℝ) ≤ s.lam ^ 2 →
    100 * s.t * norm2 x ^ 2 ≤ a ^ 2 → upperScaleNN s.etaOfScale s.lam * dist x (x.truncate2 a) ≤ s.invLambdaPow 17 := by
  filter_upwards [eventually_dist_truncate_le_rate 19, eventually_lambda_power_absorption 2 1 17,
      eventually_variance_and_scale_le, eventually_scale_pos] with s clip invLambdaPow ⟨_, hi⟩ ⟨h2, hl, _⟩ L _ x a hx ha h
  have controlled_approx_of_same_point := clip x a hx (ha.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) <|
    (abs_le_of_sq_le_sq' (by rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; linarith) a.coe_nonneg).2
  exact (mul_le_mul hi controlled_approx_of_same_point dist_nonneg (by linarith)).trans (by simpa using invLambdaPow)

theorem chain_of_normal {p : ℕ} [Fact p.Prime] [NeZero p] {target3 : ResidueClosureModel p} {n : ℕ} {lam η :
    ℝ} (S : ImportedHeightTransferSite target3 n lam η)
    (L : EvaluationTransfer S.W.M S.W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → AlgebraicClosure (ZMod p)} {ϑ : ℝ≥0}
    {r : ℕ} {π R : ℝ} (hTheta13 : 0 < ϑ) (hν : HasBoundedFibers ν π) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) (hR : 0 ≤ R)
    (hr : R + ϑ ≤ r * ϑ) (g : ι → RenamingGroup) {w : S.W.M.F} (hw : IsBoundedBy w R) {anchor : target3.M.F}
        (hz : IsDiscreteBounded anchor ϑ (r * ϑ))
    {ξ : Filtration2 L.S} (hξ : L.IsStrictMinimizer ν ϑ (fun i => g i • w) ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * (ϑ : ℝ) ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → dist (genericFiberPoint target3.mass ν ϑ r (fun i =>
          g i • anchor) σ 0) (S.shiftIncrement (L.evalAt 0 ξ)) ≤
        √(err σ) + dist anchor (S.shiftIncrement w) + 9 * √r * ϑ := by
  obtain ⟨L'⟩ := nonempty_evaluationTransfer target3.M target3.mass
  have pos : (0 : ℝ) < ϑ := hTheta13
  have hr₁ : (1 : ℝ) ≤ r := le_of_mul_le_mul_right (by linarith) pos
  have width : 2 * (r * ϑ) * π ≤ ϑ := by
    have : r * π ≤ r ^ 3 * π := by gcongr; exact le_self_pow₀ hr₁ (by norm_num)
    nlinarith
  have hSmulCondition : ∀ i, IsDiscreteBounded (g i • anchor) ϑ (r * ϑ) := fun i => (action_preserves_bounds_and_grid (g i)).2 hz
  have range : ∀ i, IsBoundedBy (g i • w) R := fun i => (action_preserves_bounds_and_grid (δ := 0) (g i)).1 hw
  have range' : ∀ i, IsBoundedBy (S.shiftIncrement (g i • w)) (r * ϑ) := fun i => IsBoundedBy.mono (R := R)
    ⟨(congrArg (S.φ.app Unit) (range i).1).trans (map_top _), fun a ha =>
      (congrArg (S.φ.app Unit) ((range i).2 a ha)).trans (map_bot _)⟩ (by linarith)
  obtain ⟨ξ₁, h₁, -⟩ := L'.exists_strict_minimizer hν pos (by positivity) width _ fun i => (hSmulCondition i).2
  obtain ⟨ξ₂, h₂, -⟩ := L'.exists_strict_minimizer hν pos (by positivity) width _ range'
  obtain ⟨err, e₀, e₁, e₂⟩ := exists_sample_error_bound target3.mass L' hTheta13 hν hπ hSmulCondition h₁
  refine ⟨err, e₀, e₁, fun σ hσ => ?_⟩
  have distBound2 : dist ξ₁ ξ₂ ≤ dist anchor (S.shiftIncrement w) := (h₁.distBound2 h₂).trans <|
    Finset.expect_le Finset.univ_nonempty fun i _ => by rw [S.pushforward_group_smul, _root_.dist_smul]
  have compare : dist (S.shiftIncrement (L.evalAt 0 ξ)) (L'.evalAt 0 ξ₂) ≤ 9 * √r * ϑ :=
    evaluation_transfer_map_bound S.W.mass target3.mass S.φ S.size2 L L' hTheta13 hν hπ hR hr range hξ h₂ 0
  linarith [dist_triangle4_right (genericFiberPoint target3.mass ν ϑ r (fun i => g i • anchor) σ 0)
      (S.shiftIncrement (L.evalAt 0 ξ)) (L'.evalAt 0 ξ₁)
    (L'.evalAt 0 ξ₂), Real.le_sqrt_of_sq_le (e₂ σ hσ 0), L'.dist_evalAt_le 0 ξ₁ ξ₂]

end AuxiliaryTheory.PrimeCoordinates.EventMeasure
