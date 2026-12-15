/- Reading edition
Combines equality of projective limits and a fiber approximation estimate to transfer
window tests into a Gram lower bound for open sets.
-/

module
public import P.CoordinateModels.W.WeightedProjectiveGramEstimates

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WeightedProjectiveGeometry
open MetricCone PrimeCoordinates
variable {p m : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} {X Y : SampleDomain → ZMod (p ^ (m + 1))}
  (hE : Uniform2 (pair2 X Y))
include hE

theorem projective_constructions_congr {x x' y y' : LevelFunction W (m + 1)} (hx : ∀ E, Uniform2 E → x E =
    x' E) (hy : ∀ E, Uniform2 E → y E = y' E) :
    middleShiftedTriple x y X Y = middleShiftedTriple x' y' X Y ∧ firstShiftedTriple x y X Y =
        firstShiftedTriple x' y' X Y ∧ ∀ s, finiteSlopeSum x y X Y s = finiteSlopeSum x' y' X Y s := by
  obtain ⟨hX, hY, -⟩ := nondegenerate_pair_iff.1 hE
  have hS := (nondegenerate_pair_iff.1 (nondegenerate_pair_add_left hE)).1
  refine ⟨?_, ?_, fun s => ?_⟩
  · rw [middleShiftedTriple, middleShiftedTriple, hx X hX, hx Y hY, hy Y hY, hx _ hS]
  · rw [firstShiftedTriple, firstShiftedTriple, hx X hX, hx Y hY, hy Y hY, hx _ hS]
  · rw [finiteSlopeSum, finiteSlopeSum, hx X hX, hx Y hY, hy Y hY, hx _ (nondegenerate_pair_iff.1
      (DigitCombination.nondegenerate_shear2 hE _)).1]

variable [W.IsDense] (S : Scheme2 D) {η l : ℝ}

theorem window_limits_eq_and_fiber_dist_le (h : PrimeCoordinates.Orthogonal2 p η l) (hI : joinShiftedUnit η l ⊆ admissibleWindow p) :
    projectiveLimit p (threePoints p) (weightedProjectiveTriple S (schemeTensor η l) X Y) =
        projectiveLimit p (threePoints p) (subspaceLiftSum S (schemeTensor η l) X Y) ∧
      ∀ s : ZMod p, dist (supportFiberLimit p (threePoints p) (weightedProjectiveTriple S (schemeTensor η l) X Y)
          (embed2 p s)) (weightedSlopeSum S (schemeTensor η l) X Y s) ^ 2 ≤
        2 * (η * l) ^ 2 * dyadicScale η := by
  obtain ⟨L⟩ := exists_lp_isometry_of_opposite_pairs (D := D) h
  have top : ∀ E, Uniform2 E → S.G (schemeTensor η l) (m + 1) (m + 1) E = LevelFunction.mul (lo η l).toNNReal (L.G (m + 1)) E :=
    fun E hE => by rw [S.generator_smul_weight (isWindowWeight_windowIndicator hI) _ le_rfl hE,
        S.generator_full_eq_scheme, S.link η l h hI L _ E hE]
  have low : ∀ E, Uniform2 E → S.G (schemeTensor η l) (m + 1) m E = LevelFunction.mul (lo η l).toNNReal ((L.G m).up (m + 1)) E :=
    fun E hE => (S.generator_smul_weight (isWindowWeight_windowIndicator hI) _ m.le_succ hE).trans
      (congrArg _ (S.link η l h hI L m _ (hE.comp (balanced_reduce m.le_succ))))
  obtain ⟨eA, eB, eC⟩ := projective_constructions_congr hE top low
  simp only [weightedProjectiveTriple, subspaceLiftSum, weightedSlopeSum, eA, eB, eC]
  exact shifted_triples_of_nondegenerate_pair h L m hE

variable {ξ : FrobeniusProjectiveFiltration p W.M} (s : ZMod p)

theorem gram_window_lower_bound_of_test (h : PrimeCoordinates.Orthogonal2 p η l) (hI :
    joinShiftedUnit η l ⊆ admissibleWindow p) {t : ℝ} (ht : 0 < t) (hOneLeT4 : t ≤ 1) (hη : η ≤ t ^ 2)
    (test : norm2 (projectiveLimit p (threePoints p) (weightedProjectiveTriple S (schemeTensor η l) X Y)) ^ 2 ≤
        pairing2 (projectiveLimit p (threePoints p) (weightedProjectiveTriple S (schemeTensor η l) X Y)) ξ) :
    (8 * m + 5 - (12 * norm2 ξ + 8) * t) * logInner p (schemeTensor η l) (schemeTensor η l) ≤
      pairing2 (ξ.eval2 (embed2 p s)) (weightedSlopeSum S (schemeTensor η l) X Y s) := by
  have fib := test.trans (LocalModels.ProjectiveFiltration.gram_le_gram_genericFiber _ _ (embed2 p s))
  rw [norm_projective_limit_eq_fiber p _ _ (embed2 p s), generic_fiber_projective_limit] at fib
  have controlled_approx_of_same_point := (window_limits_eq_and_fiber_dist_le hE S h hI).2 s
  obtain ⟨e₁, e₂⟩ := window_errors_le_weightPairing h ht hOneLeT4 hη
  have key := gram_lower_bound_of_dist_le fib le_rfl (y := weightedSlopeSum S (schemeTensor η l) X Y s)
  rw [norm_weightedSlopeSum_sq S hE ((isWindowWeight_windowIndicator hI).smul _),
      LocalModels.ProjectiveFiltration.normFromZero_genericFiber] at key
  have lin := mul_le_mul_of_nonneg_left ((Real.le_sqrt_of_sq_le controlled_approx_of_same_point).trans e₁) (normOf_nonneg ξ)
  linarith

theorem gram_open_lower_bound_of_tests {U : Set ℝ} (hU : IsOpen U) (hI : U ⊆ admissibleWindow p)
    (test : ∀ η l, PrimeCoordinates.Orthogonal2 p η l → joinShiftedUnit η l ⊆ U →
      norm2 (projectiveLimit p (threePoints p) (weightedProjectiveTriple S (schemeTensor η l) X Y)) ^ 2 ≤
          pairing2 (projectiveLimit p (threePoints p) (weightedProjectiveTriple S (schemeTensor η l) X Y)) ξ) :
    (8 * m + 5) * logInner p (indicatorWeight U) (indicatorWeight U) ≤ pairing2 (ξ.eval2 (embed2 p s))
        (weightedSlopeSum S (indicatorWeight U) X Y s) := by
  have pf := isWindowWeight_identityIndicator hU.measurableSet hI
  have one : (1 : ℝ) ≤ 8 * m + 5 := by linarith [m.cast_nonneg (α := ℝ)]
  have hXi := normOf_nonneg ξ
  rw [← norm_weightedSlopeSum_sq S hE pf s]
  refine norm_sq_le_gram_of_approx (8 * m + 5 + (12 * norm2 ξ + 8)) fun t ht hOneLeT4 => ?_
  obtain ⟨η, Λ, hη, hLambda, sub, controlled_approx_of_same_point⟩ := exists_routing_approx S.hScaledBound8 hU hI (pow_pos ht 2)
  have hAdmissibleFamily : ∀ l ∈ Λ, isWindowWeight p (schemeTensor η l) := fun l hl =>
      (isWindowWeight_windowIndicator ((sub l hl).trans hI)).smul _
  refine ⟨weightedSlopeSum S (∑ l ∈ Λ, schemeTensor η l) X Y s, ?_, ?_⟩
  · refine le_trans (b := (8 * m + 5) * t) (abs_le_of_sq_le_sq' ?_ (by positivity)).2
      (mul_le_mul_of_nonneg_right (by linarith) ht.le)
    rw [dist_comm, dist_weightedSlopeSum_sq S hE pf (isWindowWeight.sum2 hAdmissibleFamily), mul_pow]
    exact mul_le_mul (le_self_pow₀ one two_ne_zero) controlled_approx_of_same_point.le
      (MeasureTheory.integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
  · have sum := (Finset.sum_le_sum fun l hl => gram_window_lower_bound_of_test hE S s (hLambda.par l hl)
      ((sub l hl).trans hI) ht hOneLeT4 hη.le
      (test η l (hLambda.par l hl) (sub l hl))).trans (sum_gram_le_gram_weightedSlopeSum S hE hAdmissibleFamily s _)
    rw [← Finset.mul_sum, ← weightPairing_window_sum_self hLambda fun l hl => (sub l hl).trans hI] at sum
    rw [norm_weightedSlopeSum_sq S hE (isWindowWeight.sum2 hAdmissibleFamily), ← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (MeasureTheory.integral_nonneg fun _ => by positivity)) sum
    have : 0 ≤ (12 * norm2 ξ + 8) * t := by positivity
    nlinarith [mul_le_mul_of_nonneg_left one this, mul_nonneg (sq_nonneg (8 * m + 5 : ℝ)) ht.le]

end AuxiliaryTheory.CoordinateModels.WeightedProjectiveGeometry
