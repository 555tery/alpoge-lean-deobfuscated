/- Reading edition
Combines individual prime power moves into a chain transfer and bounds the base point’s
displacement under renamings that nearly preserve the chain coordinates.
-/

import P.ExplicitBounds.B.BlockGramDistanceEstimates
import P.ExplicitBounds.T.TransferStepDecomposition
import P.ExplicitBounds.W.WeightedRepresentationEstimates
import P.ExplicitBounds.L.LocalDegreeEstimateAssembly

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone

variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : ScaleParameters d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem dist_scaled_nu_le (q : Nat.Primes) (m : ℕ) (y y' : A.M.F) :
    dist ((A.pl q).nu2 ((m : ℝ≥0) • y)) ((A.pl q).nu2 ((m : ℝ≥0) • y')) ≤ m * dist y y' := by
  refine ((A.pl q).center_properties _ _).1.trans ?_
  rw [Filtration2.truncation_smul, Filtration2.truncation_smul, MetricCone.dist_smul_smul, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (Filtration2.dist_truncation_le (A.pl q).mass_eq_one y y') (Nat.cast_nonneg m)

private theorem dist_rename_scaled_nu_le (q : Nat.Primes) (g : finiteRenamingGroup) (m : ℕ) (y : A.M.F) :
    dist (g • (A.pl q).nu2 ((m : ℝ≥0) • y)) ((A.pl q).nu2 ((m : ℝ≥0) • y)) ≤
      m * dist (g • y) y := by
  rw [← (A.placeData_actOn q g _ y ((A.pl q).nu2 y)).1, A.toEquivariantModel.actOn_smul]
  exact dist_scaled_nu_le q m (g • y) y

private theorem mul_log_two_mul_le_two_mul_sq {c : ℝ} (hc : 0 ≤ c) {R : ℕ} (hR : 1 ≤ R) :
    c * R * Real.log (2 * R) ≤ 2 * c * (R : ℝ) ^ 2 := by
  have hLogTwoRLe : Real.log (2 * R) ≤ 2 * R :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  calc c * R * Real.log (2 * R) ≤ c * R * (2 * R) := by gcongr
    _ = 2 * c * (R : ℝ) ^ 2 := by ring

omit [Fintype ι] [DecidableEq ι] in
private theorem two_le_q_pow_fifty_nine (h : K.NumericalBounds3) : 1 + 1 ≤ K.Q ^ 59 := by
  have := h.hundred_mul_q_pow_le_nat (i := 0) (j := 59) (by norm_num)
  rw [pow_zero] at this
  omega

namespace PrimeStepConditions
variable {R : ChainFrame K dep τ} {q : Nat.Primes} {m : ℕ}

theorem has_transfer_move (h : K.NumericalBounds3) (hs : DepthWeightBounds K dep τ) (hg : PrimeStepConditions R q m) :
    R.hasTransferMove q m := by
  have hloc : ∀ α, Loc (R.Z α) := R.hCoordFamily.1
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hFrameCondition2 := (K.frame_conditions_of_size_bounds h (Z' := R.Z) 1 R.hCoordFamily (fun α =>
      (scaleAt_mem_sizes_and_ge_base h α).2)
    (card_indexTypes_le_pow h hs).1).2.1
  have hc := two_le_q_pow_fifty_nine h
  have hy := (ScaleParameters.representsWeights.distance_gram_and_norm_bounds h hFrameCondition2 R.baseRepresents
      R.stepRepresents.2 (by norm_num) (by norm_num)
    hc).1
  have hd : dist ((A.pl q).nu2 ((m : ℝ≥0) • R.yp)) (R.scaledBasePoint q m) ≤
      m * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lambdaScale + (K.levelLambdaDivPow 60 + K.levelLambdaDivPow 60 + 1)) := by
    refine (dist_scaled_nu_le q m R.yp R.y₀).trans (mul_le_mul_of_nonneg_left ?_ hm)
    rw [dist_comm]
    linarith [(abs_le.1 hy).2, gramDist_chainWeight_fullWeight_le h hs]
  have hp : (K.Q : ℝ) ^ 15 * (K.π / (K.Q : ℝ) ^ 20) ≤ K.π / 4 := by
    rw [h.q_pow_mul_div_q_pow K.π (a := 15) (i := 5) (j := 20) rfl]
    have := h.hundred_mul_q_pow_le_real (i := 0) (j := 5) (by norm_num)
    rw [pow_zero] at this
    exact div_le_div_of_nonneg_left h.pi_lower_bounds.1.le (by norm_num) (by linarith)
  have e1 : (K.Q : ℝ) ^ 15 * (m * K.levelLambdaDivPow 59) = m * K.levelLambdaDivPow 44 := by
    rw [mul_left_comm, h.q_pow_mul_scaled_lambda (a := 15) (i := 44) rfl]
  have hZeroTwoBound := h.hundred_mul_q_pow_le_real (i := 0) (j := 2) (by norm_num)
  have hZeroFortyFourBound := h.scaled_lambda_antitone (i := 0) (j := 44) (by norm_num)
  have hZeroSixtyBound := h.scaled_lambda_antitone (i := 0) (j := 60) (by norm_num)
  rw [K.scaled_lambda_zero] at hZeroFortyFourBound hZeroSixtyBound
  have hunit : K.levelLambdaDivPow 44 +
      2 * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lambdaScale + (K.levelLambdaDivPow 60 + K.levelLambdaDivPow 60 + 1)) ≤
      2 * (K.Q : ℝ) ^ 2 * K.lambdaScale := by
    nlinarith [h.one_le_lambda]
  refine ((approxRealizes_transfer h hs hloc (div_nonneg h.pi_lower_bounds.1.le (h.q_pow_pos 20).le)
    (mul_nonneg hm (h.scaled_lambda_pos 59).le) hg.step).absorb_shift (R.scaledBasePoint q m)).mono hp ?_
  rw [e1]
  nlinarith [mul_le_mul_of_nonneg_left hunit hm]

theorem base_point_displacement_le (h : K.NumericalBounds3) (hs : DepthWeightBounds K dep τ)
    (hg : PrimeStepConditions R q m) (g : finiteRenamingGroup) (hoff : FamilyDisagreementBound (renameFamily g (R.Z ∘ Sum.inl)) (R.Z ∘
        Sum.inl) K.π) :
    dist (g • R.scaledBasePoint q m) (R.scaledBasePoint q m) ≤ m * (3 * K.levelLambdaDivPow 60) := by
  have hInlAtZero : ApproxProductUniform (R.Z ∘ Sum.inl) (extendedFrameSize K dep ∘ Sum.inl) 0 :=
    coupling_laws_hold.1 R.Z (extendedFrameSize K dep) 0 R.hCoordFamily ⟨Sum.inl, Sum.inl_injective⟩
  have hFrameCondition2 := (K.frame_conditions_of_size_bounds h (Z' := R.Z ∘ Sum.inl) 1 hInlAtZero (fun α =>
      (scaleAt_mem_sizes_and_ge_base h _).2)
    (card_indexTypes_le_pow h hs).2.1).2.1
  have hc := two_le_q_pow_fifty_nine h
  have hSmulOffset := (R.leftRepresents.smul h g fun α => R.hCoordFamily.1 (Sum.inl α)).change_frame h (i := 99) hoff
  have hy := (ScaleParameters.representsWeights.distance_gram_and_norm_bounds h hFrameCondition2 hSmulOffset
      R.leftRepresents (by norm_num) (by norm_num) hc)
  have : dist (g • R.y₀) R.y₀ ≤ 3 * K.levelLambdaDivPow 60 := by
    linarith [(abs_le.1 hy.1).2, hy.2.2.2.2, h.one_le_scaled_lambda (i := 60) le_rfl]
  exact (dist_rename_scaled_nu_le q g m R.y₀).trans (mul_le_mul_of_nonneg_left this m.cast_nonneg)

theorem base_point_origin_bound (h : K.NumericalBounds3) (hs : DepthWeightBounds K dep τ) (hg : PrimeStepConditions R q m) :
    hasBoundedOriginDistance K q (R.scaledBasePoint q m) := by
  have hFrameCondition2 := (K.frame_conditions_of_size_bounds h (Z' := R.Z) 1 R.hCoordFamily (fun α =>
      (scaleAt_mem_sizes_and_ge_base h α).2)
    (card_indexTypes_le_pow h hs).1).2.1
  have hc := two_le_q_pow_fifty_nine h
  have hy := (ScaleParameters.representsWeights.distance_gram_and_norm_bounds h hFrameCondition2 R.baseRepresents
      R.baseRepresents (by norm_num) (by norm_num)
    hc).2.2.1
  have hN : 0 ≤ norm2 R.y₀.center2 := by
    rw [← IndexSet.dist_center_origin (A.pl q)]
    exact dist_nonneg
  have hlu : m * Real.log (q : ℕ) ≤ K.chainSpacing := by linarith [hg.hi, h.scaleWidthBound.1]
  have hScaledJLe : K.levelLambdaDivPow 73 * K.J ≤ (K.Q : ℝ) ^ 8 * K.lambdaScale / 2 * K.J := by
    have h1 := h.scaled_lambda_antitone (i := 0) (j := 73) (by norm_num)
    have h2 := h.hundred_mul_q_pow_le_real (i := 0) (j := 8) (by norm_num)
    rw [K.scaled_lambda_zero, pow_zero] at *
    exact mul_le_mul_of_nonneg_right (by nlinarith [h.lambda_pos]) h.j_pos.le
  unfold hasBoundedOriginDistance ChainFrame.scaledBasePoint
  rw [IndexSet.dist_center_origin, Filtration2.truncation_smul, normOf_smul, NNReal.coe_natCast]
  calc Real.log (q : ℕ) * (m * norm2 R.y₀.center2) = (m * Real.log (q : ℕ)) * norm2 R.y₀.center2 := by ring
    _ ≤ K.chainSpacing * (TowerApproximation2.coefficientDistance K.level (baseWeight2 K dep τ) 0 +
        K.levelLambdaDivPow                                60) :=
        by
        gcongr
        · exact h.chain_spacing_pos.le
        · linarith [(abs_le.1 hy).2]
    _ = K.chainSpacing * TowerApproximation2.coefficientDistance K.level (baseWeight2 K dep τ) 0 +
        K.levelLambdaDivPow                                 73 *
        K.J := by
        rw [mul_add, K.chain_spacing_mul_scaled_lambda]
    _ ≤ (K.Q : ℝ) ^ 8 * K.lambdaScale * K.J := by
        linarith [stepScale_mul_gramNorm_chainWeight_le h hs]

theorem residueRatio (h : K.NumericalBounds3) (hs : DepthWeightBounds K dep τ) (hg : PrimeStepConditions R q m) :
    Symmetrization.AlmostSuperadditive K.level R.I (fun y => -LocalDegreeBounds.adjustedFiltrationDegree d q (R.scaledBasePoint q m) y)
      ((K.Q : ℝ) ^ 8 * K.lambdaScale * K.J) (K.levelLambdaDivPow 60 * K.J) (K.J / (K.Q : ℝ) ^ 60) := by
  have hvol : (A.pl q).volume3 (R.scaledBasePoint q m) = 0 := ((A.pl q).center_properties _ 0).2.1
  refine ⟨fun y z hy hz => ?_, fun g y hg' hy => ?_, fun y hy => ?_⟩
  · have := (LocalDegreeBounds.local_degree_estimates.boxSum A d q (R.scaledBasePoint q m) hvol).2 K.level.degreeEstimateConstant y z
      K.level.quarterRootScale K.level.hScaleBound29.box
      K.level.hOneLeFloor hy.1 hz.1 hy.2.1 hz.2.1
    have := mul_log_two_mul_le_two_mul_sq K.level.hScaleBound29.nonneg K.level.hOneLeFloor
    linarith [h.exponent_le_vanishing_bound]
  · obtain ⟨I', hdisj, hDisjointWitness⟩ := hg'
    have hTranslatedInl : FamilyDisagreementBound (renameFamily g (R.Z ∘ Sum.inl)) (R.Z ∘ Sum.inl) K.π := by
      rw [show renameFamily g (R.Z ∘ Sum.inl) = R.Z ∘ Sum.inl from
        funext fun x => PrimeCoordinates.Renaming.rename_eq_of_disjoint hDisjointWitness hdisj.symm (R.leftDepends x)]
      exact (show FamilyDisagreementBound (R.Z ∘ Sum.inl) (R.Z ∘ Sum.inl) 0 by simp [FamilyDisagreementBound,
          PrimeCoordinates.prob]).trans
        h.pi_lower_bounds.1.le
    have hd := hg.base_point_displacement_le h hs g hTranslatedInl
    have e1 := (LocalDegreeBounds.local_degree_estimates.action_property A d q g (g⁻¹ • R.scaledBasePoint q m)).2.2.1 y hy.1
    rw [smul_inv_smul] at e1
    have e2 := (LocalDegreeBounds.local_degree_estimates.lipschitz A d q (g⁻¹ • R.scaledBasePoint q m) (R.scaledBasePoint q m)
      ((A.height_smul_origin_fixed q g⁻¹ _).1.trans hvol) hvol).2.1 y
    have hdist : dist (g⁻¹ • R.scaledBasePoint q m) (R.scaledBasePoint q m) =
        dist (g • R.scaledBasePoint q m) (R.scaledBasePoint q m) := by
      rw [← dist_smul g, smul_inv_smul, dist_comm]
    have hn : 0 ≤ norm2 y.center2 := dist_nonneg
    have hThreeMLogQLeJ : 3 * (m * Real.log ((q : ℕ) : ℝ)) ≤ K.J := by
      have := h.hundred_mul_q_pow_le_real (i := 0) (j := 13) (by norm_num)
      have := h.q_pow_mul_chain_spacing
      nlinarith [hg.hi, h.scaleWidthBound.1, h.chain_spacing_pos]
    have hLogQDistBound : Real.log ((q : ℕ) : ℝ) * (norm2 y.center2 * dist (g⁻¹ • R.scaledBasePoint q m) (R.scaledBasePoint q m))
        ≤ K.levelLambdaDivPow 60 * K.J * norm2 y.center2 := by
      rw [hdist]
      calc Real.log ((q : ℕ) : ℝ) * (norm2 y.center2 * dist (g • R.scaledBasePoint q m) (R.scaledBasePoint q m))
          ≤ Real.log ((q : ℕ) : ℝ) * (norm2 y.center2 * (m * (3 * K.levelLambdaDivPow 60))) := by gcongr
        _ = K.levelLambdaDivPow 60 * norm2 y.center2 * (3 * (m * Real.log ((q : ℕ) : ℝ))) := by ring
        _ ≤ K.levelLambdaDivPow 60 * norm2 y.center2 * K.J := by
          gcongr
          exact mul_nonneg (h.scaled_lambda_pos 60).le hn
        _ = K.levelLambdaDivPow 60 * K.J * norm2 y.center2 := by ring
    change -LocalDegreeBounds.adjustedFiltrationDegree d q (R.scaledBasePoint q m) y - K.levelLambdaDivPow 60 * K.J * norm2 y.center2 ≤
      -LocalDegreeBounds.adjustedFiltrationDegree d q (R.scaledBasePoint q m) (A.toEquivariantModel.modularAction g y)
    rw [e1]
    linarith [(abs_le.1 e2).2]
  · calc -LocalDegreeBounds.adjustedFiltrationDegree d q (R.scaledBasePoint q m) y
        ≤ Real.log ((q : ℕ) : ℝ) * dist (R.scaledBasePoint q m) ImportedChain.o * norm2 y.center2 :=
          (LocalDegreeBounds.local_degree_estimates.lipschitz A d q _ _ hvol hvol).2.2.2.1 y hy.1
      _ ≤ (K.Q : ℝ) ^ 8 * K.lambdaScale * K.J * norm2 y.center2 :=
          mul_le_mul_of_nonneg_right (hg.base_point_origin_bound h hs) dist_nonneg

end PrimeStepConditions

end ArithBounds.InfiniteDepthScaling
