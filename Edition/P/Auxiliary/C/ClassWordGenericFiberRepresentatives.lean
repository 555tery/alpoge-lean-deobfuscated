/- Reading edition
Defines class words with fixed integral node matrices and controlled radii, then relates
generic fiber representatives to evaluations at reduced rational parameters.
-/

module

public import P.Auxiliary.P.PrimeReductionApproximationAndLimits
public import P.Auxiliary.G.GenericFiberReductionAtIntegralNodes
import P.Auxiliary.C.ConeNormalizationGrowthEstimates
import P.Auxiliary.I.IntegerStepBoundedFiltrations

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.ClassWordReduction
open FiltrationApproximation
variable {R : GrowthScale} (S : FinitePlace2 R) {k : ℕ}

structure AdmissibleFamily (E : ℕ → ArithmeticModel.IntegralSupportData S.A k) (N : Fin k → ℤ) (H : ℕ) (c : ℝ≥0) : Prop where
  mappedLift : ∀ i v, (E i).mappedLift v = branchSpace (N v)
  adm : ∀ v, S.IsAdmissibleExtension fun i => (E i).z v
  range : ∀ᶠ i in (R.U : Filter ℕ), ((E i).degree2 : ℝ) ≤ c * S.lam i
  H_eq_map_weight : ∀ i, (E i).H = H

theorem eventually_ceil_mul_lambda_le (a : ℝ≥0) :
    ∀ᶠ i in (R.U : Filter ℕ), ((⌈(a : ℝ) * S.lam i⌉₊ : ℕ) : ℝ) ≤ (a + 1) * S.lam i := by
  filter_upwards [eventually_one_le_lam S] with i hl
  linarith [Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)]

theorem lambda_isBigO_J : (fun i => (S.lam i : ℝ)) =O[(R.U : Filter ℕ)] R.J := by
  refine .of_bound' ?_
  filter_upwards [R.hU S.eventualGrowthBound, eventually_one_le_J R] with i hi hIndexJ
  rw [Real.norm_natCast]
  exact hi.trans ((Real.rpow_le_self_of_one_le hIndexJ (by norm_num)).trans (le_abs_self _))

theorem lambda_cubed_mul_J_isLittleO_J_pow : (fun i => S.lam i * ((S.lam i : ℝ) ^ 2 * R.J i)) =o[(R.U :
    Filter ℕ)] fun i => R.J i ^ 4 := by
  have sq : (fun i => (S.lam i : ℝ) ^ 2) =O[(R.U : Filter ℕ)] R.J := by
    refine .of_bound' ?_
    filter_upwards [R.hU S.eventualGrowthBound, eventually_one_le_J R] with i hi hIndexJ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans (le_trans ?_ (le_abs_self _))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_self_of_one_le hIndexJ (by norm_num)
  have hPowLittleO := (isLittleO_pow_pow_atTop_of_lt (by norm_num : 3 < 4)).comp_tendsto (GrowthScale.tendsto_scale_atTop (R := R))
  exact ((lambda_isBigO_J S).mul (sq.mul (isBigO_refl R.J _))).trans_isLittleO
    (hPowLittleO.congr_left fun i => by simp only [Function.comp]; ring)

theorem pair_height_isBigO_J {s₁ s₂ : IntegerSequence} (h₁ : R.ExpBounded s₁) (h₂ : R.ExpBounded s₂) :
    (fun i => ht (s₁ i, s₂ i)) =O[(R.U : Filter ℕ)] R.J := by
  obtain ⟨C₁, h₁⟩ := h₁
  obtain ⟨C₂, h₂⟩ := h₂
  refine .of_bound (max (max C₁ C₂) 0) ?_
  filter_upwards [h₁, h₂, eventually_one_le_J R] with i h₁ h₂ hIndexJ
  have pos : 0 ≤ R.J i := by linarith
  rw [ht, Real.norm_of_nonneg (Real.log_natCast_nonneg _), Real.norm_of_nonneg pos]
  have exp : ∀ {x : ℤ} {C : ℝ}, (|x| : ℝ) ≤ Real.exp (C * R.J i) → C ≤ max C₁ C₂ →
      (x.natAbs : ℝ) ≤ Real.exp (max (max C₁ C₂) 0 * R.J i) := fun hx hC => by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact hx.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (hC.trans (le_max_left _ _)) pos))
  rcases Nat.eq_zero_or_pos (max (s₁ i).natAbs (s₂ i).natAbs) with zero | positive
  · rw [zero, Nat.cast_zero, Real.log_zero]
    positivity
  · rw [Real.log_le_iff_le_exp (Nat.cast_pos.2 positive), Nat.cast_max]
    exact max_le (exp h₁ (le_max_left _ _)) (exp h₂ (le_max_right _ _))

variable {S} {E : ℕ → ArithmeticModel.IntegralSupportData S.A k} {N : Fin k → ℤ} {H : ℕ} {c : ℝ≥0} {s₁ s₂ : IntegerSequence}

namespace AdmissibleFamily

theorem total_radius_isBigO_lambda (h : AdmissibleFamily S E N H c) :
    (fun i => ((E i).degree2 : ℝ)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
  .of_bound c (h.range.mono fun i hi => by rwa [Real.norm_natCast, Real.norm_natCast])

theorem height_isBigO_J_sq (h : AdmissibleFamily S E N H c) (C : ℝ) : (fun i => ∑ v, S.d.D ((E i).z v) +
    C * (E i).degree2 ^ 2 * Real.log (2 * (E i).H * (E i).degree2)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
  have log : (fun i => Real.log (2 * (E i).H * (E i).degree2)) =O[(R.U : Filter ℕ)] R.J := by
    refine IsBigO.trans (.of_bound' (.of_forall fun i => ?_))
      ((h.total_radius_isBigO_lambda.trans (lambda_isBigO_J S)).const_mul_left (2 * H))
    have nonneg : 0 ≤ Real.log (2 * H * (E i).degree2) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * (E i).degree2)
    rw [h.H_eq_map_weight, Real.norm_of_nonneg nonneg]
    exact (Real.log_le_self (by positivity)).trans (le_abs_self _)
  exact (IsBigO.fun_sum fun v _ => (h.adm v).height).add (((h.total_radius_isBigO_lambda.pow 2).const_mul_left C).mul log)

theorem agreeOff (h : AdmissibleFamily S E N H c) {i : ℕ} (h₂ : s₂ i ≠ 0) (h₁ : ∀ v, s₁ i ≠ N v * s₂ i) :
    (E i).IsAdapted (intPairToRat (s₁ i, s₂ i)) :=
  ⟨fun e => Int.cast_ne_zero.2 h₂ (congrArg Prod.snd e), fun v =>
    (node_linear_form_eq_sub_mul _ (h.mappedLift i v ▸ (E i).cast v) _ _).trans_ne (Int.cast_ne_zero.2 (sub_ne_zero.2 (h₁ v)))⟩

theorem exists_point_of_approx (h : AdmissibleFamily S E N H c) (h₁ : R.ExpBounded s₁) (h₂ : R.ExpBounded s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ IsCoprime (s₁ i) (s₂ i) ∧ ∀ v, s₁ i ≠ N v * s₂ i) :
    ∃ (x : S.X) (y : ℕ → S.A.M.F), S.DegreeCompatible y x.1 ∧
      ∀ᶠ i in (R.U : Filter ℕ), y i = (E i).eval2 (intPairToRat (s₁ i, s₂ i)) ∧ LocalModels.IsIntegerStep (y i) (E i).degree2 := by
  have off : ∀ᶠ i in (R.U : Filter ℕ), (E i).IsAdapted (intPairToRat (s₁ i, s₂ i)) := hs.mono fun i hi => h.agreeOff hi.1 hi.2.2
  have fin := fun i => ArithmeticModel.finite_basic_data_fiber (E i).toData2 (E i).fin (intPairToRat (s₁ i, s₂ i))
  have mean : (fun i => ((E i).eval2 (intPairToRat (s₁ i, s₂ i))).mean2) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
    (IsLittleO.fun_sum (s := Finset.univ) fun v _ => (h.adm v).mean).congr'
      (off.mono fun i hi => by simp only [← (E i).supportFiltration_eval_of_adapted hi, (E i).supportFiltration_degree_eq_sum hi.1]) .rfl
  have height : (fun i => S.d.D ((E i).eval2 (intPairToRat (s₁ i, s₂ i)))) =O[(R.U : Filter ℕ)]
      fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
    refine IsBigO.trans (.of_bound' ?_)
      ((h.height_isBigO_J_sq S.c₀).add ((h.total_radius_isBigO_lambda.pow 2).mul (pair_height_isBigO_J h₁ h₂)))
    filter_upwards [hs, off] with i hi hoff
    rw [Real.norm_of_nonneg (S.d.D_nonneg (fin i))]
    exact ((S.hA.evaluationDegree (E i) _ hi.2.1 hoff).trans_eq (add_right_comm _ _ _)).trans (le_abs_self _)
  obtain ⟨y, adm, hAdmissibleAux, target_matches⟩ := FinitePlace2.exists_admissible_eventually_eq _ (fun i => (E i).degree2)
    (off.mono fun i hi => ⟨fin i, (E i).supportFiltration_eval_of_adapted hi ▸ (E i).supportFiltration_eval_boundedBy hi.1⟩)
    (h.total_radius_isBigO_lambda.trans (lambda_isBigO_J_tenth S)) mean height
  obtain ⟨x, rep⟩ := adm.exists_measurable_rep
    ⟨c, h.range.mono fun i hi => ((hAdmissibleAux i).bounded2.norm_le_of_boundedBy (Nat.cast_nonneg _) S.A.mass.le).trans hi⟩
  have bdd : x ∈ S.boundedStepSet c :=
    ⟨y, rep, h.range.mono fun i hi => (hAdmissibleAux i).mono (Nat.cast_le.1 (hi.trans (Nat.le_ceil _)))⟩
  exact ⟨⟨x, FinitePlace2.boundedStepSet.pairModel_property bdd⟩, y, rep, target_matches.mono fun i hi => ⟨hi, hAdmissibleAux i⟩⟩
end AdmissibleFamily

abbrev residueRatio (s₁ s₂ : IntegerSequence) (p : ℕ × Nat.Primes) : ZMod p.2 := (s₁ p.1 : ZMod p.2) / (s₂ p.1 : ZMod p.2)

abbrev twice_score_sub_norm_sq_le (N : Fin k → ℤ) (u : Fin k → S.PrimeFiltrationFamily) (s₁ s₂ : IntegerSequence) :
    S.PrimeFiltrationFamily := fun p =>
  perfectFieldFiltration (K := AlgebraicClosure (ZMod p.2)) p.2 (fun v => residueProjectivePoint (N v :
      ZMod p.2)) (fun v => u v p) (residueProjectivePoint (residueRatio s₁ s₂ p))

theorem cast_coprime_pair_ne_zero {u : IntegerSequence} (hu : R.ExpBounded u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.indexedPrimeFilter, (u p.1 : ZMod p.2) ≠ 0 :=
  (R.eventually_primes_not_dvd u hu h0).mono fun _ hp e => hp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)

theorem eventually_injective_int_cast (R : GrowthScale) (hN : Function.Injective N) :
    ∀ᶠ p in R.indexedPrimeFilter, Function.Injective fun v => (N v : ZMod p.2) := by
  have hEventuallyDiffNeZero : ∀ v w, ∀ᶠ p in R.indexedPrimeFilter, v ≠ w → ((N v - N w : ℤ) : ZMod p.2) ≠ 0 := fun v w => by
    by_cases e : v = w
    · exact .of_forall fun _ h => absurd e h
    · exact (cast_coprime_pair_ne_zero (GrowthScale.exponential_bound_const _) (.of_forall fun _ =>
        sub_ne_zero.2 (hN.ne e))).mono fun _ h _ => h
  filter_upwards [eventually_all.2 fun v => eventually_all.2 (hEventuallyDiffNeZero v)] with p hp v w e
  by_contra hNonzero
  exact hp v w hNonzero (by rw [Int.cast_sub, sub_eq_zero]; exact e)

theorem AdmissibleFamily.reduce2 (h : AdmissibleFamily S E N H c) (hN : Function.Injective N) (h₁ :
    R.ExpBounded s₁) (h₂ : R.ExpBounded s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ ∀ v, s₁ i ≠ N v * s₂ i) {x : S.X} {y} (rep : S.DegreeCompatible y x.1)
    (target_matches : ∀ᶠ i in (R.U : Filter ℕ), y i = (E i).eval2 (intPairToRat (s₁ i, s₂ i))) :
    S.IntegralChangeOfBasis x (twice_score_sub_norm_sq_le N (fun v p => S.A.restrictValue p.2 ((E p.1).z v)) s₁ s₂) := by
  choose reductionDefect nonneg sum importedHeightGapProof using fun i => S.hA.goodReduction (E i)
  have total := ((h.total_radius_isBigO_lambda.const_mul_left 2).mul (h.height_isBigO_J_sq S.c₀)).trans_isLittleO
      (lambda_cubed_mul_J_isLittleO_J_pow S)
  have small := R.eventually_primes_le_inv_sq reductionDefect (.of_forall nonneg) (total.eventuallyLE.mono fun i hi s =>
    (sum i s).trans ((le_abs_self _).trans (hi.trans_eq (Real.norm_of_nonneg (by positivity)))))
  have off : ∀ v, ∀ᶠ p in R.indexedPrimeFilter, ((s₁ p.1 - N v * s₂ p.1 : ℤ) : ZMod p.2) ≠ 0 := fun v =>
    (cast_coprime_pair_ne_zero (h₁.add ((GrowthScale.exponential_bound_const (N v)).mul h₂).neg2)
      (hs.mono fun i hi => by simpa [← sub_eq_add_neg, sub_eq_zero] using hi.2 v)).mono
      fun p hp => by simpa [sub_eq_add_neg] using hp
  have linear : (fun i => 4 * ((E i).degree2 : ℝ)) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 :=
    (h.total_radius_isBigO_lambda.const_mul_left 4).trans_isLittleO
      ((isLittleO_pow_pow_atTop_of_lt one_lt_two).comp_tendsto (tendsto_lambda_atTop S) |>.congr_left fun i => pow_one _)
  refine (FinitePlace2.reduction_rep_of_representative rep).congr (IsLittleO.of_pow (n := 2) (IsBigO.trans_isLittleO (.of_bound' ?_)
    (linear.comp_tendsto R.tendsto_fst_primesFilter)) two_ne_zero)
  filter_upwards [small, eventually_all.2 off, eventually_injective_int_cast R hN, cast_coprime_pair_ne_zero h₂
      (hs.mono fun _ hi => hi.1),
    R.tendsto_fst_primesFilter.eventually target_matches, R.tendsto_fst_primesFilter.eventually
        (eventually_one_le_J R)] with p small off inj unit target_matches hIndexJ
  have hReductionSpec := dist_reduced_fiber_eval_sq_le (E p.1) (h.mappedLift p.1) p.2 (fun E' red =>
      (importedHeightGapProof p.1 p.2 E' red).2 (s₁ p.1, s₂ p.1)) inj unit off
  have le_one : reductionDefect p.1 p.2 ≤ 1 := small.trans ((div_le_one (by positivity)).2 (one_le_pow₀ hIndexJ))
  rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _), target_matches]
  exact hReductionSpec.trans ((mul_le_of_le_one_right (by positivity) le_one).trans (le_abs_self _))

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.ClassWordReduction
