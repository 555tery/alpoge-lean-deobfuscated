/- Reading edition
Combines preservation under shear, modular unit scaling, a weighted Gram lower bound, and
a filtration step distance estimate.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.V.ValueContextPowerAndErrorArithmetic
import P.Arithmetic.P.PartialShearsAndPairedLevelWeights

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem shear_preserves_residue_condition (hH : modApproxSurjectiveAdditiveMap) {dep : ι → ℕ} (N : ℕ) [NeZero N] (z : ι → ℤ) (F : IsPlaneNorm dep → IntegerObservable)
    (E : IsPlaneNorm dep → SampleDomain → ZMod N) (p : ℝ) (hE : ModApprox N F E p) :
    ModApprox N (G.survives dep z F) (fun α ω => G.shearAddHom2 (dep := dep) (fun l => (z l : ZMod N)) (fun α => E α ω) α) p :=
  hH N F E p (G.survives dep z F) (G.shearAddHom2 fun l => (z l : ZMod N)) hE (G.shear_add_hom_surjective _) fun ω => by
    funext ⟨β, b⟩
    cases b <;> simp [G.shearAddHom2, G.survives]

theorem scaled_shear_eq_unit_mul_shear {dep : ι → ℕ} {N q : ℕ} (hq : IsUnit (q : ZMod N)) (SubmodulesInCoordinateSpan : ι → ℕ) (z : ι → ℤ)
    (E : IsPlaneNorm dep → SampleDomain → ZMod N) :
    linear_theta_comparison q SubmodulesInCoordinateSpan z E = fun α ω => ((if α.2 then hq.unit ^ SubmodulesInCoordinateSpan (G.SignedDigitExpansion.slot α.1) else 1 : (ZMod N)ˣ) : ZMod N) *
      G.shearAddHom2 (dep := dep) (fun l => (z l : ZMod N)) (fun α => E α ω) α := by
  funext ⟨β, b⟩ ω
  cases b <;> simp [linear_theta_comparison, G.shearAddHom2, G.survives]

theorem quarter_kappa_le_weighted_sum {n : ℕ} {dep : ι → ℕ} (hCoordinateDependence : ∀ l, dep l ≤ n) (κ : ℝ) (hκ : 0 ≤ κ)
    (s t : SignedDigitExpansion dep → ℝ≥0) (β : SignedDigitExpansion dep) (hβ : 1 / 2 ≤ s β ∨ 1 / 2 ≤ t β) :
    κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * blockMinGram (IsPlaneNorm dep) n κ x y * G.wt dep s t y := by
  have hnn : ∀ x y, 0 ≤ (G.wt (n := n) dep s t x : ℝ) * blockMinGram (IsPlaneNorm dep) n κ x y * G.wt dep s t y := by
    intro x y
    have : 0 ≤ blockMinGram (IsPlaneNorm dep) n κ x y := by
      unfold blockMinGram
      split_ifs <;> positivity
    positivity
  have hj : G.SignedDigitExpansion.depth3 β < n := G.level_lt_of_pos hCoordinateDependence β
  have key : ∀ (b : Bool) (u : ℝ≥0), 1 / 2 ≤ u → (u = if b then t β else s β) →
      κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * blockMinGram (IsPlaneNorm dep) n κ x y * G.wt dep s t y := by
    intro b u hu hUAux
    set x₀ : IsPlaneNorm dep × Fin n := ((β, b), ⟨G.SignedDigitExpansion.depth3 β, hj⟩)
    have hw : (G.wt (n := n) dep s t x₀ : ℝ) = u := by
      cases b <;> simp [x₀, G.wt, hUAux]
    have hg : blockMinGram (IsPlaneNorm dep) n κ x₀ x₀ = ((G.SignedDigitExpansion.depth3 β : ℕ) + 1) * κ := by
      simp [blockMinGram, x₀]
    have hu' : (1 / 2 : ℝ) ≤ u := by exact_mod_cast hu
    calc κ / 4 ≤ (u : ℝ) * (((G.SignedDigitExpansion.depth3 β : ℕ) + 1) * κ) * u := by
          have h1 : κ ≤ ((G.SignedDigitExpansion.depth3 β : ℕ) + 1) * κ := le_mul_of_one_le_left hκ (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (G.SignedDigitExpansion.depth3 β : ℕ))])
          nlinarith [mul_le_mul hu' hu' (by norm_num) (by linarith)]
      _ = (G.wt (n := n) dep s t x₀ : ℝ) * blockMinGram (IsPlaneNorm dep) n κ x₀ x₀ * G.wt dep s t x₀ := by rw [hw, hg]
      _ ≤ ∑ y, (G.wt (n := n) dep s t x₀ : ℝ) * blockMinGram (IsPlaneNorm dep) n κ x₀ y * G.wt dep s t y :=
          Finset.single_le_sum (fun y _ => hnn x₀ y) (Finset.mem_univ _)
      _ ≤ _ := Finset.single_le_sum (f := fun x => ∑ y, (G.wt (n := n) dep s t x : ℝ) * blockMinGram (IsPlaneNorm dep) n κ x y *
            G.wt dep s t y) (fun x _ => Finset.sum_nonneg fun y _ => hnn x y) (Finset.mem_univ _)
  rcases hβ with h | h
  · exact key false (s β) h rfl
  · exact key true (t β) h rfl

theorem dist_step_le_abs_val_sub {L : Type*} [CompleteValuedLattice L] (w : Filtration2 L) (x x' : ℝ) :
    ValuedLattice.dist2 (w.step x) (w.step x') ≤ |ValuedLattice.val (w.step x) - ValuedLattice.val (w.step x')| := by
  rcases le_total x x' with h | h
  · rw [ValuedLattice.valDist_comm, ValuedLattice.valDist_of_le (w.anti h)]
    exact le_abs_self _
  · rw [ValuedLattice.valDist_of_le (w.anti h), abs_sub_comm]
    exact le_abs_self _

theorem weightLowerBound_holds : WeightLowerBoundReduction := by
  intro scalingLaws det_eq_prod hScalingInput gluedFamily A d n ι _ _ K dep τ a hK hS N c z s t y l b h hN hw hy hl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := scalingLaws.var
  obtain ⟨-, -, -, -, -, -, -, -, -, hScalingStep, hScalingAux, -, hScalingConclusion⟩ := scalingLaws.steps
  have hM := hScalingInput K hK
  have hG := det_eq_prod K dep τ hK hS
  obtain ⟨hYStep, B, hB, hT⟩ := hy
  obtain ⟨hStepLeft, hStepRight⟩ := hM.step c y l hYStep
  have hLamEventuallyPos := hK.eventually_lam_pos
  have hQ := hK.qpow_pos
  unfold LocalGeodesicModel.HasLocalSubmoduleApproximation FrobeniusData.ForMostGoodPrimes
  refine ⟨hStepLeft, ?_, insert a.q B, ?_, fun P hP hPExtra => ?_⟩
  · have hHundredLeDZero : (100 : ℝ) ≤ K.D₀ := by
      have := hK.hundred_mul_q_pow_le_of_lt_real (i := 0) (j := 60) (by norm_num)
      rw [pow_zero, mul_one] at this
      exact this.trans (hK.powerBound3.trans hK.low.2.2.1)
    push_cast
    linarith
  · calc ((insert a.q B).card : ℝ) ≤ B.card + 1 := by exact_mod_cast Finset.card_insert_le _ _
      _ ≤ c * K.μ + 1 := by linarith
      _ ≤ ((c + 2 : ℕ) : ℝ) * K.μ := by push_cast; nlinarith [hK.one_le_mu]
  rw [Finset.mem_insert, not_or] at hPExtra
  refine ⟨hPExtra.1, fun E hE => ?_⟩
  set E' : IsPlaneNorm dep → SampleDomain → ZMod ((P : ℕ) ^ n) := fun α ω => G.shearAddHom2 (dep := dep) (fun l => (z l : ZMod ((P : ℕ) ^ n))) (fun α => E α ω) α with hEDef8
  have hPrimePowBound : ModApprox ((P : ℕ) ^ n) (G.survives dep z a.F) E' (90 * K.π) := shear_preserves_residue_condition hH _ z a.F E _ hE
  have hdy : dist (A.restrictValue P y) (K.S.ζ P E' ((N : ℝ≥0) • G.wt dep s t)) ≤ N * K.invLogPow 52 :=
    hT P hP hPExtra.2 E' (by exact_mod_cast hPrimePowBound)
  have hQNeP : (a.q : ℕ) ≠ (P : ℕ) := fun e => hPExtra.1 (Subtype.ext e.symm)
  have hq : IsUnit ((a.q : ℕ) : ZMod ((P : ℕ) ^ n)) :=
    (ZMod.isUnit_iff_coprime _ _).2 (Nat.Coprime.pow_right _ ((Nat.coprime_primes a.q.2 P.2).2 hQNeP))
  have hKernelProp : Uniform2 fun ω α => linear_theta_comparison (a.q : ℕ) a.SubmodulesInCoordinateSpan z E α ω := (gluedFamily _ _ a.SubmodulesInCoordinateSpan z E hq).1 hE.1
  have hunit : K.S.ζ P (linear_theta_comparison (a.q : ℕ) a.SubmodulesInCoordinateSpan z E) (G.wt dep s t) = K.S.ζ P E' (G.wt dep s t) := by
    rw [scaled_shear_eq_unit_mul_shear hq]
    exact K.S.unit P hP E' _ _ hPrimePowBound.1
  set w := K.S.ζ' P (linear_theta_comparison (a.q : ℕ) a.SubmodulesInCoordinateSpan z E) (G.wt dep s t) with hwDef
  have hDistWZetaLe : dist w (K.S.ζ P E' (G.wt dep s t)) ≤ K.S.firstStandardForm * ∑ x, (G.wt (n := n) dep s t x : ℝ) := by
    rw [← hunit]
    exact K.S.controlled_approx_of_same_point P hP _ _ hKernelProp
  have hNPos : (0 : ℝ≥0) < N := by exact_mod_cast hN
  set y' : A.M.F := (N : ℝ≥0)⁻¹ • y with hDecomp4
  have hzs : K.S.ζ P E' (G.wt dep s t) = (N : ℝ≥0)⁻¹ • K.S.ζ P E' ((N : ℝ≥0) • G.wt dep s t) := by
    rw [← (K.S.scheme_tensor_admissible P hP).smul E' _ _ hPrimePowBound.1, inv_smul_smul₀ hNPos.ne']
  have hDistReduceZetaLe : dist (A.restrictValue P y') (K.S.ζ P E' (G.wt dep s t)) ≤ K.invLogPow 52 := by
    rw [hzs, hDecomp4, ArithmeticModel.reduce_smul, MetricCone.dist_smul_smul]
    calc (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * dist (A.restrictValue P y) (K.S.ζ P E' ((N : ℝ≥0) • G.wt dep s t))
        ≤ (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (N * K.invLogPow 52) := mul_le_mul_of_nonneg_left hdy (by positivity)
      _ = K.invLogPow 52 := by
        have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
        push_cast
        field_simp
  set e := K.invLogPow 52 + K.S.firstStandardForm * ∑ x, (G.wt (n := n) dep s t x : ℝ) with heDef
  have hDistReduceWLe : dist (A.restrictValue P y') w ≤ e := by
    calc dist (A.restrictValue P y') w ≤ dist (A.restrictValue P y') (K.S.ζ P E' (G.wt dep s t)) + dist (K.S.ζ P E' (G.wt dep s t)) w :=
          dist_triangle _ _ _
      _ ≤ e := by rw [dist_comm] at hDistWZetaLe; linarith
  have hex := K.S.exact P hP
  have hnorm : w.extendedGroupLaw = ProbabilityTheory.gaussianReal 0 (norm2 w ^ 2).toNNReal := hex.normal _ _ hKernelProp
  set v : ℝ≥0 := (norm2 w ^ 2).toNNReal with hvDef
  have hLamSqDivLeV : K.lam ^ 2 / 12 ≤ (v : ℝ) := by
    obtain ⟨κ₁, l₁, hz⟩ := hex.zeta
    have hNormSqGram : norm2 w ^ 2 = ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * blockMinGram (IsPlaneNorm dep) n K.S.κ' x y * G.wt dep s t y := by
      rw [← MetricCone.inner_self]
      exact hz.gram _ _ _ hKernelProp
    obtain ⟨β, hβ⟩ := hw.2
    have hq4 := quarter_kappa_le_weighted_sum (fun l => (hS.dep_bounds l).2) K.S.κ' (K.S.kappa_nonneg3.trans hK.ackermannBound2.2.1) s t β hβ
    rw [hvDef, Real.coe_toNNReal _ (sq_nonneg _), hNormSqGram]
    obtain ⟨hLowerBound, hUpperBound, -⟩ := hK.ackermannBound2
    linarith
  have hVRealPos : (0 : ℝ) < v := lt_of_lt_of_le (by positivity) hLamSqDivLeV
  have hVPos : 0 < v := by exact_mod_cast hVRealPos
  have hsq : K.lam / 2 ≤ Real.sqrt v * Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_mul hVRealPos.le]
    apply Real.le_sqrt_of_sq_le
    nlinarith [Real.pi_gt_three]
  have hHalfLamLeSqrt : K.lam / 2 ≤ Real.sqrt (2 * Real.pi * v) := by
    rw [mul_comm (2 * Real.pi), Real.sqrt_mul hVRealPos.le]
    exact hsq
  have hScaledStep : y'.step ((l : ℝ) / N) = y.step l := by
    rw [hDecomp4, Filtration2.smul_step_of_ne_zero (inv_ne_zero hNPos.ne')]
    congr 1
    have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    push_cast
    field_simp
  have hr := hK.errorBound_pos 35
  have hR := hScalingConclusion A P y' w v e (K.invLogPow 35) ((l : ℝ) / N) hVPos hr hnorm hDistReduceWLe
  rw [hScaledStep] at hR
  have hshift : ValuedLattice.dist2 (w.step ((l : ℝ) / N)) (w.step b) ≤ 2 * h / K.lam := by
    refine (dist_step_le_abs_val_sub w _ _).trans ?_
    rw [hScalingAux _ w v hVPos hnorm, hScalingAux _ w v hVPos hnorm]
    refine (hScalingStep _ _ _ (Real.sqrt_pos.2 hVRealPos)).trans ?_
    have hh : 0 ≤ h := (abs_nonneg _).trans hl
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hsq) hLamEventuallyPos]
    nlinarith [mul_le_mul_of_nonneg_left hsq hh, mul_le_mul_of_nonneg_right hl hLamEventuallyPos.le]
  have he : e ≤ 2 * K.invLogPow 52 := by
    have hs := (hG.weight_bounds 1 s t hw.1).2
    have hInvLogPowLe : 100 * K.invLogPow 60 ≤ K.invLogPow 52 := hK.hundred_mul_inv_log_pow_le_of_lt (by norm_num)
    have hScaleBound := hK.one_le_q_real
    have hX : K.S.firstStandardForm * (K.Q : ℝ) ≤ K.invLogPow 60 := by
      refine le_trans ?_ hK.firstStandardForm.2
      have : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left this hK.firstStandardForm.1
    have : K.S.firstStandardForm * ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ K.S.firstStandardForm * (2 * K.Q) := mul_le_mul_of_nonneg_left hs hK.firstStandardForm.1
    rw [heDef]
    linarith [(hK.errorBound_pos 60).le]
  have hErrorRatioLe : e / K.invLogPow 35 ≤ 2 / (K.Q : ℝ) ^ 17 := by
    rw [div_le_div_iff₀ hr (hK.prime_pow_real_pos 17)]
    have := hK.q_pow_mul_inv_log_pow_of_eq_add (a := 17) (i := 35) (j := 52) rfl
    have h2 := mul_le_mul_of_nonneg_right he (hK.prime_pow_real_pos 17).le
    linarith
  have hErrorRatioSqLe : 2 * (e / K.invLogPow 35) ^ 2 ≤ 8 / (K.Q : ℝ) ^ 34 := by
    have he0 : 0 ≤ e / K.invLogPow 35 := div_nonneg (le_trans dist_nonneg hDistReduceWLe) hr.le
    have h1 := pow_le_pow_left₀ he0 hErrorRatioLe 2
    have h2 : (2 / (K.Q : ℝ) ^ 17) ^ 2 = 4 / (K.Q : ℝ) ^ 34 := by rw [div_pow, ← pow_mul]; norm_num
    rw [h2] at h1
    have h3 : 8 / (K.Q : ℝ) ^ 34 = 2 * (4 / (K.Q : ℝ) ^ 34) := by ring
    rw [h3]
    linarith
  have hInvLogDivSqrtLe : 2 * K.invLogPow 35 / Real.sqrt (2 * Real.pi * v) ≤ 4 / (K.Q : ℝ) ^ 35 := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hHalfLamLeSqrt) (hK.prime_pow_real_pos 35)]
    have h1 := hK.q_pow_mul_inv_log_pow_of_eq_add (a := 35) (i := 0) (j := 35) rfl
    rw [ValueContext.Admissible6.inv_log_pow_zero] at h1
    linarith
  have hInvPowSumLe : 8 / (K.Q : ℝ) ^ 34 + 4 / (K.Q : ℝ) ^ 35 ≤ 1 / (K.Q : ℝ) ^ 32 := by
    have h32 := hK.prime_pow_real_pos 32
    have hQPowSplitSq : (K.Q : ℝ) ^ 34 = (K.Q : ℝ) ^ 2 * (K.Q : ℝ) ^ 32 := by ring
    have hQPowSplitCube : (K.Q : ℝ) ^ 35 = (K.Q : ℝ) ^ 3 * (K.Q : ℝ) ^ 32 := by ring
    have hQSqLower : (10000 : ℝ) ≤ (K.Q : ℝ) ^ 2 :=
      calc (10000 : ℝ) = 100 * 100 := by norm_num
        _ ≤ (K.Q : ℝ) * K.Q := mul_le_mul hK.hundred_le_q_real2 hK.hundred_le_q_real2 (by norm_num) hQ.le
        _ = (K.Q : ℝ) ^ 2 := by ring
    have hQCubeLower : (1000000 : ℝ) ≤ (K.Q : ℝ) ^ 3 :=
      calc (1000000 : ℝ) = 10000 * 100 := by norm_num
        _ ≤ (K.Q : ℝ) ^ 2 * K.Q := mul_le_mul hQSqLower hK.hundred_le_q_real2 (by norm_num) (by positivity)
        _ = (K.Q : ℝ) ^ 3 := by ring
    rw [hQPowSplitSq, hQPowSplitCube, ← div_div, ← div_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ h32.le
    have : 8 / (K.Q : ℝ) ^ 2 ≤ 8 / 10000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hQSqLower
    have : 4 / (K.Q : ℝ) ^ 3 ≤ 4 / 1000000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hQCubeLower
    linarith
  show ValuedLattice.dist2 (A.red P (y.step l)) (w.step b) ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam
  calc ValuedLattice.dist2 (A.red P (y.step l)) (w.step b)
      ≤ ValuedLattice.dist2 (A.red P (y.step l)) (w.step ((l : ℝ) / N)) + ValuedLattice.dist2 (w.step ((l : ℝ) / N)) (w.step b) :=
        ValuedLattice.valDist_triangle _ _ _
    _ ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam := by linarith

end ArithmeticCore.E.InfiniteDepthScaling
