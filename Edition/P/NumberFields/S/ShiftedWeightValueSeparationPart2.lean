/- Reading edition
Lower bounds weighted sums by κ/4 when some coordinate weight is at least one half, bounds
lattice distance by value differences, and assembles a separation reduction.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart3
import P.Arithmetic.A.ArithmeticLatticeEstimateAssembly
import P.Arithmetic.P.PartialShearsAndPairedLevelWeights

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2 ModApprox)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2 coordinateShear2 SeparatedByPoints scaledCoordWeight hasNormalizedWeights)
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

variable {ι : Type} [Finite ι] [DecidableEq ι]

private theorem kappa_div_four_le_weighted_sum {n : ℕ} {dep : ι → ℕ} (hCoordinateDependence : ∀ l, dep l ≤ n) (κ : ℝ)
    (hκ : 0 ≤ κ) (s t : SignedDigitExpansion dep → ℝ≥0) (β : SignedDigitExpansion dep) (hβ : 1 / 2 ≤ s β ∨ 1 / 2 ≤ t β) :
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
    have hj1 : (1 : ℝ) ≤ (G.SignedDigitExpansion.depth3 β : ℕ) + 1 := by
      linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (G.SignedDigitExpansion.depth3 β : ℕ))]
    calc κ / 4 ≤ (u : ℝ) * (((G.SignedDigitExpansion.depth3 β : ℕ) + 1) * κ) * u := by
          have h1 : κ ≤ ((G.SignedDigitExpansion.depth3 β : ℕ) + 1) * κ := le_mul_of_one_le_left hκ hj1
          nlinarith [mul_le_mul hu' hu' (by norm_num) (by linarith)]
      _ = (G.wt (n := n) dep s t x₀ : ℝ) * blockMinGram (IsPlaneNorm dep) n κ x₀ x₀ * G.wt dep s t x₀ := by
          rw [hw, hg]
      _ ≤ ∑ y, (G.wt (n := n) dep s t x₀ : ℝ) * blockMinGram (IsPlaneNorm dep) n κ x₀ y * G.wt dep s t y :=
          Finset.single_le_sum (fun y _ => hnn x₀ y) (Finset.mem_univ _)
      _ ≤ _ := Finset.single_le_sum (f := fun x => ∑ y, (G.wt (n := n) dep s t x : ℝ) *
            blockMinGram (IsPlaneNorm dep) n κ x y * G.wt dep s t y)
            (fun x _ => Finset.sum_nonneg fun y _ => hnn x y)
            (Finset.mem_univ _)
  rcases hβ with h | h
  · exact key false (s β) h rfl
  · exact key true (t β) h rfl

private theorem step_dist_le_abs_val_sub {L : Type*} [CompleteValuedLattice L] (w : Filtration2 L) (x x' : ℝ) :
    ValuedLattice.dist2 (w.step x) (w.step x') ≤ |ValuedLattice.val (w.step x) - ValuedLattice.val (w.step x')| := by
  rcases le_total x x' with h | h
  · rw [ValuedLattice.valDist_comm, ValuedLattice.valDist_of_le (w.anti h)]
    exact le_abs_self _
  · rw [ValuedLattice.valDist_of_le (w.anti h), abs_sub_comm]
    exact le_abs_self _

theorem step_reduction_of_filtration_bounds : ScaledStepEstimateReduction := by
  intro hBase _ _ hStepInput A n ι _ _ K dep τ a hK hS N c z s t y l b h hN hw hy hl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hLatticeBound, hLatticeRank, hLatticeDet, -⟩ := ArithmeticCore.E.Preliminaries.arithmetic_lattice_estimates
  obtain ⟨hyStep, hyRest⟩ := hy
  obtain ⟨hDense, hStepNext⟩ := (hStepInput K hK).step c y l hyStep
  have hKGrowth := hK.eventually_lam_pos
  refine ⟨hDense, ?_, ?_⟩
  · have hHundredLeDZero : (100 : ℝ) ≤ K.D₀ := by
      have := hK.hundred_mul_pow_le_pow (i := 0) (j := 60) (by norm_num)
      rw [pow_zero, mul_one] at this
      exact this.trans (hK.powerBound3.trans hK.low.2.2.1)
    push_cast
    linarith
  refine (hBase K.S).mono hyRest (by push_cast; nlinarith [hK.mu_nonneg]) fun P hP hPR E hE => ?_
  obtain ⟨hF, hT⟩ := hPR
  have hECast : ModApprox ((P.1 : ℕ) ^ n) a.F E ((90 : ℕ) * K.π) := by exact_mod_cast hE
  have hdy := hT E hECast
  have hU : Uniform2 (fun ω α => E α ω) := hE.1
  have hCont := (K.S.cont P hP).spanningFamily
  set w := K.S.point2 (shearedCoordinateRows K dep z) (G.wt dep s t) P E with hwDef
  have hScaleSmul : K.S.point2 (shearedCoordinateRows K dep z) ((N : ℝ≥0) • G.wt dep s t) P E = (N : ℝ≥0) • w :=
    hCont.smul E _ _ _ hU hF
  have hNPos : (0 : ℝ≥0) < N := by exact_mod_cast hN
  set y' : A.M.F := (N : ℝ≥0)⁻¹ • y with hDecomp4
  have hd : dist (A.restrictValue P y') w ≤ K.invLogPow 52 := by
    have hw' : w = (N : ℝ≥0)⁻¹ • ((N : ℝ≥0) • w) := (inv_smul_smul₀ hNPos.ne' w).symm
    rw [hDecomp4, LocalExpansionData.reduce_smul, hw', ← hScaleSmul, MetricCone.dist_smul_smul]
    calc (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) *
          dist (A.restrictValue P y) (K.S.point2 (shearedCoordinateRows K dep z) ((N : ℝ≥0) • G.wt dep s t) P E)
        ≤ (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (N * K.invLogPow 52) :=
          mul_le_mul_of_nonneg_left hdy (by positivity)
      _ = K.invLogPow 52 := by
        have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
        push_cast
        field_simp
  have hnorm : w.extendedGroupLaw = ProbabilityTheory.gaussianReal 0 (norm2 w ^ 2).toNNReal :=
    hCont.normal E _ _ hU hF
  set v : ℝ≥0 := (norm2 w ^ 2).toNNReal with hvDef
  have hLamLe : K.lam ^ 2 / 12 ≤ (v : ℝ) := by
    have hNormSq : norm2 w ^ 2 =
        ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * blockMinGram (IsPlaneNorm dep) n K.S.κ x y * G.wt dep s t y := by
      rw [← MetricCone.inner_self]
      exact hCont.gram E _ _ _ hU hF
    obtain ⟨β, hβ⟩ := hw.2
    have hq4 := kappa_div_four_le_weighted_sum (fun l => (hS.dep_bounds l).2) K.S.κ K.S.kappa_nonneg3 s t β hβ
    rw [hvDef, Real.coe_toNNReal _ (sq_nonneg _), hNormSq]
    obtain ⟨hQLow, -⟩ := hK.ackermannBound2
    linarith
  have hVRealPos : (0 : ℝ) < v := lt_of_lt_of_le (by positivity) hLamLe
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
  have hR := hLatticeDet _ (A.restrictValue P y') w v (K.invLogPow 52) (K.invLogPow 35) ((l : ℝ) / N) hVPos hr hnorm hd
  rw [LocalExpansionData.step_reduce, hScaledStep] at hR
  have hshift : ValuedLattice.dist2 (w.step ((l : ℝ) / N)) (w.step b) ≤ 2 * h / K.lam := by
    refine (step_dist_le_abs_val_sub w _ _).trans ?_
    rw [hLatticeRank _ w v hVPos hnorm, hLatticeRank _ w v hVPos hnorm]
    refine (hLatticeBound _ _ _ (Real.sqrt_pos.2 hVRealPos)).trans ?_
    have hh : 0 ≤ h := (abs_nonneg _).trans hl
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hsq) hKGrowth]
    nlinarith [mul_le_mul_of_nonneg_left hsq hh, mul_le_mul_of_nonneg_right hl hKGrowth.le]
  have hInvLogRatio : K.invLogPow 52 / K.invLogPow 35 = 1 / (K.Q : ℝ) ^ 17 := by
    rw [div_eq_div_iff hr.ne' (hK.prime_pow_real_pos 17).ne',
      ← hK.Q_pow_mul_invLogPow (a := 17) (i := 35) (j := 52) rfl]
    ring
  have hSqRatio : 2 * (K.invLogPow 52 / K.invLogPow 35) ^ 2 = 2 / (K.Q : ℝ) ^ 34 := by
    rw [hInvLogRatio, div_pow, one_pow, ← pow_mul]
    ring
  have hInvLogDivSqrtLe : 2 * K.invLogPow 35 / Real.sqrt (2 * Real.pi * v) ≤ 4 / (K.Q : ℝ) ^ 35 := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hHalfLamLeSqrt) (hK.prime_pow_real_pos 35)]
    have h1 := hK.Q_pow_mul_invLogPow (a := 35) (i := 0) (j := 35) rfl
    rw [ValueContext.Admissible6.invLogPow_zero] at h1
    linarith
  have hSumLe : 2 / (K.Q : ℝ) ^ 34 + 4 / (K.Q : ℝ) ^ 35 ≤ 1 / (K.Q : ℝ) ^ 32 := by
    have h32 := hK.prime_pow_real_pos 32
    have hQPowSplitSq : (K.Q : ℝ) ^ 34 = (K.Q : ℝ) ^ 2 * (K.Q : ℝ) ^ 32 := by ring
    have hQPowSplitCube : (K.Q : ℝ) ^ 35 = (K.Q : ℝ) ^ 3 * (K.Q : ℝ) ^ 32 := by ring
    have hQSqLower : (10000 : ℝ) ≤ (K.Q : ℝ) ^ 2 :=
      calc (10000 : ℝ) = 100 * 100 := by norm_num
        _ ≤ (K.Q : ℝ) * K.Q := mul_le_mul hK.hundred_le_Q hK.hundred_le_Q (by norm_num) hK.qpow_pos.le
        _ = (K.Q : ℝ) ^ 2 := by ring
    have hQCubeLower : (1000000 : ℝ) ≤ (K.Q : ℝ) ^ 3 :=
      calc (1000000 : ℝ) = 10000 * 100 := by norm_num
        _ ≤ (K.Q : ℝ) ^ 2 * K.Q := mul_le_mul hQSqLower hK.hundred_le_Q (by norm_num) (by positivity)
        _ = (K.Q : ℝ) ^ 3 := by ring
    rw [hQPowSplitSq, hQPowSplitCube, ← div_div, ← div_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ h32.le
    have : 2 / (K.Q : ℝ) ^ 2 ≤ 2 / 10000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hQSqLower
    have : 4 / (K.Q : ℝ) ^ 3 ≤ 4 / 1000000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hQCubeLower
    linarith
  change ValuedLattice.dist2 (A.reduce2 P (y.step l)) (w.step b) ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam
  calc ValuedLattice.dist2 (A.reduce2 P (y.step l)) (w.step b)
      ≤ ValuedLattice.dist2 (A.reduce2 P (y.step l)) (w.step ((l : ℝ) / N)) +
          ValuedLattice.dist2 (w.step ((l : ℝ) / N)) (w.step b) :=
        ValuedLattice.valDist_triangle _ _ _
    _ ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam := by linarith

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
