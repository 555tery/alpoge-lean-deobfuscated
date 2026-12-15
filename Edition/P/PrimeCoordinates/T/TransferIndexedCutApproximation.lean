/- Reading edition
Constructs rational approximations to indexed cuts of three rational inputs when the
restricted height is at most t² and the threshold is at most 2λ.
-/

module
public import P.PrimeCoordinates.T.ThreePointGenericFiberLifts
public import P.Arithmetic.E.ExplicitScaleFilterEstimates
public import P.PrimeCoordinates.T.TransferThreePointApproximation
public import P.PrimeCoordinates.R.RationalApproximationAndReductionTransfer
public import P.PrimeCoordinates.I.IndexedCutBoxLiftsAtSix

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.Lift
variable [ArithmeticCore.canTransfer.logT]
open MetricCone
section Shadow
variable {q q' : ℕ} (B : Box q q') (h : 2 ≤ q) (h' : 2 ≤ q')
include h h'
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense]
end Shadow
variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {C₀ : ℕ}
theorem _root_.ArithmeticCore.canTransfer.exists_rat_indexed_cut_approx (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀) (c : ℕ)
    [ArithmeticCore.canTransfer.Control (C : ℝ)] (hExp3 : 6 * c + 27 ≤ ArithmeticCore.canTransfer.logT.be) : ∃ C' : ℕ, C' = 6 * c + 27 ∧ (∀ᶠ s : Sc in ArithmeticCore.canTransfer.scaleFilter,
    ∀ (y : Fin 3 → A.M.F) (R D : ℝ) (I : Finset CoordSlot) (θ : ℝ≥0), (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c →
    D ≤ s.J → H (restrictTo I) ≤ s.t ^ 2 → θ ≤ 2 * s.lam →
    ∃ w, IsRat d w (3 * R + 2 * s.lam * s.t ^ 2 + 16) (3 * D + s.lam ^ C') ∧
      norm2 w ≤ ∑ v, norm2 (y v) + 2 * s.lam * √(H (restrictTo I)) + 8 ∧
      ForMostGoodPrimes (s.invLambdaPow c) fun p : PowerOfTwoConstraints C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.restrictValue p.1 w) (hDataZ (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (sampleDegrees v : ℤ)) yb 6 ⊞₂
          θ • indexElement (A.res p.1) I) ≤ ∑ v, dist (A.restrictValue p.1 (y v)) (yb v) + 15) := by
  obtain ⟨C₁, hCOneSpec, hCOneBound⟩ := ArithmeticCore.canTransfer.exists_rat_threePoint_approx hA h₀ (c + 3) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega))
  obtain ⟨C₂, hCTwoSpec, neg⟩ := ArithmeticCore.canTransfer.exists_rat_approx_indexElement hA (c + 3) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega))
  obtain ⟨C₃, hCThreeSpec, box⟩ := ArithmeticCore.canTransfer.exists_rat_approx_add_reduction hA h₀ (c + 3) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega))
  set m := C₁ + C₂ + C₃ + 1
  refine ⟨m + 1, by omega, ?_⟩
  filter_upwards [hCOneBound,
    neg,
    box,
    ArithmeticCore.canTransfer.eventually_le_lambda 18 (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)),
    ArithmeticCore.canTransfer.eventually_mul_log_pow_le_lambda 1 2 (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.canTransfer.eventually_mul_lambda_pow_le_J 2 m (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.canTransfer.eventually_le_J 2 (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)),
    ArithmeticCore.canTransfer.eventually_lambda_power_absorption 2 1 (c + 1) (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)),
    ArithmeticCore.canTransfer.eventually_lambda_power_absorption 2 0 c (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)),
    ArithmeticCore.canTransfer.eventually_invPowers_pos_antitone] with s hCOneBound neg box hl hTLeL hm hIndexJ hLeftEstimate hRightEstimate ⟨_, _, pos, anti⟩ y R D I θ hy hR hD hI hθ
  clear hExp3 hCOneSpec hCTwoSpec hCThreeSpec
  have h1 : 1 ≤ s.lam := by linarith
  have hLamPowMono : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h1
  have hInvLambdaPowLeOne : ∀ a, s.invLambdaPow a ≤ 1 := fun a => by simpa [Sc.invLambdaPow] using anti (Nat.zero_le a)
  have step : ∀ a, 18 * s.lam ^ a ≤ s.lam ^ (a + 1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have hFourJLeCube : 4 * s.J ≤ s.J ^ 3 := by nlinarith [mul_le_mul hIndexJ hIndexJ (by norm_num) (by linarith)]
  obtain ⟨h, rat, hRatioHeight, hRatioBound⟩ := hCOneBound y R D hy (hR.trans (hLamPowMono (by omega))) hD
  obtain ⟨n₀, hIndexSpec, hIndexBound⟩ := neg I hI
  have hSmulIsRat : IsRat d (θ • n₀) (2 * s.lam * s.t ^ 2) (2 * s.lam ^ m) := by
    refine (hIndexSpec.smul hA θ).mono (by gcongr) ?_
    calc θ * s.lam ^ C₂ ≤ 2 * s.lam * s.lam ^ C₂ := by gcongr
      _ = 2 * s.lam ^ (C₂ + 1) := by ring
      _ ≤ 2 * s.lam ^ m := by gcongr; omega
  have hSmulDistLeOne : dist (θ • n₀) (θ • indexElement A.toEquivariantModel I) ≤ 1 := by
    rw [MetricCone.dist_smul_smul]
    rw [pow_one] at hLeftEstimate
    exact le_trans (by gcongr) (hLeftEstimate.trans (hInvLambdaPowLeOne _))
  have pm : s.lam ^ C₁ ≤ s.lam ^ m ∧ s.lam ^ C₃ ≤ s.lam ^ m ∧ 0 ≤ s.lam ^ m :=
    ⟨hLamPowMono (by omega), hLamPowMono (by omega), by positivity⟩
  obtain ⟨w, hwSpec, hwApprox, hwBound⟩ := box h (θ • n₀) _ _ _ _ rat hSmulIsRat
    (by linarith [step c, hLamPowMono (show c + 1 ≤ c + 3 by omega), one_le_pow₀ (n := c) h1])
    (by nlinarith [step 2, hLamPowMono (show 2 + 1 ≤ c + 3 by omega)]) (by linarith) (by linarith)
  refine ⟨w, hwSpec.mono (by linarith) (by linarith [step m]), ?_, (hRatioBound.conj2 hwBound).mono ?_ fun p ⟨h₁, h₂⟩ yb => ?_⟩
  · have hIndexNormEq : norm2 (indexElement A.toEquivariantModel I) = √(H (restrictTo I)) := by
      rw [← (indexElement_moments_and_norm_sq (W := A.toEquivariantModel) I).2, Real.sqrt_sq (normOf_nonneg _)]
    have hSmulNormBound : norm2 (θ • indexElement A.toEquivariantModel I) ≤ 2 * s.lam * √(H (restrictTo I)) := by
      rw [normOf_smul, hIndexNormEq]
      gcongr
    have := dist_box_eq_of_compatible h (θ • n₀) 0 0
    rw [box_zero] at this
    unfold norm2 at hRatioHeight hSmulNormBound ⊢
    linarith [dist_triangle w (h ⊞₂ θ • n₀) 0, dist_triangle (θ • n₀) (θ • indexElement A.toEquivariantModel I) 0, hInvLambdaPowLeOne (c + 3)]
  · rw [pow_zero, mul_one] at hRightEstimate
    linarith [anti (show c + 0 + 1 ≤ c + 3 by omega)]
  · have h₃ := (lipschitz_reduce p.1 _ _).trans hSmulDistLeOne
    rw [ArithmeticModel.reduce_smul p.1 θ (indexElement _ I), reduce_indexElement] at h₃
    refine (dist_triangle _ _ _).trans ((add_le_add h₂ ((dist_box_eq_of_compatible _ _ _ _).trans (add_le_add (h₁ yb) h₃))).trans ?_)
    linarith [hInvLambdaPowLeOne (c + 3)]
end AuxiliaryTheory.PrimeCoordinates.Lift
