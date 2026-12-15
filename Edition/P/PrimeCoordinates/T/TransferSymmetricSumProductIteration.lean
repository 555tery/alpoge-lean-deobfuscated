/- Reading edition
Iterates off-coordinate lifts to obtain sum-product states with label symmetry and
combines prime-shift estimates to derive the explicit ABC condition from bounded input
lifts.
-/

module
public import P.PrimeCoordinates.O.OffCoordinateLiftsAndInitialStates
public import P.PrimeCoordinates.E.EnergyDecrementAcrossPrimes
public import P.Arithmetic.E.ExplicitScaleFilterEstimates
public import P.PrimeCoordinates.T.TransferBudgetAndStabilizerEstimates
public import P.PrimeCoordinates.T.TransferScaleAndLogarithmBounds
public import P.PrimeCoordinates.T.TransferInitialSumProductState
public import P.PrimeCoordinates.T.TransferLiftAndCoordinateHypotheses
public import P.PrimeCoordinates.S.SumProductEnergyDecrementTransfer
public import P.PrimeCoordinates.S.SumProductIterationAndLabelSymmetry

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ImportedChain
variable [ArithmeticCore.canTransfer.logT]
open MetricCone
variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n C₀ : ℕ} (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀)
include h₀
theorem _root_.ArithmeticCore.canTransfer.remaining_condition
    [ArithmeticCore.canTransfer.Control (n : ℝ)] : ∀ᶠ s : Sc in ArithmeticCore.canTransfer.scaleFilter, ∀ (𝒮 : StructuralData A n C₀ s) (j : ℕ), j < n → ∀ (B : BudgetBox s n C₀ j) (G y : A.M.F)
    (R D D' ε ε' ς e : ℝ), OffCoordinateLift d 𝒮 B G ε' D' → SumProductState d 𝒮 B y R D ε → HasLabelSymmetry B y G ς e →
    ForMostGoodPrimes (ε + ε' + ς) fun p => ∃ yo, TaggedSlotIndex (𝒮 p).T j (ε * s.lam) yo ∧
      ApproxPrimeShift (𝒮 p).T s j (e + 2 * ε * s.lam + 4 * ε' * s.lam) (s.budget n C₀ (ex n j)) yo ∧
      dist (A.restrictValue p.1 y) ((𝒮 p).shiftIncrement (yo B.X)) ≤ ε * s.lam := by
  filter_upwards [ArithmeticCore.canTransfer.eventually_scale_bounds,
    ArithmeticCore.canTransfer.eventually_coord_primePowerApprox n h₀] with s hs hat 𝒮 j hj B G y R D D' ε ε' ς e hG hy move
  refine ((hy.shadow.conj2 hG.lift).conj2 move).mono le_rfl ?_
  rintro p ⟨⟨⟨yo, sh, -, controlled_approx_of_same_point⟩, lift⟩, move⟩
  obtain ⟨E, hE⟩ := hat _ B.secondIndex (one_le_ex n j) p
  have weight := mul_le_mul_of_nonneg_right hs.upperScaleNN_le_two_mul (dist_nonneg.trans (lift E hE))
  exact ⟨yo, sh, (box_prime_shift_estimate (𝒮 p) (s.two_le_budget n C₀ _) (s.two_le_budget n C₀ _) B hj.le sh.eqv controlled_approx_of_same_point lift move).mono
    (by linarith), controlled_approx_of_same_point⟩
include hA
theorem _root_.ArithmeticCore.canTransfer.iterate (b : ℕ) (hb : 0 < b)
    [ArithmeticCore.canTransfer.Control (n : ℝ)] [ArithmeticCore.canTransfer.Control (C₀ : ℝ)] [ArithmeticCore.canTransfer.Control (C : ℝ)] (hAlpha8 : 9 * b + 18 ≤ ArithmeticCore.canTransfer.logT.al) : ∃ a : ℕ, a = 12 * b + 21 ∧ (∀ c : ℕ, 2 * c + 900 ≤ ArithmeticCore.canTransfer.logT.be → ∃ C' : ℕ, C' = 2 * c + 899 ∧ (∀ᶠ s : Sc in ArithmeticCore.canTransfer.scaleFilter, ∀ (𝒮 : StructuralData A n C₀ s) (j : ℕ),
    j < n → ∀ (B : BudgetBox s n C₀ j) (G : A.M.F), OffCoordinateLift d 𝒮 B G (s.invLogPow a) (s.lam ^ c) →
    ∃ y, SumProductState d 𝒮 B y (s.lam ^ 3) (s.lam ^ C') (s.invLogPow b) ∧ HasLabelSymmetry B y G (s.invLogPow b) (3 * (s.invLogPow b * s.lam) + 1))) := by
  obtain ⟨a₁, hCPos6, hBase4⟩ := ArithmeticCore.canTransfer.one2 (n := n) hA h₀ (b + (2 * b + 3)) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega))
  obtain ⟨a₂, hcNe6, hStepDistLe⟩ := ArithmeticCore.canTransfer.exists_energy_decrement (n := n) hA h₀ (b + (2 * b + 3)) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega))
  refine ⟨a₁ + a₂, by omega, fun c hExp3 => ?_⟩
  obtain ⟨C₁, hFirstConstant, hBase4⟩ := hBase4 c (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega))
  obtain ⟨C₂, hSecondConstant, hStepDistLe⟩ := hStepDistLe c (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega))
  refine ⟨C₁ + C₂ + 2, by omega, ?_⟩
  filter_upwards [ArithmeticCore.canTransfer.eventually_scale_bounds,
    hBase4,
    hStepDistLe,
    ArithmeticCore.canTransfer.eventually_mul_log_pow_le_lambda 1 (2 * b + 3) (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.canTransfer.eventually_mul_lambda_pow_le_J 1 (C₁ + C₂ + 2) (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega))]
    with s hs hBase4 hStepDistLe hLamLowerBound hIndexJ 𝒮 j hj B G hG
  clear hAlpha8 hExp3 hCPos6 hcNe6 hFirstConstant hSecondConstant
  set ε := s.invLogPow (b + (2 * b + 3)) with hε
  have hl := hs.eventually_lam_pos
  have ht := hs.t
  have hε0 : 0 < ε := hs.errorBound_pos _
  set M := ⌊2 * s.t ^ (2 * b + 2)⌋₊ + 1 with hM
  have hOneLeTPow : 1 ≤ s.t ^ (2 * b + 2) := one_le_pow₀ (by linarith)
  have hTwoMulTPowLtM : 2 * s.t ^ (2 * b + 2) < M := by rw [hM]; push_cast; exact Nat.lt_floor_add_one _
  have hMLeTPow : (M : ℝ) ≤ s.t ^ (2 * b + 3) := by
    have := Nat.floor_le (a := 2 * s.t ^ (2 * b + 2)) (by linarith)
    rw [hM, pow_succ s.t (2 * b + 2)]
    push_cast
    nlinarith
  have hStepBounds : ∀ i < M, s.lam ^ 2 + i * (4 * s.lam * s.t) ≤ s.lam ^ 3 ∧
      s.lam ^ C₁ + i * s.lam ^ C₂ ≤ s.lam ^ (C₁ + C₂ + 2) ∧ (i + 1) * ε ≤ s.invLogPow b := by
    intro i hi
    have hi₁ : (i : ℝ) + 1 ≤ s.t ^ (2 * b + 3) := le_trans (by exact_mod_cast hi) hMLeTPow
    have hi₂ : (i : ℝ) ≤ s.lam := by linarith
    refine ⟨?_, ?_, (mul_le_mul_of_nonneg_right hi₁ hε0.le).trans_eq (hs.t_pow_mul_errorBound_add _ _)⟩
    · have h₁ : (i : ℝ) * (4 * s.lam * s.t) ≤ s.lam * (4 * s.lam * s.t) := by gcongr
      have h₂ : s.lam ^ 2 * (100 * s.t) ≤ s.lam ^ 2 * s.lam := by gcongr; nlinarith [hs.lam]
      linarith [hs.hundred_mul_lam_pow_le_of_lt (show 2 < 3 by omega), hs.one_le_lam_pow 3]
    · have h₁ : (i : ℝ) * s.lam ^ C₂ ≤ s.lam ^ (C₂ + 1) := by rw [pow_succ']; gcongr
      linarith [hs.add_lam_pow_le_of_lt (show C₁ < C₁ + C₂ + 2 by omega)    (show C₂ + 1 < C₁ + C₂ + 2 by omega)]
  have sq : s.invLogPow b ^ 2 = s.invLogPow (2 * b) := by rw [Sc.invLogPow, Sc.invLogPow, ← pow_mul, mul_comm]
  refine (exists_of_finite_descent (M := M) (N := fun y => norm2 y ^ 2) (N₀ := (s.t * s.lam) ^ 2)
    (κ := s.invLogPow (2 * b) * s.lam ^ 2 / 2)
    (St := fun i y => SumProductState d 𝒮 B y (s.lam ^ 2 + i * (4 * s.lam * s.t)) (s.lam ^ C₁ + i * s.lam ^ C₂) ((i + 1) * ε))
    (Good := fun y => HasLabelSymmetry B y G (s.invLogPow b) (3 * (s.invLogPow b * s.lam) + 1))
    (by have := hs.errorBound_pos (2 * b); positivity) (fun _ => sq_nonneg _) ?_ ?_ ?_).elim
    fun i ⟨hi, y, hy, move⟩ => ⟨y, sumProductState_mono hs hy (hStepBounds i hi).1 (hStepBounds i hi).2.1 (hStepBounds i hi).2.2, move⟩
  · have h₁ : s.t ^ (2 * b + 2) * s.invLogPow (2 * b) = s.t ^ 2 := by
      have := hs.t_pow_mul_errorBound_add (2 * b) 0
      rw [zero_add, Sc.invLogPow, Sc.invLogPow, pow_zero] at this
      rw [pow_add, mul_right_comm, Sc.invLogPow, this, one_mul]
    have h₂ := mul_lt_mul_of_pos_right hTwoMulTPowLtM (half_pos (mul_pos (hs.errorBound_pos (2 * b)) (pow_pos hl 2)))
    refine lt_of_eq_of_lt ?_ h₂
    rw [mul_pow, ← h₁]
    ring
  · obtain ⟨y, hy, hGramBound6⟩ := hBase4 𝒮 j hj B G (offCoordinateLift_mono_error hG (hs.errorBound_antitone (by omega)))
    exact ⟨y, by simpa using hy, pow_le_pow_left₀ (normOf_nonneg _) hGramBound6 2⟩
  · intro i hi y hy hGramBound6
    obtain ⟨hR, hD, he⟩ := hStepBounds i hi
    have hYLeTMulLam : norm2 y ≤ s.t * s.lam := (abs_le_of_sq_le_sq' hGramBound6 (by positivity)).2
    obtain ⟨y', Ψ, hΨ, hy', hMoveAux, move⟩ := hStepDistLe 𝒮 j hj B G y _ _ _ (offCoordinateLift_mono_error hG (hs.errorBound_antitone (by omega))) hy hR
      (by linarith) (by linarith [hs.hundred_mul_errorBound_le_one hb]) (by nlinarith)
    rcases le_or_gt Ψ ((s.invLogPow b * s.lam) ^ 2) with small | hLogLarge
    · have : √Ψ ≤ s.invLogPow b * s.lam := Real.sqrt_le_iff.2 ⟨(mul_pos (hs.errorBound_pos b) hl).le, small⟩
      exact .inl (ForMostGoodPrimes.mono move (hs.errorBound_antitone (by omega)) fun _ hp => hp.trans (by linarith))
    · refine .inr ⟨y', sumProductState_mono hs hy' ?_ ?_ ?_, ?_⟩
      iterate 3 exact le_of_eq (by push_cast; ring)
      rw [mul_pow, sq] at hLogLarge
      linarith [mul_le_mul_of_nonneg_right (hs.hundred_mul_errorBound_le_of_lt (show 2 * b < b + (2 * b + 3) by omega)) (sq_nonneg s.lam),
        mul_pos hε0 (pow_pos hl 2)]
theorem _root_.ArithmeticCore.canTransfer.eq_zero_of_zsmul_eq_zero {j : ℕ} (hj : j < n) (a' : ℕ)
    [ArithmeticCore.canTransfer.Control (n : ℝ)] [ArithmeticCore.canTransfer.Control (C₀ : ℝ)] [ArithmeticCore.canTransfer.Control (C : ℝ)] (hAlpha8 : 9 * a' + 27 ≤ ArithmeticCore.canTransfer.logT.al) :
    ∃ a : ℕ, a = 13 * a' + 34 ∧ (∀ c : ℕ, 2 * c + 900 ≤ ArithmeticCore.canTransfer.logT.be → ∃ C' : ℕ, C' = 2 * c + 899 ∧ (ArithmeticCore.canTransfer.HasBoundedInputLifts d n C₀ j a c → ArithmeticCore.canTransfer.ExplicitAbc d n C₀ j a' C')) := by
  obtain ⟨a, hCPos6, hLe10⟩ := ArithmeticCore.canTransfer.iterate (n := n) hA h₀ (a' + 1) a'.succ_pos (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega))
  refine ⟨a + (a' + 1), by omega, fun c hExp3 => ?_⟩
  obtain ⟨C', hcNe6, hLe10⟩ := hLe10 c (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega))
  refine ⟨C', by omega, fun h => ?_⟩
  filter_upwards [ArithmeticCore.canTransfer.eventually_scale_bounds,
    ArithmeticCore.canTransfer.offCoordinateLift_of_bounded_lifts (n := n) h₀ h,
    hLe10,
    ArithmeticCore.canTransfer.remaining_condition (d := d) (n := n) h₀,
    ArithmeticCore.canTransfer.eventually_one_le_invLogPow_mul_lambda (a' + 1) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega))]
    with s hs hcZero hLe10 hper one 𝒮
  clear hAlpha8 hExp3 hCPos6 hcNe6
  obtain ⟨B, G, hG⟩ := hcZero 𝒮
  obtain ⟨y, hy, move⟩ := hLe10 𝒮 j hj B G (offCoordinateLift_mono_error hG (hs.errorBound_antitone (by omega)))
  have small := mul_le_mul_of_nonneg_right (hs.hundred_mul_errorBound_succ_le a') hs.eventually_lam_pos.le
  refine ⟨B.firstIndex, y, hy.rat, (hper 𝒮 j hj B G y _ _ _ _ _ _ _ (offCoordinateLift_mono_error hG (hs.errorBound_antitone (show a' + 1 ≤ _ by omega)))
    hy move).mono (by linarith [hs.hundred_mul_errorBound_succ_le a', hs.errorBound_pos (a' + 1)]) fun p ⟨yo, sh, hp, controlled_approx_of_same_point⟩ =>
      ⟨yo, sh.mono (by linarith), hp.mono (by linarith), controlled_approx_of_same_point.trans (by linarith)⟩⟩
end AuxiliaryTheory.PrimeCoordinates.ImportedChain
