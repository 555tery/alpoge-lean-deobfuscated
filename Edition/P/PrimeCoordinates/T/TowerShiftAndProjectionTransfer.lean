/- Reading edition
Derives tower shift bounds at the next budget and constructs prime power approximations
controlling stabilizer projections for independent inputs and linear combinations.
-/

module
public import P.PrimeCoordinates.B.BoxWitnessConstruction
import P.PrimeCoordinates.P.PrimePowerShiftErrorEstimates
import P.PrimeCoordinates.R.ResidueCouplingsAndTowerProjections
import P.PrimeCoordinates.T.TowerApproximationStepAssembly
public import P.Arithmetic.E.ExplicitScaleFilterEstimates
public import P.PrimeCoordinates.T.TransferScaleEventualParameterBounds
public import P.PrimeCoordinates.I.IntegerLiftAndBoxLawTransfer
public import P.PrimeCoordinates.T.TowerBudgetsAndStabilizerApproximation

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
variable [ArithmeticCore.canTransfer.logT]
open MetricCone TowerApproximation
private theorem ex_eq_succ_add_two {n j : ℕ} (hj : j < n) : ex n j = ex n (j + 1) + 1 + 1 := by unfold ex; omega
private theorem exponent_sub_one_add_one (n j : ℕ) : ex n j = (ex n j - 1) + 1 := by unfold ex; omega
private theorem exponent_succ_le (n j : ℕ) : ex n j + 1 ≤ 2 * n + 51 := by unfold ex; omega
private theorem base_le_budget_succ (s : Sc) (n C₀ k : ℕ) : s.base_proof n C₀ ≤ s.budget n C₀ (k + 1) :=
  (Nat.le_self_pow k.succ_ne_zero _).trans (Nat.le_add_right _ _)
private theorem sqrt_lam_sq_div_rho_even {s : Sc} {n C₀ p : ℕ} (h : ParameterSet s n C₀ p) (a : ℕ) :
    √(s.lam ^ 2 / s.rho2 (2 * a)) = s.invLogPow a * s.lam := by
  have ht : 0 < s.t := by linarith [h.t_lower_bound]
  have := h.eventually_lam_pos
  rw [(h.rho_one_le_and_coe _).2, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by unfold Sc.invLogPow; positivity), Sc.invLogPow, inv_pow]
  field_simp
  ring
variable (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include h₀
theorem _root_.ArithmeticCore.canTransfer.eventually_next_budget_bound
    [ArithmeticCore.canTransfer.Control (n : ℝ)] [ArithmeticCore.canTransfer.Control (C₀ : ℝ)] : ∀ᶠ s : Sc in ArithmeticCore.canTransfer.scaleFilter, ∀ (p : PowerOfTwoConstraints C₀ s.J) (W : ResidueClosureModel p.1) [W.IsDense] (T : TowerConstants2 W n s.lam s.etaOfScale)
    (j : ℕ), j < n → ∀ (δ : ℝ) (yo : (SampleDomain → ZMod (s.budget n C₀ (ex n j + 1))) → W.M.F), TaggedSlotIndex T j δ yo →
    ApproxPrimeShift T s j δ (s.budget n C₀ (ex n j)) yo → TowerShiftBounds T j (10 * δ + 1) (2 * s.budget n C₀ (ex n (j + 1) + 1)) yo := by
  filter_upwards [ArithmeticCore.canTransfer.eventually_good_prime_parameters n h₀,
    ArithmeticCore.canTransfer.eventually_integerLift_sizeParams n (by omega : 1 ≤ C₀)] with s num eventually_sizeParams_of_large_radius p W _ T j hj δ yo hS hP
  have h := num p
  have hq := h.log_card_budget_le_J (exponent_succ_le n j)
  have hBudgetStep := fun (Y : SampleDomain → ZMod (s.budget n C₀ (ex n j))) hY =>
    (eventually_sizeParams_of_large_radius _ Y (by rw [exponent_sub_one_add_one n j]; exact base_le_budget_succ s n C₀ _) hY).2 p
  have hδ : 0 ≤ δ := by
    obtain ⟨E, hNondegE, -⟩ := exists_nondegenerate_indep (ZMod (s.budget n C₀ (ex n j + 1))) (Z := fun _ => ()) ⟨∅, fun _ _ _ => rfl⟩
    obtain ⟨E', hEPrimeNondegenerate, hEPrimeIndep⟩ := exists_nondegenerate_indep (ZMod (s.budget n C₀ (ex n j + 1))) hNondegE.1
    exact dist_nonneg.trans (hS.up E' E (nondegenerate_pair_linear_forms hEPrimeNondegenerate hNondegE hEPrimeIndep))
  refine ⟨fun X V hX hi hV => (dist_prime_power_shift_le h hj hq hS hP hBudgetStep ?_ hX hi hV).trans (by linarith),
    fun X E hu => (dist_neg_prime_lift_shift_box_le h hj hq hS hP hBudgetStep ?_ hu).trans (by linarith)⟩
  · exact h.eventually_div_le_add (by exact_mod_cast NeZero.pos _) (by rw [ex_eq_succ_add_two hj]; exact h.ratio _)
  · rw [exponent_sub_one_add_one n j]
    exact_mod_cast h.prime_pow_div_budget_le_inv_fifth _
theorem _root_.ArithmeticCore.canTransfer.exists_scales_for_nondegenerate_pair (a' : ℕ)
    [ArithmeticCore.canTransfer.Control (n : ℝ)] [ArithmeticCore.canTransfer.Control (C₀ : ℝ)] (hAlpha8 : 6 * a' + 9 ≤ ArithmeticCore.canTransfer.logT.al) : ∃ r a : ℕ, r = 2 * a' + 2 ∧ a = 6 * a' + 8 ∧ (∀ᶠ s : Sc in ArithmeticCore.canTransfer.scaleFilter, ∀ (p : PowerOfTwoConstraints C₀ s.J) (W : ResidueClosureModel p.1) [W.IsDense]
    (T : TowerConstants2 W n s.lam s.etaOfScale) (j : ℕ), j < n → ∀ (yo : (SampleDomain → ZMod (s.budget n C₀ (ex n j + 1))) → W.M.F)
    (X : SampleDomain → ZMod (s.budget n C₀ (ex n j + 1))) (X' : SampleDomain → ZMod (s.budget n C₀ (ex n (j + 1) + 1))),
    TaggedSlotIndex T j (s.invLogPow a * s.lam) yo → TowerShiftBounds T j (s.invLogPow a * s.lam) (2 * s.budget n C₀ (ex n (j + 1) + 1)) yo →
    Uniform2 (pair2 X X') →
    let v := stabilizerProj X' (s.rho2 r • yo X ⊞₂ s.lambdaNNReal • partitionValue W (shift2 X (lift2 X')))
    norm2 (fixedProj v) ≤ s.invLogPow a * s.lam →
    ∃ yh, TowerSandwichBounds T j (s.invLogPow a' * s.lam) yh ∧ ∀ E, PrimePowerApproximation s E (lift2 X') → dist v (yh E) ≤ s.invLogPow a' * s.lam) := by
  refine ⟨2 * (a' + 1), 2 * (a' + 1) + (2 * (2 * (a' + 1)) + 1) + 1, by omega, by omega, ?_⟩
  set r := 2 * (a' + 1) with hr
  filter_upwards [ArithmeticCore.canTransfer.eventually_good_prime_parameters n h₀,
    ArithmeticCore.canTransfer.eventually_integerLift_sizeParams n (by omega : 1 ≤ C₀),
    ArithmeticCore.canTransfer.eventually_one_le_invLogPow_mul_lambda (r + (2 * r + 1) + 1) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.canTransfer.eventually_invPowers_pos_antitone,
    ArithmeticCore.canTransfer.eventually_log_power_absorption 10 r (a' + 1) (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)),
    ArithmeticCore.canTransfer.eventually_log_power_absorption 30 (2 * r + 1) r (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)),
    ArithmeticCore.canTransfer.eventually_log_power_absorption 5 0 a' (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num))]
    with s num eventually_sizeParams_of_large_radius one ⟨pos, anti, _⟩ lin normalize_to_quadric last p W _ T j hj yo X X' hS hP hu v hWitness
  clear hAlpha8
  have h := num p
  have hl := h.eventually_lam_pos
  have ht : 0 < s.t := by linarith [h.t_lower_bound]
  obtain ⟨E₀, hEZeroSpec, hEZeroBound⟩ := (eventually_sizeParams_of_large_radius _ X' (base_le_budget_succ s n C₀ _) (nondegenerate_pair_iff.1 hu).2.1).2 p
  obtain ⟨ρ₁, ρ₂⟩ := h.rho_one_le_and_coe r
  have e₁ : 10 * (s.rho2 r * (s.invLogPow (r + (2 * r + 1) + 1) * s.lam)) ≤ s.invLogPow (a' + 1) * s.lam := by
    have := anti (show a' + 1 + r + 1 ≤ r + (2 * r + 1) + 1 by omega)
    calc _ = 10 * s.t ^ r * s.invLogPow (r + (2 * r + 1) + 1) * s.lam := by rw [ρ₂]; ring
      _ ≤ 10 * s.t ^ r * s.invLogPow (a' + 1 + r + 1) * s.lam := by gcongr
      _ ≤ _ := by gcongr
  have e₂ : √(2 * (3 * s.rho2 r * s.lam * s.t) * (5 * (s.rho2 r * (s.invLogPow (r + (2 * r + 1) + 1) * s.lam)))) ≤
      s.invLogPow (a' + 1) * s.lam := by
    refine Real.sqrt_le_iff.2 ⟨(mul_pos (pos _) hl).le, ?_⟩
    calc _ = 30 * s.t ^ (2 * r + 1) * s.invLogPow (r + (2 * r + 1) + 1) * s.lam ^ 2 := by rw [ρ₂]; ring
      _ ≤ s.invLogPow r * s.lam ^ 2 := by gcongr
      _ = _ := by rw [hr, Sc.invLogPow, Sc.invLogPow]; ring
  obtain ⟨yh, hM, hd⟩ := residue_zero_iff_exists_nsmul h hj (h.log_card_budget_le_J (exponent_succ_le n j)) (h.prime_pow_div_budget_le_inv_fifth _) (h.twice_prime_pow_le_budget_succ _) ρ₁ one e₁ e₂
    (sqrt_lam_sq_div_rho_even h (a' + 1)).le hS hP hu hEZeroSpec hEZeroBound hWitness
  have fin : 5 * (s.invLogPow (a' + 1) * s.lam) ≤ s.invLogPow a' * s.lam := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by simpa using last) hl.le
  exact ⟨yh, hM.mono fin, fun E hE => (hd E hE).trans fin⟩
theorem _root_.ArithmeticCore.canTransfer.exists_projection_approx_next_level (a' : ℕ)
    [ArithmeticCore.canTransfer.Control (n : ℝ)] [ArithmeticCore.canTransfer.Control (C₀ : ℝ)] (hAlpha8 : 2 * a' + 3 ≤ ArithmeticCore.canTransfer.logT.al) : ∃ r : ℕ, r = 2 * a' + 2 ∧ (∀ᶠ s : Sc in ArithmeticCore.canTransfer.scaleFilter, ∀ (p : PowerOfTwoConstraints C₀ s.J) (W : ResidueClosureModel p.1) [W.IsDense]
    (T : TowerConstants2 W n s.lam s.etaOfScale) (j : ℕ), j < n → ∀ (X' : SampleDomain → ZMod (s.budget n C₀ (ex n (j + 1) + 1))) (V : SampleDomain → ℤ),
    Uniform2 X' → Indep X' V → SizeParams s n C₀ V → (∀ ω, |(V ω : ℝ)| ≤ s.budget n C₀ (ex n (j + 1))) →
    ∃ E₀, PrimePowerApproximation s E₀ (lift2 X') ∧ ∀ E, PrimePowerApproximation s E V →
      dist (stabilizerProj V (s.rho2 r • T.q j E₀ ⊞₂ s.lambdaNNReal • partitionValue W (shift2 X' V))) (s.lambdaNNReal • T.G (j + 1) E) ≤ s.invLogPow a' * s.lam) := by
  refine ⟨2 * (a' + 1), by omega, ?_⟩
  filter_upwards [ArithmeticCore.canTransfer.eventually_good_prime_parameters n h₀,
    ArithmeticCore.canTransfer.eventually_integerLift_sizeParams n (by omega : 1 ≤ C₀),
    ArithmeticCore.canTransfer.eventually_one_le_invLogPow_mul_lambda (a' + 1) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.canTransfer.eventually_log_power_absorption 4 0 a' (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)),
    ArithmeticCore.canTransfer.eventually_mul_log_pow_le_lambda 1 (2 * (a' + 1)) (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega))] with s num eventually_sizeParams_of_large_radius one last hρ p W _ T j hj X' V hX hi hV hm
  clear hAlpha8
  have h := num p
  obtain ⟨X₀, hXZeroSpec, hXZeroBound⟩ := (eventually_sizeParams_of_large_radius _ X' (base_le_budget_succ s n C₀ _) hX).2 p
  obtain ⟨L₀, hNondegL, hLZeroIndep⟩ := hV.2 p
  obtain ⟨ρ₁, ρ₂⟩ := h.rho_one_le_and_coe (2 * (a' + 1))
  have hP0 : (0 : ℝ) ≤ ((p.1 : ℕ) : ℝ) ^ n := by positivity
  have hle : (p.1 : ℕ) ^ n ≤ s.budget n C₀ (ex n (j + 1) + 1) := by
    exact_mod_cast (by linarith [h.twice_prime_pow_le_budget_succ (ex n (j + 1)), h.prime_pow_le_succ] :
      ((p.1 : ℕ) : ℝ) ^ n ≤ s.budget n C₀ (ex n (j + 1) + 1))
  have hBudgetRatioLe : (s.budget n C₀ (ex n (j + 1)) : ℝ) / s.budget n C₀ (ex n (j + 1) + 1) ≤ s.J⁻¹ ^ 5 := by
    refine h.eventually_div_le_add (by exact_mod_cast NeZero.pos _) (le_trans ?_ (h.ratio _))
    have : 0 < s.J := by linarith [h.powerBound3]
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) (s.budget n C₀ (ex n (j + 1)))]
  obtain ⟨E₀, hEZeroSpec2, hd⟩ := is_unit_of_componentwise_is_unit h (T := T) hj (h.hLogBound8 _ (exponent_succ_le n (j + 1))) (h.prime_pow_div_budget_le_inv_fifth _) hle ρ₁
    (by rw [ρ₂]; linarith) hX hi hm hBudgetRatioLe hXZeroSpec hXZeroBound hNondegL hLZeroIndep
  refine ⟨E₀, hEZeroSpec2, fun E hE => (hd E hE).trans ?_⟩
  have := mul_le_mul_of_nonneg_right last h.eventually_lam_pos.le
  simp only [pow_zero, mul_one, add_zero] at this
  rw [sqrt_lam_sq_div_rho_even h]
  linarith
theorem _root_.ArithmeticCore.canTransfer.exists_pair_approx_linear_combination (c : ℕ)
    [ArithmeticCore.canTransfer.Control (n : ℝ)] [ArithmeticCore.canTransfer.Control (C₀ : ℝ)] (hExp3 : 4 * c + 5 ≤ ArithmeticCore.canTransfer.logT.be) : ∀ᶠ s : Sc in ArithmeticCore.canTransfer.scaleFilter, ∀ (p : PowerOfTwoConstraints C₀ s.J) (W : ResidueClosureModel p.1) [W.IsDense]
    (x x' : (SampleDomain → ZMod ((p.1 : ℕ) ^ n)) → W.M.F) (X Y : SampleDomain → ℤ) (Q : ℤ) (E' : SampleDomain → ZMod ((p.1 : ℕ) ^ n)),
    EquivariantPolarFamily x → EquivariantPolarFamily x' → Le x (partitionValue W) → Le x' (partitionValue W) → Loc X → Loc Y → SizeParams s n C₀ (fun ω => X ω + Q * Y ω) →
    Uniform2 E' → Indep E' (fun ω => X ω + Q * Y ω) → prob (fun ω => E' ω ≠ project2 _ Y ω) ≤ s.J⁻¹ ^ 5 →
    ∃ E₁ E₂, Uniform2 (pair2 E₁ E₂) ∧ prob (fun ω => E₁ ω ≠ project2 _ X ω ∨ E₂ ω ≠ project2 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, PrimePowerApproximation s E (fun ω => X ω + Q * Y ω) →
        dist (stabilizerProj (fun ω => X ω + Q * Y ω) (x (linearCombo E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ s.invLambdaPow c := by
  filter_upwards [ArithmeticCore.canTransfer.eventually_good_prime_parameters n h₀,
    ArithmeticCore.canTransfer.eventually_scaled_bound_le_exception (c + 1) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.canTransfer.eventually_lambda_power_absorption 8 0 c (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)),
    ArithmeticCore.canTransfer.eventually_le_lambda 1 (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num))]
    with s num small last hl p W _ x x' X Y Q E' hx hx' le _ _ _ eventually_sizeParams_of_large_radius hEPrimeNondegenerate hi hFourMulAddLe
  clear hExp3
  obtain ⟨L₀, hNondegL, hLZeroIndep⟩ := eventually_sizeParams_of_large_radius.2 p
  obtain ⟨E₁, E₂, hu, hpr, hd⟩ := exists_pair_stabilizer_proj_dist_le (num p) hx hx' le hNondegL hLZeroIndep hEPrimeNondegenerate hi hFourMulAddLe
  refine ⟨E₁, E₂, hu, hpr, fun E hE => (hd E hE).trans ?_⟩
  have := le_mul_of_one_le_left (ackermann_bound_nonneg s) (one_le_pow₀ (n := c + 1) hl)
  simp only [pow_zero, mul_one, add_zero] at last
  linarith
end AuxiliaryTheory.PrimeCoordinates
