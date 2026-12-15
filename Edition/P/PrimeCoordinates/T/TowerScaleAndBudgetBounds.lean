/- Reading edition
Collects scale and budget conditions, proves that good primes eventually satisfy them, and
derives bounds for weighted errors, logarithmic cardinalities, and prime power ratios.
-/

module

public import P.PrimeCoordinates.S.StabilizerProjectionErrorBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.TowerApproximation
open MetricCone

structure ParameterSet (s : Sc) (n C₀ p : ℕ) : Prop where
  powerBound3 : 10 ≤ s.J
  t_lower_bound : 2 ≤ s.t
  scaled_linear_term_le_fourth_pow : (n : ℝ) + 1 ≤ s.t
  logEventually : s.t ≤ s.lam
  sq_le : s.t ^ 2 ≤ s.J
  hLamAck : 16 * s.lam ^ 2 * ackermannBound2 s ≤ 1
  hLogBound8 : ∀ k ≤ 2 * n + 51, Real.log (s.budget n C₀ k) ≤ s.J
  hLogLeSq : Real.log (p ^ n : ℕ) ≤ s.t ^ 2
  ratio : ∀ k, 2 * (s.budget n C₀ k : ℝ) * s.J ^ 5 ≤ s.budget n C₀ (k + 1)
  budgetGrowth : ∀ k, 2 * (p : ℝ) ^ (n + 1) * s.J ^ 5 ≤ s.budget n C₀ (k + 1)
  hOneLeP : 1 ≤ p

theorem eventually_scaled_bound_le_exception (c : ℕ) : ∀ᶠ s : Sc in scaleFilter, s.lam ^ c * ackermannBound2 s ≤ s.invLambdaPow c := by
  filter_upwards [eventually_entropy_error_le c, eventually_le_J 0] with s h h0
  exact h _ _ (by positivity) le_rfl le_rfl

theorem eventually_good_prime_parameters (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in scaleFilter,
    ∀ p : PowerOfTwoConstraints C₀ s.J, ParameterSet s n C₀ p.1 := by
  filter_upwards [eventually_le_J 10, eventually_scale_pos, eventually_le_log (n + 1),
      eventually_mul_log_pow_le_lambda 1 2, eventually_scaled_bound_le_exception 3, eventually_le_lambda 16,
      eventually_size_and_log_bounds n (by omega : 1 ≤ C₀),
    eventually_mul_log_pow_le_lambda ((2 * n + 52) * ((n + 4) * C₀ + 21)) 1, eventually_le_log ((n + 4) * C₀ + 21)]
    with s hIndexJ ⟨ht, hLe3, hLamPowLeJ⟩ hn hsq hκ hKappa11 ⟨_, hSecond8, hbase⟩ hLogBound28 hc p
  set b : ℝ := (s.base_proof n C₀ : ℝ) with hb
  set A := 2 * s.J ^ C₀ with hA
  have hp : ((p.1 : ℕ) : ℝ) ≤ A := p.2.2
  have hp1 : 1 ≤ (p.1 : ℕ) := p.1.2.one_le
  have hA2 : 2 ≤ A := by linarith [one_le_pow₀ (n := C₀) (by linarith : 1 ≤ s.J)]
  have hTenMulJFifthLeTwentieth : 10 * s.J ^ 5 ≤ s.J ^ 20 :=
    calc 10 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = s.J ^ 6 := by ring
      _ ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hJ1 : 1 ≤ s.J ^ 5 := one_le_pow₀ (by linarith)
  have hb1 : 10 * s.J ^ 5 ≤ b :=
    hTenMulJFifthLeTwentieth.trans ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))).trans hbase)
  have hb2 : 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5 ≤ b :=
    calc 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5 ≤ (A * A) * A ^ (n + 1) * s.J ^ 20 := by
          gcongr <;> nlinarith
      _ = A ^ (n + 3) * s.J ^ 20 := by ring
      _ ≤ b := hbase
  have hBudgetCastEq : ∀ k, (s.budget n C₀ k : ℝ) = b ^ k + 2 := fun k => by simp [Sc.budget, hb]
  have hOneLeBPow : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ (by linarith)
  refine ⟨hIndexJ, ht, hn, hLe3, by linarith, ?_, fun k hk => ?_, ?_, fun k => ?_, fun k => ?_, hp1⟩
  · have hti : s.invLambdaPow 3 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    calc 16 * s.lam ^ 2 * ackermannBound2 s ≤ s.lam * s.lam ^ 2 * ackermannBound2 s := by gcongr; exact ackermann_bound_nonneg s
      _ = s.lam ^ 3 * ackermannBound2 s := by ring
      _ ≤ 1 := hκ.trans hti
  · have hk' : (k : ℝ) + 1 ≤ 2 * n + 52 := by exact_mod_cast (by omega : k + 1 ≤ 2 * n + 52)
    calc Real.log (s.budget n C₀ k) ≤ Real.log (b ^ (k + 1)) :=
          Real.log_le_log (by rw [hBudgetCastEq]; positivity) (by rw [hBudgetCastEq, pow_succ]; nlinarith [hOneLeBPow k])
      _ = (k + 1) * s.logSizeBound n C₀ := by rw [Real.log_pow, Sc.logSizeBound]; push_cast; rfl
      _ ≤ (2 * n + 52) * (((n + 4) * C₀ + 21) * s.t) := by
          gcongr
          exact Real.log_natCast_nonneg _
      _ ≤ s.J := by linarith
  · have hP : ((p.1 : ℕ) : ℝ) ^ n ≤ b :=
      calc ((p.1 : ℕ) : ℝ) ^ n ≤ ((p.1 : ℕ) : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by exact_mod_cast hp1) (by omega)
        _ ≤ b := by nlinarith [pow_pos (show (0 : ℝ) < (p.1 : ℕ) by exact_mod_cast hp1) (n + 1)]
    calc Real.log ((p.1 : ℕ) ^ n : ℕ) ≤ s.logSizeBound n C₀ :=
          Real.log_le_log (by positivity) (by rwa [Nat.cast_pow])
      _ ≤ s.t ^ 2 := by nlinarith
  · rw [hBudgetCastEq, hBudgetCastEq, pow_succ b]
    nlinarith [hOneLeBPow k, mul_le_mul_of_nonneg_left hb1 (zero_le_one.trans (hOneLeBPow k))]
  · rw [hBudgetCastEq, pow_succ b]
    nlinarith [hOneLeBPow k]

namespace ParameterSet
variable {s : Sc} {n C₀ p : ℕ} (h : ParameterSet s n C₀ p)
include h
theorem two_le_J : 2 ≤ s.J := by linarith [h.powerBound3]
theorem eventually_lam_pos : 0 < s.lam := by linarith [h.t_lower_bound, h.logEventually]
theorem coe_level_param : (s.lambdaNNReal : ℝ) = s.lam := Real.coe_toNNReal _ h.eventually_lam_pos.le
theorem eta_of_scale_bounds : 0 ≤ s.etaOfScale ∧ s.etaOfScale ≤ 1 := by
  have ht : 2 ≤ Real.log s.J := h.t_lower_bound
  exact ⟨by unfold Sc.etaOfScale; positivity, pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))⟩
theorem upper_scale_bounds : s.lam ≤ upperScaleNN s.etaOfScale s.lam ∧ (upperScaleNN s.etaOfScale s.lam : ℝ) ≤ 2 * s.lam := by
  obtain ⟨h0, h1⟩ := h.eta_of_scale_bounds
  have := h.eventually_lam_pos
  rw [upperScaleNN, Real.coe_toNNReal _ (by unfold upperWindow; positivity), upperWindow]
  constructor <;> nlinarith
theorem variance_le_two : dyadicScale s.etaOfScale ≤ 1 := by
  obtain ⟨h0, h1⟩ := h.eta_of_scale_bounds
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  linarith
theorem rho_one_le_and_coe (r : ℕ) : 1 ≤ s.rho2 r ∧ (s.rho2 r : ℝ) = s.t ^ r := by
  have : 1 ≤ s.t ^ r := one_le_pow₀ (by linarith [h.t_lower_bound])
  exact ⟨Real.one_le_toNNReal.2 this, Real.coe_toNNReal _ (by linarith)⟩
theorem four_mul_scale_bound_le_one {ϱ : ℝ} (hGammaLe10 : ϱ ≤ 2 * s.lam) : 4 * ϱ * ackermannBound2 s ≤ 1 := by
  have := ackermann_bound_nonneg s
  have h1 : 1 ≤ s.lam := by linarith [h.t_lower_bound, h.logEventually]
  have : ϱ * ackermannBound2 s ≤ 2 * s.lam ^ 2 * ackermannBound2 s := by gcongr; nlinarith
  nlinarith [h.hLamAck, mul_nonneg (sq_nonneg s.lam) (ackermann_bound_nonneg s)]
theorem log_card_prime_power_le_J [NeZero p] : Real.log (Fintype.card (ZMod (p ^ n))) ≤ s.J := by
  rw [ZMod.card]
  exact h.hLogLeSq.trans h.sq_le
theorem log_card_budget_le_J {k : ℕ} (hk : k ≤ 2 * n + 51) : Real.log (Fintype.card (ZMod (s.budget n C₀ k))) ≤ s.J := by
  rw [ZMod.card]
  exact h.hLogBound8 k hk
theorem eventually_div_le_add {m q : ℝ} (hq : 0 < q) (hm : m * s.J ^ 5 ≤ q) : m / q ≤ s.J⁻¹ ^ 5 := by
  have : 0 < s.J := by linarith [h.powerBound3]
  rwa [inv_pow, ← one_div, div_le_div_iff₀ hq (by positivity), one_mul]
theorem exists_rounded_average (a : ℕ) : 0 ≤ s.J⁻¹ ^ (a + 1) ∧ 10 * s.J⁻¹ ^ (a + 1) ≤ s.J⁻¹ ^ a := by
  have hIndexJ : 0 < s.J := by linarith [h.powerBound3]
  refine ⟨by positivity, ?_⟩
  rw [pow_succ, mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one hIndexJ]; exact h.powerBound3)
theorem prime_pow_le_succ : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by exact_mod_cast h.hOneLeP) (by omega)
theorem twice_prime_pow_le_budget_succ (k : ℕ) : 2 * (p : ℝ) ^ (n + 1) ≤ s.budget n C₀ (k + 1) :=
  (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [h.powerBound3]))).trans (h.budgetGrowth k)
theorem prime_pow_div_budget_le_inv_fifth (k : ℕ) : (p : ℝ) ^ n / s.budget n C₀ (k + 1) ≤ s.J⁻¹ ^ 5 := by
  refine h.eventually_div_le_add (by exact_mod_cast NeZero.pos _) (le_trans ?_ (h.budgetGrowth k))
  have := h.prime_pow_le_succ
  have : 0 < s.J := by linarith [h.powerBound3]
  gcongr
  nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) p) n]
end ParameterSet

end AuxiliaryTheory.PrimeCoordinates.TowerApproximation
