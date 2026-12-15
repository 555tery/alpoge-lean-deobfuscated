/- Reading edition
Uses bounded fibers and suitable sampling estimates to control how evaluation of a strict
minimizer for combined inputs differs from the corresponding split expression.
-/

module
public import P.PrimeCoordinates.B.BoxWitnessConstruction
import P.PrimeCoordinates.P.PerturbedMinimizerEvaluationBound
public import P.Arithmetic.E.ExplicitScaleFilterEstimates
public import P.PrimeCoordinates.E.EvaluationMinimizerSplitting

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
variable [ArithmeticCore.canTransfer.logT]
open MetricCone
variable {K : Type} [Field K] [Infinite K] {W : EquivariantModel K}
private theorem _root_.ArithmeticCore.canTransfer.eventually_exists_nat_scale_bounds2 (c : ℕ)
    (hExp3 : 14 * c + 7 ≤ ArithmeticCore.canTransfer.logT.be) : ∀ᶠ s : Sc in ArithmeticCore.canTransfer.scaleFilter, 20 ≤ s.lam ∧ 0 < s.J ∧ ∃ N : ℕ, 0 < N ∧
    (s.lam ^ c) ^ 2 ≤ N * s.invLambdaPow (c + 1) ^ 2 ∧ 16 * s.J⁻¹ * N ^ 2 * (s.lam ^ c) ^ 4 ≤ s.invLambdaPow (c + 1) ^ 2 := by
  filter_upwards [ArithmeticCore.canTransfer.eventually_le_lambda 20 (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)),
    ArithmeticCore.canTransfer.eventually_le_J 1 (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)),
    ArithmeticCore.canTransfer.eventually_mul_lambda_pow_le_J 64 (14 * c + 6) (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega))] with s hl hJ₁ hIndexJ
  clear hExp3
  have pos : 0 < s.lam := by linarith
  have one : 1 ≤ s.lam ^ (4 * c + 2) := one_le_pow₀ (by linarith)
  have low := Nat.le_ceil (s.lam ^ (4 * c + 2))
  have up : (⌈s.lam ^ (4 * c + 2)⌉₊ : ℝ) ≤ 2 * s.lam ^ (4 * c + 2) := by
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans one)]
  refine ⟨hl, by linarith, ⌈s.lam ^ (4 * c + 2)⌉₊, Nat.ceil_pos.2 (by positivity), ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right low (sq_nonneg _))
    rw [Sc.invLambdaPow, inv_pow]
    field_simp
    ring
  · calc _ ≤ 16 * (64 * s.lam ^ (14 * c + 6))⁻¹ * (2 * s.lam ^ (4 * c + 2)) ^ 2 * (s.lam ^ c) ^ 4 := by gcongr
      _ = s.invLambdaPow (c + 1) ^ 2 := by rw [Sc.invLambdaPow, inv_pow]; field_simp; ring
theorem _root_.ArithmeticCore.canTransfer.split (c : ℕ)
    (hExp3 : 14 * c + 7 ≤ ArithmeticCore.canTransfer.logT.be) : ∀ᶠ s : Sc in ArithmeticCore.canTransfer.scaleFilter, ∀ {K : Type} [Field K] [Infinite K] (W : EquivariantModel K) [W.IsDense]
    (L : EvaluationTransfer W.M W.mass) {ι Γ Δ : Type} [Fintype ι] [Nonempty ι] [Fintype Γ] (ν : ι → K) (ϑ R m : ℝ)
    (E : SampleDomain → Γ) (Z : SampleDomain → Δ) (x indexedWittVariables z : ι → W.M.F) (x₀ : W.M.F) (c₀ : K) (χ psi5 ξ : Filtration2 L.S),
    HasBoundedFibers ν s.J⁻¹ → s.invLambdaPow c ≤ ϑ → R ≤ s.lam ^ c → 0 ≤ m → Uniform2 E → Indep E Z →
    (∀ i, InFixedPolar (x i) ∧ Invariant2 E (x i) ∧ IsBoundedBy (indexedWittVariables i) R ∧ dist (indexedWittVariables i) (x i) ≤ s.invLambdaPow (c + 1)) → InFixedPolar x₀ → Invariant2 E x₀ →
    (∀ i, Invariant2 Z (z i) ∧ IsBoundedBy (z i) R ∧ norm2 (z i) ≤ m) →
    IsBoundedBy χ R → L.totalDegree2 χ ≠ ∞ → ϑ * (L.totalDegree2 χ).toReal ≤ 1 →
    (∀ i, dist (L.evalAt (ν i) χ) (x i) ≤ 3) → dist (L.evalAt c₀ χ) x₀ ≤ 3 →
    L.IsStrictMinimizer ν ϑ z psi5 → IsBoundedBy psi5 R → L.IsStrictMinimizer ν ϑ (fun i => indexedWittVariables i ⊞₂ z i) ξ → IsBoundedBy ξ (2 * R) →
    dist (L.evalAt c₀ ξ) (x₀ ⊞₂ L.evalAt c₀ psi5) ^ 2 ≤ 100 * (m + 1) := by
  filter_upwards [ArithmeticCore.canTransfer.eventually_exists_nat_scale_bounds2 c (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega))] with s ⟨hl, hIndexJ, N, hN, hκ, hε⟩ K _ _ W _ L ι Γ Δ _ _ _ ν ϑ R m E Z x indexedWittVariables z x₀ c₀ χ psi5 ξ
    hν hTheta13 hR _ hE hi hx n₀ f₀ hz hχ fin hLe1 controlled_approx_of_same_point dist_le_of_le h₀ r₀ h r
  clear hExp3
  have pos : 0 < s.lam := by linarith
  have hThetaNonneg : 0 ≤ ϑ := le_trans (by unfold Sc.invLambdaPow; positivity) hTheta13
  have hOneLeThetaMulPow : 1 ≤ ϑ * s.lam ^ c := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hTheta13 (by positivity))
    rw [Sc.invLambdaPow, ← mul_pow, inv_mul_cancel₀ pos.ne', one_pow]
  have hτ : s.lam ^ c * s.invLambdaPow (c + 1) ≤ 1 / 20 := by
    rw [Sc.invLambdaPow, pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ pos.ne', one_pow, one_mul, one_div]
    gcongr
  exact EventMeasure.perturbed_minimizer_eval_dist_sq_le hν (by positivity) (one_le_pow₀ (by linarith)) hOneLeThetaMulPow hR hτ hN hκ hε hE hi hx n₀ f₀ hz hχ fin hLe1
    controlled_approx_of_same_point dist_le_of_le h₀ r₀ (fixed_by_stabilizer_eval_minimizer L hThetaNonneg (fun i => (hz i).1) h₀) h r
end AuxiliaryTheory.PrimeCoordinates
