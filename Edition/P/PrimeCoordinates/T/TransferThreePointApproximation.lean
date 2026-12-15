/- Reading edition
Establishes an eventual lower bound of seven for good primes and constructs rational
approximations to three-point interpolation with controlled norm and degree.
-/

module
public import P.PrimeCoordinates.B.BoxWitnessConstruction
import P.Auxiliary.G.GridConvolutionPrimeCorrection
import P.Auxiliary.F.FiltrationTruncationGeometry
public import P.Arithmetic.E.ExplicitScaleFilterEstimates
public import P.PrimeCoordinates.R.RationalApproximationAndReductionTransfer
public import P.PrimeCoordinates.T.ThreePointGenericFiberLifts

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.Lift
variable [ArithmeticCore.canTransfer.logT]
open MetricCone
section Data
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}
variable {hc : Function.Injective fun i => ((sampleDegrees i : ℤ) : K)} {z : Fin 3 → M.F} {ρ : ℕ} {h : ∀ v, LocalModels.IsIntegerStep (z v) ρ}
end Data
variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {C₀ : ℕ}
section Exact
variable {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, LocalModels.IsIntegerStep (z v) ρ) (fin : ∀ v, A.isFiniteBasic (z v))
end Exact
theorem _root_.ArithmeticCore.canTransfer.eventually_goodPrime_ge_seven (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in ArithmeticCore.canTransfer.scaleFilter, ∀ p : PowerOfTwoConstraints C₀ s.J, 7 ≤ p.1.1 := by
  filter_upwards [ArithmeticCore.canTransfer.eventually_le_J 7 (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num))] with s hIndexJ p
  exact_mod_cast (hIndexJ.trans (le_self_pow₀ (by linarith) (by omega))).trans p.2.1
theorem _root_.ArithmeticCore.canTransfer.exists_rat_threePoint_approx (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀) (c : ℕ)
    [ArithmeticCore.canTransfer.Control (C : ℝ)] (hExp3 : 3 * c + 8 ≤ ArithmeticCore.canTransfer.logT.be) : ∃ C' : ℕ, C' = 3 * c + 4 ∧ (∀ᶠ s : Sc in ArithmeticCore.canTransfer.scaleFilter, ∀ (y : Fin 3 → A.M.F) (R D : ℝ),
    (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ w, IsRat d w (3 * R + 15) (3 * D + s.lam ^ C') ∧ norm2 w ≤ ∑ v, norm2 (y v) + 6 ∧
      ForMostGoodPrimes (s.invLambdaPow c) fun p : PowerOfTwoConstraints C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.restrictValue p.1 w) (hDataZ (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (sampleDegrees v : ℤ)) yb 6) ≤
          ∑ v, dist (A.restrictValue p.1 (y v)) (yb v) + 13) := by
  refine ⟨3 * (c + 1) + 1, by omega, ?_⟩
  filter_upwards [ArithmeticCore.canTransfer.reduction_genericFiber_close hA h₀ (c + 2) (ArithmeticCore.canTransfer.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.canTransfer.eventually_goodPrime_ge_seven h₀,
    ArithmeticCore.canTransfer.eventually_le_lambda 18 (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)),
    ArithmeticCore.canTransfer.eventually_le_lambda (6 + 6 * C) (ArithmeticCore.canTransfer.six_add_six_mul_le_T C),
    ArithmeticCore.canTransfer.eventually_le_J 3 (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)),
    ArithmeticCore.canTransfer.eventually_invPowers_pos_antitone]
    with s fib seven_le_p hl hFibreCondition hIndexJ ⟨_, _, _, anti⟩ y R D hy hR hD
  clear hExp3
  have hRNonneg : 0 ≤ R := (normOf_nonneg _).trans ((hy 0).range.norm_le_of_boundedBy A.mass).1
  have h1 : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  set ρ := ⌈R⌉₊ + 2 with hρ
  have hRhoLe : (ρ : ℝ) ≤ R + 3 := by
    rw [hρ]
    push_cast
    linarith [Nat.ceil_lt_add_one hRNonneg]
  choose z fin clippedFloor ht controlled_approx_of_same_point mean using fun v => (hy v).discretize hA (R' := ρ) one_pos (by
    rw [hρ]
    push_cast
    linarith [Nat.le_ceil R])
  have int : ∀ v, LocalModels.IsIntegerStep (z v) ρ := fun v => grid_bounded_one_iff_integer_step.1 (clippedFloor v)
  obtain ⟨range, hRangeBound2, hSixBounds⟩ := genericFiber_six_bounds int fin
  have degree2 := threePointIntegralData_totalRadius int fin
  have hRhoLeLam : ((3 * ρ : ℕ) : ℝ) ≤ s.lam ^ (c + 1) := by
    push_cast
    rw [pow_succ]
    nlinarith
  have up : 18 * s.lam ^ (c + 1) ≤ s.lam ^ (c + 2) := by
    rw [pow_succ _ (c + 1), mul_comm]
    gcongr
  have hSumLe : ∑ v, d.D (z v) ≤ 3 * D := by
    rw [Fin.sum_univ_three]
    linarith [ht 0, ht 1, ht 2]
  have hBound := degree_genericFiber_six_le hA int fin (one_le_pow₀ (by linarith)) hRhoLeLam
  set E := threePointIntegralData z ρ int fin
  have hAbsLe : |(E.eval2 (intPairToRat (6, 1))).mean2| ≤ 6 := by
    rw [hRangeBound2]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Fin.sum_univ_three]
    linarith [mean 0, mean 1, mean 2]
  have rat := IsRat.center2 hA (ArithmeticModel.finite_basic_data_fiber E.toData2 fin (intPairToRat (6, 1))) range
  refine ⟨_, rat.mono (by push_cast; linarith) (hBound.trans (add_le_add hSumLe ?_)), ?_, ?_⟩
  · rw [← pow_mul, mul_comm (c + 1), pow_succ, mul_comm]
    gcongr
  · refine (Filtration2.norm_truncation_le (L := A.M.Sub Unit) A.mass _).trans (hSixBounds.trans ?_)
    have : ∀ v, norm2 (z v) ≤ norm2 (y v) + 2 := fun v => by
      linarith [dist_triangle (z v) (y v) 0, controlled_approx_of_same_point v, show norm2 (z v) = dist (z v) 0 from rfl,
        show norm2 (y v) = dist (y v) 0 from rfl]
    simp only [Fin.sum_univ_three]
    linarith [this 0, this 1, this 2]
  · have hLamNonneg : 0 ≤ s.lam ^ (c + 1) := by positivity
    have log : Real.log (2 * E.H * E.degree2) ≤ s.lam ^ (c + 2) := by
      refine (Real.log_le_self (by positivity)).trans ?_
      rw [degree2, show E.H = 3 from rfl]
      push_cast at hRhoLeLam ⊢
      linarith
    have htJ : ∑ v, d.D (E.z v) ≤ s.J ^ 4 := hSumLe.trans (by nlinarith [pow_le_pow_left₀ (by norm_num) hIndexJ 3])
    refine (fib E (by rw [degree2]; linarith) log htJ).mono (anti (by omega)) fun p hp yb => ?_
    obtain ⟨E', red, hReduced, e⟩ := exists_threePoint_reduction p.1 (seven_le_p p) int fin
    have h₁ : dist (A.restrictValue p.1 (E.eval2 (intPairToRat (6, 1))).center2) (A.restrictValue p.1 (E.eval2 (intPairToRat (6, 1)))) ≤ 6 :=
      (lipschitz_reduce _ _ _).trans ((dist_centered_eq_abs_first_moment (L := A.M.Sub Unit) A.mass _).trans_le hAbsLe)
    have h₂ := (hp E' red (6, 1) hReduced).trans (anti (Nat.zero_le _))
    have h₃ := dist_eval_int_le_sum p.1 (injective_cast_zero_two_three (seven_le_p p)) (fun v => A.restrictValue p.1 (z v)) yb 6
    have h₄ : ∀ v, dist (A.restrictValue p.1 (z v)) (yb v) ≤ 2 + dist (A.restrictValue p.1 (y v)) (yb v) := fun v =>
      (dist_triangle _ (A.restrictValue p.1 (y v)) _).trans (by linarith [lipschitz_reduce p.1 (z v) (y v), controlled_approx_of_same_point v])
    rw [e, Sc.invLambdaPow, pow_zero] at h₂
    refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans ?_)
    simp only [Fin.sum_univ_three]
    linarith [h₄ 0, h₄ 1, h₄ 2]
end AuxiliaryTheory.PrimeCoordinates.Lift
