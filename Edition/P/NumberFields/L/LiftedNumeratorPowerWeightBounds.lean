/- Reading edition
Computes the exact weight of a lifted variable power and derives uniform and variable
dependent bounds for the prescribed numerator power.
-/

import P.NumberFields.F.FirstStageAndNumeratorConditions

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.CoordDual
open ArithmeticCore.Gadget (initialNumeratorDegree annihilatingPolynomialDegreeBound stageThreshold)

namespace NumeratorPowerWeightBounds

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

private abbrev baseIndex7 (r m : ℕ) (y : Constraint r) : CoordIndex (auxVarDepth r m) := ⟨(y, 0), Nat.succ_pos m⟩

omit [Fact p.Prime] in
private theorem frobenius_lift_var_pow_eq_monomial (y : Constraint r) (N : ℕ) :
    wittFrobeniusSubstitution p (auxVarDepth r m) K (X y ^ N) = monomial (Finsupp.single (baseIndex7 r m y) (p ^ m * N)) 1 := by
  rw [map_pow, ← X_pow_eq_monomial]
  simp [wittFrobeniusSubstitution, wittVariables, auxVarDepth, baseIndex7, ← pow_mul]

private theorem indexWeight_single_base2 (y : Constraint r) (N : ℕ) (ω : Constraint r → ℝ) :
    indexWeight p ω (Finsupp.single (baseIndex7 r m y) (p ^ m * N)) = N * ω y := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [indexWeight, Finsupp.weight_single, nsmul_eq_mul]
  simp only [coordWeight, auxVarDepth]
  push_cast
  field_simp
  ring

private theorem frobenius_lift_var_pow_mem_weight (y : Constraint r) (N : ℕ) {ω : Constraint r → ℝ} {γ : ℝ} (h : N * ω y ≤ γ) :
    wittFrobeniusSubstitution p (auxVarDepth r m) K (X y ^ N) ∈ weightAtMost p (auxVarDepth r m) K ω γ := by
  rw [frobenius_lift_var_pow_eq_monomial]
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), indexWeight_single_base2]
  exact h

private theorem initial_degree_add_kappa_le_size {q s l m κ r : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    initialNumeratorDegree q s l m + κ ≤ annihilatingPolynomialDegreeBound 1 q r s l m κ := by
  unfold annihilatingPolynomialDegreeBound
  have hRPowFourPos : 0 < r ^ 4 := by positivity
  have hst : initialNumeratorDegree q s l m + κ ≤ ArithmeticCore.Gadget.stageVanishingOrder 1 q s l m κ (1 + 1) := by
    simp only [ArithmeticCore.Gadget.stageVanishingOrder, ArithmeticCore.Gadget.successorOrderBase]
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hc : 0 < 100 * 1 * q * r ^ 4 := Nat.mul_pos (Nat.mul_pos (by norm_num) hq) hRPowFourPos
  exact le_trans (by omega) (Nat.le_mul_of_pos_left _ hc)

end NumeratorPowerWeightBounds

open NumeratorPowerWeightBounds in
theorem numerator_power_weight_bounds : NumeratorPowerWeightBounds := by
  intro q s l m κ r hq hr p _ K _ δ hδ τ hτ
  have hN : initialNumeratorDegree q s l m + δ ≤ initialNumeratorDegree q s l m + κ := by omega
  have hS := initial_degree_add_kappa_le_size (s := s) (l := l) (m := m) (κ := κ) hq hr
  refine ⟨frobenius_lift_var_pow_mem_weight _ _ ?_, frobenius_lift_var_pow_mem_weight _ _ ?_⟩
  · simp only [Pi.one_apply, mul_one]
    exact_mod_cast hN.trans hS
  · have hw : τ Constraint.denominatorVar ≤ ArithmeticCore.Gadget.binaryWeightBound q r (τ ∘ embedSquarefreeConstraint r) := le_max_left _ _
    have h0 : 0 ≤ τ Constraint.denominatorVar := hτ _
    have hN' : ((initialNumeratorDegree q s l m + δ : ℕ) : ℝ) ≤ (initialNumeratorDegree q s l m : ℝ) + κ := by exact_mod_cast hN
    simp only [stageThreshold, Nat.cast_one, one_mul, sub_self, zero_mul, add_zero]
    exact (mul_le_mul_of_nonneg_right hN' h0).trans (mul_le_mul_of_nonneg_left hw (by positivity))

end ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
