/- Reading edition
Combines the truncated root cofactor identity, a zeroth coefficient weight estimate and
the Taylor remainder bound to establish local root series approximation.
-/

import P.NumberFields.L.LocalWittApproximationConditions
import P.Arithmetic.C.CofactorCoefficientWeightBound

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.NumberFields
open ArithmeticCore.Gadget.MonicPolynomialData (teichmuller_scaling)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem rootCofactor_coeff_zero_mem_weight (r m q : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (v : Fin q) : (rootCofactor p K r m g₀ θ v).coeff 0 ∈ weightAtMost p (auxVarDepth r m) K 1 (q / p ^ m) := by
  have hu : ∀ l, (wittVariables p (auxVarDepth r m) K l).coeff 0 ∈ weightAtMost p (auxVarDepth r m) K 1 (1 / p ^ m) := fun l => by
    simpa using ArithmeticCore.Gadget.MonicPolynomialData.WittArithmeticWeightBounds.witt_variable_coeff_mem_weight_at_most (ω := 1) m l rfl 0 (Nat.zero_le m)
  have hf : ∀ u ∈ Finset.univ.erase v, (wittVariables p (auxVarDepth r m) K Constraint.numeratorVar).coeff 0 -
      C ((θ u).coeff 0) * (wittVariables p (auxVarDepth r m) K Constraint.denominatorVar).coeff 0 ∈ weightAtMost p (auxVarDepth r m) K 1 (1 / p ^ m) :=
    fun u _ => sub_mem (hu _)
      (by simpa using mul_mem_weightAtMost (ArithmeticCore.Gadget.MonicPolynomialData.WittArithmeticWeightBounds.C_mem_weight_at_most_zero2 ((θ u).coeff 0)) (hu _))
  have hExtend := ArithmeticCore.Gadget.MonicPolynomialData.WittEvaluationWeightBound.prod_pow_mem_weight_at_most (Finset.univ.erase v) _ (fun _ => 1) _ hf
  simp only [pow_one, Nat.cast_one, one_mul, Finset.sum_const, nsmul_eq_mul] at hExtend
  rw [← WittVector.constantCoeff_apply]
  simp only [rootCofactor, map_mul, map_prod, map_sub, WittVector.constantCoeff_apply, WittVector.map_coeff]
  refine ArithmeticCore.Gadget.MonicPolynomialData.WittArithmeticWeightBounds.mem_weight_le_of_le ?_
    (mul_mem_weightAtMost (ArithmeticCore.Gadget.MonicPolynomialData.WittArithmeticWeightBounds.C_mem_weight_at_most_zero2 (g₀.coeff 0)) hExtend)
  have hcard : ((Finset.univ.erase v).card : ℝ) ≤ q := by
    exact_mod_cast (Finset.card_erase_le).trans (by simp)
  have hPowPos15 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [zero_add, ← div_eq_mul_one_div]
  exact div_le_div_of_nonneg_right hcard hPowPos15.le

theorem taylor_step_membership (hP : TruncatedRootCofactorIdentity) (hH : LowWeightTaylorRemainderBound) : TaylorStepMembership := by
  intro p _ K _ r m k q g₀ θ v ρ j₀ c' Y w P N₀ D Λ Γ hw hG hParam hN hNBound hΛ hΓ hx0 hx1 hFinal
  set y := rootCofactor p K r m g₀ θ v with hy
  set c := y.coeff 0 ^ (m + 1) with hc
  set x : CoordinateFamily p (Fin 2) (CoordPolynomial K (auxVarDepth r m)) :=
    ![WittVector.teichmuller p c * wittVariables p (auxVarDepth r m) K Constraint.denominatorVar,
      WittVector.map C (θ v) * (WittVector.teichmuller p c * wittVariables p (auxVarDepth r m) K Constraint.denominatorVar) + Y * w] with hx
  set e : CoordinateFamily p (Fin 2) (CoordPolynomial K (auxVarDepth r m)) := ![0, WittVector.map C c' * evaluatedRelations p K r m ρ j₀ * w] with he
  have hEvalScale : c ^ N₀ * ev K _ (wittVariablePair p K r m) P = ev K _ (x + e) P := by
    rw [← teichmuller_scaling p K (constantDepth 2 (m + 1)) _ (wittVariablePair p K r m) c N₀ P hParam]
    refine congrArg (fun f => f P) (ev_eq_of_truncate_eq (K := K) (dep := constantDepth 2 (m + 1))
      (z := fun l => WittVector.teichmuller p c * wittVariablePair p K r m l) (z' := x + e) ?_)
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp only [x, e, wittVariablePair, Pi.add_apply, Matrix.cons_val_zero, add_zero]
    · have hs := hP p K r m q g₀ θ v w hw
      rw [hG, ← hy, ← hc] at hs
      simp only [x, e, wittVariablePair, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show constantDepth 2 (m + 1) 1 = m + 1 from rfl, hs]
      exact congrArg (WittVector.truncate (m + 1)) (by ring)
  have hCoeffPow : y.coeff 0 ^ (p ^ m * ((m + 1) * D)) = c ^ (p ^ m * D - N₀) * c ^ N₀ := by
    rw [← pow_add, Nat.sub_add_cancel hN, hc, ← pow_mul]
    ring_nf
  have hHApplied := hH p K r m k ρ j₀ c' P x w D Λ Γ
    (ArithmeticCore.Gadget.MonicPolynomialData.TaylorStepMembership.weighted_homogeneous_mem_weightAtMost hParam hN) hNBound hΛ hΓ
    (by intro i; fin_cases i; exacts [hx0, hx1]) hFinal
  have hPowMem : c ^ (p ^ m * D - N₀) ∈ weightAtMost p (auxVarDepth r m) K 1 ((m + 1) * q * D) := by
    have h1 := pow_mem_weight_le (pow_mem_weight_le (rootCofactor_coeff_zero_mem_weight r m q g₀ θ v) (m + 1)) (p ^ m * D - N₀)
    refine ArithmeticCore.Gadget.MonicPolynomialData.WittArithmeticWeightBounds.mem_weight_le_of_le ?_ h1
    have hPowPos15 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have hE : ((p ^ m * D - N₀ : ℕ) : ℝ) ≤ (p : ℝ) ^ m * D := by exact_mod_cast Nat.sub_le _ _
    have hScaledLeD : ((p ^ m * D - N₀ : ℕ) : ℝ) / (p : ℝ) ^ m ≤ D := by
      rw [div_le_iff₀ hPowPos15]; linarith
    calc ((p ^ m * D - N₀ : ℕ) : ℝ) * ((m + 1 : ℕ) * (q / (p : ℝ) ^ m))
        = (m + 1) * q * (((p ^ m * D - N₀ : ℕ) : ℝ) / (p : ℝ) ^ m) := by push_cast; ring
      _ ≤ (m + 1) * q * D := mul_le_mul_of_nonneg_left hScaledLeD (by positivity)
  have hmul := ArithmeticCore.Gadget.MonicPolynomialData.TaylorStepMembership.mul_mem_submodule_mul_weight_at_most4 hPowMem hHApplied
  have heq : ((Λ + Γ + (m + 1) * q) * D : ℝ) = (Λ + Γ) * D + (m + 1) * q * D := by ring
  rw [heq, hCoeffPow, mul_assoc (c ^ (p ^ m * D - N₀)), hEvalScale, ← mul_sub]
  exact hmul

end ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
