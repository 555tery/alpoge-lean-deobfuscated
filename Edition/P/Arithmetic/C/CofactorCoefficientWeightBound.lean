/- Reading edition
Shows weighted-homogeneous polynomials and the constant coefficient of a product cofactor
lie in weight-bounded submodules, combining these to prove the local root-series
approximation statement.
-/

module
public import P.Arithmetic.T.TeichmullerScalingOfWittEvaluation
public import P.Arithmetic.C.CofactorProductFactorization
public import P.Arithmetic.W.WittArithmeticCoordinateWeights
public import P.Arithmetic.W.WittPolynomialEvaluationWeight
public import P.Arithmetic.G.GenericWittPairWeightBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.Gadget.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace TaylorStepMembership

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem weighted_homogeneous_mem_weightAtMost {m N₀ D : ℕ} {P : CoordPolynomial K (constantDepth 2 (m + 1))}
    (hP : P.IsWeightedHomogeneous (frobeniusWeight2 p (constantDepth 2 (m + 1))) N₀) (hN : N₀ ≤ p ^ m * D) :
    P ∈ weightAtMost p _ K 1 D := by
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  have hw : Finsupp.weight (frobeniusWeight2 p (constantDepth 2 (m + 1))) a = N₀ := hP (mem_support_iff.1 ha)
  have hw' : (N₀ : ℝ) = ∑ v ∈ a.support, (a v : ℝ) * (p : ℝ) ^ v.1.2 := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum]
    push_cast
    simp [frobeniusWeight2, smul_eq_mul]
  have hPowPos15 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [WittEvaluationWeightBound.monomial_weight_constant_depth]
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div, ← hw', div_le_iff₀ hPowPos15]
  have : ((N₀ : ℕ) : ℝ) ≤ ((p ^ m * D : ℕ) : ℝ) := Nat.cast_le.2 hN
  push_cast at this
  linarith

theorem cofactor_coeff_zero_mem_weightAtMost (r m q : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (v : Fin q) :
    (rootCofactor p K r m g₀ θ v).coeff 0 ∈ weightAtMost p (auxVarDepth r m) K 1 (q / p ^ m) := by
  have hu : ∀ l, (wittVariables p (auxVarDepth r m) K l).coeff 0 ∈ weightAtMost p (auxVarDepth r m) K 1 (1 / p ^ m) := fun l => by
    simpa using WittArithmeticWeightBounds.witt_variable_coeff_mem_weight_at_most (ω := 1) m l rfl 0 (Nat.zero_le m)
  have hf : ∀ u ∈ Finset.univ.erase v, (wittVariables p (auxVarDepth r m) K Constraint.numeratorVar).coeff 0 -
      C ((θ u).coeff 0) * (wittVariables p (auxVarDepth r m) K Constraint.denominatorVar).coeff 0 ∈ weightAtMost p (auxVarDepth r m) K 1 (1 / p ^ m) :=
    fun u _ => sub_mem (hu _) (by simpa using mul_mem_weightAtMost (WittArithmeticWeightBounds.C_mem_weight_at_most_zero2 ((θ u).coeff 0)) (hu _))
  have hSum := WittEvaluationWeightBound.prod_pow_mem_weight_at_most (Finset.univ.erase v) _ (fun _ => 1) _ hf
  simp only [pow_one, Nat.cast_one, one_mul, Finset.sum_const, nsmul_eq_mul] at hSum
  rw [← WittVector.constantCoeff_apply]
  simp only [rootCofactor, map_mul, map_prod, map_sub, WittVector.constantCoeff_apply, WittVector.map_coeff]
  refine WittArithmeticWeightBounds.mem_weight_le_of_le ?_ (mul_mem_weightAtMost (WittArithmeticWeightBounds.C_mem_weight_at_most_zero2 (g₀.coeff 0)) hSum)
  have hcard : ((Finset.univ.erase v).card : ℝ) ≤ q := by
    exact_mod_cast (Finset.card_erase_le).trans (by simp)
  have hPowPos15 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [zero_add, ← div_eq_mul_one_div]
  exact div_le_div_of_nonneg_right hcard hPowPos15.le

theorem mul_mem_submodule_mul_weight_at_most4 {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {I : Submodule K (CoordPolynomial K dep)} {A B : ℝ}
    {s t : CoordPolynomial K dep} (hs : s ∈ weightAtMost p dep K ω B) (ht : t ∈ I * weightAtMost p dep K ω A) :
    s * t ∈ I * weightAtMost p dep K ω (A + B) := by
  induction ht using Submodule.mul_induction_on' with
  | mem_mul_mem i hi u hu =>
    rw [mul_left_comm]
    exact Submodule.mul_mem_mul hi (by rw [mul_comm]; exact mul_mem_weightAtMost hu hs)
  | add x _ z _ hx hz =>
    rw [mul_add]
    exact add_mem hx hz

end TaylorStepMembership

open TaylorStepMembership in
theorem taylor_step_membership : TaylorStepMembership := by
  intro p _ K _ r m k q g₀ θ v ρ j₀ c' Y w P N₀ D Λ Γ hw hG hP hN hAuxiliary hΛ hΓ hx0 hx1 hFinal
  set y := rootCofactor p K r m g₀ θ v with hy
  set c := y.coeff 0 ^ (m + 1) with hc
  set x : CoordinateFamily p (Fin 2) (CoordPolynomial K (auxVarDepth r m)) :=
    ![WittVector.teichmuller p c * wittVariables p (auxVarDepth r m) K Constraint.denominatorVar,
      WittVector.map C (θ v) * (WittVector.teichmuller p c * wittVariables p (auxVarDepth r m) K Constraint.denominatorVar) + Y * w] with hx
  set e : CoordinateFamily p (Fin 2) (CoordPolynomial K (auxVarDepth r m)) := ![0, WittVector.map C c' * evaluatedRelations p K r m ρ j₀ * w] with he
  have hEvalScale : c ^ N₀ * ev K _ (wittVariablePair p K r m) P = ev K _ (x + e) P := by
    rw [← teichmuller_scaling p K (constantDepth 2 (m + 1)) _ (wittVariablePair p K r m) c N₀ P hP]
    congr 1
    apply ev_eq_of_truncate_eq
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp only [x, e, wittVariablePair, Pi.add_apply, Matrix.cons_val_zero, add_zero]
    · have hs := cofactor_truncation_identity p K r m q g₀ θ v w hw
      rw [hG, ← hy, ← hc] at hs
      simp only [x, e, wittVariablePair, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show constantDepth 2 (m + 1) 1 = m + 1 from rfl, hs]
      exact congrArg (WittVector.truncate (m + 1)) (by ring)
  have hCoeffPow : y.coeff 0 ^ (p ^ m * ((m + 1) * D)) = c ^ (p ^ m * D - N₀) * c ^ N₀ := by
    rw [← pow_add, Nat.sub_add_cancel hN, hc, ← pow_mul]
    ring_nf
  have hReduced := low_weight_taylor_remainder_bound p K r m k ρ j₀ c' P x w D Λ Γ (weighted_homogeneous_mem_weightAtMost hP hN) hAuxiliary hΛ hΓ
    (by intro i; fin_cases i; exacts [hx0, hx1]) hFinal
  have hPowMem : c ^ (p ^ m * D - N₀) ∈ weightAtMost p (auxVarDepth r m) K 1 ((m + 1) * q * D) := by
    have h1 := pow_mem_weight_le (pow_mem_weight_le (cofactor_coeff_zero_mem_weightAtMost r m q g₀ θ v) (m + 1)) (p ^ m * D - N₀)
    refine WittArithmeticWeightBounds.mem_weight_le_of_le ?_ h1
    have hPowPos15 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have hE : ((p ^ m * D - N₀ : ℕ) : ℝ) ≤ (p : ℝ) ^ m * D := by exact_mod_cast Nat.sub_le _ _
    have hScaledLeD : ((p ^ m * D - N₀ : ℕ) : ℝ) / (p : ℝ) ^ m ≤ D := by
      rw [div_le_iff₀ hPowPos15]; linarith
    calc ((p ^ m * D - N₀ : ℕ) : ℝ) * ((m + 1 : ℕ) * (q / (p : ℝ) ^ m))
        = (m + 1) * q * (((p ^ m * D - N₀ : ℕ) : ℝ) / (p : ℝ) ^ m) := by push_cast; ring
      _ ≤ (m + 1) * q * D := mul_le_mul_of_nonneg_left hScaledLeD (by positivity)
  have hmul := mul_mem_submodule_mul_weight_at_most4 hPowMem hReduced
  have heq : ((Λ + Γ + (m + 1) * q) * D : ℝ) = (Λ + Γ) * D + (m + 1) * q * D := by ring
  rw [heq, hCoeffPow, mul_assoc (c ^ (p ^ m * D - N₀)), hEvalScale, ← mul_sub]
  exact hmul

end ArithmeticCore.Gadget.MonicPolynomialData
