/- Reading edition
Evaluates the modular inversion identity at i/√p and uses character orthogonality to prove
absolute convergence and vanishing of a weighted sum of matrix coefficients.
-/

module
public import P.Consequences.M.MatrixFourierTransformsAndFrickeSums

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private lemma has_sum_nat_prod_fintype {ι E : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {F : ι → ℕ → E} {s : ι → E}
    (h : ∀ i, HasSum (F i) (s i)) : HasSum (fun m768693 : ℕ × ι => F m768693.2 m768693.1) (∑ i, s i) := by
  have hF : (fun m768693 : ℕ × ι => F m768693.2 m768693.1) = fun m768693 => ∑ i, if m768693.2 = i then F i m768693.1 else 0 := by
    funext m768693
    simp
  rw [hF]
  refine hasSum_sum fun i _ => ?_
  have hinj : Function.Injective (fun m : ℕ => (m, i)) := fun a b hab => (Prod.mk.inj hab).1
  rw [← hinj.hasSum_iff]
  · simpa [Function.comp_def] using h i
  · rintro ⟨m, j⟩ hMJ
    have hji : j ≠ i := fun hji => hMJ ⟨m, by simp [hji]⟩
    simp [hji]

private lemma trace_pairing_neg_swap (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    traceAdjugatePairing (-Y) X = -traceAdjugatePairing X Y := by
  simp only [traceAdjugatePairing, Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.neg_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  ring

private lemma neg_char_sum_trace_hyperplane (hL : MatrixFourierIdentities) {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ ≠ 0)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ∑ X, (if traceAdjugatePairing X ψ = 0 then ZMod.stdAddChar (-traceAdjugatePairing X Y) else 0) =
      (p : ℂ) ^ 3 * (if ∃ k : ZMod p, Y = k • ψ then 1 else 0) := by
  have h := (hL p).2 ψ hψ (-Y)
  have hSAux : (∃ k : ZMod p, -Y = k • ψ) ↔ ∃ k : ZMod p, Y = k • ψ := by
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨-k, by rw [_root_.neg_smul, ← hk, neg_neg]⟩
    · rintro ⟨k, hk⟩
      exact ⟨-k, by rw [hk, _root_.neg_smul]⟩
  simp only [trace_pairing_neg_swap, hSAux] at h
  exact h

variable (p) in
private noncomputable def inversionPoint : ℍ :=
  UpperHalfPlane.mk (Complex.I * (((√p)⁻¹ : ℝ) : ℂ)) (by
    have : 0 < √(p : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)
    simp [this, (Fact.out : p.Prime).pos])

private lemma sqrt_ne_zero' : (√(p : ℝ) : ℂ) ≠ 0 := by
  have : 0 < √(p : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)
  exact_mod_cast this.ne'

omit [Fact p.Prime] in
private lemma complex_sqrt_prime_sq : (√(p : ℝ) : ℂ) ^ 2 = p := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp

private lemma inversion_point_sq : ((inversionPoint p : ℂ)) ^ 2 = -((p : ℂ))⁻¹ := by
  simp only [inversionPoint, UpperHalfPlane.coe_mk, mul_pow, Complex.I_sq, Complex.ofReal_inv, inv_pow,
    complex_sqrt_prime_sq]
  ring

private lemma q_param_inversion_point :
    Function.Periodic.qParam p (inversionPoint p) = ((exp (-2 * π / (p * √p)) : ℝ) : ℂ) := by
  rw [Function.Periodic.qParam, Complex.ofReal_exp]
  congr 1
  have hs := sqrt_ne_zero' (p := p)
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [inversionPoint, UpperHalfPlane.coe_mk]
  push_cast
  field_simp
  ring_nf
  simp [Complex.I_sq]

private lemma q_param_S_inversion_point :
    Function.Periodic.qParam p ((ModularGroup.S • inversionPoint p : ℍ) : ℂ) = ((exp (-2 * π / √p) : ℝ) : ℂ) := by
  rw [Function.Periodic.qParam, Complex.ofReal_exp, UpperHalfPlane.modular_S_smul]
  congr 1
  have hs := sqrt_ne_zero' (p := p)
  have hp : (p : ℂ) = (√(p : ℝ) : ℂ) ^ 2 := complex_sqrt_prime_sq.symm
  simp only [inversionPoint, UpperHalfPlane.coe_mk]
  push_cast
  rw [hp]
  field_simp

private lemma complex_of_real_exp_pow (a : ℝ) (m : ℕ) : ((exp a : ℝ) : ℂ) ^ m = ((exp (m * a) : ℝ) : ℂ) := by
  rw [Real.exp_nat_mul, Complex.ofReal_pow]

theorem IsDualWeightTwoMatrixForm.weighted_coeff_has_sum_zero (hL : MatrixFourierIdentities) {G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ}
    {g : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hG : IsDualWeightTwoMatrixForm G g) {ψ : Matrix (Fin 2)
        (Fin 2) (ZMod p)} (hψ : ψ ≠ 0) :
    Summable (fun measurableSpace2 : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) =>
        ‖(periodExponentialWeights ψ measurableSpace2.2 measurableSpace2.1 :
        ℂ) * g measurableSpace2.1 measurableSpace2.2‖) ∧
      HasSum (fun measurableSpace2 : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) =>
          (periodExponentialWeights ψ measurableSpace2.2 measurableSpace2.1 :
          ℂ) * g measurableSpace2.1 measurableSpace2.2) 0 := by
  classical
  obtain ⟨hExp, -, hS⟩ := hG
  have hHigh : ∀ X, HasSum (fun m : ℕ => ((exp (-2 * π * m / √p) : ℝ) : ℂ) * g m X)
      (G X (ModularGroup.S • inversionPoint p)) := by
    intro X
    have h := (hExp X).2 (ModularGroup.S • inversionPoint p)
    simp only [pow_zero, one_mul, q_param_S_inversion_point, complex_of_real_exp_pow] at h
    convert h using 2 with m
    rw [mul_comm]
    congr 3
    ring
  have hLow4 : ∀ X, HasSum (fun m : ℕ => ((exp (-2 * π * m / (p * √p)) : ℝ) : ℂ) * g m X)
      (G X (inversionPoint p)) := by
    intro X
    have h := (hExp X).2 (inversionPoint p)
    simp only [pow_zero, one_mul, q_param_inversion_point, complex_of_real_exp_pow] at h
    convert h using 2 with m
    rw [mul_comm]
    congr 3
    ring
  set s : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ := fun X =>
    (if traceAdjugatePairing X ψ = 0 then G X (ModularGroup.S • inversionPoint p) else 0) +
      (if ∃ k : ZMod p, X = k • ψ then G X (inversionPoint p) else 0) with hsDef2
  have hf : ∀ X, HasSum (fun m : ℕ => (periodExponentialWeights ψ X m : ℂ) * g m X) (s X) := by
    intro X
    have h := ((hHigh X).mul_left (if traceAdjugatePairing X ψ = 0 then 1 else 0)).add
      ((hLow4 X).mul_left (if ∃ k : ZMod p, X = k • ψ then 1 else 0))
    convert h using 1
    · funext m
      simp only [periodExponentialWeights]
      split_ifs <;> push_cast <;> ring
    · simp only [hsDef2]
      split_ifs <;> simp
  have hsum : ∑ X, s X = 0 := by
    have hX : ∀ X, (if traceAdjugatePairing X ψ = 0 then G X (ModularGroup.S • inversionPoint p) else 0) =
        ((inversionPoint p : ℂ)) ^ 2 * (((p : ℂ) ^ 2)⁻¹ *
          ∑ Y, (if traceAdjugatePairing X ψ = 0 then ZMod.stdAddChar (-traceAdjugatePairing X Y) else 0) * G Y (inversionPoint p)) := by
      intro X
      rw [hS]
      split_ifs <;> simp
    simp only [hsDef2, Finset.sum_add_distrib, hX]
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    simp only [← Finset.sum_mul, neg_char_sum_trace_hyperplane hL hψ, mul_assoc, ← Finset.mul_sum, boole_mul,
      inversion_point_sq]
    have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · exact (has_sum_nat_prod_fintype fun X => (summable_norm_iff.mpr (hf X).summable).hasSum).summable
  · have h := has_sum_nat_prod_fintype hf
    rw [hsum] at h
    exact h

end ArithmeticResults
