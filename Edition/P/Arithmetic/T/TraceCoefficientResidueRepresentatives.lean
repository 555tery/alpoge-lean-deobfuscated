/- Reading edition
Constructs residue pairing representatives extracting trace polynomial coefficients,
identifies the indices extracted by their pth powers and proves corresponding finite
linear combination formulas.
-/

module
public import P.Arithmetic.P.PoleSupportedTraceCoefficientFormulas

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

variable (k) in
def traceCoeffRepresentative (x : F) (n : ℕ) (t γ : F) (i : ℕ) : Place2 k F → F :=
  archChart t (-(γ * (t ^ (i + 1))⁻¹ * derivativeWrt k x t * (derivativeWrt k x t ^ n)⁻¹))

theorem trace_coeff_representative_mem (x : F) (n : ℕ) (t γ : F) (i : ℕ) : traceCoeffRepresentative k x n t γ i ∈ adeleSpace k F := by
  exact pole_supported_function_mem t _

theorem pairing_eq_trace_coeff {x t : F} (hx : IsSeparatingElement k x) (ht : IsSeparatingElement k t) {n : ℕ}
    {h h' γ : F} (hh : h = h' * derivativeWrt k x t ^ n) {Q : k[X]}
    (hQ : Algebra.trace k⟮t⟯ F (h' * γ) = aeval (AdjoinSimple.gen k t) Q) (i : ℕ) :
    residueSum k x (h • traceCoeffRepresentative k x n t γ i) = Q.coeff i := by
  have hD : derivativeWrt k x t ≠ 0 := (isSeparating_iff_derivative_ne_zero hx).1 ht
  have hStepError : Algebra.trace k⟮t⟯ F (-(h' * γ)) = aeval (AdjoinSimple.gen k t) (-Q) := by
    rw [map_neg, hQ, map_neg]
  have e : h * -(γ * (t ^ (i + 1))⁻¹ * derivativeWrt k x t * (derivativeWrt k x t ^ n)⁻¹) =
      -(h' * γ) * (t ^ (i + 1))⁻¹ * derivativeWrt k x t := by
    rw [hh]
    field_simp
  rw [traceCoeffRepresentative, smul_pole_supported_function, e, pole_functional_eq_neg_trace_coeff hx ht hStepError, coeff_neg, neg_neg]

variable (p : ℕ) [Fact p.Prime] [CharP F p]

theorem pth_power_pairing_eq_trace_coeff {x t : F} (hx : IsSeparatingElement k x) (ht : IsSeparatingElement k t) {n M : ℕ}
    (hM : M + p = p * n + 1) {h h' γ : F} (hh : h = h' * derivativeWrt k x t ^ M) {Q : k[X]}
    (hQ : Algebra.trace k⟮t⟯ F (h' * γ ^ p) = aeval (AdjoinSimple.gen k t) Q) (i : ℕ) :
    residueSum k x (h • traceCoeffRepresentative k x n t γ i ^ p) = Q.coeff (p * (i + 1) - 1) := by
  have hD : derivativeWrt k x t ≠ 0 := (isSeparating_iff_derivative_ne_zero hx).1 ht
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hStepError : Algebra.trace k⟮t⟯ F (-(h' * γ ^ p)) = aeval (AdjoinSimple.gen k t) (-Q) := by
    rw [map_neg, hQ, map_neg]
  have hDAux6 : derivativeWrt k x t ^ M * derivativeWrt k x t ^ p = derivativeWrt k x t ^ (p * n) * derivativeWrt k x t := by
    rw [← pow_add, hM, pow_succ]
  have e : h * (-(γ * (t ^ (i + 1))⁻¹ * derivativeWrt k x t * (derivativeWrt k x t ^ n)⁻¹)) ^ p =
      -(h' * γ ^ p) * (t ^ (p * (i + 1) - 1 + 1))⁻¹ * derivativeWrt k x t := by
    rw [hh, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (mul_ne_zero hp (Nat.succ_ne_zero i))),
      mul_comm p (i + 1), pow_mul, neg_pow, neg_one_pow_char F p, mul_pow, mul_pow, mul_pow,
      inv_pow, inv_pow, ← pow_mul (derivativeWrt k x t) n p, ← pow_mul t, mul_comm n p]
    generalize (t ^ ((i + 1) * p))⁻¹ = s
    have hSumBound7 : derivativeWrt k x t ^ (p * n) ≠ 0 := pow_ne_zero _ hD
    field_simp
    linear_combination (-(h' * γ ^ p)) * s * hDAux6
  rw [traceCoeffRepresentative, pole_supported_function_pow _ _ hp, smul_pole_supported_function, e, pole_functional_eq_neg_trace_coeff hx ht hStepError, coeff_neg, neg_neg]

theorem residue_pairing_sum_smul {x : F} (hx : IsSeparatingElement k x) {ι : Type} [Fintype ι]
    {α : ι → Place2 k F → F} (hα : ∀ l, α l ∈ adeleSpace k F) (c : ι → k) (h : F) :
    residueSum k x (h • ∑ l, c l • α l) = ∑ l, c l * residueSum k x (h • α l) := by
  have hmem : ∀ l ∈ Finset.univ, c l • h • α l ∈ adeleSpace k F := fun l _ =>
    adeles_smul_mem ((adeleSpace k F).smul_mem h (hα l)) (c l)
  rw [Finset.smul_sum]
  simp_rw [smul_comm h]
  rw [residueSum_finset_sum hx _ hmem]
  exact Finset.sum_congr rfl fun l _ => residueSum_smul hx ((adeleSpace k F).smul_mem h (hα l)) (c l)

theorem residue_pairing_sum_smul_pow {x : F} (hx : IsSeparatingElement k x) {ι : Type} [Fintype ι]
    {α : ι → Place2 k F → F} (hα : ∀ l, α l ∈ adeleSpace k F) (c : ι → k) (h : F) :
    residueSum k x (h • (∑ l, c l • α l) ^ p) = ∑ l, c l ^ p * residueSum k x (h • α l ^ p) := by
  have e : (∑ l, c l • α l) ^ p = ∑ l, c l ^ p • α l ^ p := by
    funext P
    simp only [Pi.pow_apply, Finset.sum_apply, Pi.smul_apply]
    rw [sum_pow_char]
    exact Finset.sum_congr rfl fun l _ => smul_pow _ _ _
  rw [e]
  exact residue_pairing_sum_smul hx (fun l => adeles_pow_mem (hα l) p) _ h

end ArithmeticCore.FrobeniusProjectiveFiltration
