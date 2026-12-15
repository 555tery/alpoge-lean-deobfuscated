/- Reading edition
Computes singleton index weights and bounds monomial and polynomial evaluations to show
that the low weight Taylor sum respects the prescribed filtration.
-/

import P.Arithmetic.W.WittPerturbationAndDivisibilityStatements

noncomputable section
namespace ArithmeticCore.Gadget.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace LowWeightTaylorWeightBound

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

theorem mem_weight_at_most_of_le24 {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : CoordPolynomial K dep} (hQ : Q ∈ weightAtMost p dep K ω γ) : Q ∈ weightAtMost p dep K ω γ' :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans hγ

theorem index_weight_single3 (m : ℕ) (v : CoordIndex (constantDepth 2 (m + 1))) (k : ℕ) :
    indexWeight p 1 (Finsupp.single v k) = k * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [indexWeight, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply, one_mul, coordWeight]
  congr 1
  simp only [constantDepth, pow_succ]
  field_simp

theorem ev_monomial_mem_weight_at_most (m : ℕ) (x : CoordinateFamily p (Fin 2) (CoordPolynomial K dep)) (Λ : ℝ)
    (hx : ∀ i, ∀ j ≤ m, (x i).coeff j ∈ weightAtMost p dep K ω (Λ * p ^ j / p ^ m)) (a : WittMultiIndex (constantDepth 2 (m + 1))) :
    ev K (constantDepth 2 (m + 1)) x (monomial a 1) ∈ weightAtMost p dep K ω (Λ * indexWeight p 1 a) := by
  induction a using Finsupp.induction with
  | zero =>
    have h := pow_mem_weight_le (Submodule.zero_mem (weightAtMost p dep K ω 0)) 0
    rw [pow_zero, Nat.cast_zero, zero_mul] at h
    rw [monomial_zero', C_1, map_one, indexWeight, map_zero, mul_zero]
    exact h
  | single_add v k a _ _ ih =>
    have hEvalXMem : ev K (constantDepth 2 (m + 1)) x (X v) ∈ weightAtMost p dep K ω (Λ * p ^ v.1.2 / p ^ m) := by
      rw [ev, aeval_X]
      exact hx _ _ (Nat.lt_succ_iff.1 v.2)
    have h := mul_mem_weightAtMost (pow_mem_weight_le hEvalXMem k) ih
    rw [← mul_one (1 : K), ← monomial_mul_monomial, ← X_pow_eq_monomial, map_mul, map_pow]
    rw [multiIndexWeight_add, index_weight_single3]
    refine mem_weight_at_most_of_le24 (le_of_eq ?_) h
    ring

theorem ev_mem_weight_at_most_of_coeff_bounds (m : ℕ) (x : CoordinateFamily p (Fin 2) (CoordPolynomial K dep)) (Λ δ : ℝ) (hΛ : 0 ≤ Λ)
    (hx : ∀ i, ∀ j ≤ m, (x i).coeff j ∈ weightAtMost p dep K ω (Λ * p ^ j / p ^ m)) (Q : CoordPolynomial K (constantDepth 2 (m + 1)))
    (hQ : Q ∈ weightAtMost p _ K 1 δ) : ev K (constantDepth 2 (m + 1)) x Q ∈ weightAtMost p dep K ω (Λ * δ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  exact Submodule.smul_mem _ _
    (mem_weight_at_most_of_le24 (mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 hQ a ha) hΛ) (ev_monomial_mem_weight_at_most m x Λ hx a))

end LowWeightTaylorWeightBound

open LowWeightTaylorWeightBound in
theorem low_weight_taylor_weight_bound : LowWeightTaylorWeightBound := by
  intro p _ K _ ι dep m ω P x e Λ D' hΛ _ hxe hP
  refine Submodule.sum_mem _ fun I _ => ?_
  have h := mul_mem_weightAtMost
    (ev_mem_weight_at_most_of_coeff_bounds m x Λ _ hΛ (fun i j hj => (hxe i j hj).1) _ (deriv_mem_weightedDegLe I hP))
    (ev_mem_weight_at_most_of_coeff_bounds m e Λ _ hΛ (fun i j hj => (hxe i j hj).2) (monomial I 1)
      (mem_weightAtMost_iff.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]))
  rw [← mul_add, sub_add_cancel] at h
  exact h

end ArithmeticCore.Gadget.MonicPolynomialData
