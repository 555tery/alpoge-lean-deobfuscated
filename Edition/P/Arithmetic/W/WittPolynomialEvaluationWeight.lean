/- Reading edition
Expands coordinate polynomials into monomials and uses normalized prime power weights to
bound evaluation weight by the input scale times the polynomial weight bound.
-/

module
public import P.Arithmetic.W.WittPerturbationAndDivisibilityStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Gadget.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace WittEvaluationWeightBound

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

theorem mem_weight_at_most_of_le22 {γ γ' : ℝ} (h : γ ≤ γ') {Q : CoordPolynomial K dep} (hQ : Q ∈ weightAtMost p dep K ω γ) :
    Q ∈ weightAtMost p dep K ω γ' :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

theorem prod_pow_mem_weight_at_most {σ : Type} (s : Finset σ) (f : σ → CoordPolynomial K dep) (a : σ → ℕ) (c : σ → ℝ)
    (hf : ∀ v ∈ s, f v ∈ weightAtMost p dep K ω (c v)) :
    ∏ v ∈ s, f v ^ a v ∈ weightAtMost p dep K ω (∑ v ∈ s, (a v : ℝ) * c v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pow_mem_weight_le (p := p) (ω := ω) (γ := 0) (Q := (0 : CoordPolynomial K dep)) (zero_mem _) 0
  | insert v s hWitness ih =>
    rw [Finset.prod_insert hWitness, Finset.sum_insert hWitness]
    exact mul_mem_weightAtMost (pow_mem_weight_le (hf v (Finset.mem_insert_self v s)) _)
      (ih fun w hw => hf w (Finset.mem_insert_of_mem hw))

theorem coord_weight_constant_depth {n m : ℕ} (v : CoordIndex (constantDepth n (m + 1))) : coordWeight p v = (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [coordWeight]
  simp only [constantDepth]
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]

theorem monomial_weight_constant_depth {n m : ℕ} (a : WittMultiIndex (constantDepth n (m + 1))) :
    indexWeight p 1 a = ∑ v ∈ a.support, (a v : ℝ) * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul, coord_weight_constant_depth]

end WittEvaluationWeightBound

open WittEvaluationWeightBound in
theorem witt_evaluation_weight_bound : WittEvaluationWeightBound := by
  intro p _ K _ ι dep m ω n x Λ D' Q hΛ _ hx hQ
  classical
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def, Finsupp.prod]
  refine Submodule.smul_mem _ _ (mem_weight_at_most_of_le22 ?_ (prod_pow_mem_weight_at_most a.support
    (fun v => (x v.1.1).coeff v.1.2) a (fun v => Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m)
    fun v _ => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)))
  calc ∑ v ∈ a.support, (a v : ℝ) * (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) = Λ * indexWeight p 1 a := by
        rw [monomial_weight_constant_depth, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ ≤ Λ * D' := mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 hQ a ha) hΛ

end ArithmeticCore.Gadget.MonicPolynomialData
