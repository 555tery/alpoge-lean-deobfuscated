/- Reading edition
Shows that real parts of complex polynomials uniformly approximate continuous real
functions on the unit circle and satisfy the mean value identity there.
-/

import Mathlib

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped Real ComplexConjugate

namespace ArithmeticCore.Hyperbolic2.CirclePolynomialApproximation

theorem circleAverage_polynomial_re (P : Polynomial ℂ) :
    Real.circleAverage (fun ζ => (P.eval ζ).re) 0 1 = (P.eval 0).re := by
  have hd : DiffContOnCl ℂ (fun ζ => P.eval ζ) (ball (0 : ℂ) |1|) :=
    (Polynomial.differentiable P).diffContOnCl
  have hi : CircleIntegrable (fun ζ => P.eval ζ) 0 1 :=
    (Polynomial.continuous P).continuousOn.circleIntegrable'
  have := Complex.reCLM.circleAverage_comp_comm hi
  rw [hd.circleAverage] at this
  exact this

private lemma re_mul_zpow_eq_re_mul_natAbs {ζ : ℂ} (hζ : ‖ζ‖ = 1) (a : ℂ) (n : ℤ) :
    (a * ζ ^ n).re = ((if 0 ≤ n then a else conj a) * ζ ^ n.natAbs).re := by
  rcases le_or_gt 0 n with hn | hn
  · simp only [hn, ↓reduceIte]
    rw [← zpow_natCast, Int.natAbs_of_nonneg hn]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨n.natAbs, by omega⟩
    have h1 : ‖ζ ^ m‖ = 1 := by rw [norm_pow, hζ, one_pow]
    have hinv : (ζ ^ m)⁻¹ = conj (ζ ^ m) := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h1]; simp
    simp only [hn.not_ge, ↓reduceIte]
    rw [Int.natAbs_neg, Int.natAbs_natCast, zpow_neg, zpow_natCast, hinv]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring

theorem exists_polynomial_re_approx_on_circle {h : ℂ → ℝ} (hh : Continuous h) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : Polynomial ℂ, ∀ ζ ∈ sphere (0 : ℂ) 1, |(P.eval ζ).re - h ζ| < δ := by
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  let F : C(AddCircle (2 * π), ℂ) :=
    ⟨fun x => (h (AddCircle.toCircle x : ℂ) : ℂ),
      continuous_ofReal.comp (hh.comp (continuous_subtype_val.comp AddCircle.continuous_toCircle))⟩
  have hF : F ∈ closure (↑(Submodule.span ℂ (range (fourier (T := 2 * π)))) : Set _) := by
    rw [← Submodule.topologicalClosure_coe, span_fourier_closure_eq_top]; trivial
  obtain ⟨G, hG, hFG⟩ := Metric.mem_closure_iff.1 hF δ hδ
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hG
  refine ⟨c.sum fun n a => Polynomial.C (if 0 ≤ n then a else conj a) * Polynomial.X ^ n.natAbs, ?_⟩
  intro ζ hζ
  have hζ1 : ‖ζ‖ = 1 := by simpa using hζ
  have hZeta4 : exp (arg ζ * I) = ζ := by
    have := Complex.norm_mul_exp_arg_mul_I ζ
    rwa [hζ1, ofReal_one, one_mul] at this
  set θ := arg ζ with hθ
  clear_value θ
  have key := lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm (F - c.sum fun n a => a • fourier n)
    (θ : AddCircle (2 * π))) (by rw [← dist_eq_norm]; exact hFG)
  have hx : (AddCircle.toCircle (θ : AddCircle (2 * π)) : ℂ) = ζ := by
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, ← hZeta4]
    congr 1
    push_cast
    field_simp
  have hExpNeg : ∀ n : ℤ, fourier n (θ : AddCircle (2 * π)) = ζ ^ n := by
    intro n
    rw [fourier_coe_apply, ← hZeta4, ← Complex.exp_int_mul]
    congr 1
    field_simp
    push_cast
    ring
  have hsum : (c.sum fun n a => a • fourier n) (θ : AddCircle (2 * π)) =
      ∑ n ∈ c.support, c n * ζ ^ n := by
    simp [Finsupp.sum, hExpNeg]
  have hP : ((c.sum fun n a => Polynomial.C (if 0 ≤ n then a else conj a) *
      Polynomial.X ^ n.natAbs).eval ζ).re = (∑ n ∈ c.support, c n * ζ ^ n).re := by
    simp only [Finsupp.sum, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Complex.re_sum]
    exact Finset.sum_congr rfl fun n _ => (re_mul_zpow_eq_re_mul_natAbs hζ1 (c n) n).symm
  rw [hP]
  rw [ContinuousMap.sub_apply, hsum] at key
  have hFAux4 : F (θ : AddCircle (2 * π)) = (h ζ : ℂ) := by
    simp only [F, ContinuousMap.coe_mk, hx]
  rw [hFAux4] at key
  calc |(∑ n ∈ c.support, c n * ζ ^ n).re - h ζ|
      = |((∑ n ∈ c.support, c n * ζ ^ n) - (h ζ : ℂ)).re| := by simp
    _ ≤ ‖(∑ n ∈ c.support, c n * ζ ^ n) - (h ζ : ℂ)‖ := Complex.abs_re_le_norm _
    _ = ‖(h ζ : ℂ) - ∑ n ∈ c.support, c n * ζ ^ n‖ := norm_sub_rev _ _
    _ < δ := key

end ArithmeticCore.Hyperbolic2.CirclePolynomialApproximation
