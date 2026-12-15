/- Reading edition
Combines a polynomial root bound with homogeneous coefficient estimates to derive a
uniform complex evaluation bound from valuative domination and an auxiliary relation
hypothesis.
-/

import P.Hyperbolicity.A.AlgebraicImplicationsForValuativeBounds
import P.Hyperbolicity.V.ValuativeDominationAndHomogeneousRelationsPart2
import P.Hyperbolicity.P.PeriodPointPolynomialSpecialization

noncomputable section

open MvPolynomial Finset

namespace ArithmeticCore.Hyperbolic2

namespace HomogeneousPolynomialBounds

theorem le_one_add_sum_mul_of_pow_le_weighted_sum {d : ℕ} (hd : 0 < d) {x ρ : ℝ} (c : ℕ → ℝ) (hρ : 0 ≤ ρ)
    (hc : ∀ r, 0 ≤ c r) (h : x ^ d ≤ ∑ r ∈ range d, c r * ρ ^ (d - r) * x ^ r) :
    x ≤ (1 + ∑ r ∈ range d, c r) * ρ := by
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hsum : 0 ≤ ∑ r ∈ range d, c r := sum_nonneg fun r _ => hc r
  have hRhoX : ρ ≤ x := by nlinarith
  have hx0 : 0 < x := lt_of_le_of_lt (by positivity) hlt
  have key : ∀ r ∈ range d, c r * ρ ^ (d - r) * x ^ r ≤ c r * ρ * x ^ (d - 1) := by
    intro r hr
    have hr' : r < d := mem_range.mp hr
    obtain ⟨s, hs⟩ : ∃ s, d - r = s + 1 := ⟨d - r - 1, by omega⟩
    have hBasicBound : d - 1 = s + r := by omega
    rw [hs, hBasicBound, pow_succ, pow_add, mul_assoc, mul_assoc, mul_assoc]
    gcongr (c r) * ?_
    · exact hc r
    rw [← mul_assoc, mul_comm (ρ ^ s) ρ, mul_assoc]
    gcongr
  have h2 : ∑ r ∈ range d, c r * ρ ^ (d - r) * x ^ r ≤ (∑ r ∈ range d, c r) * ρ * x ^ (d - 1) := by
    rw [sum_mul, sum_mul]
    exact sum_le_sum key
  have h3 : (∑ r ∈ range d, c r) * ρ < x := by nlinarith
  have h4 : (∑ r ∈ range d, c r) * ρ * x ^ (d - 1) < x * x ^ (d - 1) :=
    mul_lt_mul_of_pos_right h3 (pow_pos hx0 _)
  have h5 : x * x ^ (d - 1) = x ^ d := by
    rw [← pow_succ']
    congr 1
    omega
  linarith

variable {k κ : Type} [Field k] [Algebra k ℂ]

def coeffNormSum (H : MvPolynomial κ k) : ℝ := ∑ m ∈ H.support, ‖algebraMap k ℂ (H.coeff m)‖

theorem coeff_norm_sum_nonneg (H : MvPolynomial κ k) : 0 ≤ coeffNormSum H :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem norm_aeval_le_coeff_norm_sum_mul_pow [Finite κ] {H : MvPolynomial κ k} {e : ℕ} (hH : H.IsHomogeneous e)
    (y : κ → ℂ) {ρ : ℝ} (hy : ∀ j, ‖y j‖ ≤ ρ) : ‖aeval y H‖ ≤ coeffNormSum H * ρ ^ e := by
  have := Fintype.ofFinite κ
  rw [aeval_def, eval₂_eq', coeffNormSum, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
  rw [norm_mul, norm_prod]
  gcongr
  have hdeg : ∑ i, m i = e := by
    have := hH (mem_support_iff.mp hm)
    rw [← this, Finsupp.weight_apply, Finsupp.sum_fintype]
    · simp
    · simp
  calc ∏ i, ‖y i ^ m i‖ ≤ ∏ i, ρ ^ m i := by
        gcongr with i
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hy i) _
    _ = ρ ^ e := by rw [prod_pow_eq_pow_sum, hdeg]

end HomogeneousPolynomialBounds

open HomogeneousPolynomialBounds in
theorem eval_bound_of_valuative_domination : PeriodPolynomialComparisonStep := by
  intro _ k K κ _ _ _ _ _ n ξ t Δ Z F G hDataZ hdom
  obtain ⟨d, H, hd, hH, heq⟩ := hdom.exists_homogeneous_monic_relation2
  set c : ℕ → ℝ := fun r => coeffNormSum (H r)
  refine ⟨((1 + ∑ r ∈ range d, c r)) ^ 2, fun p hp => ?_⟩
  set y : κ → ℂ := fun j => evalAt4 (complexifyPolynomial (G j)) p
  set x : ℂ := evalAt4 (complexifyPolynomial F) p
  set S : Polynomial (MvPolynomial (Fin n) k) := F ^ d + ∑ r ∈ range d, aeval G (H r) * F ^ r
  have hVal2 : evalParamsVarsHom ξ t S = 0 := by
    have hcomp : ∀ r, evalParamsVarsHom ξ t (aeval G (H r)) = aeval (fun j => evalPolynomialAtParams ξ t (G j)) (H r) := by
      intro r
      rw [aeval_def, aeval_def, eval₂_comp_left]
      congr 1
      ext a
      simp [evalParamsVarsHom]
    simp only [S, map_add, map_sum, map_mul, map_pow, hcomp, residue_hom_eq_fraction_value]
    exact heq
  have hPoint4 : evalAtPointHom p S = 0 := hDataZ.point_eval_zero_of_residue_zero hVal2 hp
  have hAevalChange : ∀ r, evalAtPointHom p (aeval G (H r)) = aeval y (H r) := by
    intro r
    rw [aeval_def, aeval_def, eval₂_comp_left]
    congr 1
    · ext a
      simp [evalAtPointHom]
    · funext j
      exact point_eval_eq_eval_complexification p (G j)
  have hEquation : x ^ d + ∑ r ∈ range d, aeval y (H r) * x ^ r = 0 := by
    simpa only [S, map_add, map_sum, map_mul, map_pow, hAevalChange, point_eval_eq_eval_complexification] using hPoint4
  set ρ : ℝ := Real.sqrt (normSq2 y)
  have hRhoPos : 0 ≤ ρ := Real.sqrt_nonneg _
  have hSqAux : 0 ≤ normSq2 y := sum_nonneg fun _ _ => by positivity
  have hy : ∀ j, ‖y j‖ ≤ ρ := by
    intro j
    apply Real.le_sqrt_of_sq_le
    exact single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun _ _ => by positivity) (mem_univ j)
  have hbound : ‖x‖ ^ d ≤ ∑ r ∈ range d, c r * ρ ^ (d - r) * ‖x‖ ^ r := by
    have : x ^ d = -∑ r ∈ range d, aeval y (H r) * x ^ r := eq_neg_of_add_eq_zero_left hEquation
    rw [← norm_pow, this, norm_neg]
    refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
    rw [norm_mul, norm_pow]
    gcongr
    exact norm_aeval_le_coeff_norm_sum_mul_pow (hH r) y hy
  have hRoot5 := le_one_add_sum_mul_of_pow_le_weighted_sum hd c hRhoPos (fun r => coeff_norm_sum_nonneg _) hbound
  calc ‖x‖ ^ 2 ≤ ((1 + ∑ r ∈ range d, c r) * ρ) ^ 2 := by gcongr
    _ = (1 + ∑ r ∈ range d, c r) ^ 2 * normSq2 y := by rw [mul_pow, Real.sq_sqrt hSqAux]

end ArithmeticCore.Hyperbolic2
