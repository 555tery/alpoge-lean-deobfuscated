/- Reading edition
Computes coefficients of combinations of bivariate monomials and shows that if a plane
model equation divides the weighted operator applied to such a combination, all
coefficients vanish.
-/

module
public import P.Arithmetic.C.ChartSystemWeightedQuotients
public import P.AdditionalResults.N.NormalizedDerivationsAndSeparation

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {k K : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K] [hasGraphSizeBound k K]

omit [IsAlgClosed k] [CharZero k] in
private theorem coeff_monomial_combination {n : ℕ} (t : Fin (n + 1) × Fin (n - 1) → k) (a : Fin (n + 1) × Fin (n - 1)) :
    ((∑ b, t b • bivariateMonomial k n b).coeff a.2.val).coeff a.1.val = t a := by
  simp only [finsetSum_coeff, coeff_smul, bivariateMonomial, coeff_monomial, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    by_cases h2 : b.2.val = a.2.val
    · have h1 : b.1.val ≠ a.1.val := fun h1 => hb (Prod.ext (Fin.ext h1) (Fin.ext h2))
      simp only [h2, ↓reduceIte, coeff_monomial, h1, mul_zero]
    · simp [h2]
  · simp

omit [IsAlgClosed k] [CharZero k] in
private theorem coeff_monomial_combination_high {n : ℕ} (t : Fin (n + 1) × Fin (n - 1) → k) {m : ℕ}
    (hm : n - 1 ≤ m) : (∑ b, t b • bivariateMonomial k n b).coeff m = 0 := by
  simp only [finsetSum_coeff, coeff_smul, bivariateMonomial, coeff_monomial]
  refine Finset.sum_eq_zero fun b _ => ?_
  have : b.2.val ≠ m := by have := b.2.2; omega
  simp [this]

theorem IsPlaneModel.eq_zero_of_dvd_weighted_operator {x y : K} {G : k[X][Y]} {n : ℕ} (h : IsPlaneModel x y G)
    (hn : G.natDegree = n) (t : Fin (n + 1) × Fin (n - 1) → k)
    (ht : G ∣ ∑ a, t a • weightedCurveOperator G (derivative G) (bivariateMonomial k n a)) : t = 0 := by
  set u := ∑ a, t a • bivariateMonomial k n a with hu
  have hpos : 0 < n := hn ▸ h.nat_degree_pos
  have hsep : IsSeparatingElement k x := separating_of_finrank_ne_zero h.transcendental h.heightBound22
    (by rw [← h.natDegree_eq, hn]; exact Nat.cast_ne_zero.2 hpos.ne')
  have hgy : aevalAeval x y (derivative G) ≠ 0 := h.derivative_ne_zero_iff_separating.2 hsep
  set d := derivativeWrt k x
  have hBasicBound : d x = 1 := derivative_self hsep
  have hdNonneg : d ≠ 0 := fun e => by simp [e] at hBasicBound
  have hD : ∀ v, aevalAeval x y (curveDerivation2 G v) = aevalAeval x y (derivative G) * d (aevalAeval x y v) :=
    fun v => by
      have := eval_curveDerivation_mul_dx d h.aeval_eq_zero v
      rwa [hBasicBound, mul_one] at this
  rw [← weightedCurveOperator_sum_smul] at ht
  have hw := h.aeval_aeval_eq_zero_iff_dvd.2 ht
  simp only [weightedCurveOperator, map_sub, map_mul, hD] at hw
  set gy := aevalAeval x y (derivative G)
  set e := aevalAeval x y u
  set f := e / gy
  have hef : e = f * gy := (div_mul_cancel₀ e hgy).symm
  have hDf2 : d f = 0 := by
    have hl : d e = d f * gy + f * d gy := by
      rw [hef, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
    have h3 : gy ^ 3 * d f = 0 := by
      rw [hl] at hw
      rw [hef] at hw
      linear_combination hw
    exact (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ hgy)
  obtain ⟨l, hl⟩ : f ∈ Set.range (algebraMap k K) := by
    by_contra hf
    exact derivation_ne_zero_of_transcendental3 hdNonneg (transcendental_iff_not_constant.2 hf) hDf2
  have hz : u - C (C l) * derivative G = 0 := by
    refine h.eq_zero_of_degree_lt_of_eval_zero ?_ ?_
    · rw [degree_lt_iff_coeff_zero]
      intro m hm
      rw [coeff_sub, coeff_C_mul, coeff_derivative, hu, coeff_monomial_combination_high t (by omega),
        coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
    · rw [map_sub, map_mul, aevalAeval_C, aeval_C, hl]
      exact sub_eq_zero.2 hef
  have hLowerBound : l = 0 := by
    have := congrArg (fun p => (p.coeff (n - 1)).coeff 0) hz
    simp only [coeff_sub, coeff_C_mul, coeff_derivative, hu, coeff_monomial_combination_high t le_rfl,
      Nat.sub_add_cancel hpos] at this
    have hc : G.coeff n = 1 := hn ▸ h.monic.coeff_natDegree
    simpa [hc, Nat.cast_pred hpos, hpos.ne'] using this
  have hu0 : u = 0 := by simpa [hLowerBound] using hz
  funext a
  rw [← coeff_monomial_combination t a, ← hu, hu0]
  simp

end ArithmeticCore.FrobeniusProjectiveFiltration
