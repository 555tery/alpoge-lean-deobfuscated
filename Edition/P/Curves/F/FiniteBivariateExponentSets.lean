/- Reading edition
Proves finiteness of bivariate exponent vectors of bounded total degree and uses the
resulting finite set in a conditional polynomial argument.
-/

import P.Curves.W.WeightedCopyIngredientChain

noncomputable section

namespace ArithmeticCore.SmoothCurveData.WeightedCopyFamily



namespace UltraproductPolynomialTransfer

theorem finite_bivariate_exponents (n : ℕ) :
    {m : Fin 2 →₀ ℕ | (m.sum fun _ e => e) ≤ n}.Finite := by
  refine (Finsupp.finite_of_degree_le (σ := Fin 2) n).subset ?_
  intro m hm
  rw [Set.mem_ofPred_eq, Finsupp.degree_apply]
  simpa [Finsupp.sum] using hm

end UltraproductPolynomialTransfer

theorem polynomial_result_of_finite_exponents : UltraproductPolynomialStep := by
  intro _ 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hℓ hc n G hG
  classical
  set S := (UltraproductPolynomialTransfer.finite_bivariate_exponents n).toFinset with hS
  have hsupp : ∀ k m, (G k).coeff m ≠ 0 → m ∈ S := by
    intro k m hm
    rw [hS, Set.Finite.mem_toFinset]
    exact (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hm)).trans (hG k).2
  set c : (Fin 2 →₀ ℕ) → K := fun m => e fun k => (G k).coeff m with hcEq
  have hSRel : ∀ m, m ∉ S → c m = 0 := by
    intro m hPowLeS
    have : (fun k => (G k).coeff m) = 0 := funext fun k => by
      by_contra h
      exact hPowLeS (hsupp k m h)
    simp [c, this]
  refine ⟨∑ m ∈ S, MvPolynomial.monomial m (c m), ?_, ?_, ?_, ?_⟩
  · intro h0
    have imported_bound_spec : ∀ m ∈ S, ∀ᶠ k in (𝒰 : Filter ℕ), (G k).coeff m = 0 := by
      intro m hm
      have : c m = 0 := by
        have := congrArg (fun p : MvPolynomial (Fin 2) K => p.coeff m) h0
        simpa [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hm] using this
      exact (he.2 _).1 this
    obtain ⟨k, hk⟩ := ((Filter.eventually_all_finset S).2 imported_bound_spec).exists
    apply (hG k).1
    ext m
    by_cases hm : m ∈ S
    · simpa using hk m hm
    · by_contra h
      exact hm (hsupp k m h)
  · refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    rw [hS, Set.Finite.mem_toFinset] at hm
    exact hm
  · intro m
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hm
    · rfl
    · exact (hSRel m hm).symm
  · intro z
    have hPointwise : ∀ m : Fin 2 →₀ ℕ,
        ℓ (fun k => algebraMap (E k) (L k) ((G k).coeff m) * m.prod fun i a => z i k ^ a) =
          algebraMap K Ω (c m) * m.prod fun i a => ℓ (z i) ^ a := by
      intro m
      have : (fun k => algebraMap (E k) (L k) ((G k).coeff m) * m.prod fun i a => z i k ^ a) =
          (fun k => algebraMap (E k) (L k) ((G k).coeff m)) * ∏ i ∈ m.support, z i ^ m i := by
        funext k
        simp [Finsupp.prod, Finset.prod_apply]
      rw [this, map_mul, map_prod, hc]
      simp [Finsupp.prod, map_pow]
    have hG' : ∀ k, MvPolynomial.aeval (fun i => z i k) (G k) =
        ∑ m ∈ S, algebraMap (E k) (L k) ((G k).coeff m) * m.prod fun i a => z i k ^ a := by
      intro k
      conv_lhs => rw [(G k).as_sum]
      rw [map_sum]
      simp only [MvPolynomial.aeval_monomial]
      refine Finset.sum_subset (fun m hm => hsupp k m (MvPolynomial.mem_support_iff.mp hm)) ?_
      intro m _ hm
      simp [MvPolynomial.notMem_support_iff.mp hm]
    have hFun : (fun k => MvPolynomial.aeval (fun i => z i k) (G k)) =
        ∑ m ∈ S, fun k =>
          algebraMap (E k) (L k) ((G k).coeff m) * m.prod fun i a => z i k ^ a := by
      funext k
      rw [hG', Finset.sum_apply]
    rw [hFun, map_sum, map_sum]
    simp only [MvPolynomial.aeval_monomial, hPointwise]

end ArithmeticCore.SmoothCurveData.WeightedCopyFamily
