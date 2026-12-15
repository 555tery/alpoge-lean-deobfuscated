/- Reading edition
Characterizes homogeneous equations on point differences by substituted group laws and
preserves those equations under field endomorphisms fixing the first representative.
-/

module
public import P.Consequences.P.ProjectivePointsAndInvariantFormEvaluation
public import P.Consequences.T.TranslatedPolynomialDefinition

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.CoefficientHeightReduction
open MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : importedLogForms ρ}
  {E : Type} [Field E] [Algebra k E]

private theorem aeval_smul_of_homogeneous {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

private theorem aeval_substitution_zero_of_sub_on (G : ω.importedGroupLaw) {σ : ι' → MvPolynomial (Fin (r + 1)) k}
    (hσ : Homogeneous2 σ) {P Q : G.RationalPoint2 E} {x y : Fin (r + 1) → E} (hx : P.Has2 x) (hy : Q.Has2 y)
    (hPQ : (P - Q).On2 σ) (i : ι') (j : Fin G.n) : aeval x (translatePoly (σ i) (G.law j) y) = 0 := by
  obtain ⟨e, he⟩ := hσ i
  rw [aeval_translatePoly]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  by_cases h0 : (fun l => aeval (Sum.elim x y) (G.law j l)) = 0
  · obtain ⟨z, hz⟩ : ∃ z, (P - Q).Has2 z := ⟨_, importedLogForms.RationalPoint2.has_rep _⟩
    have h1 := aeval_smul_of_homogeneous he (0 : E) z
    rw [zero_smul, (hz.isOn_iff_of_chart_coordinates hσ).1 hPQ i, mul_zero] at h1
    rw [h0]
    exact h1
  · obtain ⟨l, hl⟩ := Function.ne_iff.1 h0
    have hs : (P - Q).Has2 fun l => aeval (Sum.elim x y) (G.law j l) := G.sound E P Q x y hx hy j l hl
    exact (hs.isOn_iff_of_chart_coordinates hσ).1 hPQ i

theorem sub_on_of_aeval_substitution_zero (hρ : Homogeneous2 ρ) (G : ω.importedGroupLaw) {σ : ι' → MvPolynomial (Fin (r + 1)) k}
    (hσ : Homogeneous2 σ) {P' Q : G.RationalPoint2 E} {x y : Fin (r + 1) → E} (hx : P'.Has2 x) (hy : Q.Has2 y)
    (h : ∀ i j, aeval x (translatePoly (σ i) (G.law j) y) = 0) : (P' - Q).On2 σ := by
  obtain ⟨j, l, hjl⟩ := G.complete E P' Q x y hx hy
  have hs : (P' - Q).Has2 fun l => aeval (Sum.elim x y) (G.law j l) := G.sound E P' Q x y hx hy j l hjl
  refine (hs.isOn_iff_of_chart_coordinates hσ).2 fun i => ?_
  have := h i j
  rw [aeval_translatePoly] at this
  simpa only [Algebra.algebraMap_self, RingHom.id_apply] using this

theorem aeval_homogeneous_component_eq_zero_of_sub_on [Infinite E] (hρ : Homogeneous2 ρ) (G : ω.importedGroupLaw)
    {σ : ι' → MvPolynomial (Fin (r + 1)) k} (hσ : Homogeneous2 σ) {P Q : G.RationalPoint2 E} {x y : Fin (r + 1) → E}
    (hx : P.Has2 x) (hy : Q.Has2 y) (hPQ : (P - Q).On2 σ) (i : ι') (j : Fin G.n) (d : ℕ) :
    aeval x (homogeneousComponent d (translatePoly (σ i) (G.law j) y)) = 0 := by
  set p := translatePoly (σ i) (G.law j) y
  have hsum : ∀ t : E, aeval (t • x) p =
      ∑ d ∈ Finset.range (p.totalDegree + 1), t ^ d * aeval x (homogeneousComponent d p) := by
    intro t
    conv_lhs => rw [← sum_homogeneousComponent p]
    rw [map_sum]
    exact Finset.sum_congr rfl fun d _ =>
      aeval_smul_of_homogeneous (homogeneousComponent_isHomogeneous d p) t x
  set F : Polynomial E := ∑ d ∈ Finset.range (p.totalDegree + 1),
    Polynomial.C (aeval x (homogeneousComponent d p)) * Polynomial.X ^ d with hFEq5
  have hF : ∀ t, F.eval t = aeval (t • x) p := by
    intro t
    simp only [hFEq5, hsum, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  have hF0 : F = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.infinite_univ.diff (Set.finite_singleton (0 : E))).mono fun t ht => ?_
    simp only [Set.mem_diff, Set.mem_univ, Set.mem_singleton_iff, true_and] at ht
    simp only [Set.mem_setOf_eq, Polynomial.IsRoot.def, hF]
    exact aeval_substitution_zero_of_sub_on G hσ (hx.smul ht) hy hPQ i j
  by_cases hd : d ≤ p.totalDegree
  · have := congrArg (fun q : Polynomial E => q.coeff d) hF0
    simp only [hFEq5, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
      Finset.sum_ite_eq, Finset.mem_range] at this
    simpa [Nat.lt_succ_of_le hd] using this
  · rw [homogeneousComponent_eq_zero d p (by omega), map_zero]

theorem exists_sub_on_of_map_fixing_left (hρ : Homogeneous2 ρ) (G : ω.importedGroupLaw) {σ : ι' → MvPolynomial (Fin (r + 1)) k}
    (hσ : Homogeneous2 σ) (f : E →ₐ[k] E) {P Q : G.RationalPoint2 E} {x y : Fin (r + 1) → E} (hx : P.Has2 x)
    (hfx : ∀ l, f (x l) = x l) (hy : Q.Has2 y) (hPQ : (P - Q).On2 σ) :
    ∃ Q' : G.RationalPoint2 E, Q'.Has2 (fun l => f (y l)) ∧ (P - Q').On2 σ := by
  refine ⟨G.map hρ f Q, G.map_has_coords hρ f hy, ?_⟩
  have hP : G.map hρ f P = P := by
    refine importedLogForms.RationalPoint2.Has2.ext ?_ hx
    have := G.map_has_coords hρ f hx
    simpa only [hfx] using this
  obtain ⟨z, hz⟩ : ∃ z, (P - Q).Has2 z := ⟨_, importedLogForms.RationalPoint2.has_rep _⟩
  have hfz := G.map_has_coords hρ f hz
  rw [map_sub, hP] at hfz
  refine (hfz.isOn_iff_of_chart_coordinates hσ).2 fun i => ?_
  have hcomp := congrArg (fun φ : MvPolynomial (Fin (r + 1)) k →ₐ[k] E => φ (σ i)) (MvPolynomial.comp_aeval z f)
  simp only [AlgHom.comp_apply] at hcomp
  rw [← hcomp, (hz.isOn_iff_of_chart_coordinates hσ).1 hPQ i, map_zero]

end ArithmeticResults.LogCotangent2.CoefficientHeightReduction
